"""Where the radicals sit.

Give every starred atom a loop +k*x and every unstarred atom a loop -k*x, where x is the distance of the atom
from a line. Outside the molecule the count is known exactly from the numbers of the two kinds of atoms. While
the line moves across the molecule the count changes only when it meets an unpaired orbital. The steps say how
many radicals there are and where, also when the usual count of the whole molecule shows none.
Theorems: lean/VifGeneral/Radicals.lean.
    python radicals.py
"""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from vifx import reduce_graph


# ---- molecules as patches of hexagons, bond length 1 -------------------------------------------------------
def hexagons(cells):
    pts = []
    for q, r in cells:
        cx, cy = np.sqrt(3) * (q + r / 2), 1.5 * r
        for k in range(6):
            t = np.pi / 6 + k * np.pi / 3; p = (cx + np.cos(t), cy + np.sin(t))
            if not any(abs(p[0] - o[0]) + abs(p[1] - o[1]) < 1e-2 for o in pts): pts.append(p)
    P = np.array(pts); return P - P.mean(0)


def bonds(P): d = np.linalg.norm(P[:, None] - P[None], axis=2); return (d > .5) & (d < 1.2)


def colours(A):
    c = np.zeros(len(A), int)
    for s in range(len(A)):
        if c[s]: continue
        c[s] = 1; stack = [s]
        while stack:
            i = stack.pop()
            for j in np.flatnonzero(A[i]):
                if c[j] == 0: c[j] = -c[i]; stack.append(j)
                else: assert c[j] == -c[i], "not alternant"
    return c


rows = lambda spec: [(q, r) for r, n, s in spec for q in range(s, s + n)]
def triangulene(n): return [(q, r) for r in range(n) for q in range(n - r)]
GOBLET = rows(((2, 3, -2), (1, 2, -1), (0, 1, 0), (-1, 2, 0), (-2, 3, 0)))
CORONENE = rows(((1, 2, -1), (0, 3, -1), (-1, 2, 0)))
MOLECULES = {"phenalenyl": triangulene(2), "triangulene": triangulene(3), "[4]triangulene": triangulene(4),
             "[5]triangulene": triangulene(5), "Clar goblet": GOBLET, "coronene": CORONENE, "pentacene": [(q, 0) for q in range(5)]}


# ---- the count along a road --------------------------------------------------------------------------------
def probe(A, c, x, k): return -A.astype(float) + np.diag(k * c * x)


def below(A, c, x, k): return reduce_graph(probe(A, c, x, k), tol=1e-9)[0]


def steps(P, k=.1, angle=0., n=160):
    """walk of a line across the molecule: [(position, change of the count, orbital)], count outside before and after"""
    A = bonds(P); c = colours(A); u = P @ np.array([np.cos(angle), np.sin(angle)])
    z = np.linspace(u.min() - .37, u.max() + .37, n); N = [below(A, c, u - q, k) for q in z]; out = []
    for a, b, x, y in zip(z, z[1:], N, N[1:]):
        if x != y:
            lo, hi = a, b
            for _ in range(40):
                m = (lo + hi) / 2; lo, hi = (m, hi) if below(A, c, u - m, k) == x else (lo, m)
            w, v = np.linalg.eigh(probe(A, c, u - lo, k)); i = np.argsort(abs(w))[:abs(y - x)]
            out.append((lo, y - x, (v[:, i] ** 2).sum(1)))
    return out, (z, np.array(N)), (A, c)


def cover(A, c, inside):
    """smallest number of atoms that touch all bonds crossing the border (a largest matching of these bonds)"""
    st, un = np.flatnonzero(c > 0), np.flatnonzero(c < 0); M = A[np.ix_(st, un)] & (inside[st][:, None] != inside[un][None])
    return int((maximum_bipartite_matching(csr_matrix(M.astype(int)), perm_type="column") >= 0).sum())


def certain(P):
    """largest number of radicals that the cut rule proves on one side of a straight line"""
    A = bonds(P); c = colours(A); best = 0
    for t in np.arange(0, np.pi, np.pi / 12):
        u = P @ np.array([np.cos(t), np.sin(t)])
        for q in np.unique((u + .01).round(6)):
            i = u < q; best = max(best, abs(int(c[i].sum())) - cover(A, c, i))
    return best


# ---- tests -------------------------------------------------------------------------------------------------
def test_theorems(n=1500, seed=1):
    """count outside, crossing of every extra level, cut rule, on random alternant graphs with random places"""
    rng = np.random.default_rng(seed); met = 0
    for _ in range(n):
        a, b = rng.integers(1, 7, 2); T = rng.normal(size=(a, b)) * (rng.random((a, b)) < rng.uniform(.2, 1)); N = a + b
        H = np.zeros((N, N)); H[:a, a:] = T; H += H.T; c = np.r_[np.ones(a), -np.ones(b)]; x = rng.uniform(-3, 3, N); k = 10 ** rng.uniform(-2, 1.5)
        M = lambda z: H + np.diag(k * c * (x - z)); cnt = lambda z: reduce_graph(M(z), tol=1e-10)[0]
        assert cnt(x.min() - 1e-2) == b and cnt(x.max() + 1e-2) == a
        z = rng.uniform(x.min(), x.max()); i = x < z; plain = int(((c > 0) & i).sum() + ((c < 0) & ~i).sum())
        assert abs(cnt(z) - plain) <= cover(H != 0, c, i)
        for j in range(min(a, b), max(a, b)):                # level number j has opposite signs at the two ends
            e = [np.linalg.eigvalsh(M(q))[j] for q in (x.min() - 1e-2, x.max() + 1e-2)]; assert e[0] * e[1] < 0; met += 1
    print(f"random graphs: {n}; count outside, cut rule and {met} levels that must be met: no exception")


def table(k=.1):
    print(f"\n{'molecule':16s}{'atoms':>6s}{'N*-N0':>7s}{'2S':>4s}  radicals met by a moving line (along, across)   proved by cutting")
    for nm, cells in MOLECULES.items():
        P = hexagons(cells); c = colours(bonds(P)); d = int(c.sum()); out = []
        for t in (np.pi / 2, 0):
            s, (z, N), _ = steps(P, k, t); out.append(" ".join(f"{q:+.1f}" if abs(m) == 1 else f"{q:+.1f}(x{abs(m)})" for q, m, _ in s) or "none")
            assert abs(N[-1] - N[0]) == abs(d)
        cut = certain(P); print(f"{nm:16s}{len(P):6d}{abs(d):7d}{abs(d):4d}  {out[0]:>22s} | {out[1]:<22s}  {cut}")
        if nm == "Clar goblet":
            A = bonds(P); w = np.linalg.eigvalsh(-A.astype(float)); assert d == 0 and (abs(w) < 1e-9).sum() == 2 and cut == 1
            s, (_, N), (_, col) = steps(P, k, np.pi / 2); assert [m for _, m, _ in s] in ([-1, 1], [1, -1])
            hidden = [(q, float((o * (col > 0)).sum())) for q, _, o in s]
    print(f"\nClar goblet: the whole molecule has 19 starred and 19 unstarred atoms, so its spin is zero. The line meets one radical at\n"
          f"{hidden[0][0]:+.2f} ({100*hidden[0][1]:.0f} % on starred atoms) and one at {hidden[1][0]:+.2f} ({100*hidden[1][1]:.0f} %). Different colours: the two spins are opposite (parallel_or_opposite).")
    P = hexagons(GOBLET); print("  the same two steps for k =", *(f"{q}: {', '.join(f'{s[0]:+.2f}' for s in steps(P, q, np.pi/2)[0])};" for q in (.02, .05, .2, .4)))


if __name__ == "__main__":
    test_theorems(); table()
