"""A floor under the energy.

Trial states give energies that are too high. Numbers that are certainly too low are harder to get. lean/VifGeneral proves,
for electrons on atoms with one orbital each and any state with any number of electrons:
    bonds_need_ions   squares of the bond orders at an atom <= 4 I (1 - I),  I = weight of the structures in which it is ionic
    drawing_floor     energy >= mu N + a sum over the dots of the drawing, each from its own loop, lines and repulsion
    mueller_below     energy >= Mueller's expression of 1984, for repulsion on the atoms
and where the last one ends:
    every_pair        two molecules side by side: Mueller's expression misses the van der Waals attraction
    mueller_too_high  three spin states
This script tests the statements by exact diagonalisation and applies them to pi systems.
    python floor.py
"""
from itertools import combinations, product
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
from scipy.sparse.linalg import eigsh
from magnet import basis, moves

BETA, U0, CC = 2.4, 11.26, 1.397                 # eV, eV, Angstrom: usual Pariser-Parr-Pople parameters of carbon
ohno = lambda r: 14.397 / np.sqrt((14.397 / U0) ** 2 + np.asarray(r) ** 2)     # repulsion at distance r (Ohno), eV


# ---- exact energies ------------------------------------------------------------------------------------------------
def charges(L, a, b):
    n = lambda k: (basis(L, k)[:, None] >> np.arange(L) & 1).astype(float) if k else np.zeros((1, L))
    return n(a)[:, None, :] + n(b)[None, :, :] - 1.


def exact(h, V, a, b):
    """lowest energy and state (matrix: up sets x down sets) for sum h c+c + 1/2 sum V (n_i - 1)(n_j - 1), real h"""
    L = len(h); lines = [(i, j, h[i, j]) for i, j in combinations(range(L), 2) if h[i, j]]
    q = charges(L, a, b); W = .5 * np.einsum("xyi,ij,xyj->xy", q, V, q) + (q + 1) @ np.diag(h)
    T = [moves(L, k, lines) if k else sp.csr_matrix((1, 1)) for k in (a, b)]; I = sp.identity
    H = (sp.kron(T[0], I(W.shape[1])) + sp.kron(I(W.shape[0]), T[1]) + sp.diags(W.ravel())).tocsr()
    if H.shape[0] < 500:
        e, x = np.linalg.eigh(H.toarray())
    else:
        e, x = eigsh(H, k=1, which="SA", v0=np.ones(H.shape[0]) + .01 * np.arange(H.shape[0]) / H.shape[0], tol=1e-11)
    return e[0], x[:, 0].reshape(W.shape)


def one_body(L, k):
    """E[i][j] = c+_i c_j for k electrons of one spin"""
    B = basis(L, k) if k else np.array([0]); ix = {s: n for n, s in enumerate(B)}; E = np.zeros((L, L, len(B), len(B)))
    for n, s in enumerate(B):
        for i, j in product(range(L), repeat=2):
            if s >> j & 1 and (i == j or not s >> i & 1):
                t = s ^ (1 << j); sign = bin(t & ((1 << j) - 1)).count("1") + bin(t & ((1 << i) - 1)).count("1")
                E[i, j, ix[t | 1 << i], n] = (-1) ** sign
    return E


def read(P, L, a, b):
    """bond orders and charges of both spins, and the ionic weight of every atom"""
    gu = np.einsum("xy,ijxz,zy->ij", P.conj(), one_body(L, a), P); gd = np.einsum("xy,ijyz,xz->ij", P.conj(), one_body(L, b), P)
    return gu, gd, np.einsum("xy,xyi->i", abs(P) ** 2, abs(charges(L, a, b)))


# ---- the floor read from the drawing ---------------------------------------------------------------------------------
def dot(alpha, W, d2, mu=0.):
    """what one dot contributes: loop alpha, repulsion W, sum of the squares of its lines d2"""
    A = W / 2 - abs(alpha - mu)
    return alpha - mu + A / 2 - np.sqrt(A * A / 4 + d2)


def drawing(K, W, N, mu=0.):
    d2 = (abs(K) ** 2).sum(1) - abs(np.diag(K)) ** 2
    return mu * N + dot(np.diag(K).real, W, d2, mu).sum()


def best_division(h, W, N, mu=0.):
    """divide every line between its two ends so that the floor becomes as high as possible (a convex problem)"""
    i, j = np.nonzero(np.triu(h, 1))
    def K(t): k = h.copy(); k[i, j] *= 1 + t; k[j, i] *= 1 - t; return k
    r = minimize(lambda t: -drawing(K(t), W + 1e-9, N, mu), np.full(len(i), .01), method="BFGS")
    return max(drawing(K(r.x), W, N, mu), drawing(h, W, N, mu))


# ---- Mueller's expression, its certified minimum, and Hartree-Fock ----------------------------------------------------
def roots(g):
    w, u = np.linalg.eigh(g); return np.sqrt(np.clip(w, 0, None)), u


def mueller_value(h, V, gu, gd):
    """Mueller's expression for repulsion V between all atoms"""
    r = (np.diag(gu) + np.diag(gd)).real; s = [(u * w) @ u.conj().T for w, u in (roots(gu), roots(gd))]
    return np.trace(h @ (gu + gd)).real + .5 * (r - 1) @ V @ (r - 1) + .5 * np.diag(V) @ r - .5 * np.sum(V * (abs(s[0]) ** 2 + abs(s[1]) ** 2))


def fermi(X, N):
    e, u = np.linalg.eigh(X); lo, hi = e[0] - 60, e[-1] + 60
    for _ in range(100):
        m = (lo + hi) / 2; n = 1 / (1 + np.exp(np.clip(e - m, -600, 600))); lo, hi = (lo, m) if n.sum() > N else (m, hi)
    return (u * n) @ u.T


def mueller_floor(h, W, a, b, steps=400):
    """A number certainly below Mueller's expression with repulsion W on the atoms, for all one-electron matrices with a and b
    electrons. The expression is convex, so any tangent plane lies below it, and the lowest value of a plane is a sum of levels."""
    D = np.diag(W)
    def slope(gu, gd):
        r = np.diag(gu) + np.diag(gd); out = []
        for g in (gu, gd):
            w, u = roots(g); w = np.maximum(w, 1e-9); s = np.einsum("ik,k,ik->i", u, w, u)
            out.append(h + np.diag(W * (r - .5)) - u @ ((u.T * (W * s)) @ u / (w[:, None] + w)) @ u.T)
        return out
    X = [h.copy(), h.copy()]; g = [fermi(x, n) for x, n in zip(X, (a, b))]; v = mueller_value(h, D, *g); step, best = 1., -np.inf
    for k in range(steps):
        A = slope(*g)
        plane = v - sum(np.sum(x * y) for x, y in zip(A, g)) + np.linalg.eigvalsh(A[0])[:a].sum() + np.linalg.eigvalsh(A[1])[:b].sum()
        best = max(best, plane)
        if v - best < 1e-8: break
        while True:
            Y = [x - step * (-y) for x, y in zip(X, A)]; g1 = [fermi(x, n) for x, n in zip(Y, (a, b))]; v1 = mueller_value(h, D, *g1)
            if v1 <= v + 1e-13 or step < 1e-8: break
            step /= 2
        X, g, v = Y, g1, v1; step *= 1.5
    return best


def colours(h):
    """+1 and -1 along the bonds, starting from atom 0"""
    s = np.zeros(len(h)); s[0] = 1
    for _ in h:
        for i, j in zip(*np.nonzero(h)): s[j] = s[j] or -s[i]
    return s


def hartree_fock(h, V, a, b, tries=4, seed=0):
    """lowest energy of a single determinant found (a ceiling), starting from equal spins, from spins that alternate, and at random"""
    rng = np.random.default_rng(seed); L = len(h); best = np.inf
    for t in range(tries):
        d = .4 * t * colours(h) if t < 2 else .3 * rng.normal(size=L); g = [np.diag(np.clip(n / L + x, 0, 1)) for n, x in ((a, d), (b, -d))]; old = 0.
        for k in range(500):
            r = np.diag(g[0]) + np.diag(g[1]) - 1; new = []
            for x, n in zip(g, (a, b)):
                w, u = np.linalg.eigh(h + np.diag(V @ r + .5 * np.diag(V)) - V * x); new.append(u[:, :n] @ u[:, :n].T)
            g = [.5 * x + .5 * y for x, y in zip(g, new)]; r = np.diag(new[0]) + np.diag(new[1])
            e = np.sum(h * (new[0] + new[1])) + .5 * (r - 1) @ V @ (r - 1) + .5 * np.diag(V) @ r - .5 * np.sum(V * (new[0] ** 2 + new[1] ** 2))
            best = min(best, e)
            if abs(e - old) < 1e-11: break
            old = e
    return best


# ---- tests on random states ---------------------------------------------------------------------------------------------
def test_random(n=400, seed=7):
    rng = np.random.default_rng(seed); z = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s); slack = np.full(4, np.inf)
    for t in range(n):
        L = int(rng.integers(2, 5)); a, b = (int(rng.integers(0, L + 1)) for _ in "ab"); h = z(L, L); h = (h + h.conj().T) / 2
        Eu, Ed = one_body(L, a), one_body(L, b); P = z(Eu.shape[2], Ed.shape[2]) * rng.random((Eu.shape[2], Ed.shape[2])) ** rng.integers(0, 6)
        q = charges(L, a, b); M = rng.normal(size=(L, L)); V = M @ M.T + np.diag(rng.uniform(0, 3, L)); U = np.diag(rng.uniform(0, 8, L))
        W = np.linalg.eigvalsh(V)[0] * np.ones(L); H = np.einsum("ij,ijxz->xz", h, Eu), np.einsum("ij,ijyz->yz", h, Ed)
        for k in range(2):                               # a random state, then a step towards the ground state
            P /= np.linalg.norm(P); gu, gd, I = read(P, L, a, b); g = gu + gd
            en = lambda R: (np.vdot(P, H[0] @ P + P @ H[1].T).real + np.sum(abs(P) ** 2 * .5 * np.einsum("xyi,ij,xyj->xy", q, R, q)))
            p2 = (abs(g) ** 2).sum(1) - abs(np.diag(g)) ** 2; slack[0] = min(slack[0], (4 * I * (1 - I) - p2).min())
            K = h + (lambda x: (x - x.conj().T) / 2)(z(L, L)) * rng.integers(0, 2); mu = rng.normal()
            K = K - 1j * np.diag(np.diag(K).imag)
            slack[1] = min(slack[1], en(V) - drawing(K, W, a + b, mu)); slack[2] = min(slack[2], en(U) - mueller_value(h, U, gu.T, gd.T))
            slack[3] = min(slack[3], en(V) - mueller_value(h, np.diag(W), gu.T, gd.T))
            P = P - .1 * (H[0] @ P + P @ H[1].T + P * .5 * np.einsum("xyi,ij,xyj->xy", q, V, q))
    print(f"{2 * n} random states of 2 to 4 atoms, complex lines, loops, random repulsion, 0 to 8 electrons; smallest slack")
    for s, m in zip(slack, ("bond orders against ionic weight", "energy above the drawing", "energy above Mueller, repulsion on the atoms",
                            "energy above Mueller with the part of the repulsion on the atoms")):
        print(f"  {m:68s}{s:10.1e}"); assert s > -1e-9, m


# ---- pi systems --------------------------------------------------------------------------------------------------------------
def places(kind):
    """places of the carbon atoms, all bonds 1.397 Angstrom, all angles 120 degrees"""
    hexagon = [(np.cos(t), np.sin(t)) for t in np.radians(30 + 60 * np.arange(6))]
    zigzag = lambda n: [(k * np.sqrt(3) / 2, .5 * (k % 2)) for k in range(n)]
    return CC * np.array({"ethylene": zigzag(2), "allyl radical": zigzag(3), "butadiene": zigzag(4), "hexatriene": zigzag(6), "benzene": hexagon,
                          "benzyl radical": hexagon + [(0, 2)], "naphthalene": hexagon + [(x + np.sqrt(3), y) for x, y in hexagon if x > -.1]}[kind])


def pi_system(kind):
    x = places(kind); r = np.linalg.norm(x[:, None] - x, axis=2); return np.where((r > .1) & (r < 1.6), -BETA, 0.), ohno(r)


def table():
    print(f"\npi electrons with repulsion between all atoms (beta = -{BETA} eV, U = {U0} eV, Ohno), energies in eV per molecule, zero: neutral atoms far apart")
    print(f"  {'':16s}{'W':>6s}{'drawing':>10s}{'divided':>10s}{'Mueller':>10s}{'exact':>10s}{'Hartree-Fock':>14s}   max (sum of p^2) / 4I(1-I)")
    for kind in ("ethylene", "allyl radical", "butadiene", "hexatriene", "benzene", "benzyl radical", "naphthalene"):
        h, V = pi_system(kind); L = len(h); a, b = (L + 1) // 2, L // 2; W = np.linalg.eigvalsh(V)[0] * np.ones(L)
        e, P = exact(h, V, a, b); lo, mid, up, hf = drawing(h, W, L), best_division(h, W, L), mueller_floor(h, W, a, b), hartree_fock(h, V, a, b)
        assert max(lo, mid, up) <= e + 1e-8 and e <= hf + 1e-8, kind
        ratio = "" 
        if L < 9:
            gu, gd, I = read(P, L, a, b); g = gu + gd; r = ((g ** 2).sum(1) - np.diag(g) ** 2) / (4 * I * (1 - I)); assert r.max() < 1 + 1e-9; ratio = f"{r.max():.3f}"
        print(f"  {kind:16s}{W[0]:6.2f}{lo:10.3f}{mid:10.3f}{up:10.3f}{e:10.3f}{hf:14.3f}   {ratio}")


def hubbard(kind="benzene", Us=(0, .5, 1, 1.5, 2, 3, 4, 5, 6, 7, 8)):
    """floors, exact energy and Hartree-Fock against the repulsion on the atoms, in |beta|"""
    h = pi_system(kind)[0] / BETA; L = len(h); a, b = (L + 1) // 2, L // 2; out = []
    for U in Us:
        W = np.full(L, float(U)); out.append((U, drawing(h, W, L), mueller_floor(h, W, a, b), exact(h, np.diag(W), a, b)[0], hartree_fock(h, np.diag(W), a, b)))
    return np.array(out)


# ---- where Mueller's expression stops being a floor -----------------------------------------------------------------------------
def pair(R, d=1.339, beta=BETA):
    """two ethylene molecules face to face at distance R (Angstrom): lines, repulsion, energy of one molecule"""
    V = ohno(np.array([[0, d, R, np.hypot(R, d)], [d, 0, np.hypot(R, d), R], [R, np.hypot(R, d), 0, d], [np.hypot(R, d), R, d, 0]]))
    h = np.zeros((4, 4)); h[0, 1] = h[1, 0] = h[2, 3] = h[3, 2] = -beta; u = V[0, 0] - V[0, 1]
    return h, V, u / 2 - np.sqrt(u * u / 4 + 4 * beta ** 2)


def mueller_minimum(h, V, N, tries=6, seed=1):
    """direct search over all pairs of one-electron matrices, no certificate"""
    L = len(h); rng = np.random.default_rng(seed); iu = np.triu_indices(L); k = len(iu[0])
    def f(x):
        s = np.zeros((2, L, L)); s[0][iu], s[1][iu] = x[:k], x[k:]; s = s + s.transpose(0, 2, 1); s *= np.sqrt(N / np.sum(s ** 2)); g = s @ s
        r = np.diag(g[0]) + np.diag(g[1]); return np.sum(h * (g[0] + g[1])) + .5 * (r - 1) @ V @ (r - 1) + .5 * np.diag(V) @ r - .5 * np.sum(V * (s ** 2).sum(0))
    return min(minimize(f, rng.normal(size=2 * k), method="BFGS", options=dict(gtol=1e-8)).fun for _ in range(tries))


def two_molecules(Rs=(3., 3.5, 4., 5., 6., 8.)):
    print("\ntwo ethylene molecules face to face, energies relative to two single molecules in meV")
    print("  distance (Angstrom)     exact   Mueller, direct minimum")
    for R in Rs:
        h, V, e1 = pair(R); e = exact(h, V, 2, 2)[0]; m = mueller_minimum(h, V, 4) if R in (3.5, 5.) else None
        print(f"  {R:10.1f}{1e3 * (e - 2 * e1):20.3f}" + (f"{1e3 * (m - 2 * e1):16.3f}" if m is not None else "")); assert e < 2 * e1 - 1e-9
        assert m is None or abs(m - 2 * e1) < 1e-6
    V = np.array([[5, 2, 2, 1], [2, 5, 1, 2], [2, 1, 5, 2], [1, 2, 2, 5.]]); h = pair(3.)[0] / BETA; e, m = exact(h, V, 2, 2)[0], mueller_minimum(h, V, 4)
    print(f"  the numbers of `Pair.not_a_floor`: exact {e:.6f}, state in Lean {-810 / 401:.6f}, Mueller {m:.6f}"); assert e < -810 / 401 < m - .01 and abs(m + 2) < 1e-6


def spin_states(q, U):
    """q spin states, one electron each, on two atoms with a bond of strength 1: exact energy and minimum of Mueller's expression"""
    S = list(product((0, 1), repeat=q)); H = np.zeros((2 ** q, 2 ** q))
    for k, s in enumerate(S):
        m = sum(s); H[k, k] = U * (m * (m - 1) + (q - m) * (q - m - 1)) / 2
        for j in range(q): H[k ^ (1 << (q - 1 - j)), k] -= 1
    return np.linalg.eigvalsh(H)[0], q / 4 * ((q - 1) * U - np.sqrt(U * U + 16))


def many_spins():
    print("\nq spin states on two atoms, exact energy minus the minimum of Mueller's expression")
    print("  U        " + "".join(f"{u:>10g}" for u in (.5, 1, 2, 4, 8)))
    for q in (2, 3, 4):
        d = [np.subtract(*spin_states(q, u)) for u in (.5, 1, 2, 4, 8)]; print(f"  q = {q}    " + "".join(f"{x:+10.4f}" for x in d))
        assert (q == 2 and max(map(abs, d)) < 1e-12) or min(d) < -.05


if __name__ == "__main__":
    test_random()
    table()
    two_molecules()
    many_spins()
