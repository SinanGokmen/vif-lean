"""The spin of a molecule is a count.

lean/VifGeneral/MagnetElectrons.lean proves: in a connected molecule with atoms of two colours (starred and
unstarred), one electron per atom and any repulsion on the atoms, the lowest energy is reached exactly for the
numbers of spin-up electrons between N* and N0. So 2S = |N* - N0|, for any bonds and any repulsion.

This script tests the statement by exact diagonalisation, first on random molecules, then on real ones.
    python magnet.py
"""
from itertools import combinations
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh


def colours(L, lines):
    """+1 / -1 for the two classes of atoms; the molecule must be connected and alternant"""
    near = [[] for _ in range(L)]
    for i, j, *_ in lines:
        near[i].append(j); near[j].append(i)
    c = [0] * L; c[0] = 1; stack = [0]
    while stack:
        i = stack.pop()
        for j in near[i]:
            if c[j] == 0:
                c[j] = -c[i]; stack.append(j)
            elif c[j] == c[i]:
                raise ValueError("not alternant")
    if 0 in c:
        raise ValueError("not connected")
    return np.array(c)


def basis(L, a):
    """occupation sets with a electrons as bit patterns"""
    return np.array([sum(1 << i for i in s) for s in combinations(range(L), a)])


def moves(L, a, lines):
    """sum of b (c+_i c_j + c+_j c_i) for a electrons of one spin"""
    B = basis(L, a); ix = {s: k for k, s in enumerate(B)}; r, c, v = [], [], []
    for k, s in enumerate(B):
        for i, j, b in lines:
            for x, y in ((i, j), (j, i)):                    # y -> x
                if s >> y & 1 and not s >> x & 1:
                    lo, hi = min(x, y), max(x, y)
                    between = bin(s >> (lo + 1) & ((1 << (hi - lo - 1)) - 1)).count("1")
                    r.append(ix[s ^ (1 << x) ^ (1 << y)]); c.append(k); v.append(b * (-1) ** between)
    return sp.csr_matrix((v, (r, c)), (len(B), len(B)))


def occupation(L, a):
    return (basis(L, a)[:, None] >> np.arange(L) & 1) - .5


def hamiltonian(L, lines, U, a):
    """a spin-up and L - a spin-down electrons; repulsion U_i (n_up - 1/2)(n_down - 1/2)"""
    Tu, Td = moves(L, a, lines), moves(L, L - a, lines)
    W = (occupation(L, a) * U) @ occupation(L, L - a).T
    I = sp.identity
    return sp.diags(W.ravel()) - sp.kron(Tu, I(Td.shape[0])) - sp.kron(I(Tu.shape[0]), Td)


def lowest(H, k=2):
    """k lowest energies and the lowest state"""
    if H.shape[0] < 400:
        e, x = np.linalg.eigh(H.toarray())
    else:
        e, x = eigsh(H, k=k, which="SA", v0=np.ones(H.shape[0]) + .01 * np.arange(H.shape[0]) / H.shape[0], tol=1e-11)
        o = np.argsort(e); e, x = e[o], x[:, o]
    return e[:k], x[:, 0]


def floors(L, lines, U):
    """lowest energy for every number of spin-up electrons"""
    return np.array([lowest(hamiltonian(L, lines, U, a), 1)[0][0] for a in range(L + 1)])


def random_molecule(rng, L):
    """random connected alternant molecule: a random tree and some more lines between the colours"""
    lines = [(int(rng.integers(i)), i, rng.uniform(.2, 2)) for i in range(1, L)]
    c = colours(L, lines); have = {(i, j) for i, j, _ in lines}
    for i, j in combinations(range(L), 2):
        if c[i] != c[j] and (i, j) not in have and rng.random() < .35:
            lines.append((i, j, rng.uniform(.2, 2)))
    return lines, rng.uniform(.2, 10, L)


def pair_turned(L, a, psi, i, j):
    """<S+_i S-_j> of a state given as a vector over (up set, down set)"""
    Bu, Bd = basis(L, a), basis(L, L - a); iu, id_ = ({s: k for k, s in enumerate(B)} for B in (Bu, Bd))
    P = psi.reshape(len(Bu), len(Bd)); tot = 0.
    sign = lambda s, x, y: (-1) ** bin(s >> (min(x, y) + 1) & ((1 << (abs(x - y) - 1)) - 1)).count("1")
    for k, s in enumerate(Bu):
        if not (s >> j & 1) or s >> i & 1: continue
        for l, t in enumerate(Bd):
            if t >> i & 1 and not t >> j & 1:                # c+_{i up} c_{j up} and c+_{j down} c_{i down}
                s2, t2 = s ^ (1 << i) ^ (1 << j), t ^ (1 << i) ^ (1 << j)
                tot -= P[iu[s2], id_[t2]] * sign(s, i, j) * sign(t, i, j) * P[k, l]
    return tot


def test_random(n=60, seed=5):
    rng = np.random.default_rng(seed); worst = np.inf; pairs = 0; smallest = np.inf; amp = np.inf
    for t in range(n):
        L = int(rng.integers(3, 7)); lines, U = random_molecule(rng, L); c = colours(L, lines)
        p, q = int((c > 0).sum()), int((c < 0).sum()); lo, hi = min(p, q), max(p, q)
        E = floors(L, lines, U)
        assert np.ptp(E[lo:hi + 1]) < 1e-9, "the window is not flat"
        for a in range(hi, L): assert E[a + 1] > E[a] + 1e-12; worst = min(worst, E[a + 1] - E[a])
        for a in range(1, lo + 1): assert E[a - 1] > E[a] + 1e-12
        a = hi if hi < L else lo
        e, psi = lowest(hamiltonian(L, lines, U, a))
        assert len(e) < 2 or e[1] - e[0] > 1e-9, "the lowest state is not unique"
        # every covalent structure (one electron per atom) occurs
        Bu, Bd = basis(L, a), basis(L, L - a); P = psi.reshape(len(Bu), len(Bd)); full = (1 << L) - 1
        cov = [abs(P[k, list(Bd).index(full ^ s)]) for k, s in enumerate(Bu)]; amp = min(amp, min(cov)); assert min(cov) > 1e-12
        for i, j in combinations(range(L), 2):
            v = pair_turned(L, a, psi, i, j) * c[i] * c[j]; assert v > 0, "wrong direction of a pair"; pairs += 1; smallest = min(smallest, v)
    print(f"random molecules: {n} with 3 to 6 atoms, random bonds and repulsions 0.2 to 10")
    print(f"  lowest energy flat exactly between the two colour numbers, one state each: no exception")
    print(f"  smallest cost of one more turned spin outside the window: {worst:.2e}")
    print(f"  {pairs} pairs of atoms: same colour parallel, different colours opposite, no exception (smallest {smallest:.1e})")
    print(f"  smallest amplitude of a covalent structure: {amp:.1e}")


ring = lambda at: [(at[k], at[(k + 1) % len(at)], 1.) for k in range(len(at))]
# name: atoms, bonds, spin found in experiment (sources: notes/one_law.md, section 5)
MOLECULES = {
    "allyl": (3, [(0, 1, 1.), (1, 2, 1.)], "1/2"),
    "cyclobutadiene, square": (4, ring(range(4)), "0"),
    "trimethylenemethane": (4, [(0, 1, 1.), (0, 2, 1.), (0, 3, 1.)], "1"),
    "pentadienyl": (5, [(i, i + 1, 1.) for i in range(4)], "1/2"),
    "benzene": (6, ring(range(6)), "0"),
    "tetramethyleneethane": (6, [(0, 1, 1.), (0, 2, 1.), (0, 3, 1.), (1, 4, 1.), (1, 5, 1.)], "0"),
    "benzyl": (7, ring(range(6)) + [(0, 6, 1.)], "1/2"),
    "o-xylylene": (8, ring(range(6)) + [(0, 6, 1.), (1, 7, 1.)], "0"),
    "m-xylylene": (8, ring(range(6)) + [(0, 6, 1.), (2, 7, 1.)], "1"),
    "p-xylylene": (8, ring(range(6)) + [(0, 6, 1.), (3, 7, 1.)], "0"),
}


def half(n): return str(n // 2) if n % 2 == 0 else f"{n}/2"


def real_molecules(U=4.):
    print(f"\nreal molecules, U = {U:g} |beta|, exact diagonalisation (energies in |beta|)")
    print(f"  {'molecule':24s}{'N*':>3s}{'N0':>3s}  S(count)  S(exact)  S(experiment)  cost of one more spin")
    out = {}
    for nm, (L, lines, exp) in MOLECULES.items():
        c = colours(L, lines); p, q = int((c > 0).sum()), int((c < 0).sum()); E = {}
        for a in range((L + 1) // 2, min(L, max(p, q) + 1) + 1): E[a] = lowest(hamiltonian(L, lines, np.full(L, U), a), 1)[0][0]
        e0 = min(E.values()); top = max(a for a, e in E.items() if e < e0 + 1e-8)
        S = half(abs(p - q)); Sx = half(2 * top - L); gap = E[top + 1] - e0
        assert S == Sx == exp, nm
        print(f"  {nm:24s}{p:3d}{q:3d}  {S:>6s}    {Sx:>6s}    {exp:>8s}         {gap:8.4f}"); out[nm] = gap
    return out


if __name__ == "__main__":
    test_random()
    real_molecules()
