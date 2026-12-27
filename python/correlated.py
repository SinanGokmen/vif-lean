"""Hueckel's rule with interacting electrons on one ring, by exact diagonalisation.

Ring of L sites, line i joins i and i+1 with strength b[i] > 0; W is any real function of the positions of
all electrons. Theorems: lean/VifGeneral/CorrelatedRing.lean."""
import itertools, functools, numpy as np

@functools.lru_cache(None)
def configs(L, a): return [frozenset(c) for c in itertools.combinations(range(L), a)]
@functools.lru_cache(None)
def hop(L, a, i, j):
    """c+_i c_j on a fermions, sites ordered 0..L-1"""
    C = configs(L, a); ix = {s: k for k, s in enumerate(C)}; M = np.zeros((len(C),)*2)
    for k, s in enumerate(C):
        if j in s and (i == j or i not in s):
            r = s-{j}; M[ix[r | {i}], k] = (-1)**(sum(x < j for x in s)+sum(x < i for x in r))
    return M
def kinetic(L, a, b, u):
    T = sum(-b[i]*u[i]*hop(L, a, (i+1) % L, i) for i in range(L)); return T+T.conj().T
def ring(L, a, c, b, u, v, W):
    """a spin-up and c spin-down electrons; u, v are the line phases for the two spins"""
    A, B = kinetic(L, a, b, np.asarray(u)), kinetic(L, c, b, np.asarray(v))
    return np.kron(A, np.eye(len(B)))+np.kron(np.eye(len(A)), B)+np.diag(W)
def hueckel(L): return np.ones(L)
def moebius(L): u = np.ones(L); u[-1] = -1; return u
def hubbard(L, a, c, U, V=0., eps=None):
    O = lambda n: np.array([[x in s for x in range(L)] for s in configs(L, n)], float)
    A, B = O(a), O(c); n = A[:, None]+B[None]; e = np.zeros(L) if eps is None else np.asarray(eps)
    return (U*(A[:, None]*B[None]).sum(-1)+V*(n*np.roll(n, 1, -1)).sum(-1)+n@e).ravel()
def ground(H): w, X = np.linalg.eigh(H); return w[0], X[:, 0]

def check(L, a, c, b, W, rng, twists=6):
    """window 0 <= E(worse) - E(better) <= (1 - cos(pi/L)) |kinetic energy|, and no twist beats the better ring"""
    good, bad = (hueckel(L), moebius(L)) if a % 2 else (moebius(L), hueckel(L))
    H = ring(L, a, c, b, good, good, W); e, x = ground(H); e2 = ground(ring(L, a, c, b, bad, bad, W))[0]
    K = -(e-(x**2*W).sum()); cap = (1-np.cos(np.pi/L))*K
    ok = -1e-9 <= e2-e <= cap+1e-9
    for _ in range(twists):
        u, v = np.exp(2j*np.pi*rng.random((2, L))); ok &= ground(ring(L, a, c, b, u, v, W))[0] >= e-1e-9
    return ok, e2-e, cap

if __name__ == "__main__":
    rng = np.random.default_rng(0); n = 0
    for L, a, c in ((3, 1, 1), (4, 1, 1), (4, 2, 2), (4, 3, 1), (5, 3, 3), (5, 2, 2), (5, 3, 1), (6, 3, 3), (6, 2, 2), (6, 4, 2)):
        for t in range(12 if L < 6 else 3):
            d = len(configs(L, a))*len(configs(L, c)); b = rng.uniform(.2, 2, L); W = rng.normal(size=d)*rng.choice((.5, 5, 30)); ok, *_ = check(L, a, c, b, W, rng); assert ok; n += 1
    print(n, "rings with random bonds and random many-body interactions: rule and window hold")
    print("half-filled Hubbard rings, U from 0 to 16: stabilisation E(other) - E(favoured), proved cap")
    for L in (4, 6):
        for U in (0, 2, 4, 8, 16): ok, d, cap = check(L, L//2, L//2, np.ones(L), hubbard(L, L//2, L//2, U), rng); assert ok; print(f"  L = {L}  U = {U:2d}:  {d:.4f}  <= {cap:.4f}")
    from rings import interacting, twisted                   # general spin-orbit twists, all spin sectors together
    A = np.zeros((5, 5), int); nb = [(i, (i+1) % 5) for i in range(5)]
    for i, j in nb: A[i, j] = A[j, i] = 1
    M = -A.astype(float); M[0, 4] = M[4, 0] = 1; real = lambda X: np.stack([X]+[0*X]*3, -1)
    for n, ref, nm in ((2, -A, "Hueckel"), (4, M, "Moebius"), (6, -A, "Hueckel")):
        e = interacting(real(ref*1.), n, 3., 1., nb)[0]; g = min(interacting(twisted(A, rng, 2), n, 3., 1., nb)[0] for _ in range(40)); assert g >= e-1e-9
        print(f"5-ring, {n} electrons, U = 3, V = 1: {nm} {e:.4f}, lowest of 40 spin-orbit twists {g:.4f}")
    N = [[min(ground(ring(4, a, n-a, np.ones(4), u, u, hubbard(4, a, n-a, 8, -3)))[0] for a in range(max(0, n-4), min(4, n)+1)) for n in range(9)] for u in (hueckel(4), moebius(4))]
    print("pair count is NOT bounded by the ring bound with interactions: U = 8, V = -3, mu = -3.26 gives", [int(np.argmin(np.array(E)+3.26*np.arange(9))) for E in N], "electrons (Hueckel, Moebius)")
