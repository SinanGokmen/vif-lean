"""Exact many-electron states of a d^n ion: every Slater determinant is a vertex of the graph.
Full Coulomb repulsion (Racah B, C), octahedral field (Delta) and spin-orbit coupling (zeta)."""
import itertools, functools, numpy as np

ML = [m for m in range(2, -3, -1)]; ORB = [(m, s) for m in ML for s in (.5, -.5)]
def _ck():
    """Gaunt coefficients c^k(2m, 2m') by quadrature"""
    from scipy.special import sph_harm_y
    x, w = np.polynomial.legendre.leggauss(24); th = np.arccos(x); Y = lambda l, m: sph_harm_y(l, m, th, 0).real
    return {(k, a, b): np.sqrt(4*np.pi/(2*k+1))*2*np.pi*(w*Y(2, a)*Y(k, a-b)*Y(2, b)).sum()
            for k in (0, 2, 4) for a in ML for b in ML if abs(a-b) <= k}
CK = _ck()

def one_body(Delta, zeta):
    h = np.zeros((10, 10)); q = Delta/10
    for i, (m, s) in enumerate(ORB):
        for j, (n, t) in enumerate(ORB):
            if s == t: h[i, j] += q*{0: 6, 1: -4, 2: 1}[abs(m)]*(m == n)+5*q*(abs(m) == 2 and n == -m)
            if m == n and s == t: h[i, j] += zeta*m*s
            if (m-n, s-t) in ((1, -1), (-1, 1)): h[i, j] += zeta/2*np.sqrt(6-m*n)
    return h
@functools.lru_cache(None)
def two_body():
    """<ab|cd> - <ab|dc> in units of (A, B, C)"""
    V = np.zeros((3, 10, 10, 10, 10))
    F = {0: (1, 0, 7/5), 2: (0, 49, 7), 4: (0, 0, 63/5)}     # F0 = A + 7C/5, F2 = 49B + 7C, F4 = 63C/5
    for a, b, c, d in itertools.product(range(10), repeat=4):
        (ma, sa), (mb, sb), (mc, sc), (md, sd) = (ORB[i] for i in (a, b, c, d))
        if ma+mb != mc+md or sa != sc or sb != sd: continue
        for k in (0, 2, 4):
            if abs(ma-mc) <= k: V[:, a, b, c, d] += CK[k, ma, mc]*CK[k, md, mb]*np.array(F[k])
    return V-V.transpose(0, 1, 2, 4, 3)
def _apply(state, ann, cre):
    sg = 1
    for o in ann:
        if not state >> o & 1: return 0, 0
        sg *= (-1)**bin(state & ((1 << o)-1)).count("1"); state ^= 1 << o
    for o in cre:
        if state >> o & 1: return 0, 0
        sg *= (-1)**bin(state & ((1 << o)-1)).count("1"); state ^= 1 << o
    return state, sg
@functools.lru_cache(None)
def basis(n): S = [sum(1 << i for i in c) for c in itertools.combinations(range(10), n)]; return S, {s: i for i, s in enumerate(S)}
def lift(h, n):
    """one-electron operator in the n-electron determinants"""
    S, ix = basis(n); H = np.zeros((len(S),)*2, h.dtype); nz = np.argwhere(abs(h) > 1e-12)
    for j, s in enumerate(S):
        for a, b in nz:
            t, g = _apply(s, (b,), (a,))
            if g: H[ix[t], j] += g*h[a, b]
    return H
@functools.lru_cache(None)
def coulomb(n):
    S, ix = basis(n); V = two_body(); H = np.zeros((3, len(S), len(S)))
    pairs = list(itertools.combinations(range(10), 2))
    conn = {p: [r for r in pairs if abs(V[:, r[0], r[1], p[0], p[1]]).max() > 1e-12] for p in pairs}
    for j, s in enumerate(S):
        for c, d in pairs:
            if s >> c & 1 and s >> d & 1:
                for a, b in conn[c, d]:
                    t, g = _apply(s, (c, d), (b, a))         # a+ b+ d c acting on |s>
                    if g: H[:, ix[t], j] += g*V[:, a, b, c, d]
    return H
@functools.lru_cache(None)
def unit_ops(n): return lift(one_body(1., 0.), n), lift(one_body(0., 1.), n)
def hamiltonian(n, Delta, B, C, zeta=0.):
    V = coulomb(n); f, so = unit_ops(n); return B*V[1]+C*V[2]+Delta*f+zeta*so
@functools.lru_cache(None)
def spin2(n):
    sp = np.zeros((10, 10)); sz = np.diag([s for _, s in ORB])
    for i in range(0, 10, 2): sp[i, i+1] = 1
    P, Z = lift(sp, n), lift(sz, n); return P.T@P+Z@Z+Z
def spins(n, H, E, X):
    """2S+1 of eigenvectors, valid when zeta = 0 (degenerate blocks are resolved)"""
    return np.sqrt(4*np.einsum("ik,ij,jk->k", X, spin2(n), X)+1)
def moment(n, Delta, B, C, zeta, kT):
    """effective magnetic moment (Bohr magnetons), Van Vleck formula with l + 2s, k = 1"""
    w, X = np.linalg.eigh(hamiltonian(n, Delta, B, C, zeta)); w = w-w[0]
    M = X.T@lift(np.diag([m+2*s for m, s in ORB]), n)@X; d = w[None]-w[:, None]; same = abs(d) < 1e-6*max(1, w[-1])
    p = np.exp(-w/kT); K = np.where(same, 1/kT, 2/np.where(same, 1, d))
    return np.sqrt(3*kT*(p[:, None]*M**2*K).sum()/p.sum())
def reduce_np(M, tol=1e-8):
    """the two VIF moves, vectorised (loops first by size, otherwise a line)"""
    M = np.array(M, float); lo = hi = 0
    while len(M):
        g = np.diag(M); i = int(abs(g).argmax()); O = abs(M-np.diag(g)); a, b = np.unravel_index(O.argmax(), O.shape)
        if max(abs(g[i]), O[a, b]) <= tol: break
        P = [i] if abs(g[i]) >= .64*O[a, b] else [a, b]; D = M[np.ix_(P, P)]
        if len(P) == 1: lo += D[0, 0] < 0; hi += D[0, 0] > 0
        else: lo += 1; hi += 1
        k = np.setdiff1d(np.arange(len(M)), P); M = M[np.ix_(k, k)]-M[np.ix_(k, P)]@np.linalg.solve(D, M[np.ix_(P, k)])
    return int(lo), len(M), int(hi)
