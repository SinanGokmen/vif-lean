"""Molecules with shadows: scalar relativity and spin-orbit coupling from one quaternionic graph.
    python dirac_molecule.py
Orbitals are Cartesian Gaussians, integrals are analytic (McMurchie-Davidson). Only the lines between shadows know about spin:
W_ij = int V (grad i . grad j) + i sigma . int V (grad i x grad j), one quaternion per pair of dots."""
import itertools
from functools import lru_cache
import numpy as np
from scipy.special import gamma, gammainc
from quatvif import real, reduce_quat, spinor
C = 137.0359895

def cartesian(l): return [(i, j, l-i-j) for i in range(l, -1, -1) for j in range(l-i, -1, -1)]
def boys(n, x): y = np.maximum(x, 1e-13); return np.where(x < 1e-13, 1/(2*n+1), gamma(n+.5)*gammainc(n+.5, y)/(2*y**(n+.5)))
def product_rule(PA, PB, p):
    """coefficients of the product of two Gaussians along one axis in Hermite Gaussians"""
    @lru_cache(None)
    def e(i, j, t):
        if t < 0 or t > i+j or min(i, j) < 0: return 0.
        if i == j == 0: return 1.
        if i: return e(i-1, j, t-1)/(2*p)+PA*e(i-1, j, t)+(t+1)*e(i-1, j, t+1)
        return e(i, j-1, t-1)/(2*p)+PB*e(i, j-1, t)+(t+1)*e(i, j-1, t+1)
    return e
def coulomb(X, F, q):
    """Hermite integrals over the charges q sitting on one nucleus"""
    @lru_cache(None)
    def r(t, u, v, n=0):
        if min(t, u, v) < 0: return 0.
        if t: return X[0]*r(t-1, u, v, n+1)+(t-1)*r(t-2, u, v, n+1)
        if u: return X[1]*r(t, u-1, v, n+1)+(u-1)*r(t, u-2, v, n+1)
        if v: return X[2]*r(t, u, v-1, n+1)+(v-1)*r(t, u, v-2, n+1)
        return F[n]
    return lambda t, u, v: -(r(t, u, v)*q).sum(-1)

class Molecule:
    """atoms: (position, [(charge, exponent)]); a charge q with exponent a gives the potential -q erf(sqrt(a) r)/r, a = inf is a point.
    shells: (atom, l, exponents). Matrices are scaled to unit overlap diagonal."""
    def __init__(s, atoms, shells):
        s.pos = [np.array(p, float) for p, _ in atoms]; s.charges = [np.array(c, float).T for _, c in atoms]
        s.sets = [(c, m, np.array(a, float)) for c, l, a in shells for m in cartesian(l)]; o = np.r_[0, np.cumsum([len(a) for *_, a in s.sets])]
        s.at = [slice(*x) for x in zip(o, o[1:])]; n = s.n = o[-1]; s.S, s.T, s.V = np.zeros((3, n, n)); s.W = np.zeros((n, n, 4))
        blocks = [list(g) for _, g in itertools.groupby(range(len(s.sets)), lambda k: (s.sets[k][0], sum(s.sets[k][1]), len(s.sets[k][2]), s.sets[k][2][0]))]
        for x, bra in enumerate(blocks):
            for ket in blocks[:x+1]: s.pair(bra, ket)
        d = 1/np.sqrt(np.diag(s.S)); D = d*d[:, None]; s.S, s.T, s.V, s.W = s.S*D, s.T*D, s.V*D, s.W*D[..., None]
    def pair(s, bra, ket):
        (A, la, a), (B, lb, b) = s.sets[bra[0]], s.sets[ket[0]]; a, b = a[:, None], b[None]; p = a+b; RA, RB = s.pos[A], s.pos[B]
        P = (a[..., None]*RA+b[..., None]*RB)/p[..., None]; K = np.exp(-a*b/p*((RA-RB)**2).sum()); L = sum(la)+sum(lb)+2
        e = [product_rule(P[..., x]-RA[x], P[..., x]-RB[x], p) for x in range(3)]; nuc = []
        for R, (q, al) in zip(s.pos, s.charges):
            f = np.where(np.isinf(al), 1., al/(p[..., None]+np.where(np.isinf(al), 1, al))); rho = p[..., None]*f; X = [P[..., x, None]-R[x] for x in range(3)]
            y = rho*sum(x*x for x in X); nuc.append(coulomb(X, [np.sqrt(f)*(-2*rho)**n*boys(n, y) for n in range(L+1)], q))
        total = lru_cache(None)(lambda t, u, v: sum(r(t, u, v) for r in nuc))
        overlap = lru_cache(None)(lambda l, m: K*(np.pi/p)**1.5*e[0](l[0], m[0], 0)*e[1](l[1], m[1], 0)*e[2](l[2], m[2], 0))
        @lru_cache(None)
        def attraction(l, m): return 2*np.pi/p*K*sum(e[0](l[0], m[0], t)*e[1](l[1], m[1], u)*e[2](l[2], m[2], v)*total(t, u, v) for t in range(l[0]+m[0]+1) for u in range(l[1]+m[1]+1) for v in range(l[2]+m[2]+1))
        def grad(l, x, z): up, dn = [tuple(l[y]+k*(y == x) for y in range(3)) for k in (1, -1)]; return [(-2*z, up)]+([(l[x], dn)] if l[x] else [])
        for i, j in itertools.product(bra, ket):
            if j > i: continue
            l, m = s.sets[i][1], s.sets[j][1]; gl, gm = [grad(l, x, a) for x in range(3)], [grad(m, x, b) for x in range(3)]
            G = [[sum(ca*cb*attraction(u, v) for ca, u in gl[x] for cb, v in gm[y]) for y in range(3)] for x in range(3)]
            W = np.stack([G[0][0]+G[1][1]+G[2][2], G[2][1]-G[1][2], G[0][2]-G[2][0], G[1][0]-G[0][1]], -1)       # units i, j, k are -i sigma
            T = .5*sum(ca*cb*overlap(u, v) for x in range(3) for ca, u in gl[x] for cb, v in gm[x]); i, j = s.at[i], s.at[j]
            for M, z in ((s.S, overlap(l, m)), (s.T, T), (s.V, attraction(l, m))): M[i, j] = z; M[j, i] = z.T
            s.W[i, j] = W; s.W[j, i] = W.transpose(1, 0, 2)*[1, -1, -1, -1]
    def graph(s, E, c=C):
        """quaternionic graph with shadows at energy E, every dot scaled to size one"""
        g = 2*c*c; n = s.n; G = np.zeros((2*n, 2*n, 4)); G[:n, :n, 0] = s.V-E*s.S; G[:n, n:, 0] = G[n:, :n, 0] = s.T; G[n:, n:] = s.W/(2*g); G[n:, n:, 0] -= (1+E/g)*s.T
        d = 1/np.sqrt(np.r_[np.diag(s.T), np.diag(s.T)]); return G*(d*d[:, None])[..., None]
    def levels(s, c=C, spin=True):
        """electron levels, one per Kramers pair; c = inf is the Schroedinger equation"""
        def frame(M): w, U = np.linalg.eigh(M); k = w > 1e-10*w[-1]; return U[:, k]/np.sqrt(w[k])
        X = frame(s.S); h = lambda Y, M, Z: Y.T@M@Z
        if np.isinf(c): return np.linalg.eigvalsh(h(X, s.T+s.V, X))
        d = 1/np.sqrt(np.diag(s.T)); Y = d[:, None]*frame(s.T*d*d[:, None])*np.sqrt(2)*c; n, k = X.shape[1], Y.shape[1]; H = np.zeros((n+k, n+k, 4))
        H[:n, :n, 0] = h(X, s.V, X); H[:n, n:, 0] = h(X, s.T, Y); H[n:, :n, 0] = H[:n, n:, 0].T; H[n:, n:] = np.stack([h(Y, s.W[..., i]/(4*c*c)-(i == 0)*s.T, Y) for i in range(4)], -1)
        if not spin: return np.linalg.eigvalsh(H[..., 0])[k:]
        return np.linalg.eigvalsh(spinor(H))[2*k::2]

def dithorium(quality=2):
    """Th2 179+: one electron, two bare thorium nuclei 2/90 bohr apart, the usual test for two-centre Dirac codes"""
    sets = [[(0, 120, 2.6, 8), (1, 120, 3, 4)], [(0, 120, 2.3, 34), (1, 120, 2.6, 20), (2, 150, 2.6, 9)], [(0, 120, 2.3, 34), (1, 120, 2.6, 20), (2, 150, 2.6, 9), (3, 400, 2.8, 5)]][quality]
    return Molecule([((0, 0, z), [(90, np.inf)]) for z in (-1/90, 1/90)], [(k, l, a*r**np.arange(n)) for k in (0, 1) for l, a, r, n in sets])

@lru_cache(None)
def screened(symbol, rel=True):
    """nucleus and electron cloud of a neutral atom as Gaussian charges, fitted to its self-consistent potential"""
    from scipy.special import erf
    from dirac import Atom
    a = Atom(symbol); f, m = (a.f1, a.m1) if rel else (a.f0, a.m0); al = np.geomspace(.07, 60*a.Z**2, 9 if a.Z < 3 else 18); k = m.r > 1e-5; r = m.r[k]
    A = erf(np.sqrt(al)*r[:, None]); w = np.sqrt(m.w[k]/r)/(r+.02); q = np.linalg.lstsq((A-A[:, -1:])[:, :-1]*w[:, None], (f[k]+a.Z*(1-A[:, -1]))*w, rcond=1e-10)[0]
    return [(a.Z, np.inf)]+[(-x, y) for x, y in zip(np.r_[q, a.Z-q.sum()], al)]
def hydride(symbol, R, rel=True):
    """MH with all electrons, in the sum of the potentials of the two neutral atoms"""
    heavy = [(0, .03, 2.6, 28), (1, .05, 2.7, 21), (2, .06, 2.8, 12)]+([(3, .25, 3, 7)] if symbol in ("Au", "Hg", "Tl", "Pb") else [])
    return Molecule([((0, 0, 0), screened(symbol, rel)), ((0, 0, R), screened("H", rel))], [(k, l, a*r**np.arange(n)) for k, x in enumerate((heavy, [(0, .05, 2.8, 7), (1, .2, 3, 3)])) for l, a, r, n in x])

def ground(M, U, N):
    """lowest energy of N electrons with quaternionic lines M and an energy U(n_1, n_2, ...) of the site occupations"""
    h = spinor(M); D = list(itertools.combinations(range(len(h)), N)); ix = {d: i for i, d in enumerate(D)}; H = np.zeros((len(D),)*2, complex)
    for d, i in ix.items():
        H[i, i] += U[tuple(sum(p//2 == a for p in d) for a in range(len(M)))]
        for x, p in enumerate(d):
            rest = d[:x]+d[x+1:]
            for q in range(len(h)):
                if q not in rest: y = sum(z < q for z in rest); H[ix[rest[:y]+(q,)+rest[y:]], i] += (-1)**(x+y)*h[q, p]
    return np.linalg.eigvalsh(H)[0]

if __name__ == "__main__":
    import time
    from dirac import EV, hydrogen
    m = Molecule([((0, 0, 0), [(90, np.inf)])], [(0, 0, 200*2.25**np.arange(36)), (0, 1, 60*2.25**np.arange(34))]); w = m.levels()
    print("Th 89+   1s, 2p3/2:", *(f"{w[i]:.3f} (exact {hydrogen(90, n, k):.3f})" for i, n, k in ((0, 1, -1), (3, 2, -2)))); assert all(abs(w[i]/hydrogen(90, n, k)-1) < 1e-5 for i, n, k in ((0, 1, -1), (3, 2, -2)))
    for q in (1, 2): m = dithorium(q); e = m.levels()[0]; print(f"Th2 179+ {m.n} orbitals: {e:.4f}, reference -9504.7567, relative difference {abs(e/9504.756746922+1):.0e}; without relativity {m.levels(np.inf)[0]:.2f}"); assert abs(e/9504.756746922+1) < (1e-4, 1e-5)[q-1]
    print("\nHydrides with all electrons; pairs counted by the two moves of the graph, middle of the gap, no eigenvalue used for the count")
    for x, R, P in (("Ag", 3.057, 24), ("Au", 2.879, 40)):
        t = time.time(); m = hydride(x, R); w = m.levels(); s = m.levels(spin=False); c = reduce_quat(m.graph((w[P-1]+w[P])/2), 1e-13); n = hydride(x, R, False).levels(np.inf)
        print(f"  {x}H: {2*P} electrons, {m.n} orbitals; below: {c[0]} = {m.n} shadows + {c[0]-m.n} pairs ({time.time()-t:.0f} s)"); assert c[0] == m.n+P and c[1] == 0
        for lab, v in (("without relativity", n), ("without spin-orbit", s), ("with everything", w)): print(f"     {lab:19s}", *(f"{EV*e:7.2f}" for e in v[P-6:P]), f"  | {EV*v[P]:6.2f} eV")
    rng = np.random.default_rng(3); bad = strict = 0; tot = 400
    for _ in range(tot):                                     # `spin_orbit_never_raises`
        k = rng.integers(2, 4); A = rng.normal(size=(k, k, 4)); A = (A+A.transpose(1, 0, 2)*[1, -1, -1, -1])/2; U = 3*rng.normal(size=(3,)*k); N = rng.integers(1, 2*k); a, b = ground(A, U, N), ground(real(A[..., 0]), U, N); bad += a > b+1e-9; strict += a < b-1e-6
    print(f"\nspin-orbit coupling never raises the ground state of interacting electrons: {tot} random cases, {bad} violations, {strict} strict"); assert bad == 0
