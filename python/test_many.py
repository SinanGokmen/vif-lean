"""Numerical checks of the spin-orbit and many-electron parts (tests, not proofs)."""
import numpy as np, scipy.linalg as sl
from quatvif import *
from multiplet import *

def eig(w, E=0, t=1e-7): return int((w < E-t).sum()), int((abs(w-E) <= t).sum()), int((w > E+t).sum())
def osmium(zeta):
    """[OsCl6]2-: extended Hueckel H and S, plus zeta l.s on the metal d shell (eV)"""
    from organomet import run
    from spin import ml, O
    H, S, e, ne = run(ml("Os", O, 2.33, "Cl"), -2); d = [8, 7, 6, 4, 5]     # yz, zx, xy, x2-y2, z2 in RDKit order
    Q = real(H); Q[np.ix_(d, d)] += zeta*d_spin_orbit(); return Q, S, ne
def pair_levels(Q, S): return sl.eigvalsh(spinor(Q), np.kron(S, np.eye(2)))[::2]
def bands_d3(D, B):
    """three spin-allowed bands of octahedral d3 (independent of C)"""
    w, X = np.linalg.eigh(hamiltonian(3, D, B, 4.5*B)); q = np.unique(np.round(w[spins(3, None, w, X) > 3.99], 3)); return q[1:]-q[0]
def star(N, v, L): M = np.zeros((N+1,)*2); M[0, 1:] = M[1:, 0] = v; M[range(1, N+1), range(1, N+1)] = L; return M

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    for t in range(1500):
        n = rng.integers(1, 9); A = rng.integers(-2, 3, (n, n, 4))*(rng.random((n, n, 1)) < .5); A = (A+conj(A.transpose(1, 0, 2))).astype(float)
        if t % 2: A[range(n), range(n)] = 0
        assert eig(np.linalg.eigvalsh(spinor(A))) == tuple(2*k for k in reduce_quat(A))
    print("1500 random quaternionic graphs: reduction = diagonalisation, every count even")
    for t in range(300):                                     # random forests: direction of the coupling is invisible
        n = rng.integers(2, 9); A = np.zeros((n, n, 4)); L = np.zeros((n, n))
        for j in range(1, n): i = rng.integers(j); A[i, j] = rng.normal(size=4); A[j, i] = conj(A[i, j]); L[i, j] = L[j, i] = np.linalg.norm(A[i, j])
        assert np.allclose(np.linalg.eigvalsh(spinor(A))[::2], np.linalg.eigvalsh(L))
    print("300 random forests: levels depend only on the lengths of the lines")
    so = d_spin_orbit()[:3, :3]; print("t2g shell, zeta = 1:", np.linalg.eigvalsh(spinor(so)).round(6)[::2], "count at 0:", reduce_quat(so))

    for z in (0, .2, .496):                                  # 0.496 eV = 4000 cm-1
        Q, S, ne = osmium(z); w = pair_levels(Q, S); P = ne//2; E = (w[P-1]+w[P])/2
        c = reduce_quat(Q-E*real(S), 1e-9); print(f"[OsCl6]2- zeta {z:.3f} eV: {ne} electrons, HOMO-LUMO gap {w[P]-w[P-1]:.3f} eV, pairs below mid-gap by reduction {c[0]}")
        assert z == 0 or c[0] == P

    w = np.linalg.eigvalsh(hamiltonian(2, 0, 1, 4.5)); assert np.allclose(np.unique(w.round(6)), [-8, 6, 7, 13, 45.5])
    print("d2 free ion: Racah terms 3F 1D 3P 1G 1S reproduced")
    bad = tot = 0
    for n in range(1, 10):
        for D, z in ((0, .6), (12, 0), (12, .6), (30, 2.)):
            H = hamiltonian(n, D, 1, 4.5, z); w = np.linalg.eigvalsh(H)
            for E in w[0]+np.array([.37, 5.3, 21.7]):
                r = reduce_np(H-E*np.eye(len(H))); tot += 1; bad += r != eig(w, E)
                if n % 2: assert r[0] % 2 == r[1] % 2 == r[2] % 2 == 0
    print(f"d1-d9 configuration graphs (up to 252 determinants): {tot-bad}/{tot} counts equal diagonalisation; odd n always even")
    for n, hs in ((4, 5), (5, 6), (6, 5), (7, 4)):
        for D in np.arange(10, 40, .25):
            w, X = np.linalg.eigh(hamiltonian(n, D, 1, 4.5))
            if spins(n, None, w[:1], X[:, :1])[0] < hs-.5: print(f"d{n}: low spin from Delta/B = {D}"); break
    print("d2 octahedral ground state 2S+1 for Delta/B 1..60:", {round(float(spins(2, None, w[:1], X[:, :1])[0])) for w, X in (np.linalg.eigh(hamiltonian(2, D, 1, 4.5)) for D in range(1, 61))})
    from scipy.optimize import brentq
    for nm, v1, v2, extra in (("Cr(H2O)6 3+", 17400, 24600, "observed 37800"), ("Cr(NH3)6 3+", 21600, 28500, "third band hidden; literature B = 650")):
        B = brentq(lambda b: bands_d3(v1, b)[1]-v2, 200, 1100); print(f"{nm}: from two bands B = {B:.0f}, predicted third band {bands_d3(v1, B)[2]:.0f} cm-1 ({extra})")
    v, L = .5, 2.; e = L/2-np.hypot(L/2, v)
    for N in (2, 5, 20): print(f"{N} pairs: exact {N*e:.4f}  truncated {np.linalg.eigvalsh(star(N, v, L))[0]:.4f}  dressed {np.linalg.eigvalsh(star(N, v, L+(N-1)*e))[0]:.4f}")
    print("t2g4 moment (Delta 30000, B 500, C 2250, 300 K):", {z: round(float(moment(4, 30000, 500, 2250, z, 208.5)), 2) for z in (1, 400, 1400, 4000)})
