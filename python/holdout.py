"""Frozen threshold E* = -10 eV (chosen on the 6 molecules of organomet.py), new molecules only.
capacity = 2 x orbitals below E*, found by the VIF reduction; compared with the electron count."""
import numpy as np, scipy.linalg as sl
from organomet import *
ES = -10.0
def ring(n, rc, z, rch=1.08, ph=0):
    a = []
    for k in range(n):
        t = 2*np.pi*k/n+ph; e = np.array([np.cos(t), np.sin(t), 0]); a += [("C", e*rc+[0, 0, z]), ("H", e*(rc+rch)+[0, 0, z])]
    return a
def piano(M, n, rc, h, k, rMC, ang=125, rCO=1.15):
    a = [(M, (0, 0, 0))]+ring(n, rc, h); th = np.radians(ang)
    for j in range(k):
        p = 2*np.pi*j/k+.3; u = np.array([np.sin(th)*np.cos(p), np.sin(th)*np.sin(p), np.cos(th)]); a += [("C", u*rMC), ("O", u*(rMC+rCO))]
    return a
def ml(M, X, geom, r): return [(M, (0, 0, 0))]+[(X, np.array(v)/np.linalg.norm(v)*r) for v in vectors(geom)]
# name: atoms, charge, electron count usually assigned
T = {"V(CO)6-": (carbonyl("V", "ML6 octahedral", 1.93), -1, 18), "V(CO)6": (carbonyl("V", "ML6 octahedral", 2.0), 0, 17),
 "Mo(CO)6": (carbonyl("Mo", "ML6 octahedral", 2.06), 0, 18), "W(CO)6": (carbonyl("W", "ML6 octahedral", 2.06), 0, 18),
 "Mn(CO)6+": (carbonyl("Mn", "ML6 octahedral", 1.90), 1, 18), "Co(CO)4-": (carbonyl("Co", "ML4 tetrahedral", 1.78), -1, 18),
 "Fe(CO)4 2-": (carbonyl("Fe", "ML4 tetrahedral", 1.75), -2, 18), "Ru(CO)5": (carbonyl("Ru", "ML5 trig. bipyramid", 1.95), 0, 18),
 "Ru(C5H5)2": (sandwich("Ru", 5, 1.21, 1.82), 0, 18), "Co(C5H5)2+": (sandwich("Co", 5, 1.21, 1.64), 1, 18),
 "Co(C5H5)2": (sandwich("Co", 5, 1.21, 1.72), 0, 19), "Mn(C5H5)(CO)3": (piano("Mn", 5, 1.21, 1.77, 3, 1.79), 0, 18),
 "Cr(C6H6)(CO)3": (piano("Cr", 6, 1.42, 1.73, 3, 1.84), 0, 18), "PtCl4 2-": (ml("Pt", "Cl", "ML4 square planar", 2.32), -2, 16),
 "PtH4 2-": (ml("Pt", "H", "ML4 square planar", 1.58), -2, 16), "FeH6 4-": (ml("Fe", "H", "ML6 octahedral", 1.61), -4, 18),
 "ReH9 2-": (ml("Re", "H", "ML9 tricapped prism", 1.68), -2, 18), "Ni(C5H5)2": (sandwich("Ni", 5, 1.21, 1.82), 0, 20)}
print(f"{'molecule':15s} rule  electrons capacity  capacity in metal count")
for nm, (at, q, k) in T.items():
    try: H, S, e, ne = run(at, q)
    except AssertionError: raise
    M = H-ES*S; c = int(reduce_graph(M, tol=1e-9)[0]); w = sl.eigh(H, S, eigvals_only=True)
    assert c == (w < ES).sum() and np.abs(w-e).max() < 1e-7
    if k in (16, 18): assert 2*c == ne   # closed shells
    near = np.sort(np.abs(w-ES))[0]
    print(f"{nm:15s} {k:3d}   {ne:4d}     {2*c:4d}      {k+2*c-ne:3d}   nearest level {near:.2f} eV")
# donor push / acceptor pull on the d shell of Cr(CO)6, and the separation hypothesis of pi_acceptor
H, S, e, ne = run(*SYS["Cr(CO)6"]); Ed, d, o = split(H, S); M = H-Ed*S
L = [i for i in range(len(H)) if i >= 9]; w, V = sl.eigh(H[np.ix_(L, L)], S[np.ix_(L, L)])
G = np.zeros((len(H), len(H))); G[:9, :9] = np.eye(9); G[9:, 9:] = V; M = G.T@M@G
low = [9+i for i in range(len(w)) if w[i] < Ed]; sp = [i for i in range(9) if i not in d]; up = sp+[9+i for i in range(len(w)) if w[i] > Ed]
A = M[np.ix_(up, up)]; C = M[np.ix_(d, up)]; Bd = M[np.ix_(d, low)]-C@np.linalg.solve(A, M[np.ix_(up, low)])
W = C@np.linalg.solve(A, C.T); r = lambda X: np.linalg.matrix_rank(X, tol=1e-6)
print("Cr(CO)6: high block posdef", np.linalg.eigvalsh(A).min() > 0, "rank W", r(W), "rank B", r(Bd), "|W B|", round(float(np.abs(W@Bd).max()), 3))
