"""Real organometallics (EHT via RDKit). Effective d matrix: Delta(E) = -C Q(E)^-1 C^T."""
import numpy as np, scipy.linalg as sl
from rdkit import Chem
from rdkit.Chem import rdEHTTools
from rdkit.Geometry import Point3D
from vifx import vectors, reduce_graph, count_at

def run(atoms, charge):
    m = Chem.RWMol()
    for s, _ in atoms: m.AddAtom(Chem.Atom(s))
    m.GetAtomWithIdx(0).SetFormalCharge(charge)
    c = Chem.Conformer(len(atoms))
    for i, (_, p) in enumerate(atoms): c.SetAtomPosition(i, Point3D(*map(float, p)))
    m.AddConformer(c); m = m.GetMol(); m.UpdatePropertyCache(strict=False)
    ok, r = rdEHTTools.RunMol(m, keepOverlapAndHamiltonianMatrices=True); assert ok
    n = r.numOrbitals
    def full(X):
        X = np.array(X)
        if X.ndim == 1:
            T = np.zeros((n, n)); T[np.tril_indices(n)] = X; X = T
        return np.where(np.abs(X) >= np.abs(X.T), X, X.T)
    return full(r.GetHamiltonian()), full(r.GetOverlapMatrix()), np.sort(r.GetOrbitalEnergies()), r.numElectrons

def carbonyl(M, geom, rMC, rCO=1.14):
    a = [(M, (0, 0, 0))]
    for v in vectors(geom):
        u = np.array(v)/np.linalg.norm(v); a += [("C", u*rMC), ("O", u*(rMC+rCO))]
    return a
def sandwich(M, n, rc, h, rch=1.08):
    a = [(M, (0, 0, 0))]
    for z in (h, -h):
        for k in range(n):
            t = 2*np.pi*k/n; e = np.array([np.cos(t), np.sin(t), 0])
            a += [("C", e*rc+[0, 0, z]), ("H", e*(rc+rch)+[0, 0, z])]
    return a
SYS = {"Cr(CO)6": (carbonyl("Cr", "ML6 octahedral", 1.91), 0), "Fe(CO)5": (carbonyl("Fe", "ML5 trig. bipyramid", 1.82), 0),
       "Ni(CO)4": (carbonyl("Ni", "ML4 tetrahedral", 1.84), 0), "Fe(C5H5)2": (sandwich("Fe", 5, 1.21, 1.66), 0),
       "Cr(C6H6)2": (sandwich("Cr", 6, 1.42, 1.61), 0), "Mn(CO)5-": (carbonyl("Mn", "ML5 trig. bipyramid", 1.81), -1)}
def split(H, S):
    dg = np.diag(H)[:9]; v, c = np.unique(np.round(dg, 4), return_counts=True)
    assert (c == 5).sum() == 1
    Ed = float(v[c == 5][0]); d = [i for i in range(9) if abs(dg[i]-Ed) < 1e-3]
    return Ed, d, [i for i in range(len(H)) if i not in d]
if __name__ == "__main__":
    for nm, (at, q) in SYS.items():
        H, S, e, ne = run(at, q); w = sl.eigh(H, S, eigvals_only=True); assert np.abs(w-e).max() < 1e-8
        Ed, d, o = split(H, S); M = H-Ed*S; Q = M[np.ix_(o, o)]; C = M[np.ix_(d, o)]
        D = -C@np.linalg.solve(Q, C.T); de = np.linalg.eigvalsh((D+D.T)/2); qe = np.linalg.eigvalsh(Q)
        P = ne//2
        print(f"{nm}: electrons {ne}, HOMO {w[P-1]:.2f} LUMO {w[P]:.2f}, E_d {Ed:.2f}; below E_d {int((w<Ed).sum())} (pairs {P}); "
              f"neg(Q) {int((qe<0).sum())}, Delta {np.round(de,2)}")
