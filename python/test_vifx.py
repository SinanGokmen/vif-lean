"""Checks: algorithm vs diagonalisation, theorems on random data, and real EHT matrices."""
import numpy as np, scipy.linalg as sl
from fractions import Fraction as F
from vifx import *
rng = np.random.default_rng(0)
def eig(w, E, t=1e-7): return int((w < E-t).sum()), int((abs(w-E) <= t).sum()), int((w > E+t).sum())

# 1. exact reduction vs eigvalsh on random integer graphs (many are singular)
bad = 0
for _ in range(1500):
    n = rng.integers(1, 11); A = np.triu(rng.integers(-1, 2, (n, n)) * (rng.random((n, n)) < .5))
    A = A + np.triu(A, 1).T
    bad += reduce_graph([[F(int(x)) for x in r] for r in A]) != eig(np.linalg.eigvalsh(A.astype(float)), 0)
assert bad == 0; print("integer graphs, mismatches:", bad, "/ 1500")

# 2. with overlap at random energies
bad = 0
for _ in range(500):
    n = rng.integers(2, 15); H = rng.normal(size=(n, n)); H += H.T
    X = rng.normal(size=(n, n)); S = X @ X.T + .1*np.eye(n); E = rng.normal()
    bad += count_at(H, S, E) != eig(sl.eigh(H, S, eigvals_only=True), E)
assert bad == 0; print("H - E S, mismatches:", bad, "/ 500")

# 3. metal theorems, random couplings on every geometry
b1 = b2 = tot = 0
for g in GEOM:
    v = vectors(g); L, r, nb, k, ok = d_count(v)
    for _ in range(40):
        Bd = np.array([d_row(np.array(u)/np.linalg.norm(u)) for u in v]).T * rng.uniform(.2, 3)
        Bs = rng.normal(size=(4, L)); X = rng.normal(size=(L, L)); G = X@X.T + .2*np.eye(L)
        Y = rng.normal(size=(4, 4)); As = Y@Y.T + .2*np.eye(4)
        def M(dl, sp): return np.block([[-dl*np.eye(5), np.zeros((5, 4)), Bd], [np.zeros((4, 5)), sp, Bs], [Bd.T, Bs.T, -G]])
        w = np.linalg.eigvalsh(M(0, As)); tot += 1
        b1 += eig(w, 0, 1e-9)[:2] != (L, nb)
        c = (np.linalg.eigvalsh(M(rng.uniform(.01, 5), As)) < 0).sum(); b2 += not (k <= c <= L+5)
assert b1 == b2 == 0; print("nonbonding_d mismatches:", b1, " window violations:", b2, "/", tot)

# 4. real extended-Hueckel matrices (YAeHMOP through RDKit): hydride complexes = pure sigma ligands
from rdkit import Chem
from rdkit.Chem import rdEHTTools
from rdkit.Geometry import Point3D
def eht(metal, vecs, R, q):
    m = Chem.RWMol(); a = Chem.Atom(metal); a.SetFormalCharge(q); m.AddAtom(a)
    for _ in vecs: m.AddBond(0, m.AddAtom(Chem.Atom("H")), Chem.BondType.SINGLE)
    c = Chem.Conformer(m.GetNumAtoms()); c.SetAtomPosition(0, Point3D(0, 0, 0))
    for i, v in enumerate(vecs):
        p = np.array(v)/np.linalg.norm(v)*R; c.SetAtomPosition(i+1, Point3D(*map(float, p)))
    m.AddConformer(c); m = m.GetMol(); m.UpdatePropertyCache(strict=False)
    ok, res = rdEHTTools.RunMol(m, keepOverlapAndHamiltonianMatrices=True)
    assert ok
    n = res.numOrbitals
    def full(X):
        X = np.array(X)
        if X.ndim == 1:
            T = np.zeros((n, n)); T[np.tril_indices(n)] = X; X = T
        return np.where(np.abs(X) >= np.abs(X.T), X, X.T)
    H, S = full(res.GetHamiltonian()), full(res.GetOverlapMatrix())
    return H, S, np.sort(res.GetOrbitalEnergies())
CASES = [("[FeH6]4-", "Fe", "ML6 octahedral", 1.61, -4), ("[NiH4]4-", "Ni", "ML4 tetrahedral", 1.54, -4),
         ("[PtH4]2-", "Pt", "ML4 square planar", 1.58, -2), ("[FeH5]3-", "Fe", "ML5 trig. bipyramid", 1.6, -3),
         ("[ReH9]2-", "Re", "ML9 tricapped prism", 1.68, -2)]
for nm, M_, g, R, qq in CASES:
    try: H, S, e = eht(M_, vectors(g), R, qq)
    except AssertionError: raise
    w = sl.eigh(H, S, eigvals_only=True); dg = np.diag(H)
    L, r, nb, k, ok = d_count(vectors(g))
    met = [i for i in range(len(dg)) if np.abs(np.delete(S[i, :9], i) if i < 9 else [1]).max() < 1e-9]
    vals, cnt = np.unique(np.round(dg[met], 4), return_counts=True)   # metal orbitals only
    assert len(met) == 9 and (cnt == 5).sum() == 1
    Ed = float(vals[cnt == 5][0])
    lig = [i for i in range(len(dg)) if i not in met]
    d_ = [i for i in met if abs(dg[i] - Ed) < 1e-3]; sp = [i for i in met if i not in d_]
    M = H - Ed*S; As = M[np.ix_(sp, sp)]; Bs = M[np.ix_(sp, lig)]; Dl = M[np.ix_(lig, lig)]
    old = np.linalg.eigvalsh(Dl).max() < 0                      # hypothesis of nonbonding_d
    Bd = M[np.ix_(d_, lig)]; K = sl.null_space(Bd, rcond=1e-8)  # ligand combinations invisible to d
    N = K.T @ (Dl - Bs.T @ np.linalg.solve(As, Bs)) @ K
    hyp = np.linalg.eigvalsh(As).min() > 0 and (K.shape[1] == 0 or np.linalg.eigvalsh(N).max() < 0)
    assert Bd.shape[1] - K.shape[1] == r                        # rank from geometry = rank in EHT
    got = tuple(int(x) for x in count_at(H, S, Ed, 1e-6))
    assert got == eig(w, Ed, 1e-4) and np.abs(w - e).max() < 1e-9
    assert hyp and got[:2] == (L, nb)
    print(f"{nm}: E_d={Ed:.2f} graph(below,at,above)={got} theorem(below,at)=({L},{nb}) "
          f"hypotheses: old {'hold' if old else 'fail'}, strong {'hold' if hyp else 'FAIL'}"
          f"{' -> match' if got[:2] == (L, nb) else ' -> MISMATCH'}")
    lv = level(H, S, 1, -40, 60); assert abs(lv - w[0]) < 1e-5
    print("   levels", np.round(w, 2))
