"""Spin states from the same orbital levels plus one exchange constant J.
E = sum of occupied levels - J M^2 / 4, where M is the d part of the unpaired electrons
(spinEnergyD in lean/VifGeneral/Exchange.lean).
J is fixed on the four TRAIN complexes. TEST was used while choosing this form of the energy
(a first version that gave exchange to ligand electrons too scored lower), so it is not blind.
FRESH was added afterwards and run once."""
import numpy as np, scipy.linalg as sl
from organomet import run, carbonyl, sandwich, split
from vifx import vectors

def ml(M, geom, r, ligand, tail=None):
    atoms = [(M, (0, 0, 0))]
    for v in vectors(geom):
        u = np.array(v)/np.linalg.norm(v); atoms.append((ligand, u*r))
        if tail: atoms.append((tail[0], u*(r+tail[1])))
    return atoms
O, T, SQ, CN = "ML6 octahedral", "ML4 tetrahedral", "ML4 square planar", ("N", 1.16)
# name: (atoms, charge, unpaired electrons known from experiment)
TRAIN = {"FeF6 3-": (ml("Fe", O, 1.93, "F"), -3, 5), "Fe(CN)6 3-": (ml("Fe", O, 1.94, "C", CN), -3, 1),
         "CoF6 3-": (ml("Co", O, 1.92, "F"), -3, 4), "Co(CN)6 3-": (ml("Co", O, 1.89, "C", CN), -3, 0)}
TEST = {"FeCl6 3-": (ml("Fe", O, 2.39, "Cl"), -3, 5), "Fe(CN)6 4-": (ml("Fe", O, 1.92, "C", CN), -4, 0),
        "CrCl6 3-": (ml("Cr", O, 2.34, "Cl"), -3, 3), "CrF6 3-": (ml("Cr", O, 1.90, "F"), -3, 3),
        "Cr(CN)6 3-": (ml("Cr", O, 2.08, "C", CN), -3, 3), "MnF6 4-": (ml("Mn", O, 2.12, "F"), -4, 5),
        "Mn(CN)6 4-": (ml("Mn", O, 1.95, "C", CN), -4, 1), "Mn(CN)6 3-": (ml("Mn", O, 2.00, "C", CN), -3, 2),
        "NiF6 4-": (ml("Ni", O, 2.01, "F"), -4, 2), "FeCl4 -": (ml("Fe", T, 2.19, "Cl"), -1, 5),
        "FeCl4 2-": (ml("Fe", T, 2.29, "Cl"), -2, 4), "CoCl4 2-": (ml("Co", T, 2.27, "Cl"), -2, 3),
        "NiCl4 2-": (ml("Ni", T, 2.27, "Cl"), -2, 2), "Ni(CN)4 2-": (ml("Ni", SQ, 1.86, "C", CN), -2, 0),
        "Cr(CO)6": (carbonyl("Cr", O, 1.91), 0, 0), "V(CO)6": (carbonyl("V", O, 2.00), 0, 1),
        "Fe(C5H5)2": (sandwich("Fe", 5, 1.21, 1.66), 0, 0), "Co(C5H5)2": (sandwich("Co", 5, 1.21, 1.72), 0, 1),
        "Ni(C5H5)2": (sandwich("Ni", 5, 1.21, 1.82), 0, 2)}

FRESH = {"MnCl4 2-": (ml("Mn", T, 2.36, "Cl"), -2, 5), "CuCl4 2-": (ml("Cu", T, 2.25, "Cl"), -2, 1),
         "FeF6 4-": (ml("Fe", O, 2.08, "F"), -4, 4), "MnF6 3-": (ml("Mn", O, 1.93, "F"), -3, 4),
         "TiF6 3-": (ml("Ti", O, 1.98, "F"), -3, 1), "VCl6 3-": (ml("V", O, 2.42, "Cl"), -3, 2),
         "V(CN)6 3-": (ml("V", O, 2.15, "C", CN), -3, 2), "V(CN)6 4-": (ml("V", O, 2.16, "C", CN), -4, 3),
         "Cr(CN)6 4-": (ml("Cr", O, 2.05, "C", CN), -4, 2), "NiF6 2-": (ml("Ni", O, 1.78, "F"), -2, 0),
         "Ni(CO)4": (carbonyl("Ni", T, 1.84), 0, 0), "Fe(CO)5": (carbonyl("Fe", "ML5 trig. bipyramid", 1.82), 0, 0),
         "Mn(CO)5-": (carbonyl("Mn", "ML5 trig. bipyramid", 1.81), -1, 0), "Cr(C6H6)2": (sandwich("Cr", 6, 1.42, 1.61), 0, 0),
         "V(C5H5)2": (sandwich("V", 5, 1.21, 1.92), 0, 3), "Cr(C5H5)2": (sandwich("Cr", 5, 1.21, 1.80), 0, 2)}

def levels(entry):
    """orbital energies, d weights (Mulliken), number of electrons"""
    H, S, e, ne = run(entry[0], entry[1]); w, X = sl.eigh(H, S); d = split(H, S)[1]
    return w, (X[d]*(S@X)[d]).sum(0), ne

def moment(lev, J, weighted=True):
    """unpaired electrons minimising the energy; at most five by theorem unpaired_le"""
    e, wd, ne = lev; best = None
    for m in range(ne % 2, 6, 2):
        a, b = (ne+m)//2, (ne-m)//2
        if a > len(e): break
        M = wd[b:a].sum() if weighted else m
        E = e[:a].sum()+e[:b].sum()-J*M*M/4
        if best is None or E < best[0]-1e-9: best = (E, m)
    return best[1]

GRID = np.round(np.arange(0, 6, .01), 2)
def fit(weighted=True):
    """interval of J that reproduces all training complexes"""
    tr = [(levels(v), v[2]) for v in TRAIN.values()]
    ok = [J for J in GRID if all(moment(l, J, weighted) == m for l, m in tr)]
    return (float(min(ok)), float(max(ok))) if ok else None
def score(data, J, weighted=True):
    out = {}
    for nm, v in data.items():
        l = levels(v); out[nm] = (v[2], moment(l, J, weighted), moment(l, 0))
    return out

if __name__ == "__main__":
    for wt in (False, True):
        iv = fit(wt); print("\nexchange on", "d part only" if wt else "all electrons (first version)", "- training interval of J:", iv)
        if not iv: continue
        J = round(sum(iv)/2, 2)
        for tag, data in (("TEST", TEST), ("FRESH", FRESH)):
            r = score(data, J, wt); bad = {k: v[:2] for k, v in r.items() if v[0] != v[1]}
            print(f"  J = {J} eV  {tag}: {len(r)-len(bad)}/{len(r)} correct (J = 0: {sum(v[0] == v[2] for v in r.values())}/{len(r)})  wrong (known, predicted): {bad}")
