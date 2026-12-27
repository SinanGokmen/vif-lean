"""Ring bound: twisting the lines of a molecule (sign, phase, quaternion) moves at most f electron
pairs across any energy, where f is the smallest number of atoms whose removal leaves no ring.
Theorems: ring_bound, ring_bound_sharp, in_phase_lowest, twist_energy, forest_many_electron."""
import itertools, functools, numpy as np
from quatvif import conj, spinor, reduce_quat, real

def adjacency(smiles):
    from rdkit import Chem
    m = Chem.MolFromSmiles(smiles); return np.array(Chem.GetAdjacencyMatrix(m), int)
def ring_free(A):
    A = A.copy(); keep = np.ones(len(A), bool)
    while True:                                              # strip end atoms; a ring survives
        leaf = keep & (A.sum(0) <= 1)
        if not leaf.any(): return not keep.any()
        keep &= ~leaf; A[leaf] = 0; A[:, leaf] = 0
def cut_number(A):
    """f: smallest set of atoms on which every ring passes"""
    for k in range(len(A)+1):
        for S in itertools.combinations(range(len(A)), k):
            K = np.setdiff1d(np.arange(len(A)), S)
            if ring_free(A[np.ix_(K, K)]): return k, S
def ring_count(A):
    import scipy.sparse.csgraph as g
    return int(A.sum()//2-len(A)+g.connected_components(A)[0])
def twisted(A, rng, kind):
    """same line lengths, new directions: 0 signs, 1 magnetic phases, 2 spin-orbit quaternions"""
    Q = np.zeros(A.shape+(4,))
    for i, j in zip(*np.nonzero(np.triu(A, 1))):
        u = np.zeros(4)
        if kind == 0: u[0] = rng.choice((-1, 1))
        elif kind == 1: t = rng.uniform(0, 2*np.pi); u[:2] = np.cos(t), np.sin(t)
        else: u = rng.normal(size=4); u /= np.linalg.norm(u)
        Q[i, j] = -A[i, j]*u; Q[j, i] = conj(Q[i, j])
    return Q
MOL = {"butadiene": "C=CC=C", "cyclobutadiene": "C1=CC=C1", "benzene": "c1ccccc1", "naphthalene": "c1ccc2ccccc2c1", "azulene": "c1ccc2cccc2cc1",
       "pentalene": "C1=CC2=CC=CC2=C1", "phenalenyl": "[CH]1C=CC2=CC=CC3=CC=CC1=C23", "biphenyl": "c1ccccc1-c1ccccc1", "anthracene": "c1ccc2cc3ccccc3cc2c1",
       "pyrene": "c1cc2ccc3cccc4ccc(c1)c2c34", "coronene": "c1cc2ccc3ccc4ccc5ccc6ccc1c1c2c3c4c5c61"}
def survey(smiles, n=400, seed=0):
    """(atoms, rings, f, largest shift of the pair count below / at energies seen over random twists)"""
    A = adjacency(smiles); f, _ = cut_number(A); rng = np.random.default_rng(seed); lo = hi = None; bottom = np.linalg.eigvalsh(-A)[0]
    W = [np.linalg.eigvalsh(-A)]+[np.linalg.eigvalsh(spinor(twisted(A, rng, k % 3)))[::2] for k in range(n)]; W = np.array(W)
    assert W.min() > bottom-1e-9                             # in_phase_lowest
    E = np.linspace(-3, 3, 121); below = (W[:, :, None] < E-1e-7).sum(1); at = (abs(W[:, :, None]-E) <= 1e-7).sum(1)
    d, z = int(np.ptp(below, 0).max()), int(np.ptp(at, 0).max()); assert d <= f and z <= 2*f
    en = 2*np.minimum(W, 0).sum(1); assert np.ptp(en) <= 2*f*(-bottom)+1e-9   # twist_energy at mu = 0
    return len(A), ring_count(A), f, d, z, np.ptp(en)

# interacting electrons (Hubbard U and neighbour repulsion V) on up to five sites, exact
def interacting(Q, n, U, V, nb):
    from multiplet import lift, basis
    m = len(Q); h = np.zeros((10, 10), complex); h[:2*m, :2*m] = spinor(Q); H = lift(h, n); S, _ = basis(n)
    keep = [i for i, s in enumerate(S) if s < 1 << 2*m]; occ = np.array([[(S[i] >> 2*a & 1)+(S[i] >> 2*a+1 & 1) for a in range(m)] for i in keep])
    return np.linalg.eigvalsh(H[np.ix_(keep, keep)]+np.diag(U*(occ == 2).sum(1)+V*sum(occ[:, a]*occ[:, b] for a, b in nb)))
def chain_ring(ring, seed=3, n=4, m=4, U=4., V=1.):
    A = np.diag(np.ones(m-1, int), 1); A = A+A.T
    if ring: A[0, -1] = A[-1, 0] = 1
    nb = list(zip(*np.nonzero(np.triu(A)))); rng = np.random.default_rng(seed)
    return interacting(real(-A), n, U, V, nb), interacting(twisted(A, rng, 2), n, U, V, nb)

if __name__ == "__main__":
    print(f"{'molecule':15s} atoms rings  f  max shift below  max shift nonbonding  energy spread")
    for k, s in MOL.items(): r = survey(s, 400 if len(s) < 30 else 200); print(f"{k:15s} {r[0]:5d} {r[1]:5d} {r[2]:2d} {r[3]:10d} (<= {r[2]}) {r[4]:12d} (<= {2*r[2]}) {r[5]:14.3f}")
    rng = np.random.default_rng(5); A = adjacency(MOL["naphthalene"])
    for k in range(30):
        Q = twisted(A, rng, k % 3); a, b = reduce_quat(Q), reduce_quat(real(-A.astype(float))); assert abs(a[0]-b[0]) <= 1 and abs(a[1]-b[1]) <= 2
    for ring in (False, True):
        a, b = chain_ring(ring); print("interacting electrons,", "4-ring :" if ring else "4-chain:", "largest change of any many-electron level", f"{abs(a-b).max():.2e}")
    a, b = chain_ring(False); assert np.allclose(a, b)
