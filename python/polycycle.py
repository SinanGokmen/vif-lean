"""Interacting electrons on alternant molecules with any number of rings.

H = hopping with line phases u (spin up), v (spin down) + sum_i U_i (n_up - 1/2)(n_dn - 1/2), U_i >= 0.
At half filling and equal U this is the Hubbard model up to a constant.
Theorems: lean/VifGeneral/SpinReflection.lean. The ring-by-ring rule tested at the end
holds without repulsion when all atoms lie on the outer rim. With repulsion it survives the moderate disorder used here but is
false in general: see ring_reversal.py and lean/VifGeneral/RingRuleFails.lean."""
import itertools, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from correlated import configs

def hops(L, a, lines, b, u):
    """-sum b (u c+_h c_t + h.c.) for a fermions, sparse"""
    C = configs(L, a); ix = {s: k for k, s in enumerate(C)}; R, K, V = [], [], []
    for k, s in enumerate(C):
        for (h, t), x, p in zip(lines, b, u):
            if t in s and h not in s:
                r = s-{t}; R.append(ix[r | {h}]); K.append(k); V.append(-x*p*(-1)**(sum(q < t for q in s)+sum(q < h for q in r)))
    T = sp.csr_matrix((np.array(V, complex), (R, K)), shape=(len(C),)*2); return T+T.conj().T
def occ(L, a): return np.array([[x in s for x in range(L)] for s in configs(L, a)], float)-.5
def energy(L, a, c, lines, b, u, v, U):
    A, B = hops(L, a, lines, b, u), hops(L, c, lines, b, v)
    H = sp.kron(A, sp.identity(B.shape[0]))+sp.kron(sp.identity(A.shape[0]), B)+sp.diags(((occ(L, a)*U)@occ(L, c).T).ravel())
    if abs(H.imag).max() < 1e-13: H = H.real
    return np.linalg.eigvalsh(H.toarray())[0] if H.shape[0] < 150 else eigsh(H.tocsr(), k=3, which="SA", tol=0, ncv=50, v0=np.random.default_rng(1).normal(size=H.shape[0]))[0].min()   # a symmetric start vector can miss the ground state

# alternant skeletons: atoms, lines, rings (as lists of atoms)
def fused(p, q):
    """p-ring and q-ring sharing one line"""
    A = list(range(p)); B = [0, p-1]+list(range(p, p+q-2)); rings = [A, B]; E = {tuple(sorted((r[i], r[(i+1) % len(r)]))) for r in rings for i in range(len(r))}
    return p+q-2, sorted(E), rings
def tail(L, E, R, at): return L+1, sorted(E+[(at, L)]), R
SK = {"4-ring + side chain": tail(4, [(0, 1), (1, 2), (2, 3), (0, 3)], [[0, 1, 2, 3]], 0), "4+4 fused": fused(4, 4), "4+4 fused + side chain": tail(*fused(4, 4), 1), "4+6 fused": fused(4, 6),
      "buried atom (cube corner)": (7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (1, 5), (3, 5), (2, 6), (3, 6)], [[0, 1, 4, 2], [0, 1, 5, 3], [0, 2, 6, 3]])}
def ring_sign(ring, lines, s):
    ix = {l: k for k, l in enumerate(lines)}; return int(round(np.prod([s[ix[tuple(sorted((ring[i], ring[(i+1) % len(ring)])))]] for i in range(len(ring))])))
def local_rule(lines, rings): return [1 if len(r) % 4 == 2 else -1 for r in rings]
def sign_classes(lines, rings):
    out = {}
    for s in itertools.product((1, -1), repeat=len(lines)):
        out.setdefault(tuple(ring_sign(r, lines, s) for r in rings), np.array(s, float))
    return out

def chain(ps):
    """linear chain of fused rings with sizes ps; every atom lies on the rim"""
    rings, L = [list(range(ps[0]))], ps[0]
    for p in ps[1:]: r = rings[-1]; k = len(r)//2; rings.append([r[k-1], r[k]]+list(range(L, L+p-2))); L += p-2
    return L, sorted({tuple(sorted((r[i], r[(i+1) % len(r)]))) for r in rings for i in range(len(r))}), rings
def grid(n, m):
    f = lambda i, j: i*m+j; E = [(f(i, j), f(i, j+1)) for i in range(n) for j in range(m-1)]+[(f(i, j), f(i+1, j)) for i in range(n-1) for j in range(m)]
    return n*m, sorted(E), [[f(i, j), f(i, j+1), f(i+1, j+1), f(i+1, j)] for i in range(n-1) for j in range(m-1)]
BIG = {"naphthalene": chain([6, 6]), "biphenylene": chain([6, 4, 6]), "anthracene": chain([6, 6, 6]), "8+10 rings": chain([8, 10]), "four 4-rings": chain([4]*4),
       "3x3 grid*": grid(3, 3), "3x4 grid*": grid(3, 4), "cube corner*": SK["buried atom (cube corner)"]}
def free_survey(n=400, seed=7):
    """(violations of the local rule, trials) for free electrons with disordered bonds; * = has a buried atom"""
    rng = np.random.default_rng(seed); out = {}
    for nm, (L, E, R) in BIG.items():
        cl = {}
        while len(cl) < 2**len(R): s = rng.choice((1., -1.), len(E)); cl.setdefault(tuple(ring_sign(r, E, s) for r in R), s)
        want = tuple(local_rule(E, R)); I, J = np.array(E).T; bad = 0
        for _ in range(n):
            b = np.exp(rng.normal(size=len(E))*rng.choice((.1, 1, 2))); w = {}
            for k, s in cl.items(): H = np.zeros((L, L)); H[I, J] = H[J, I] = b*s; w[k] = -abs(np.linalg.eigvalsh(H)).sum()
            bad += w[want] > min(w.values())+1e-9
        out[nm] = (bad, n)
    return out

if __name__ == "__main__":
    rng = np.random.default_rng(0); n = 0; tight = 1e9
    L, E, R = SK["4+4 fused"]; b = np.exp(rng.normal(size=len(E))); A = hops(L, 3, E, b, np.ones(len(E))); o = occ(L, 3); H = (sp.kron(A, sp.identity(20))+sp.kron(sp.identity(20), A)+sp.diags((3*o@o.T).ravel())).toarray()
    assert abs(np.linalg.eigvalsh(H)[0]-energy(L, 3, 3, E, b, np.ones(len(E)), np.ones(len(E)), np.full(L, 3.))) < 1e-8   # sparse = dense
    for nm, (L, E, R) in SK.items():
        for _ in range(8 if L < 7 else 3 if L < 8 else 1):   # E(u,v; a,c) >= [E(u,u; a,L-a) + E(v,v; L-c,c)]/2
            b = rng.uniform(.3, 2, len(E)); U = rng.uniform(0, 8, L); u, v = np.exp(2j*np.pi*rng.random((2, len(E))))
            a = L//2; c = L-a if rng.random() < .5 else max(1, L-a-1)
            g = energy(L, a, c, E, b, u, v, U)-(energy(L, a, L-a, E, b, u, u, U)+energy(L, L-c, c, E, b, v, v, U))/2; assert g > -1e-8; tight = min(tight, g); n += 1
            g = energy(L, a, L-a, E, b, u, u.conj(), U)-energy(L, a, L-a, E, b, u, u, U); assert g > -1e-8
    print(f"spin reflection inequality: {n} random alternant molecules, smallest margin {tight:.4f}; spin-orbit twist never below the magnetic twist")
    print("local rule at half filling: each 4n+2 ring Hueckel (+1), each 4n ring Moebius (-1); random bonds and U, too mild to reach the reversals in ring_reversal.py")
    for nm, (L, E, R) in SK.items():
        cl = sign_classes(E, R); want = tuple(local_rule(E, R)); hit = 0; tot = 60 if L < 7 else 30 if L < 8 else 25
        for _ in range(tot):
            b = np.exp(1.2*rng.normal(size=len(E))); U = np.exp(1.5*rng.normal(size=L))*rng.choice((0, 1, 5)); a = L//2
            w = {k: energy(L, a, L-a, E, b, s, s, U) for k, s in cl.items()}; hit += w[want] <= min(w.values())+1e-7
        assert hit == tot or "buried" in nm; print(f"  {nm:28s} holds in {hit}/{tot}")
    print("free electrons, larger skeletons:", {k: f"{v[0]}/{v[1]}" for k, v in free_survey().items()})
