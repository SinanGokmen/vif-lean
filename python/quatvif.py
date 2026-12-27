"""VIF reduction with spin-orbit coupling: lines are quaternions, a vertex is a Kramers pair.

Moves are the ones proved in lean/VifGeneral/Quaternion.lean (tested here, not verified).
A quaternion a + b i + c j + d k stands for the spin operator a - 1j (b sx + c sy + d sz)."""
import numpy as np

SIG = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
UNIT = np.concatenate([np.eye(2)[None], -1j*SIG])            # 1, i, j, k as 2 x 2 matrices

def mul(p, q):
    a, b, c, d = np.moveaxis(p, -1, 0); e, f, g, h = np.moveaxis(q, -1, 0)
    return np.stack([a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e], -1)
def conj(q): return q*np.array([1, -1, -1, -1])
def real(M): Q = np.zeros(np.shape(M)+(4,)); Q[..., 0] = M; return Q
def spinor(Q):
    """ordinary complex Hermitian matrix with spin written out"""
    n = len(Q); return np.einsum("ijq,qab->iajb", Q, UNIT).reshape(2*n, 2*n)

def reduce_quat(M, tol=1e-10):
    """Kramers pairs (below, at, above) of a quaternionic Hermitian matrix M[i, j, 4]."""
    M = np.array(M, float); below = above = 0
    while len(M):
        n = len(M); g = M[range(n), range(n), 0]; i = int(np.argmax(abs(g)))
        off = np.linalg.norm(M, axis=2); np.fill_diagonal(off, 0); a, b = np.unravel_index(off.argmax(), off.shape)
        if max(abs(g[i]), off[a, b]) <= tol: break
        if abs(g[i]) >= .64*off[a, b]:
            c = M[:, i]; M = M-mul(c[:, None], M[i][None])/g[i]; keep = np.arange(n) != i
            below += g[i] < 0; above += g[i] > 0
        else:
            p, s, w = g[a], g[b], M[a, b]; det = p*s-w@w      # negative here: one below, one above
            A, B = M[:, a], M[:, b]
            T = mul((s*A-mul(B, conj(w)[None]))[:, None], M[a][None])+mul((p*B-mul(A, w[None]))[:, None], M[b][None])
            M = M-T/det; keep = ~np.isin(np.arange(n), (a, b)); below += 1; above += 1
        M = M[keep][:, keep]
    return int(below), len(M), int(above)

# l.s for one d shell in the real basis (yz, zx, xy, x2-y2, z2), built from Cartesian tensors
def d_spin_orbit():
    r2, r6 = 2**.5, 6**.5
    B = [np.array(b, float) for b in ([[0, 0, 0], [0, 0, 1], [0, 1, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 1, 0], [1, 0, 0], [0, 0, 0]])]
    B = [b/r2 for b in B]+[np.diag([1, -1, 0])/r2, np.diag([-1, -1, 2])/r6]
    eps = np.zeros((3, 3, 3))
    for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): eps[a, b, c] = 1; eps[b, a, c] = -1
    Q = np.zeros((5, 5, 4))
    for k in range(3):                                       # l_k = 1j * R, and 1j * sigma_k = -(unit k)
        R = np.array([[np.trace(p.T@(-eps[k]@q+q@eps[k])) for q in B] for p in B]); Q[..., k+1] = -R/2
    return Q
