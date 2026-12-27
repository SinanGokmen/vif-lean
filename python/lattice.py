"""Lines of the crystal graph: free waves around the atoms of an fcc lattice, made short by screening
(Andersen & Jepsen 1984). Geometry only: nothing in this file depends on the metal.

The lines depend on the energy, through q = (kappa R)^2, kappa^2 / 2 = E - potential between the atoms, R = sphere radius.
    python lattice.py       # against the published two-centre table (q = 0), and the range of the lines
"""
from functools import lru_cache
import numpy as np
from scipy.special import sph_harm_y, spherical_in, spherical_jn, spherical_kn, spherical_yn

LMAX = 3
W = (3 / (16 * np.pi)) ** (1 / 3)                            # atomic sphere radius R in units of the lattice constant a
HARD = np.array([.6970, .6827, .6398, .6157])                # radii of the screening spheres for s, p, d, f, in units of R


def setup(lmax):
    """angular momentum of every orbital and a quadrature on the sphere"""
    ls = np.concatenate([[l] * (2 * l + 1) for l in range(lmax + 1)])
    x, w = np.polynomial.legendre.leggauss(14); ph = 2 * np.pi * np.arange(28) / 28
    X, F = np.meshgrid(x, ph, indexing="ij"); s = np.sqrt(1 - X ** 2)
    dirs = np.stack([s * np.cos(F), s * np.sin(F), X], -1).reshape(-1, 3)
    return ls, dirs, np.repeat(w, 28) * 2 * np.pi / 28


def to_real(l):
    """columns: real harmonics (m = 0, then cos and sin) in terms of the complex ones, m = -l..l"""
    T = np.zeros((2 * l + 1, 2 * l + 1), complex); T[l, 0] = 1
    for m in range(1, l + 1):
        T[l - m, 2 * m - 1], T[l + m, 2 * m - 1] = 1 / 2 ** .5, (-1) ** m / 2 ** .5
        T[l - m, 2 * m], T[l + m, 2 * m] = 1j / 2 ** .5, -1j * (-1) ** m / 2 ** .5
    return T


def real_harmonics(lmax, v):
    r = np.linalg.norm(v, axis=-1); th = np.arccos(np.clip(v[..., 2] / r, -1, 1)); ph = np.arctan2(v[..., 1], v[..., 0])
    out = [(np.stack([sph_harm_y(l, m, th, ph) for m in range(-l, l + 1)], -1) @ to_real(l)).real for l in range(lmax + 1)]
    return np.concatenate(out, -1), r


def waves(l, x, q):
    """free waves with angular momentum l at the distance x (units of R): K falls off, J is regular; and their slopes x K'/K, x J'/J.
    For q = 0 they are x^(-l-1) and x^l / (4l + 2)."""
    x = np.asarray(x, float); c = np.prod(np.arange(1, 2 * l, 2)); k = abs(q) ** .5; z = k * x
    if q == 0: return x ** (-l - 1.), x ** l / (4 * l + 2), -l - 1., float(l)
    f, g, a, b = (spherical_yn, spherical_jn, -1, 1) if q > 0 else (spherical_kn, spherical_in, 2 / np.pi, 1)
    K, J = f(l, z), g(l, z); return a * k ** (l + 1) * K / c, c * k ** -l * J / 2, z * f(l, z, True) / K, z * g(l, z, True) / J


def screening(q, l):
    """screening constant J / K at the screening sphere; scale and shift that make the screened wave there independent of the energy.
    The slope of the potential function is then a true norm, so it is positive."""
    a = HARD[l]; K, J, d, _ = waves(l, a, q); K0, _, d0, _ = waves(l, a, 0.); return J / K, K0 / K, -2 * a * K0 ** 2 * (d - d0)


def bare(R, qs, lmax):
    """S0[q, R, L', L]: tail of orbital L at the origin, expanded around the point R (units of a)"""
    ls, dirs, wa = setup(lmax); Y, _ = real_harmonics(lmax, dirs); rho = .25 * np.linalg.norm(R, axis=-1); Yw = Y * wa[:, None]
    out = np.zeros((len(qs), len(R), len(ls), len(ls))); part = lambda l: slice(l * l, (l + 1) ** 2)
    for a in range(0, len(R), 200):
        s = rho[a:a + 200, None]; H, r = real_harmonics(lmax, R[a:a + 200, None] + s[..., None] * dirs)
        for i, q in enumerate(qs):
            K = np.concatenate([H[..., part(l)] * waves(l, r / W, q)[0][..., None] for l in range(lmax + 1)], -1)
            J = np.concatenate([np.repeat(waves(l, s / W, q)[1], 2 * l + 1, 1) for l in range(lmax + 1)], 1); out[i, a:a + 200] = -(Yw.T @ K) / J[:, :, None]
    return out


def fcc(rmax):
    """lattice vectors in units of a, sorted by length"""
    n = int(np.ceil(2 * rmax)) + 1; g = np.arange(-n, n + 1)
    v = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
    v = v[(v.sum(1) % 2 == 0) & ((v ** 2).sum(1) <= 4 * rmax ** 2 + 1e-9)]
    return v[np.argsort((v ** 2).sum(1), kind="stable")] / 2


@lru_cache(None)
def screened(qs, lmax=LMAX, rc=2.35, keep=1.6):
    """short lines at the energies qs: the graph of a cluster with the far orbitals eliminated"""
    ls = setup(lmax)[0]; v = fcc(rc); N, n = len(v), len(ls); D = np.rint(2 * (v[:, None] - v[None])).astype(int).reshape(-1, 3); out = []
    u, inv = np.unique(D, axis=0, return_inverse=True); nz = (u ** 2).sum(1) > 0; i = np.linalg.norm(v, axis=1) <= keep + 1e-9
    for q, b in zip(qs, bare(u[nz] / 2, qs, lmax)):
        al, t, sh = np.array([screening(q, l) for l in ls]).T; B = np.zeros((len(u), n, n)); B[nz] = b
        S0 = B[inv.ravel()].reshape(N, N, n, n).transpose(0, 2, 1, 3).reshape(N * n, N * n)
        X = np.linalg.solve(np.eye(N * n) - S0 * np.tile(al, N), S0[:, :n]).reshape(N, n, n); X = t[:, None] * X * t; X[0] += np.diag(sh); out.append(X[i])
    return v[i], np.array(out)


def check():
    """nearest neighbours along z against the canonical table of Andersen; change of the lines with the size of the cluster"""
    d = 2 ** -.5; x = W / d; S = bare(np.array([[0, 0, d]]), (0.,), 2)[0, 0]
    table = ((0, 0, -2 * x), (0, 1, 2 * 3 ** .5 * x ** 2), (1, 1, 12 * x ** 3), (2, 2, -6 * x ** 3), (0, 4, -2 * 5 ** .5 * x ** 3),
             (1, 4, -6 * 15 ** .5 * x ** 4), (2, 5, 6 * 5 ** .5 * x ** 4), (4, 4, -60 * x ** 5), (5, 5, 40 * x ** 5), (7, 7, -10 * x ** 5))
    worst = max(min(abs(abs(S[a, b]) - abs(t)), abs(abs(S[b, a]) - abs(t))) for a, b, t in table)
    k = 2 * np.pi * np.random.default_rng(0).uniform(-1, 1, (6, 3))
    a, b = (np.einsum("kv,qvij->qkij", np.exp(-1j * k @ v.T), X) for v, X in (screened((0., 4.), 2, 1.8, 1.3), screened((0., 4.), 2)))
    return worst, [abs(x - y).max() / abs(y).max() for x, y in zip(a, b)]


if __name__ == "__main__":
    a, b = check(); print(f"ten two-centre lines against the canonical table: largest difference {a:.1e}")
    print(f"screened lines, cluster radius 1.8 a against 2.35 a: largest relative change {b[0]:.1e} at q = 0, {b[1]:.1e} at q = 4"); assert a < 1e-9 and max(b) < .005
