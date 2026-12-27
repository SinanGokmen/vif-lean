"""Three electrons on two charged circles: Mueller's energy is too high for N = 3 as well (text: notes/mueller.md, section 4).

1. The limit. Two parallel circles of nuclei, two electrons on one and the third on the other. When the circles are large, all that is left is one circle
   with particles of N different kinds (circle and spin) that repel each other on contact,
       H = -1/2 sum_i d^2/dphi_i^2 + 2 g sum_i<j delta(phi_i - phi_j).
   The true energy is that of Lieb and Liniger (1963), from Bethe's equations. Mueller's energy is g N^2 / (2 pi) - N k^2 / 2 with k tanh(pi k) = g.
2. Across the circle. The state of an electron near a line of charge, and the splitting of its level by a second line at the distance d.
3. Circles of finite size, with the Fourier coefficients of 1/|x-y| on them and all three electrons treated exactly.
4. A small model with the same idea: two rows of two atoms side by side (`TwoRows.three_electrons` in Lean), with one to four electrons.
    python mueller_circles.py
"""
from itertools import combinations, permutations, product
import numpy as np, scipy.sparse as sp
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq, fsolve
from scipy.sparse.linalg import eigsh


# ---- the limit: one circle, repulsion on contact ---------------------------------------------------------------------------------
def true_energy(N, g):
    """lowest energy of N particles of different kinds: 2 pi k_j = 2 pi I_j - 2 sum_l arctan((k_j - k_l) / 2g), energy sum k_j^2 / 2"""
    I = np.arange(N) - (N - 1) / 2; k = I * np.sqrt(.02 * g)
    for c in 2 * g * np.linspace(.02, 1, 60): k, _, ok, msg = fsolve(lambda k: 2 * np.pi * (k - I) + 2 * np.arctan((k[:, None] - k) / c).sum(1), k, xtol=1e-12, full_output=True)
    assert abs(2 * np.pi * (k - I) + 2 * np.arctan((k[:, None] - k) / c).sum(1)).max() < 1e-9, msg
    return k @ k / 2


def one_partner(N, g): k = brentq(lambda k: k * np.tanh(np.pi * k) - g, 0, 1 + g); return g * N * N / (2 * np.pi) - N * k * k / 2


def gain(N, g): return (true_energy(N, g) - one_partner(N, g)) / g ** 2       # true energy minus Mueller's energy, in (ln L)^2 hartree


def limit(gs=(.01, .05, .1, .2, .3, .5), Ns=(2, 3, 4, 5)):
    print("large circles, true energy - Mueller's energy in (ln L)^2 hartree; for g -> 0 it is -N (N - 2) / 6\n     g " + "".join(f"{'N = ' + str(N):>11s}" for N in Ns)); print("     0 " + "".join(f"{-N * (N - 2) / 6 + 0.:11.4f}" for N in Ns))
    for g in gs: x = [gain(N, g) for N in Ns]; print(f"  {g:4.2f} " + "".join(f"{y:11.4f}" for y in x)); assert x[0] > 0 and (g > .3 or max(x[1:]) < 0)
    assert all(abs(2 * gain(N, .005) - gain(N, .01) + N * (N - 2) / 6) < 2e-3 for N in Ns)


# ---- across the circle ---------------------------------------------------------------------------------------------------------------
def near_a_line(n=4000, R=9.):
    """-1/2 Laplacian + 2 ln r in the plane: the two lowest levels and the mean distance (geometric) of two electrons at the same line"""
    h = R / n; r = (np.arange(n) + .5) * h; edge = np.arange(n + 1) * h; off = -.5 * edge[1:-1] / (np.sqrt(r[1:] * r[:-1]) * h * h); d = .5 * (edge[1:] + edge[:-1]) / (r * h * h) + 2 * np.log(r)
    w, v = eigh_tridiagonal(d, off, select="i", select_range=(0, 0)); up = eigh_tridiagonal(d + .5 / r ** 2, off, select="i", select_range=(0, 0), eigvals_only=True); p = v[:, 0] ** 2; return w[0], up[0], np.exp(2 * np.sum(p * (np.cumsum(p) - p / 2) * np.log(r)))


def splitting(d, h=.08, X=4.):
    """two lines of charge at the distance d: difference of the two lowest levels"""
    nx, nz = int(X / h), int((d / 2 + 4) / h); hz = (d / 2 + 4) / nz; x, z = np.meshgrid((np.arange(nx) + .5) * h, (np.arange(nz) + .5) * hz, indexing="ij"); V = 2 * np.log(np.hypot(x, z - d / 2)) + 2 * np.log(np.hypot(x, z + d / 2) / d)
    def half(n, h, sign): D = np.full(n, 1 / h ** 2); D[0] -= sign * .5 / h ** 2; return sp.diags([np.full(n - 1, -.5 / h ** 2), D, np.full(n - 1, -.5 / h ** 2)], [-1, 0, 1])
    E = [eigsh((sp.kron(half(nx, h, 1), sp.eye(nz)) + sp.kron(sp.eye(nx), half(nz, hz, s)) + sp.diags(V.ravel())).tocsc(), k=1, sigma=-1., tol=1e-13, return_eigenvectors=False)[0] for s in (1, -1)]; return E[1] - E[0]


def across():
    e, up, s = near_a_line(); print(f"\nelectron near a line of charge: lowest levels {e:.4f} and {up:.4f}, mean distance of two electrons {s:.4f}\ntwo lines: " + ", ".join(f"d = {d}: splitting {splitting(d):.1e}" for d in (4, 6, 8))); assert up - e > 1.7
    return s


# ---- circles of finite size -----------------------------------------------------------------------------------------------------------
def coefficients(L, s, M):
    """L * average of exp(-i m phi) / |x-y| over the angle for two circles of radius L at the distance s << L, m = 0..2M"""
    return (np.log(8 * L / s) - np.r_[0, np.cumsum(2 / (2 * np.arange(1, 2 * M + 1) - 1))]) / np.pi


def three_electrons(G, same, other, M):
    """lowest energy of three electrons, two on one circle and one on the other, angular momenta (a, b, -a-b) up to M"""
    A = np.array([(a, b) for a in range(-M, M + 1) for b in range(-M, M + 1) if abs(a + b) <= M]); at = np.full((8 * M + 1,) * 2, -1); at[A[:, 0], A[:, 1]] = np.arange(len(A)); H = sp.diags(.5 * (A ** 2).sum(1) + .5 * A.sum(1) ** 2).tocsr()
    for m in range(-2 * M, 2 * M + 1):
        for a, b, w in ((m, -m, same), (m, 0, other), (0, m, other)): j = at[A[:, 0] + a, A[:, 1] + b]; i = np.flatnonzero(j >= 0); H = H + sp.csr_matrix((np.full(len(i), G * w[abs(m)]), (i, j[i])), shape=H.shape)
    return eigsh(H, k=1, which="SA", tol=1e-12, return_eigenvectors=False)[0]


def pair(G, w, M): m = np.arange(-M, M + 1); return np.linalg.eigvalsh(np.diag(1. * m * m) - G * w[abs(m[:, None] - m)])[0]     # two particles that attract each other


def finite(s, cases=((1e3, 16), (1e4, 18), (1e6, 22), (1e9, 28), (1e12, 34), (1e15, 40)), gs=(.02, .05, .1), M=12):
    """equal circles as in the proof, and circles whose charges differ a little, so that an electron has the same price on both"""
    w = coefficients(1000., 1., 3); num = [quad(lambda f: np.cos(m * f) / np.hypot(2 * np.sin(f / 2), 1e-3), 0, np.pi, points=[.001, .01, .1], limit=400)[0] / np.pi for m in range(4)]; assert np.allclose(w[:4], num, atol=2e-3)
    print("\nthree electrons on two circles, true energy - floor under Mueller's energy in hartree\n        L    d " + "".join(f"        g = {g:<4}  equal   tuned" for g in gs))
    for L, d in cases:
        same, other = coefficients(L, s, M), coefficients(L, d, M); row = []
        for g in gs:
            G = g / np.log(L); E, t, f = three_electrons(G, same, other, M), pair(G, same, M), G * (same[0] + other[0]); row.append(((E - 1.5 * (3 * f + t) + 2.25 * f) / G ** 2, (E - G * (same[0] + 2 * other[0]) - 1.5 * (t + G * same[0])) / G ** 2))
        print(f"  {L:7.0e}{d:5d} " + "".join(f"{a:22.2f}{b:8.2f}" for a, b in row)); assert row[0][1] < 0
    assert row[-1][0] < 0


# ---- two rows of two atoms ---------------------------------------------------------------------------------------------------------------
def rows(u, N=3):
    """three electrons with spin 1/2, hopping 1 along a row, repulsion 1 on an atom and u between the two atoms of a column: the lowest energy
    of all antisymmetric states, and the floor under Mueller's energy for equal charges on all orbitals"""
    orb = list(product(range(2), repeat=3)); I = np.eye(8)                       # column, row, spin
    h = np.array([[-float(a[0] != b[0] and a[1:] == b[1:]) for b in orb] for a in orb]); W = np.array([[(a[0] == b[0]) * (1. if a[1] == b[1] else u) for b in orb] for a in orb])
    p = np.indices((8,) * 3).reshape(3, -1); H = sum(np.kron(np.kron(*(h if i == k else I for i in (0, 1))), h if k == 2 else I) for k in range(3)) + np.diag(W[p[0], p[1]] + W[p[0], p[2]] + W[p[1], p[2]])
    D = np.zeros((512, 56))
    for j, t in enumerate(combinations(range(8), 3)):
        for q, sign in zip(permutations(t), (1, -1, -1, 1, 1, -1)): D[q[0] * 64 + q[1] * 8 + q[2], j] = sign / 6 ** .5
    r = np.full(8, N / 8); g = h + np.diag(W @ r); t = np.linalg.eigvalsh(np.kron(g, I) + np.kron(I, g) - np.diag(W.ravel()))[0]
    return np.linalg.eigvalsh(D.T @ H @ D)[0], N * t / 2 - r @ W @ r / 2


def two_rows(us=(1., .98, .95, .9)):
    print("\nthree electrons in two rows of two atoms\n     u   true energy   Mueller's energy at least")
    for u in us: e, f = rows(u); print(f"  {u:4.2f}{e:14.5f}{f:15.5f}"); assert e < f
    e, f = rows(1.); assert abs(e - 1 + 7 ** .5) < 1e-12 and abs(f - 1.5 + .75 * 17 ** .5) < 1e-12        # at u = 1 the floor is attained


def one_to_four():
    """The same model at u = 1 with N = 1..4 electrons, no two alike in row and spin: (N, true energy, Mueller's energy). The true energy is the lowest
    level of a matrix of size N + 1 (n electrons in the first column). Mueller's energy is the floor, attained for equal charges."""
    out = []
    for N in (1, 2, 3, 4):
        n = np.arange(N + 1); k = -np.sqrt(n[1:] * (N - n[:-1])); H = np.diag((n * (n - 1) + (N - n) * (N - n - 1)) / 2) + np.diag(k, 1) + np.diag(k, -1)
        out.append((N, np.linalg.eigvalsh(H)[0], N * N / 4 - N * (1 + 17 ** .5) / 4))
    return out


if __name__ == "__main__":
    limit()
    finite(across())
    two_rows()
    print("\nthe same model at u = 1\n  electrons   true energy   Mueller's energy   difference")
    for N, e, m in one_to_four(): print(f"  {N:6d}{e:16.5f}{m:17.5f}{m - e:15.5f}"); assert [m - e < -.03, abs(m - e) < 1e-12, m - e > .05, m - e > .12][N - 1]
    assert np.allclose(one_to_four()[2][1:], rows(1.))
