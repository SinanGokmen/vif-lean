"""A ten-electron ion lies below Mueller's energy (proof: notes/mueller.md).

Mueller's functional of 1984 was believed to give an energy below the true one for every atom and molecule. Take one nucleus of charge Z and
filled shells n = 1..m, that is 2, 10, 28, 60 electrons. In units of the ion the electrons repel with strength lam = 1/Z, and for Z -> infinity
    true energy - Hartree-Fock     ->  -sum_ijab <ij|ab> (2 <ij|ab> - <ij|ba>) / (e_a + e_b - e_i - e_j)      every pair of electrons
    Mueller's energy - Hartree-Fock ->  -sum_ab K_ab^2 / (e_a + e_b - 2 e_top),   K = exchange operator       one partner per electron
Both sums are computed here with hydrogen orbitals. For finite Z the second one is replaced by a floor that holds without perturbation theory.
    python mueller_atom.py
"""
from fractions import Fraction
from functools import lru_cache
from math import factorial as fac
import numpy as np
from scipy.interpolate import BSpline
from scipy.linalg import cholesky, eigh, solve_triangular

LITERATURE = -.4282, .601, -1.4      # correlation energy of ten-electron ions, a + b/Z + c/Z^2 (hartree): Whittingham and Burke 2005, from Davidson et al.
literature = lambda Z: LITERATURE[0] + LITERATURE[1] / Z + LITERATURE[2] / Z ** 2


# ---- angles ----------------------------------------------------------------------------------------------------------
@lru_cache(None)
def c(k, l, m):
    """reduced matrix element <l||C^k||m>"""
    J = l + k + m; h = J // 2
    if J % 2 or not abs(l - m) <= k <= l + m: return 0.
    q = fac(h) // (fac(h - l) * fac(h - k) * fac(h - m)); return (-1) ** (l + h) * float(Fraction((2 * l + 1) * (2 * m + 1) * fac(J - 2 * l) * fac(J - 2 * k) * fac(J - 2 * m) * q * q, fac(J + 1))) ** .5


@lru_cache(None)
def sixj(a, b, c, d, e, f):
    """Racah's formula, integer momenta"""
    T = (a, b, c), (a, e, f), (d, b, f), (d, e, c)
    if any(x + y < z or abs(x - y) > z for x, y, z in T): return 0.
    tri = np.prod([np.sqrt(fac(x + y - z) * fac(x - y + z) * fac(-x + y + z) / fac(x + y + z + 1)) for x, y, z in T]); q = a + b + d + e, b + c + e + f, a + c + d + f
    return tri * sum((-1) ** t * fac(t + 1) / (np.prod([float(fac(t - sum(x))) for x in T]) * np.prod([float(fac(y - t)) for y in q])) for t in range(max(map(sum, T)), min(q) + 1))


# ---- radial functions ------------------------------------------------------------------------------------------------------
class Radial:
    """B-splines in a box: orbitals of a nucleus of charge 1, repulsion integrals through the Poisson equation"""
    def __init__(s, L, R=60., n=60, deg=8, r0=.01):
        t = r0 * (np.exp(np.linspace(0, np.log(R / r0 + 1), n - deg + 1)) - 1); t[-1] = R; kn = np.r_[[0] * deg, t, [R] * deg]; q, w = np.polynomial.legendre.leggauss(deg + 6)
        s.r = np.concatenate([(a + b) / 2 + (b - a) / 2 * q for a, b in zip(t, t[1:])]); s.w = np.concatenate([(b - a) / 2 * w for a, b in zip(t, t[1:])]); s.L, s.R = L, R
        f = [BSpline(kn, y, deg) for y in np.eye(len(kn) - deg - 1)]; s.B, s.D, s.DD = (np.array([g.derivative(k)(s.r) if k else g(s.r) for g in f]) for k in range(3))
        ov = lambda x, y, p=0: (x * s.w / s.r ** p) @ y.T; i = slice(1, -1); s.S, s.kin, s.V1, s.V2 = ov(s.B, s.B)[i, i], ov(s.D, s.D), ov(s.B, s.B, 1)[i, i], ov(s.B, s.B, 2); s.chol = {}
        s.h = {l: (s.kin / 2 + l * (l + 1) / 2 * s.V2)[i, i] - s.V1 for l in range(L + 1)}; s.e, s.C = {}, {}
        for l in s.h: s.e[l], s.C[l] = eigh(s.h[l], s.S)

    def fit(s, k, x):
        """vectors X with R^k(x_i, x_j) = X_i . X_j for products x of two radial functions"""
        if k not in s.chol: A = s.kin + k * (k + 1) * s.V2; A[-1, -1] += k / s.R; s.chol[k] = cholesky(A[1:, 1:], lower=True)
        return np.sqrt(2 * k + 1) * solve_triangular(s.chol[k], (s.B[1:] * s.w / s.r) @ x.T, lower=True).T


# ---- high nuclear charge ------------------------------------------------------------------------------------------------------
def sums(m, L, s=None):
    """partial waves of the two sums for filled shells n = 1..m"""
    s = s or Radial(L, R={1: 40., 2: 60., 3: 130., 4: 220.}[m], n=90 if m == 2 else 60); occ = [(n, l) for n in range(1, m + 1) for l in range(n)]; no = lambda l: max(0, m - l); top = s.e[0][m - 1]
    wave = {l: s.C[l].T @ s.B[1:-1] for l in range(L + 1)}; ea = {l: s.e[l][no(l):] for l in wave}; eo = {o: s.e[o[1]][o[0] - 1 - o[1]] for o in occ}
    X = {(o, l, k): c(k, o[1], l) * s.fit(k, wave[o[1]][o[0] - 1 - o[1]] * wave[l][no(l):]) for o in occ for l in wave for k in range(abs(l - o[1]), l + o[1] + 1, 2)}
    K = {l: sum(x @ x.T for (o, a, k), x in X.items() if a == l) / (2 * l + 1) for l in wave}
    mueller = np.array([-(2 * l + 1) * np.sum(K[l] ** 2 / np.add.outer(ea[l] - top, ea[l] - top)) for l in wave]); true = np.zeros(L + 1)
    for a in wave:
        for b in range(a + 1):
            for i in occ:
                for j in occ:
                    ks = [k for k in range(2 * L) if (i, a, k) in X and (j, b, k) in X]; qs = [k for k in range(2 * L) if (j, a, k) in X and (i, b, k) in X]
                    if not ks: continue
                    d = np.add.outer(ea[a] - eo[i], ea[b] - eo[j]); u, v = {k: X[i, a, k] @ X[j, b, k].T for k in ks}, {k: X[j, a, k] @ X[i, b, k].T for k in qs}
                    true[a] -= (2 - (a == b)) * (sum(2 * np.sum(u[k] ** 2 / d) / (2 * k + 1) for k in ks) - sum((-1) ** (k + q) * sixj(i[1], a, k, j[1], b, q) * np.sum(u[k] * v[q] / d) for k in ks for q in qs))
    return true, mueller, s


def tail(x):
    """rest of a series of partial waves that falls like a power of l + 1/2"""
    l = len(x) - .5; p = np.log(x[-2] / x[-1]) / np.log(l / (l - 1)); return x[-1] * sum((l / (l + k)) ** p for k in range(1, 4000))


def error_bar(s, m=2):
    """How far Mueller's sum can lie below its value in the basis, without extrapolation. With A = h1 + h2 - 2 e_top, x the solution of A x = K in the
    basis and rest = K - A x, the error is <rest| 1/A |rest>. Below A there are two simple operators: the gap g, and because of
    -1/r + 1/(2 m^2) >= -m^2/(2 r^2) also (l(l+1) - m^2)/2 (1/r1^2 + 1/r2^2) >= (l(l+1) - m^2)/(r1 r2). Their mean is used up to l = L, the second one beyond."""
    r1, r2 = np.meshgrid(s.r, s.r, indexing="ij"); lo, hi = np.minimum(r1, r2), np.maximum(r1, r2); W = np.outer(s.w, s.w); no = lambda l: max(0, m - l); top = s.e[0][m - 1]
    P = {l: s.C[l][:, :no(l)].T @ s.B[1:-1] for l in range(m)}; rho = {l: P[l].T @ P[l] for l in P}; inside = beyond = 0.
    def kernel(l): return sum(c(k, l, q) ** 2 / (2 * l + 1) * rho[q] * (lo / hi) ** k / hi for q in rho for k in range(abs(l - q), l + q + 1, 2))
    for l in range(s.L + 1):
        K = kernel(l); Q = s.C[l][:, no(l):].T; f, ff = Q @ s.B[1:-1], Q @ s.DD[1:-1]; hf = -ff / 2 + (l * (l + 1) / 2 / s.r ** 2 - 1 / s.r) * f; e = s.e[l][no(l):] - top
        x = ((f * s.w) @ K @ (f * s.w).T) / np.add.outer(e, e); rest = K - (hf - top * f).T @ x @ f - f.T @ x @ (hf - top * f)
        for p in P.get(l, []): rest = rest - np.outer(p, (p * s.w) @ rest); rest = rest - np.outer(rest @ (p * s.w), p)
        g = 2 * min(e[0], .5 / m ** 2); inside += (2 * l + 1) * np.sum(W * rest ** 2 / (g if l < m else (g + (l * (l + 1) - m * m) / (r1 * r2)) / 2))
    more = [(2 * l + 1) / (l * (l + 1) - m * m) * np.sum(W * kernel(l) ** 2 * r1 * r2) for l in range(s.L + 1, 61)]
    return inside, sum(more) + 25 * more[-1]                     # the terms fall like 1/l^4: the rest is about 60/3 times the last one


# ---- finite nuclear charge -------------------------------------------------------------------------------------------------------
class Ion:
    """Hartree-Fock orbitals and a floor of Mueller's functional for the filled shells n = 1..m and the charge Z, for electron pairs up to l = L"""
    def __init__(s, Z, L=8, n=28, m=2, box=None):
        R = s.R = box or Radial(L); s.L, s.lam, s.M, s.no = L, 1 / Z, sum(k * k for k in range(1, m + 1)), [max(0, m - l) for l in range(L + 1)]; B = R.B[1:-1]; C, old = R.C, 0.
        for step in range(200):
            P = {l: C[l][:, :s.no[l]].T @ B for l in range(m)}; rho = sum((2 * l + 1) * (p ** 2).sum(0) for l, p in P.items())
            J = np.einsum("t,tab->ab", R.fit(0, rho[None])[0], s.pairs(0, B, B)); J, D = J, rho; K = {}
            for l in range(L + 1): K[l] = sum(c(k, l, q) ** 2 / (2 * l + 1) * (lambda x: x @ x.T)(R.fit(k, B * p)) for q in P for p in P[q] for k in range(abs(l - q), l + q + 1, 2))
            E = sum(2 * (2 * l + 1) * np.trace(C[l][:, :s.no[l]].T @ (R.h[l] + s.lam * (J - K[l] / 2)) @ C[l][:, :s.no[l]]) for l in P)
            if abs(E - old) < 1e-14: break
            old = E; C = {l: eigh(R.h[l] + s.lam * (2 * J - K[l]), R.S)[1] for l in K}
        turn = lambda A: np.array([(C[l].T @ A(l) @ C[l])[:n, :n] for l in range(L + 1)]); s.E = E; s.h, s.J, s.K = turn(lambda l: R.h[l]), turn(lambda l: J), turn(lambda l: K[l])
        s.D0 = sum((2 * l + 1) * np.trace(s.J[l][:s.no[l], :s.no[l]]) for l in P); f = [C[l].T[:n] @ B for l in range(L + 1)]
        s.X = {(l, q, k): s.pairs(k, f[l], f[q]) * abs(c(k, l, q)) / ((2 * l + 1) * (2 * q + 1)) ** .25 for l in range(L + 1) for q in range(l + 1) for k in range(l - q, l + q + 1, 2)}

    def pairs(s, k, f, g): return s.R.fit(k, (f[:, None] * g[None]).reshape(-1, len(s.R.r))).reshape(len(f), len(g), -1).transpose(2, 0, 1)

    def repel(s, x):
        """1/r12 acting on a function of two particles with total angular momentum 0"""
        out = np.zeros_like(x)
        for (l, q, k), X in s.X.items():
            out[l] += np.tensordot(X @ x[q], X, ((0, 2), (0, 2)))
            if l != q: out[q] += np.tensordot(X.transpose(0, 2, 1) @ x[l], X, ((0, 2), (0, 1)))
        return out

    def floor(s):
        """M t - 2 Tr B - 2 lam D0, with t the lowest level of (h + 2 lam v0 + B)_1 + (h + 2 lam v0 + B)_2 - lam / r12 and the penalty
        B = mu P - F P - lam P K P / 2 >= 0 on the occupied orbitals (P). Returned in hartree, relative to Hartree-Fock."""
        A = s.h + 2 * s.lam * s.J; G = [(A[l] - s.lam * s.K[l] / 2)[:o, :o] for l, o in enumerate(s.no) if o]; mu = max(np.linalg.eigvalsh(g)[-1] for g in G); x = np.zeros_like(A); trace = 0.
        for l, g in enumerate(G): o = len(g); A[l, :o, :o] += mu * np.eye(o) - g; trace += (2 * l + 1) * (mu * o - np.trace(g)); x[l, range(o), range(o)] = np.sqrt(2 * l + 1)
        diag = np.array([np.add.outer(np.diag(a), np.diag(a)) for a in A]); V, W = [], []
        for step in range(60):                           # Davidson's method
            for v in V + V: x = x - np.sum(v * x) * v
            x /= np.linalg.norm(x); V.append(x); W.append(A @ x + x @ A - s.lam * s.repel(x)); w, u = np.linalg.eigh([[np.sum(a * b) for b in W] for a in V])
            z, y = (sum(a * b for a, b in zip(u[:, 0], q)) for q in (V, W)); res = y - w[0] * z
            if np.linalg.norm(res) < 1e-12: break
            x = -res / np.maximum(diag - w[0], 1e-3)
        s.x = z / np.linalg.norm(z); return (s.M * w[0] - 2 * trace - 2 * s.lam * s.D0 - s.E) / s.lam ** 2


def helium():
    """One atom with two electrons. The state found by floor() is a trial matrix for Mueller's functional, so its energy lies above the minimum."""
    s = Ion(2, 8, m=1); s.floor(); x = s.x; g = x @ x.transpose(0, 2, 1); v = sum(np.tensordot(s.X[l, l, 0], g[l], 2) for l in range(s.L + 1))
    e = (2 * np.sum(s.h * g) + 2 * s.lam * v @ v - s.lam * np.sum(x * s.repel(x))) / s.lam ** 2
    print(f"helium: Mueller's energy <= {e:.4f}, true energy -2.9037 hartree\n"); assert e < -2.9037 - .01
    return e, s.E / s.lam ** 2           # and Hartree-Fock


def high_charge(L=(10, 12, 13, 13)):
    print("filled shells around one nucleus, Z -> infinity, correlation energies in hartree")
    print("  electrons    true energy     Mueller     true - Mueller"); out = {}
    for m, top in enumerate(L, 1):
        true, mueller, s = sums(m, top); a, b = true.sum() + tail(true), mueller.sum() + tail(mueller); N = 2 * sum(k * k for k in range(1, m + 1)); out[N] = a, b
        print(f"  {N:6d}{a:16.4f}{b:13.4f}{a - b:15.4f}"); assert abs(a - b) < 1e-9 if m == 1 else a - b < -.015
        if m == 1: assert abs(a + .046663) < 2e-5              # helium-like ions, known
        if m == 2:
            assert abs(a - LITERATURE[0]) < 1e-3; inside, beyond = error_bar(s); high, low = true.sum(), mueller.sum() - inside - beyond
            print(f"         without extrapolation: true <= {high:.4f} (variational), Mueller >= {mueller.sum():.4f} - {inside:.4f} - {beyond:.4f} = {low:.4f}"); assert high < low - .01
    return out


def along_Z(Zs=(20, 30, 40, 50, 60, 80, 100, 200, 400), L=8):
    """correlation energies of ten-electron ions; the floor in partial waves up to L is continued with the high-Z tail"""
    a = sums(2, 12)[1]; rest = a[L + 1:].sum() + tail(a); box = Radial(L); out = np.array([(Z, literature(Z), Ion(Z, L, box=box).floor() + rest) for Z in Zs])
    print("\nten electrons, nuclear charge Z, correlation energies in hartree\n       Z     true energy     floor of Mueller's energy")
    for Z, e, f in out: print(f"  {Z:6.0f}{e:14.4f}{f:20.4f}   {'below' if e < f else ''}"); assert Z < 60 or e < f - .001
    return out


if __name__ == "__main__":
    helium()
    high_charge()
    along_Z()
