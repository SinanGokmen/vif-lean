"""The sign behind the ten-electron counterexample, proved with exact fractions (text: notes/mueller.md).

For ten electrons around one nucleus and Z -> infinity the true energy lies S_T and Mueller's energy at most S_M below Hartree-Fock, where
    S_T = sum_ijab <ij|ab> (2 <ij|ab> - <ij|ba>) / (e_a + e_b - e_i - e_j),     S_M = <K| 1/A |K>,   K = Q k Q,   A = h1 + h2 - 2 e_2
(k: exchange operator of the shells 1s 2s 2p, Q: projection on the other orbitals). This program proves S_T > S_M. With hydrogen orbitals and trial
functions r^p exp(-a r) every integral is a fraction. Floating point numbers only suggest the trial functions, whatever they are the bounds hold:
    S_T >= 2 <t|v> - <t|D|t>                                                              for every t           (Hylleraas)
    S_M  = 2 <x|K> - <x|A|x> + <K - A x| 1/A |K - A x>                                    for every x in Q x Q
In the last term A >= 5/36 on Q x Q (l = 0, 1), and A >= ((l + 1/2)^2 - 4) / (r1 r2) for l >= 2, from Hardy's inequality and
-1/r + 1/8 >= -2/r^2. Partial waves beyond the last one: x = 0.
    python mueller_proof.py
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial as fac, isqrt
import numpy as np
from scipy.linalg import eigh

HALF = F(1, 2)
# occupied orbitals: l, energy, square of the norm factor, {(power of r, exponent): coefficient}
OCC = {"1s": (0, F(-1, 2), F(4), {(1, F(1)): F(1)}), "2s": (0, F(-1, 8), HALF, {(1, HALF): F(1), (2, HALF): F(-1, 2)}), "2p": (1, F(-1, 8), F(1, 24), {(2, HALF): F(1)})}
dot = lambda A, B: (A * B).sum()
rational = np.vectorize(lambda x: F(float(x)), otypes=[object])      # exactly the value of the floating point number
real = lambda A: np.array(A, dtype=float)


# ---- integrals ----------------------------------------------------------------------------------------------------------
@lru_cache(None)
def inner(m, n, a, b):
    """integral of r1^m r2^n exp(-a r1 - b r2) over r1 < r2, for n >= 0"""
    e = F(fac(m + n)) / (a + b) ** (m + n + 1)
    return (F(fac(n)) / b ** (n + 1) - e) / a if m == 0 else (m * inner(m - 1, n, a, b) - e) / a


@lru_cache(None)
def slater(p, a, q, b, k):
    """integral of r1^p exp(-a r1) r2^q exp(-b r2) r<^k / r>^(k+1)"""
    return inner(p + k, q - k - 1, a, b) + inner(q + k, p - k - 1, b, a)


@lru_cache(None)
def edge(m, n, c):
    """lower and upper bound of the integral of r1^m r2^n exp(-c (r1 + r2)) over r1 < r2, also for n < 0 (a series of positive terms)"""
    P = m + n + 2; term, total = F(1, (m + 1) * 2 ** P), F(0)
    for s in range(110): total += term; ratio = F(P + s, 2 * (m + s + 2)); term *= ratio
    f = F(fac(P - 1)) / c ** P; return f * total, f * (total + term / (1 - max(ratio, HALF)))


def overlap(P, Q, w=0): return np.array([[F(fac(p + q + w)) / (a + b) ** (p + q + w + 1) for q, b in Q] for p, a in P], dtype=object)


@lru_cache(None)
def threej2(l, k, m):
    """square of the 3j symbol (l k m; 0 0 0)"""
    J = l + k + m; h = J // 2
    if J % 2 or not abs(l - m) <= k <= l + m: return F(0)
    return F(fac(J - 2 * l) * fac(J - 2 * k) * fac(J - 2 * m), fac(J + 1)) * F(fac(h), fac(h - l) * fac(h - k) * fac(h - m)) ** 2


@lru_cache(None)
def recoupling(i, a, k, j, b, q):
    """(-1)^(k+q) <i|C^k|a> <j|C^k|b> <j|C^q|a> <i|C^q|b> {i a k; j b q}, a fraction"""
    T = (i, a, k), (i, b, q), (j, a, q), (j, b, k)
    if any(x + y < z or abs(x - y) > z for x, y, z in T): return F(0)
    top = i + a + j + b, a + k + b + q, i + k + j + q
    s = sum(F((-1) ** t * fac(t + 1)) / (np.prod([fac(t - sum(x)) for x in T], dtype=object) * np.prod([fac(y - t) for y in top], dtype=object)) for t in range(max(map(sum, T)), min(top) + 1))
    sq = s * s * ((2 * i + 1) * (2 * a + 1) * (2 * j + 1) * (2 * b + 1)) ** 2
    for x, y, z in T: sq *= F(fac(x + y - z) * fac(x - y + z) * fac(-x + y + z), fac(x + y + z + 1)) * threej2(x, z, y)
    r = F(isqrt(sq.numerator), isqrt(sq.denominator)); assert r * r == sq
    sign = (-1) ** (k + q) * (1 if s > 0 else -1)                   # signs of the four 3j symbols and of the four phases (-1)^l
    for x, y, z in T: sign *= (-1) ** ((x + y + z) // 2)
    return sign * (-1) ** (2 * (i + j)) * r


# ---- trial functions of one electron, orthogonal to the occupied orbitals --------------------------------------------------------
class Wave:
    """n Laguerre functions r^(l+1) exp(-a r) L_i(2 a r) without their occupied part, and h applied to them, as rows over the functions r^p exp(-a r)"""
    def __init__(s, l, n, a):
        s.l, s.occ = l, [o for o in OCC if OCC[o][0] == l]; s.P = [(p, a) for p in range(l, l + n + 1)] + [q for o in s.occ for q in OCC[o][3]]; N = len(s.P)
        s.G = overlap(s.P, s.P); s.f = np.full((n, N), F(0), dtype=object); hf = s.f.copy()
        for i in range(n):
            for j in range(i + 1):
                p = l + 1 + j; x = F((-1) ** j * comb(i + 2 * l + 2, i - j), fac(j)) * (2 * a) ** j; s.f[i, p - l] += x
                for d, y in ((2, F(l * (l + 1) - p * (p - 1), 2)), (1, a * p - 1), (0, -a * a / 2)):
                    if y: hf[i, p - d - l] += x * y
        s.u = np.array([[OCC[o][3].get(q, F(0)) if m > n else F(0) for m, q in enumerate(s.P)] for o in s.occ], dtype=object).reshape(len(s.occ), N)
        norm = np.array([OCC[o][2] for o in s.occ], dtype=object); eo = np.array([OCC[o][1] for o in s.occ], dtype=object); s.norm = norm
        if s.occ: c = (s.f @ s.G @ s.u.T) * norm; s.z, s.hz = s.f - c @ s.u, hf - (c * eo) @ s.u
        else: s.z, s.hz = s.f, hf
        s.S = s.z @ s.G @ s.z.T; s.T = s.z @ s.G @ s.hz.T; d = 1 / np.sqrt(real(np.diag(s.S))); w, v = np.linalg.eigh(real(s.S) * np.outer(d, d)); v = v[:, w > 1e-9] / np.sqrt(w[w > 1e-9])
        s.e, c = np.linalg.eigh(v.T @ (real(s.T) * np.outer(d, d)) @ v); s.C = d[:, None] * (v @ c)

    def coulomb(s, t, i, j, k, w=0):
        """matrix of r<^k / r>^(k+1) between occupied orbital i times functions of s (times r^w) and occupied orbital j times functions of t"""
        return np.array([[sum(x * y * slater(p + q + w, a + b, P + Q + w, A + B, k) for (q, b), x in OCC[i][3].items() for (Q, B), y in OCC[j][3].items()) for P, A in t.P] for p, a in s.P], dtype=object)


# ---- the true energy, from below in absolute value ---------------------------------------------------------------------------------
def true_sum(L=8, n=10, a=F(3, 2)):
    W = [Wave(l, n, a) for l in range(L + 1)]; total = F(0)
    for la in range(L + 1):
        for lb in range(la + 1):
            A, B = W[la], W[lb]; v, t = {}, {}
            for i in OCC:
                for j in OCC:
                    if la == lb and (j, i, 0) in t or (OCC[i][0] + OCC[j][0] + la + lb) % 2: continue
                    for k in range(max(abs(la - OCC[i][0]), abs(lb - OCC[j][0])), min(la + OCC[i][0], lb + OCC[j][0]) + 1):
                        if (k + la + OCC[i][0]) % 2: continue
                        v[i, j, k] = A.z @ A.coulomb(B, i, j, k) @ B.z.T; x = A.C.T @ real(v[i, j, k]) @ B.C / np.add.outer(A.e - float(OCC[i][1]), B.e - float(OCC[j][1])); t[i, j, k] = rational(A.C @ x @ B.C.T)
                        if la == lb: v[j, i, k] = v[i, j, k].T; t[j, i, k] = t[i, j, k].T if i != j else (t[i, j, k] + t[i, j, k].T) / 2
            up = {key: A.T @ x @ B.S + A.S @ x @ B.T - (OCC[key[0]][1] + OCC[key[1]][1]) * (A.S @ x @ B.S) for key, x in t.items()}      # D t
            for (i, j, k), x in t.items():
                li, lj = OCC[i][0], OCC[j][0]; w = OCC[i][2] * OCC[j][2] * (1 if la == lb else 2)
                total += w * 2 * (2 * li + 1) * (2 * la + 1) * (2 * lj + 1) * (2 * lb + 1) * threej2(li, k, la) * threej2(lj, k, lb) / (2 * k + 1) * (2 * dot(x, v[i, j, k]) - dot(x, up[i, j, k]))
                for (i2, j2, q) in t:
                    if (i2, j2) == (j, i): total -= w * recoupling(li, la, k, lj, lb, q) * (2 * dot(x, v[j, i, q]) - dot(x, up[j, i, q]))
    return total


# ---- Mueller's energy, from above in absolute value ------------------------------------------------------------------------------------
def kernel(l): return [(o, k, (2 * OCC[o][0] + 1) * threej2(l, k, OCC[o][0]) * OCC[o][2]) for o in OCC for k in range(abs(l - OCC[o][0]), l + OCC[o][0] + 1, 2)]


def square(l, w):
    """upper bound of the integral of K_l^2 (r1 r2)^w"""
    total = F(0); K = [(k, c, [(p + q, a, x * y) for (p, a), x in OCC[o][3].items() for (q, b), y in OCC[o][3].items()], o) for o, k, c in kernel(l)]
    for k, c, _, o in K:
        for q, d, _, u in K:
            for (p1, a1), x1 in OCC[o][3].items():
                for (p2, a2), x2 in OCC[u][3].items():
                    for (q1, _), y1 in OCC[o][3].items():
                        for (q2, _), y2 in OCC[u][3].items():
                            x = 2 * c * d * x1 * x2 * y1 * y2; lo, up = edge(p1 + p2 + k + q + w, q1 + q2 - k - q - 2 + w, a1 + a2); total += x * (up if x > 0 else lo)
    return total


def mueller_wave(l, n, a=F(2)):
    """upper bound of (2 l + 1) <K_l| 1/A |K_l>"""
    s = Wave(l, n, a); K = lambda w: sum(c * s.coulomb(s, o, o, k, w) for o, k, c in kernel(l)); K0 = K(0); k = s.z @ K0 @ s.z.T; x = s.C.T @ real(k) @ s.C / np.add.outer(s.e + .125, s.e + .125)
    x = rational(s.C @ x @ s.C.T); x = (x + x.T) / 2; value = 2 * dot(x, k) - 2 * dot(x, s.T @ x @ s.S) - dot(x, s.S @ x @ s.S) / 4; y = s.hz.T @ x @ s.z; y = y + y.T + s.z.T @ x @ s.z / 4
    w = 0 if l < 2 else 1; G = overlap(s.P, s.P, w); rest = square(l, w) - 2 * dot(y, K(1) if w else K0) + dot(y, G @ y @ G)
    if l < 2:                                              # only the part of K orthogonal to the occupied orbitals counts
        b = np.concatenate([s.f, s.u]); g = b @ s.G @ b.T; d = 1 / np.sqrt(real(np.diag(g))); m = s.u @ K0
        for i, c in enumerate(s.norm):
            r = b @ m[i]; c0 = rational(d * np.linalg.lstsq(real(g) * np.outer(d, d), real(r) * d, rcond=1e-11)[0]); rest -= 2 * c * (2 * c0 @ r - c0 @ g @ c0)
            for j, c2 in enumerate(s.norm): rest += c * c2 * (m[i] @ s.u[j]) ** 2
    assert rest >= 0; return (2 * l + 1) * (value + rest * (F(36, 5) if l < 2 else 1 / (F(2 * l + 1, 2) ** 2 - 4))), (2 * l + 1) * value


def mueller_sum(L=8, n=(30, 30, 24, 20, 18, 16, 14, 14, 14), last=60):
    waves = [mueller_wave(l, n[l]) for l in range(L + 1)]; tail = sum((2 * l + 1) * square(l, 1) / (F(2 * l + 1, 2) ** 2 - 4) for l in range(L + 1, last + 1))
    # beyond: |K_l| <= R(r1, r2) r<^(l-1) / r>^l / (2 l - 1), R^2 <= R(r1) R(r2), R(r) = u_1s^2 + u_2s^2 + 3 u_2p^2 <= 1.35, integral of r R = 22.5
    return sum(w[0] for w in waves), sum(w[1] for w in waves), tail, F(135, 100) * F(45, 2) / (3 * (last - 2) ** 3)


if __name__ == "__main__":
    T = true_sum(); M, value, tail, rest = mueller_sum(); up = M + tail + rest; show = lambda x: f"{float(x):.5f}"
    print(f"S_T >= {show(T)}\nS_M <= {show(value)} (trial functions, l <= 8) + {show(M - value)} (their error) + {show(tail)} (8 < l <= 60) + {show(rest)} (l > 60) = {show(up)}")
    print(f"S_T - S_M >= {show(T - up)} hartree, a fraction with {len(str((T - up).denominator))} digits in the denominator"); assert T - up > F(1, 100)
