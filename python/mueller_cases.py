"""Where Mueller's energy is too high, and where it is not (text: notes/mueller.md).

1. M equal nuclei of charge Z on the corners of a regular polygon with the side r / Z, two electrons for each. For Z -> infinity, in hartree,
       true energy - Mueller's energy -> sum_ab K_ab^2 / (e_a + e_b - 2 e_M) - sum_ijab <ij|ab> (2 <ij|ab> - <ij|ba>) / (e_a + e_b - e_i - e_j)
   with the orbitals i, j = 1..M of one electron in the field of all nuclei. For large r this is the attraction of London between closed shells,
   -4 C6 / R^6 - 4 C8 / R^8 for every pair of nuclei (C6, C8: two hydrogen atoms). Mueller's functional does not contain it.
2. Two stretched pairs of nuclei (bond a / Z, distance r / Z). The difference grows without limit when the bonds are stretched, about -2 V^2 / d with the
   splitting d of the two levels of one pair and V = (1/r - 1/sqrt(r^2 + a^2)) / 2. One more nucleus far away with one electron costs 0.0233 hartree,
   so five electrons are enough as well. For four electrons also to all orders: full configuration interaction against the floor of the proof.
3. One nucleus with 3 to 28 electrons. Between the filled shells the order is the expected one, and the difference grows like Z.
4. Two tests in models with a few orbitals and a random positive repulsion: the theorem behind point 1, and the step to one more nucleus far away.
    pip install pyscf
    python mueller_cases.py
"""
import sys
from fractions import Fraction as F
from math import comb, factorial as fac
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
from scipy.special import lpmv
from mueller_proof import slater
try:
    from pyscf import ao2mo, fci, gto
except ImportError:
    sys.exit("this program needs PySCF: pip install pyscf")

C6, C8 = 6.499027, 124.3991                      # two hydrogen atoms (hartree bohr^6, hartree bohr^8)


def orbitals(places, basis):
    """levels of one electron in the field of nuclei of charge 1, and a function for the integrals (pq|rs)"""
    mol = gto.M(atom=[["H", p] for p in places], unit="Bohr", basis=basis, spin=len(places) % 2, verbose=0)
    w, u = np.linalg.eigh(mol.intor("int1e_ovlp")); X = u[:, w > 1e-7] / np.sqrt(w[w > 1e-7])
    e, c = np.linalg.eigh(X.T @ (mol.intor("int1e_kin") + mol.intor("int1e_nuc")) @ X); C = X @ c
    return e, lambda *sets: ao2mo.general(mol, [C[:, s] for s in sets], compact=False).reshape([C[:, s].shape[1] for s in sets])


# ---- equal nuclei on a regular polygon, high nuclear charge -----------------------------------------------------------------
def polygon(M, r):
    R = r / (2 * np.sin(np.pi / M)); return [(R * np.cos(2 * np.pi * k / M), R * np.sin(2 * np.pi * k / M), 0.) for k in range(M)]


def second_order(places, basis, M=None):
    """the two sums S_M and S_T for the first M levels (default: one for each nucleus), two electrons in each, and the gap to the next level"""
    e, I = orbitals(places, basis); M = M or len(places); o, v = slice(0, M), slice(M, None); ei, ea = e[:M], e[M:]; g = I(v, o, v, o); K = np.einsum("aibi->ab", g)
    pairs = g * (2 * g - g.transpose(0, 3, 2, 1)) / (ea[:, None, None, None] + ea[None, None, :, None] - ei[None, :, None, None] - ei[None, None, None, :])
    return np.sum(K ** 2 / np.add.outer(ea - ei[-1], ea - ei[-1])), pairs.sum(), ea[0] - ei[-1]


def difference(places, basis, M=None): m, t, _ = second_order(places, basis, M); return m - t   # true energy minus Mueller's energy for Z -> infinity


def london(places): R = [np.linalg.norm(np.subtract(p, q)) for i, p in enumerate(places) for q in places[:i]]; return sum(-4 * C6 / x ** 6 - 4 * C8 / x ** 8 for x in R)


def two_ions(Rs=(10, 12, 14, 16, 18, 20, 24, 30), bases=("aug-cc-pvtz", "aug-cc-pvqz")):
    print("two nuclei, four electrons, Z -> infinity: true energy - Mueller's energy in hartree (ratio to London's attraction)")
    print("     r " + "".join(f"{b:>30s}" for b in bases))
    for r in Rs:
        P = polygon(2, r); d = [difference(P, b) for b in bases]; print(f"  {r:4d} " + "".join(f"{x:18.3e}  ({x / london(P):6.3f})  " for x in d)); assert r < 12 or max(d) < 0
    assert abs(d[-1] / london(P) - 1) < .005


def polygons(Ms=(3, 4, 5), Rs=(16, 20, 24), basis="aug-cc-pvtz"):
    print(f"\nregular polygons, two electrons for each nucleus, {basis}\n  electrons" + "".join(f"{'r = ' + str(r):>25s}" for r in Rs))
    for M in Ms:
        d = [(difference(polygon(M, r), basis), london(polygon(M, r))) for r in Rs]; print(f"  {2 * M:6d}   " + "".join(f"{x:15.3e}  ({x / y:.3f})" for x, y in d)); assert max(x for x, _ in d) < 0 and abs(d[-1][0] / d[-1][1] - 1) < .01


# ---- two stretched pairs of nuclei ----------------------------------------------------------------------------------------------
def pairs_of_nuclei(a, r): return [(x, 0., h) for x in (0., r) for h in (-a / 2, a / 2)]


def stretched(cases=((8, 20), (10, 24), (12, 28), (14, 32), (16, 36)), basis="aug-cc-pvqz"):
    extra = second_order([(0., 0., 0.)], basis)[0] / 2; print(f"\ntwo stretched pairs of nuclei side by side, Z -> infinity, {basis}: true energy - Mueller's energy in hartree\n   bond  distance  4 electrons   -2 V^2/d   5 electrons (one more nucleus far away, {extra:+.4f})")
    for a, r in cases:
        m, t, gap = second_order(pairs_of_nuclei(a, r), basis, 2); V = (1 / r - 1 / np.hypot(r, a)) / 2; print(f"  {a:5d}{r:10d}{m - t:13.4f}{-2 * V * V / gap:11.4f}{m - t + extra:14.4f}"); assert m < t and (a < 12 or m - t + extra < 0)
    assert abs((m - t) / (-2 * V * V / gap) - 1) < .02


class Tight(fci.direct_spin1.FCISolver): conv_tol, conv_tol_residual, lindep, max_cycle, max_space = 1e-15, 1e-12, 1e-20, 600, 40     # the gap is 1e-4, so the residual must be tiny


def four_electrons(a=12, r=28, Zs=(30000, 100000), basis="aug-cc-pvdz"):
    P = pairs_of_nuclei(a, r); e, I = orbitals(P, basis); s = slice(None); g = I(s, s, s, s); mid = e[:2].mean(); m, t, _ = second_order(P, basis, 2)
    print(f"\nthe same for finite Z, bond {a}, distance {r}, {basis}: full configuration interaction against the floor of the proof (limit {m - t:+.4f})")
    for Z in Zs:
        low = step_four(e - mid, g, 1 / Z, 2)[1]; E, c = Tight().kernel(np.diag(e - mid), g / Z, len(e), (2, 2)); s = Tight(); E = np.vdot(c, s.contract_2e(s.absorb_h1e(np.diag(e - mid), g / Z, len(e), (2, 2), .5), c, len(e), (2, 2))) / np.vdot(c, c)
        print(f"  Z = {Z}: true - Mueller <= {(E - low) * Z * Z:+.4f} hartree"); assert E < low


# ---- one nucleus, partly filled shells --------------------------------------------------------------------------------------------
def radial(n, l):
    """r times the radial function of hydrogen, {(power of r, exponent): coefficient}"""
    a = F(1, n); u = {(l + 1 + j, a): F((-1) ** j * comb(n + l, n - l - 1 - j), fac(j)) * (2 * a) ** j for j in range(n - l)}
    norm = sum(x * y * F(fac(p + q)) / (2 * a) ** (p + q + 1) for (p, _), x in u.items() for (q, _), y in u.items()); return {k: float(x) / float(norm) ** .5 for k, x in u.items()}


def repulsion(orbs, L=4):
    """(ab|cd) for hydrogen orbitals (n, l, m) with real spherical harmonics"""
    x, w = np.polynomial.legendre.leggauss(14); f = np.pi * np.arange(28) / 14; x, f = np.meshgrid(x, f, indexing="ij"); w = np.outer(w, np.full(28, np.pi / 14)); u = {(n, l): radial(n, l) for n, l, _ in orbs}; R = {}
    Y = {(l, m): np.sqrt((2 * l + 1) / (2 * np.pi * (1 + (m == 0))) * fac(l - abs(m)) / fac(l + abs(m))) * lpmv(abs(m), l, x) * (np.cos(m * f) if m >= 0 else np.sin(-m * f)) for l in range(L + 1) for m in range(-l, l + 1)}
    def R_k(k, *s):
        key = (k, *sorted([tuple(sorted(s[:2])), tuple(sorted(s[2:]))]))
        if key not in R: one, two = ([(p + q, i + j, c * d) for (p, i), c in u[x].items() for (q, j), d in u[y].items()] for x, y in (s[:2], s[2:])); R[key] = sum(c * d * float(slater(p, i, q, j, k)) for p, i, c in one for q, j, d in two)
        return R[key]
    G = np.array([[[[(w * Y[a[1:]] * Y[b[1:]] * Y[k, q]).sum() if abs(q) <= k else 0. for q in range(-L, L + 1)] for k in range(L + 1)] for b in orbs] for a in orbs]); g = np.zeros((len(orbs),) * 4)
    for k in range(L + 1):
        A = 4 * np.pi / (2 * k + 1) * np.einsum("abq,cdq->abcd", G[:, :, k], G[:, :, k])
        for i in np.argwhere(abs(A) > 1e-12): g[tuple(i)] += A[tuple(i)] * R_k(k, *(orbs[j][:2] for j in i))
    return g


def one_nucleus(n):
    """first order in 1/Z for a partly filled shell n: the true energy is a full diagonalisation inside the shell. Mueller's functional is convex, so
    its minimum has the symmetry of the ion, one occupation number for each l"""
    shell = lambda n: [(n, l, m) for l in range(n) for m in range(-l, l + 1)]; core = [o for k in range(1, n) for o in shell(k)]; orbs = core + shell(n); c, M = len(core), n * n
    g = repulsion(orbs); v = slice(c, None); J, K = np.einsum("iijj->ij", g), np.einsum("ijji->ij", g); field = 2 * np.einsum("ijkk->ij", g[v, v, :c, :c]) - np.einsum("ikkj->ij", g[v, :c, :c, v])
    zero = (2 * J - K)[:c, :c].sum(); l = np.array([o[1] for o in orbs[c:]]); deg = 2. * (2 * np.arange(n) + 1); out = []
    def value(x): p = np.r_[np.ones(c), x[l]]; return 2 * p @ J @ p - np.sqrt(p) @ K @ np.sqrt(p) - zero
    for N in range(1, 2 * M + 1):
        true = min(fci.direct_spin1.kernel(field, g[v, v, v, v], M, ((N + s) // 2, (N - s) // 2), conv_tol=1e-11)[0] for s in range(N % 2, min(N, 2 * M - N) + 1, 2)); start = np.clip(N / 2 / M + .1 * np.random.default_rng(0).normal(size=(6, n)), 1e-3, .999)
        fits = [minimize(value, x, bounds=[(1e-14, 1)] * n, constraints=dict(type="eq", fun=lambda y: deg @ y - N), method="SLSQP", options=dict(ftol=1e-14, maxiter=500)) for x in start]
        out.append((2 * c + N, true, min(r.fun for r in fits if abs(deg @ r.x - N) < 1e-8)))
    return out


def shells():
    print("\none nucleus: repulsion energy of the outer shell to first order, in hartree times Z\n  electrons      true     Mueller   true - Mueller")
    for n in (2, 3):
        rows = one_nucleus(n)
        for N, a, b in rows: print(f"  {N:6d}{a:13.5f}{b:11.5f}{a - b:14.5f}"); assert a - b > .02 or N == rows[-1][0] and abs(a - b) < 1e-9
        if n == 2: assert abs(rows[0][1] - (34 / 81 - 16 / 729)) < 1e-9          # 1s2 2s


# ---- the theorem in small random models ------------------------------------------------------------------------------------------
def step_four(e, g, lam, M, price=False):
    """Hartree-Fock energy, and the floor of the proof: lowest level of two particles that attract each other, with the penalty B = mu P - F P - lam P k P / 2
    (price=True: also mu)"""
    n = len(e); P = np.diag((np.arange(n) < M) * 1.)
    for _ in range(200): J, K = np.einsum("pqrs,rs->pq", g, P), np.einsum("prsq,rs->pq", g, P); C = np.linalg.eigh(np.diag(e) + lam * (2 * J - K))[1][:, :M]; P = C @ C.T
    G = C.T @ (np.diag(e) + lam * (2 * J - K / 2)) @ C; mu = np.linalg.eigvalsh(G)[-1]; one = np.eye(n); A = np.diag(e) + 2 * lam * J + C @ (mu * np.eye(M) - G) @ C.T
    t = np.linalg.eigvalsh(np.kron(A, one) + np.kron(one, A) - lam * g.transpose(0, 2, 1, 3).reshape(n * n, n * n))[0]
    return (2 * np.sum(e * np.diag(P)) + lam * np.sum((2 * J - K) * P), M * t - 2 * (mu * M - np.trace(G)) - 2 * lam * np.sum(J * P)) + (mu,) * price


def random_models(cases=((1, 3), (1, 4), (2, 4), (2, 5), (3, 5), (3, 6)), lams=(.004, .002), seed=1):
    print("\nrandom models, M filled orbitals of n, energies beyond Hartree-Fock / lam^2 for lam -> 0\n   M  n     full CI        -S_T       floor        -S_M"); rng = np.random.default_rng(seed)
    for M, n in cases:
        e = np.sort(rng.uniform(0, 3, n)); e[M:] += .7; a = rng.normal(size=(4, n, n)) / 4; a = a + a.transpose(0, 2, 1); g = np.einsum("kpq,krs->pqrs", a, a); x = []
        for lam in lams: E, low = step_four(e, g, lam, M); x.append([(fci.direct_spin1.kernel(np.diag(e), lam * g, n, (M, M), conv_tol=1e-14)[0] - E) / lam ** 2, (low - E) / lam ** 2])
        o, v = slice(0, M), slice(M, None); u = g[v, o, v, o]; K = np.einsum("aibi->ab", u); d = e[v, None, None, None] + e[None, None, v, None] - e[None, o, None, None] - e[None, None, None, o]
        T, S = np.sum(u * (2 * u - u.transpose(0, 3, 2, 1)) / d), np.sum(K ** 2 / np.add.outer(e[v] - e[M - 1], e[v] - e[M - 1])); full_, low = 2 * np.array(x[1]) - x[0]
        print(f"  {M:2d} {n:2d}{full_:12.5f}{-T:12.5f}{low:12.5f}{-S:12.5f}"); assert abs(full_ + T) < .01 * T and abs(low + S) < .01 * S


def smallest(systems, N, lam, tries=6):
    """minimum of Mueller's functional for N electrons on systems that do not touch: occupation numbers sin^2 and rotated orbitals, both spins alike"""
    n = [len(e) for e, _, _ in systems]; rng = np.random.default_rng(0)
    def parts(x):
        for (e, g, _), k in zip(systems, n): f, y, x = np.sin(x[:k]), x[k:k * (k + 1) // 2], x[k * (k + 1) // 2:]; A = np.zeros((k, k)); A[np.tril_indices(k, -1)] = y; yield e, g, f, expm(A - A.T)
    def energy(x):
        E = 0
        for e, g, f, U in parts(x): G, S = U * f ** 2 @ U.T, U * f @ U.T; E += 2 * e @ np.diag(G) + lam * (2 * np.einsum("pq,pqrs,rs", G, g, G) - np.einsum("pr,pqrs,qs", S, g, S))
        return E
    start = lambda: np.concatenate([np.r_[np.arcsin(np.sqrt(f)), np.zeros(k * (k - 1) // 2)] + .03 * rng.normal(size=k * (k + 1) // 2) for (_, _, f), k in zip(systems, n)])
    fits = [minimize(energy, start(), constraints=dict(type="eq", fun=lambda x: 2 * sum(f @ f for _, _, f, _ in parts(x)) - N), method="SLSQP", options=dict(ftol=1e-16, maxiter=2000)) for _ in range(tries)]
    return min(r.fun for r in fits if abs(2 * sum(f @ f for _, _, f, _ in parts(r.x)) - N) < 1e-9)


def far_apart(lams=(.02, .01, .005), seed=3):
    """a filled shell with four electrons and, far away, one electron on another system. If both ask the same price for an electron, Mueller's energy is the sum of the two floors"""
    print("\na filled shell and one electron far away, random models: (Mueller's minimum - sum of the two floors) / lam^2"); rng = np.random.default_rng(seed); M = 2
    def model(n, M, gap): e = np.sort(rng.uniform(0, 2, n)); e[M:] += gap; a = rng.normal(size=(4, n, n)) / 3; a = a + a.transpose(0, 2, 1); return e - e[M - 1], np.einsum("kpq,krs->pqrs", a, a)
    (eA, gA), (eB, gB) = model(4, M, .7), model(3, 1, .9); one = np.eye(3); out = []
    for lam in lams:
        _, low, mu = step_four(eA, gA, lam, M, price=True); A = np.diag(eB) + lam * gB[:, :, 0, 0]; t = np.linalg.eigvalsh(np.kron(A, one) + np.kron(one, A) - lam * gB.transpose(0, 2, 1, 3).reshape(9, 9))[0]
        E = smallest([(eA, gA, np.r_[.99, .99, .01, .01]), (eB + mu - t / 2, gB, np.r_[.49, .01, .01])], 2 * M + 1, lam); out.append((E - low - mu + lam * gB[0, 0, 0, 0] / 2) / lam ** 2); print(f"  lam = {lam}: {out[-1]:+.4f}")
    assert all(-1e-4 < x < .4 * lam for x, lam in zip(out, lams))


if __name__ == "__main__":
    two_ions()
    polygons()
    stretched()
    four_electrons()
    shells()
    random_models()
    far_apart()
