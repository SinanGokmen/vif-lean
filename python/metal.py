"""An fcc metal as a graph: at every wave vector k and energy E one small graph of nine dots with quaternion lines: s, three p,
five d, the orbitals of the 18-electron rule. The loops come from the atom (radial Dirac equation), the lines from the lattice,
the f orbitals are far above and are removed first. Self-consistent, atomic spheres, local density approximation.

Loops and lines depend on E, so the graph is computed at two energies and written as H - E O, which agrees with it at both energies
to second order (Andersen and Saha-Dasgupta, Phys. Rev. B 62, R16219, 2000).

A graph whose loops and lines depend on E still counts its levels (lean/VifGeneral/EnergyGraph.lean: count_is_levels).
If the count of electrons below the Fermi energy changes with k, the crystal is a metal; with an odd number of electrons
per cell it must (lean/VifGeneral/Roads.lean: metal_of_count, odd_cell_is_metal).
    python metal.py
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import erfc
import dirac as d, lattice as lt
import quatvif as qv
EV, C, BOHR = d.EV, d.C, .529177211
SILVER, GOLD = ("Ag", 4.0853), ("Au", 4.0782)                # symbol and lattice constant in Angstrom
TABLE = (-1., 1., 3., 5., 7.)                                # energies at which the lines are computed, as (kappa R)^2; quartic polynomial in between
NODES = (1., 5.)                                             # the two energies of H - E O
POINTS = {"G": (0, 0, 0), "X": (0, 0, 1), "L": (.5, .5, .5), "W": (.5, 0, 1), "K": (.75, .75, 0)}


class Mesh(d.Radial):
    """radial functions on finite elements with a node at the sphere radius R"""
    def __init__(s, R, r1, nin=14, p=12, tail=(1., 2.5, 6.)):
        L = np.polynomial.legendre; x, w = L.leggauss(p + 6); q = len(x); s.p = p
        xi = np.r_[-1, np.sort(L.legroots(L.legder(np.eye(p + 1)[p])).real), 1]; f, D = np.ones((q, p + 1)), np.zeros((q, p + 1))
        for j in range(p + 1):
            o = np.delete(np.arange(p + 1), j); c = np.prod(xi[j] - xi[o]); f[:, j] = np.prod(x[:, None] - xi[o], 1) / c
            D[:, j] = sum(np.prod(x[:, None] - xi[o[o != m]], 1) for m in o) / c
        e = np.r_[0, np.geomspace(r1, R, nin), R + np.array(tail)]; h = np.diff(e); n = len(h)
        s.r = ((e[:-1] + e[1:]) / 2 + np.outer(x, h) / 2).T.ravel(); s.w = np.outer(h, w / 2).ravel()
        s.B, s.D = np.zeros((2, n * q, n * p + 1))
        for k in range(n): a = slice(k * q, k * q + q), slice(k * p, k * p + p + 1); s.B[a], s.D[a] = f, D * 2 / h[k]
        s.K = s.D.T @ (s.D * s.w[:, None]); s.R, s.nq, s.nb = R, nin * q, nin * p


def wedge(M):
    """shifted cubic mesh in the irreducible wedge of the fcc zone, units 2 pi / a, weights add to one"""
    assert M % 2 == 0; g = (np.arange(M) + .5) / M; x, y, z = (t.ravel() for t in np.meshgrid(g, g, g, indexing="ij"))
    i = (x >= y - 1e-9) & (y >= z - 1e-9) & (x + y + z < 1.5); k = np.stack([x, y, z], 1)[i]
    e1, e2 = abs(k[:, 0] - k[:, 1]) < 1e-9, abs(k[:, 1] - k[:, 2]) < 1e-9
    w = np.where(e1 & e2, 1, np.where(e1 | e2, 3, 6)) * 8; assert w.sum() == 4 * M ** 3
    return k, w / w.sum()


class Metal:
    """s, p, d orbitals and removed f orbitals on one atom per cell, 11 valence electrons"""
    def __init__(s, symbol, a, rel, M=8, lmax=3):
        s.sym, s.a, s.rel, s.lmax = symbol, a / BOHR, rel, lmax; s.R = lt.W * s.a; s.vol = s.a ** 3 / 4
        s.Z, sh = d.ATOMS[symbol]; s.core = [list(x) for x in sh]; s.core[0].pop(); s.core[2].pop(); s.nval = 11
        assert s.Z - sum(map(sum, s.core)) == s.nval
        s.ls = lt.setup(lmax)[0]; s.v, X = lt.screened(TABLE, lmax); s.X = np.tensordot(np.linalg.inv(np.vander(s.power(TABLE), 5, increasing=True)), X, 1); s.angular(); s.dot = s.l < 3; s.k, s.wk = wedge(M); s.Sk = s.lines(s.k)
        s.m = Mesh(s.R, 3e-7 if rel else 1e-3)

    power = staticmethod(lambda q: (np.asarray(q) - 3) / 4)

    def angular(s):
        """orbitals with j = l - 1/2 and l + 1/2, and the angular part of the velocity (the line to the shadow)"""
        n = len(s.ls); LS = np.zeros((2 * n, 2 * n), complex); i = 0
        for l in range(s.lmax + 1):
            m = np.arange(-l, l + 1); T = lt.to_real(l); Lz = np.diag(m).astype(complex)
            Lp = np.diag(np.sqrt(l * (l + 1) - m[:-1] * (m[:-1] + 1.)), -1).astype(complex)
            f = lambda A: T.conj().T @ A @ T; q, q2 = slice(i, i + 2 * l + 1), slice(n + i, n + i + 2 * l + 1)
            LS[q, q], LS[q2, q2], LS[q, q2], LS[q2, q] = f(Lz), -f(Lz), f(Lp.conj().T), f(Lp); i += 2 * l + 1
        s.U = np.zeros((2 * n, 2 * n), complex); s.kap, s.l = np.zeros((2, 2 * n), int); j = 0
        for l in range(s.lmax + 1):
            q = np.where(np.tile(s.ls, 2) == l)[0]; e, x = np.linalg.eigh(LS[np.ix_(q, q)]); t = slice(j, j + len(q))
            s.U[q, t] = x; s.kap[t] = np.where(e > 0, -l - 1, l) if l else -1; s.l[t] = l; j += len(q)
        _, dirs, wa = lt.setup(s.lmax); Y, _ = lt.real_harmonics(s.lmax, dirs); Om = np.stack([Y @ s.U[:n], Y @ s.U[n:]], 1)
        sig = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]); sr = np.einsum("aq,qst->ast", dirs, sig)
        small = -np.einsum("ast,ato->aso", sr, Om); s.A = np.einsum("a,aso,qst,atp->qop", wa, Om.conj(), sig, small, optimize=True)

    def lines(s, k):
        """lines at the wave vectors k (units 2 pi / a) between the j orbitals: coefficients of the polynomial in the energy"""
        n = len(s.ls); U = s.U; S = np.tensordot(np.exp(-2j * np.pi * k @ s.v.T), s.X, ([1], [1])).swapaxes(0, 1)
        return U[:n].conj().T @ S @ U[:n] + U[n:].conj().T @ S @ U[n:]

    def wave(s, kappa, E, V, lower=0.):
        """electron with energy E inside the sphere, all inner dots eliminated: large and small part, and the potential function P. Outside,
        the wave goes over into screened free waves of the same energy. `lower` pulls the loop of this shell down by hand."""
        m = s.m; l = kappa if kappa > 0 else -kappa - 1; q = slice(0, m.nq); b = slice(m.p + 1 if s.rel and l else 1, m.nb + 1); W = E + lower - V
        r, w = m.r[q], m.w[q]; B = m.B[q, b]; G = m.D[q, b] + kappa * B / r[:, None]; M = 1 + W / (2 * C * C) if s.rel else np.ones_like(V)
        K = G.T @ (G * (w / (2 * M))[:, None]) - B.T @ (B * (w * W)[:, None]); x = np.r_[-np.linalg.solve(K[:-1, :-1], K[:-1, -1]), 1.]
        D = 2 * M[-1] * (K[-1] @ x) * m.R - kappa - 1; q0 = 2 * (E - V[-1]) * m.R ** 2; k, j, dk, dj = lt.waves(l, 1., q0); al, t, sh = lt.screening(q0, l)
        P = t / (j / k * (D - dj) / (D - dk) - al); f = -P / (2 * k * (D - dk)); return f * (B @ x), f * (G @ x) / (2 * M), t * P + sh

    def loops(s, V, lower_d=0., h=.006):
        """for every j shell: the waves, the potential functions and their slopes at the two energies"""
        par = {"E": np.array([V[-1] + q / (2 * s.R ** 2) for q in NODES])}
        for k in set(s.kap.tolist()):
            par[k] = []
            for e in par["E"]:
                a, b, (u, cq, P), c, f = (s.wave(k, e + i * h, V, lower_d * (k in (2, -3))) for i in (-2, -1, 0, 1, 2)); par[k].append((u, cq, P, (a[2] - 8 * b[2] + 8 * c[2] - f[2]) / (12 * h)))
        return par

    def exact(s, par, Sk, i, V=None, E=None):
        """the graph at node i (or at any energy E in the potential V) and its slope, with all 16 dots"""
        q = NODES[i] if E is None else 2 * (E - V[-1]) * s.R ** 2; t = s.power(q); p = t ** np.arange(5); dp = np.r_[0, np.arange(1, 5) * p[:4]] / 4 * 2 * s.R ** 2
        P = np.array([[par[k][i][2:] if E is None else (s.wave(k, E, V)[2], 0.) for k in s.kap]])[0]; return np.diag(P[:, 0]) - np.tensordot(p, Sk, 1), np.diag(P[:, 1]) - np.tensordot(dp, Sk, 1)

    def graph(s, par, Sk):
        """H and O of the graph H - E O on the nine dots (18 with spin), and the amplitudes of the waves at the two energies"""
        d = s.dot; T = lambda A: A.conj().transpose(0, 2, 1); G, D, X = [], [], []; (a, b) = par["E"]; h = a - b
        for i in (0, 1):
            M, Q = s.exact(par, Sk, i); x = np.linalg.solve(M[:, ~d][:, :, ~d], M[:, ~d][:, :, d])            # move 1 on the f orbitals
            g = np.linalg.inv(M[:, d][:, :, d] - T(M[:, ~d][:, :, d]) @ x); y = Q[:, d][:, :, ~d] @ x; Q = Q[:, d][:, :, d] - y - T(y) + T(x) @ Q[:, ~d][:, :, ~d] @ x
            G.append(g); D.append(-g @ Q @ g); X.append(x)
        F = (G[0] - G[1]) / h; I = np.linalg.inv(F); H = I @ ((F - D[0]) / h) @ I; O = -I @ ((D[0] + D[1] - 2 * F) / h ** 2) @ I
        A = np.zeros((2, len(I), len(d), d.sum()), complex)
        for i, z in enumerate((1, -1)): L = z * G[i] @ I / h; A[i][:, d] = L; A[i][:, ~d] = -X[i] @ L
        return (H + T(H)) / 2 + b * (O + T(O)) / 2, (O + T(O)) / 2, A

    def norms(s, par):
        w = s.m.w[:s.m.nq]; f = lambda a, b: w @ (a[0] * b[0] + a[1] * b[1] / C ** 2 * s.rel); return {k: np.array([[f(a, b) for b in par[k]] for a in par[k]]) for k in set(s.kap.tolist())}

    def bands(s, par, Sk, vec=True):
        """levels, and the amplitudes (two energies, all orbitals) of the electron inside the sphere"""
        H, O, A = s.graph(par, Sk); T = lambda A: A.conj().transpose(0, 2, 1); L = np.linalg.inv(np.linalg.cholesky(O)); H = L @ H @ T(L); H = (H + T(H)) / 2
        if not vec: return np.linalg.eigvalsh(H)
        e, z = np.linalg.eigh(H); x = A @ (T(L) @ z); N = s.norms(par); N = np.array([N[k] for k in s.kap]); n = np.einsum("akon,oab,bkon->kn", x.conj(), N, x, optimize=True).real; return e, x / np.sqrt(n)[:, None]

    def fermi(s, e, w, T=.003):
        f = lambda mu: .5 * erfc((e - mu) / T); lo, hi = e.min(), e.max()
        for _ in range(60): mu = (lo + hi) / 2; lo, hi = (mu, hi) if (w @ f(mu)).sum() < s.nval else (lo, mu)
        return mu, f(mu)

    def density(s, par, x, f):
        """valence density 4 pi r^2 n"""
        rho = 0
        for k in set(s.kap.tolist()):
            y = x[:, :, s.kap == k]; D = np.einsum("akon,bkon,kn->ab", y.conj(), y, f * s.wk[:, None], optimize=True).real
            for a, (u, c, *_) in enumerate(par[k]):
                for b, (v, d_, *_) in enumerate(par[k]): rho = rho + D[a, b] * (u * v + c * d_ / C ** 2 * s.rel)
        return rho

    def core_density(s, Vfull):
        m = s.m; r = m.r; rho = 0
        for l, o in enumerate(s.core):
            for k in (d.kappas(l) if s.rel else [None]) if o else []:
                j = m.span(l, k); mats = m.matrices(l, Vfull, k)
                if s.rel:
                    w, x = d.dirac(*mats, len(o)); h = len(x) // 2; sm = (m.D[:, j] + k * m.B[:, j] / r[:, None]) @ x[h:] / (2 * C)
                    rho = rho + ((m.B[:, j] @ x[:h]) ** 2 + sm ** 2) @ (np.array(o) * abs(k) / (2 * l + 1))
                else: w, x = d.schroedinger(*mats, len(o)); rho = rho + (m.B[:, j] @ x) ** 2 @ np.array(o, float)
        rin = rho[:m.nq]; out = sum(map(sum, s.core)) - m.w[:m.nq] @ rin
        return rin + out * 3 * r[:m.nq] ** 2 / m.R ** 3

    def scf(s, tol=2e-5):
        m = s.m; q = slice(0, m.nq); r, w = m.r[q], m.w[q]; b = slice(1, m.nb); _, f0, m0 = d.scf(s.Z, d.ATOMS[s.sym][1], s.rel)
        f = m.resample(m0.r, f0)[q]; f = f - r * f[-1] / r[-1] - .25 * r; Xs, Rs = [], []
        for it in range(60):
            V = f / r; vs = V[-1]; Vfull = np.r_[V, np.full(len(m.r) - m.nq, vs)]
            par = s.loops(V); e, x = s.bands(par, s.Sk); mu, occ = s.fermi(e, s.wk); val = s.density(par, x, occ)
            rho = s.core_density(Vfull) + val; u = np.zeros(m.nb + 1); u[-1] = s.Z; D = m.D[q, :m.nb + 1]
            K = D.T @ (D * w[:, None]); u[b] = np.linalg.solve(K[b, b], m.B[q].T[b] @ (w * rho / r) - K[b, -1] * s.Z)
            new = -s.Z + m.B[q, :m.nb + 1] @ u + r * d.vxc(rho / (4 * np.pi * r * r), s.rel); res = new - f
            wt = np.sqrt(w / (r + .01)); err = np.linalg.norm(wt * res)
            if err < tol: break
            Xs, Rs = (Xs + [f])[-6:], (Rs + [res])[-6:]; f = f + .3 * res
            if len(Xs) > 1:
                dX, dR = np.diff(Xs, axis=0).T, np.diff(Rs, axis=0).T
                f = f - (dX + .3 * dR) @ np.linalg.lstsq(dR * wt[:, None], res * wt, rcond=1e-8)[0]
        else: raise RuntimeError("not converged")
        s.V, s.par, s.mu, s.it = V, par, mu, it
        return s

    def top_d(s, par=None, mu=None):
        """highest d level at the point X, in eV below the Fermi level"""
        par = par or s.par; mu = s.mu if mu is None else mu; e = EV * (s.bands(par, s.lines(np.array([POINTS["X"]]) + 1e-5), False)[0] - mu)
        return -np.sort(e[:10])[-1]


def quaternions(s, M):
    """the graphs M as 16 dots with quaternion lines"""
    ph = np.tile(1j ** s.ls, 2); L = ph.conj()[:, None] * (s.U @ M @ s.U.conj().T) * ph; B = L.reshape(len(M), 2, 16, 2, 16).transpose(0, 2, 4, 1, 3)
    Q = np.stack([np.einsum("kijab,ab->kij", B, u.conj()).real / 2 for u in qv.UNIT], -1); return Q, abs(np.einsum("kijq,qab->kijab", Q, qv.UNIT) - B).max()


def count_with_moves(s, n=60, seed=4):
    """count of the energy-dependent graph with the two moves on quaternion lines, against the levels of H - E O, at random k and random energies"""
    rng = np.random.default_rng(seed); k = rng.uniform(-1, 1, (n, 3)); Sk = s.lines(k); e = s.bands(s.par, Sk, False); tot = 0; res = 0.
    for E in s.mu + rng.uniform(-10, 3, 6) / EV:
        Q, r = quaternions(s, -s.exact(None, Sk, 0, s.V, E)[0]); res = max(res, r)
        for i in range(n):
            if abs(e[i] - E).min() * EV < .1: continue       # closer than the error of H - E O
            r = qv.reduce_quat(Q[i], 1e-12); tot += 1; assert r[0] == int((e[i] < E).sum()) // 2, (r, (e[i] < E).sum(), (E - s.mu) * EV)
    return tot, res


# levels of gold relative to the Fermi energy (eV): plane waves (PBE) with spin-orbit coupling, and photoemission. Rangel et al., Phys. Rev. B 86,
# 125125 (2012), Table II
PUBLISHED = {"G": ((-10.19, -5.67, -5.67, -4.46, -3.27, -3.27), (None, -6.01, -6.01, -4.68, -3.71, -3.71)),
             "L": ((-7.74, -5.79, -4.61, -2.61, -1.90, -1.37), (-7.80, -6.20, -5.0, -3.2, -2.3, -1.0))}


def against_published(s):
    d = []; print("levels of gold at the points G and L, eV:")
    for p, (pbe, exp) in PUBLISHED.items():
        e = EV * (s.bands(s.par, s.lines(np.array([POINTS[p]]) + 1e-5), False)[0] - s.mu)[::2][:6]; f = lambda x: " ".join(f"{y:7.2f}" if y is not None else "      -" for y in x)
        print(f"  {p}  here     {f(e)}\n     PBE      {f(pbe)}\n     measured {f(exp)}"); d += list(e - np.array(pbe))
    k = np.linspace(0, 1, 401)[:, None] * np.array([[0, 0, 1.]]) + 1e-6; r = k[np.flatnonzero(np.diff((s.bands(s.par, s.lines(k), False)[:, 10] > s.mu).astype(int)))[0], 2] / .78159
    print(f"  difference from PBE between {min(d):+.2f} and {max(d):+.2f}; radius of the Fermi surface along 100 / free-electron radius: {r:.2f}"); assert max(map(abs, d)) < .45


def which_effect(rel, non, silver):
    """same crystal, only the mass or only the field of the electrons changed: highest d level at X"""
    def top(m, V, r):
        keep = m.rel; m.rel = r; par = m.loops(V); mu, _ = m.fermi(m.bands(par, m.Sk, False), m.wk); out = m.top_d(par, mu); m.rel = keep; return out
    move = lambda a, V, b: CubicSpline(np.log(a), V * a)(np.log(b)) / b; r0, r1 = (m.m.r[:m.m.nq] for m in (non, rel))
    return {"silver, without relativity": top(silver, silver.V, 0), "gold, without relativity": top(non, non.V, 0),
            "gold, heavier electron only": top(rel, move(r0, non.V, r1), 1), "gold, better screening only": top(non, move(r1, rel.V, r0), 0),
            "gold, both": top(rel, rel.V, 1)}


if __name__ == "__main__":
    au, au0, ag0 = Metal(*GOLD, 1).scf(), Metal(*GOLD, 0).scf(), Metal(*SILVER, 0).scf()
    for s in (au, ag0):
        k = np.random.default_rng(0).uniform(-1, 1, (4000, 3)); N = (s.bands(s.par, s.lines(k), False) < s.mu).sum(1); v, c = np.unique(N, return_counts=True)
        print(f"{s.sym}: electrons below the Fermi energy at 4000 wave vectors:", ", ".join(f"{a} at {100*b/4000:.0f} %" for a, b in zip(v, c)), f" average {N.mean():.2f}")
        assert len(v) > 1 and (v % 2 == 0).all() and abs(N.mean() - 11) < .15
    print("  every count is even, the average is 11: the count must change, so both crystals are metals")
    tot, res = count_with_moves(au); print(f"gold as an energy-dependent graph with quaternion lines (residual {res:.0e}): {tot} counts with the two moves agree with the levels of H - E O")
    against_published(au)
    print("highest d level at X, eV below the Fermi level:")
    for a, b in which_effect(au, au0, ag0).items(): print(f"  {a:30s}{b:6.2f}")
