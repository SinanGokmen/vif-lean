"""Why gold is yellow: reflectivity and colour from the graph of the crystal (metal.py).

The velocity of an electron is its line to the shadow, v = c alpha. All transitions of the graph at every wave vector
and the free electrons at the Fermi energy give the dielectric function, and this gives the colour of a mirror.
    python colour.py
"""
from functools import lru_cache
import numpy as np
from metal import Metal, wedge, EV, SILVER, GOLD, POINTS, PUBLISHED

LAM = np.arange(380, 781, 2.)                                # wavelengths in nm
WL = 1239.84198 / LAM                                        # photon energies in eV
D65 = np.array([.95047, 1., 1.08883])
# The local density approximation puts the d levels of both metals too high. LOWER_D (eV) lowers the d loops until the highest d level is where
# photoemission finds it: gold -2.3 +- 0.1 at the point L (Rangel et al., Phys. Rev. B 86, 125125, 2012, Table II), silver -3.97 at X
# (Marini, Del Sole and Onida, Phys. Rev. B 66, 115101, 2002, Table I). No colour was used to choose these two numbers.
LOWER_D = {"Au": 1.5, "Ag": 1.9}

# Levels of silver in eV relative to the Fermi level, spin-orbit splitting averaged out: plane waves (LDA) and photoemission, from Marini et al., Table I
# (measured by Fuster et al., Phys. Rev. B 42, 7322, 1990). Point, numbers of the levels (counted from below) and the two values.
SILVER_LEVELS = [("G", (4, 5), -3.57, -4.95), ("G", (1, 2, 3), -4.66, -6.06), ("X", (3, 4), -2.49, -3.97), ("X", (2,), -2.76, -4.35), ("X", (1,), -6.23, -7.32),
                 ("X", (0,), -6.38, -7.37), ("L", (3, 4), -2.71, -4.15), ("L", (1, 2), -4.69, -6.14), ("L", (0,), -6.35, -7.09)]

# Refractive index measured by Johnson and Christy, Phys. Rev. B 6, 4370 (1972): wavelength in micrometres, n, k.
# Copied from refractiveindex.info (M. N. Polyanskiy, public domain, CC0 1.0).
MEASURED = {
    "Au": [(.3542, 1.50, 1.866), (.3679, 1.48, 1.895), (.3815, 1.46, 1.933), (.3974, 1.47, 1.952), (.4133, 1.46, 1.958), (.4305, 1.45, 1.948),
           (.4509, 1.38, 1.914), (.4714, 1.31, 1.849), (.4959, 1.04, 1.833), (.5209, .62, 2.081), (.5486, .43, 2.455), (.5821, .29, 2.863),
           (.6168, .21, 3.272), (.6595, .14, 3.697), (.7045, .13, 4.103), (.7560, .14, 4.542), (.8211, .16, 5.083)],
    "Ag": [(.3542, .10, 1.419), (.3679, .07, 1.657), (.3815, .05, 1.864), (.3974, .05, 2.070), (.4133, .05, 2.275), (.4305, .04, 2.462),
           (.4509, .04, 2.657), (.4714, .05, 2.869), (.4959, .05, 3.093), (.5209, .05, 3.324), (.5486, .06, 3.586), (.5821, .05, 3.858),
           (.6168, .06, 4.152), (.6595, .05, 4.483), (.7045, .04, 4.838), (.7560, .03, 5.242), (.8211, .04, 5.727)]}


# ---- light -------------------------------------------------------------------------------------------------
def reflect(eps): n = np.sqrt(eps); n = np.where(n.imag < 0, -n, n); return abs((n - 1) / (n + 1)) ** 2


def measured(sym):
    t = np.array(MEASURED[sym]); n = np.interp(LAM / 1000, t[:, 0], t[:, 1]) + 1j * np.interp(LAM / 1000, t[:, 0], t[:, 2])
    return abs((n - 1) / (n + 1)) ** 2


def cmf(lam):
    """CIE 1931 colour matching functions, fit of Wyman, Sloan and Shirley (2013)"""
    g = lambda m, a, b: np.exp(-.5 * ((lam - m) / np.where(lam < m, a, b)) ** 2)
    return np.stack([1.056 * g(599.8, 37.9, 31.) + .362 * g(442., 16., 26.7) - .065 * g(501.1, 20.4, 26.2),
                     .821 * g(568.8, 46.9, 40.5) + .286 * g(530.9, 16.3, 31.1), 1.217 * g(437., 11.8, 36.) + .681 * g(459., 26., 13.8)])


def srgb(R):
    """screen colour of a flat mirror in daylight (black body of 6504 K scaled to the D65 white point)"""
    I = LAM ** -5. / (np.exp(1.43877e7 / (LAM * 6504)) - 1); X = cmf(LAM); XYZ = (X * I) @ R / (X * I).sum(1) * D65
    rgb = np.array([[3.2404542, -1.5371385, -.4985314], [-.969266, 1.8760108, .041556], [.0556434, -.2040259, 1.0572252]]) @ XYZ
    rgb = np.clip(rgb, 0, 1); return np.where(rgb <= .0031308, 12.92 * rgb, 1.055 * rgb ** (1 / 2.4) - .055)


def hexcode(c): return "#%02x%02x%02x" % tuple(int(x) for x in (255 * np.asarray(c)).round())


# ---- electrons ---------------------------------------------------------------------------------------------
def velocity(s, par):
    """matrices of the velocity between the waves of all j shells at the two energies"""
    ks = sorted(set(s.kap.tolist())); w = s.m.w[:s.m.nq]; n = len(s.kap); v = np.zeros((3, 2 * n, 2 * n), complex); B = s.A.conj().transpose(0, 2, 1); ix = np.searchsorted(ks, s.kap)
    I = np.array([[[[w @ (par[a][i][0] * par[b][j][1]) for b in ks] for j in (0, 1)] for a in ks] for i in (0, 1)])
    for i in (0, 1):
        for j in (0, 1):
            v[:, i * n:(i + 1) * n, j * n:(j + 1) * n] = 1j * (I[i][ix][:, j][:, ix] * s.A - I[j][ix][:, i][:, ix].T * B)
    return v


def states(s, par, k):
    e, x = s.bands(par, s.lines(k)); return e, np.concatenate(list(x), 1)


def elements(v, X): return np.matmul(X[:, None].conj().swapaxes(-1, -2), np.matmul(v[None], X[:, None]))


def epsilon(s, w, lower_d=0., M=40, eta=.1, gamma=.07):
    """dielectric function at the photon energies w (eV); the d loops may be lowered by lower_d (eV)"""
    par = s.loops(s.V, lower_d / EV); v = velocity(s, par); k, wk = wedge(M); db = .01; bins = np.zeros(6000); wp2 = 0.; T = .0015
    mu, _ = s.fermi(np.concatenate([s.bands(par, s.lines(k[a:a + 400]), False) for a in range(0, len(k), 400)]), wk, T)
    for a in range(0, len(k), 400):
        e, X = states(s, par, k[a:a + 400]); m = (abs(elements(v, X)) ** 2).sum(1) / 3; f = .5 * (1 - np.clip((e - mu) / T, -1, 1))
        D = e[:, None, :] - e[:, :, None]; occ = np.clip(f[:, :, None] - f[:, None, :], 0, None); i = (D * EV > .05) & (D * EV < 59.9) & (occ > 1e-6)
        np.add.at(bins, (D[i] * EV / db).astype(int), (occ * m * wk[a:a + 400, None, None])[i] / D[i])
        g = np.exp(-((e - mu) * EV / .12) ** 2) / (np.pi ** .5 * .12 / EV); same = abs(D) * EV < .02
        wp2 += ((m * same).sum(2) * g * wk[a:a + 400, None]).sum()
    wp2 *= 4 * np.pi / s.vol; x = (np.arange(6000) + .5) * db; z = w + 1j * eta
    inter = 8 * np.pi / s.vol * EV ** 2 * np.array([(bins / (x ** 2 - q ** 2)).sum() for q in z])
    return 1 + inter - wp2 * EV ** 2 / (w * (w + 1j * gamma)), wp2 ** .5 * EV, par, mu


@lru_cache(None)
def solid(metal, rel): return Metal(*metal, rel).scf()


def mirror(metal, rel, lower_d=0.):
    s = solid(metal, rel); eps, wp, par, mu = epsilon(s, WL, lower_d)
    return dict(R=reflect(eps), plasma=wp, top_d=s.top_d(par, mu))


LABELS = "without relativity", "with relativity", "with relativity, d level as measured", "measured"
def everything():
    """the eight mirrors of the figure"""
    return {(m[0], lab): dict(R=measured(m[0])) if lab == "measured" else mirror(m, int(i > 0), LOWER_D[m[0]] * (i == 2)) for m in (GOLD, SILVER) for i, lab in enumerate(LABELS)}


def velocity_check(s, n=150, h=1e-3):
    """the line to the shadow against the slope of the bands, occupied states and states up to 4 eV above the Fermi level"""
    k = np.random.default_rng(1).uniform(-1, 1, (n, 3)); e, X = states(s, s.par, k); m = elements(velocity(s, s.par), X); unit = 2 * np.pi / s.a
    b = lambda q: s.bands(s.par, s.lines(q), False); g = np.stack([(b(k + h * np.eye(3)[q]) - b(k - h * np.eye(3)[q])) / (2 * h * unit) for q in range(3)], 1)
    p = lambda a: ((a[..., 0::2] + a[..., 1::2]) / 2).transpose(0, 2, 1); A, B = p(g), p(np.einsum("kqii->kqi", m).real); E = EV * (e[:, 0::2] - s.mu); out = []
    for lo, hi in ((-20, 0), (0, 4)): i = (E > lo) & (E < hi); a, c = A[i].ravel(), B[i].ravel(); out.append((float((a * c).sum() / (a * a).sum()), float(np.corrcoef(a, c)[0, 1])))
    return out


def shift_check():
    """One shift per metal, fixed by one measured level. Where does it put the other measured levels? Returns the errors before and after the shift, and
    the difference of silver from published plane-wave levels in the same (local density) approximation."""
    pairs = lambda s, par, mu, p: EV * (s.bands(par, s.lines(np.array([POINTS[p]]) + 1e-5), False)[0] - mu)[::2]; before, after = [], []
    for m, fixed in ((GOLD, ("L", (4,))), (SILVER, ("X", (3, 4)))):
        s = solid(m, 1)
        rows = SILVER_LEVELS if m is SILVER else [(p, (i,), PUBLISHED[p][0][i], x) for p in PUBLISHED for i, x in enumerate(PUBLISHED[p][1]) if x is not None and not (p == "G" and i in (2, 5))]
        for low, out in ((0., before), (LOWER_D[m[0]], after)):
            par = s.loops(s.V, low / EV); mu, _ = s.fermi(s.bands(par, s.Sk, False), s.wk); e = {p: pairs(s, par, mu, p) for p in "GXL"}
            d = [e[p][list(i)].mean() - x for p, i, _, x in rows if (p, i) != fixed]; out += d
            if low == 0 and m is SILVER: lda = [e[p][list(i)].mean() - y for p, i, y, _ in rows]
    return np.array(before), np.array(after), np.array(lda)


if __name__ == "__main__":
    occ, empty = velocity_check(solid(GOLD, 1)); assert min(occ[1], empty[1]) > .98
    print(f"velocity from the shadows / slope of the bands: {occ[0]:.2f} for occupied states, {empty[0]:.2f} up to 4 eV above the Fermi level (correlation {occ[1]:.3f}, {empty[1]:.3f})")
    b, a, lda = shift_check(); print(f"silver against plane waves in the same approximation (9 levels): largest difference {abs(lda).max():.2f} eV")
    print(f"d loops lowered by one number per metal, fixed by one measured level. The {len(a)} other measured levels: mean error {abs(b).mean():.2f} eV before, {abs(a).mean():.2f} eV after, largest {abs(a).max():.2f} eV")
    assert abs(lda).max() < .2 and abs(a).max() < .45 and abs(a).mean() < .2
    for (m, lab), r in everything().items():
        c = srgb(r["R"]); R = lambda q: r["R"][abs(WL - q).argmin()]; more = f"  highest d level {r['top_d']:.2f} eV below the Fermi level, plasma energy {r['plasma']:.1f} eV" if "plasma" in r else ""
        print(f"{m} {lab:36s} colour {hexcode(c)}  reflects {100*R(2.):.0f} % at 2.0 eV (red), {100*R(2.8):.0f} % at 2.8 eV (blue){more}")
