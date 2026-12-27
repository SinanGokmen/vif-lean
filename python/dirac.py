"""Relativity in the VIF graph: every orbital gets a shadow (its small component).
    python dirac.py          checks and tables
    python dirac.py loops    relativistic valence loops of groups 11-14
Energies in hartree, measured from the rest energy of the electron; g = 2c^2. With kinetic balance the graph at energy E is

    [ V - E S           T            ]     S, V, T: overlap, potential, kinetic energy of the orbitals
    [    T     W/2g - T - (E/g) T    ]     W = (sigma.p) V (sigma.p), the only place where spin enters

Removing the shadows first leaves V - E S + T Q^-1 T with Q = T + (2 E T - W)/2g: an ordinary electron with a larger mass.
The theorems are in lean/VifGeneral/Dirac*.lean. This file tries to break them on random graphs, then computes real atoms
(radial finite elements, local density approximation) and compares them with the NIST tables."""
import numpy as np, scipy.linalg as sl
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
C = 137.0359895                                             # speed of light used by NIST
EV = 27.211386
sym = lambda A: (A+A.T)/2

# ---------------------------------------------------------------- the theorems on random graphs
def laws(trials=6000, seed=5):
    """name -> [trials, violations, cases where the inequality is strict]"""
    rng = np.random.default_rng(seed); out = {}
    count = lambda M: int((np.linalg.eigvalsh(sym(M)) < 0).sum())
    def pd(n, s=1.): A = rng.normal(size=(n, n+2)); return s*A@A.T/n
    def note(name, ok, strict=False): r = out.setdefault(name, [0, 0, 0]); r[0] += 1; r[1] += not ok; r[2] += bool(strict)
    for _ in range(trials):                                 # any basis for the shadows
        n, s = rng.integers(1, 6, 2); g = 10**rng.uniform(-.5, 1.5); S, M = pd(n), pd(s); E = 2*rng.normal()
        V = 3*sym(rng.normal(size=(n, n)))-rng.uniform(0, 3)*S; Vs = rng.uniform(0, 3)*sym(rng.normal(size=(s, s))); P = rng.uniform(.2, 3)*rng.normal(size=(n, s))
        graph = lambda V, Vs: np.block([[V-E*S, P], [P.T, Vs-(g+E)*M]])
        F = graph(V, Vs); a = count(F); Q, Q0 = (g+E)*M-Vs, g*M-Vs
        b = count(graph(V+pd(n, rng.uniform(0, 2)), Vs+pd(s, rng.uniform(0, 2)))); note("potential_monotone", b <= a, b < a)
        k = rng.integers(0, s); b = count(F[:n+s-k, :n+s-k]); note("more_shadows", a <= b+k, a < b+k)
        b = count(F[1:, 1:]); note("more_orbitals", b <= a, b < a)
        note("charge_conjugation", int((np.linalg.eigvalsh(np.block([[-Vs+(g+E)*M, -P.T], [-P, -V-(g-(g+E))*S]])) > 0).sum()) == a)
        if np.linalg.eigvalsh(sym(Q))[0] < 1e-6: continue
        L = V-E*S+P@np.linalg.solve(Q, P.T); l = count(L); note("shadow_count", a == s+l)
        X = rng.uniform(0, 1)*rng.normal(size=(s, n))+rng.choice([0, 1])*np.linalg.solve(Q, P.T)
        x = count(V+P@X+X.T@P.T+X.T@(Vs-g*M)@X-E*(S+X.T@M@X)); note("trial_floor", l <= x, l < x)
        if np.linalg.eigvalsh(sym(Q0))[0] > 1e-6:
            K = np.linalg.solve(Q0, P.T); z = V+P@K-E*S; i = count(z-E*K.T@M@K); z = count(z)
            if E <= 0: note("regular_order", l <= i <= z, l < z)
            else: note("zora_above", z <= l, z < l)
    for _ in range(trials):                                 # kinetic balance
        n = rng.integers(1, 7); g = 10**rng.uniform(-.5, 1.5); S = pd(n); T = pd(n, rng.uniform(.1, 3))+1e-3*np.eye(n); E = 2*rng.normal()
        V = 3*sym(rng.normal(size=(n, n)))-rng.uniform(0, 4)*S; W = rng.uniform(0, 6)*sym(rng.normal(size=(n, n)))-rng.uniform(0, 6)*T
        mass = lambda m: count(V-E*S+T/m); left = lambda W, E, g=g: V-E*S+T@np.linalg.solve(T+(2*E*T-W)/(2*g), T)
        lo, hi = 1+sl.eigh(sym(2*E*T-W)/(2*g), T, eigvals_only=True)[[0, -1]]
        if lo > 1e-6: l = count(left(W, E)); note("mass_theorem", mass(lo-1e-9) <= l <= mass(hi+1e-9), mass(lo) < mass(hi))
        W0 = -pd(n, rng.uniform(0, 5)); l = count(left(W0, 0)); b = count(V+T); note("never_unbinds", b <= l, b < l)
        O = np.zeros((n, n)); w, x = sl.eigh(np.block([[V, T], [T, W0/(2*g)-T]]), np.block([[S, O], [O, T/g]])); e = w[n+rng.integers(n)]
        lo, hi = 1+sl.eigh(sym(2*e*T-W0)/(2*g), T, eigvals_only=True)[[0, -1]]
        if lo > 1e-6: h = sl.eigh(V-e*S, T, eigvals_only=True); m = -1/h[h < 0]; note("mass_of_a_level", any((m > lo-1e-7) & (m < hi+1e-7)))
        r = rng.integers(0, n+1); c = rng.normal(size=(n, r)); d = count(V-E*S+T@np.linalg.solve(T+c@c.T, T))-mass(1); note("few_heavy_orbitals", 0 <= d <= r, d > 0)
        z = 10**rng.uniform(-.5, .5); G = lambda V, T, W, g, E: np.block([[V-E*S, T], [T, W/(2*g)-T-E/g*T]])
        note("z_squared_law", count(G(z**2*V, z**2*T, z**4*W, g, z**2*E)) == count(G(V, T, W, g/z**2, E)))
        note("nonrelativistic_limit", count(G(V, T, W, 1e9, E)) == n+mass(1))
    return out

# ---------------------------------------------------------------- radial finite elements
class Radial:
    """Functions r R(r) on [0, rmax], zero at both ends; Lagrange polynomials of degree p on elements that grow geometrically."""
    def __init__(s, r1, rmax=45., n=20, p=12):
        L = np.polynomial.legendre; x, w = L.leggauss(p+6); q = len(x); s.p = p
        xi = np.r_[-1, np.sort(L.legroots(L.legder(np.eye(p+1)[p])).real), 1]; f, d = np.ones((q, p+1)), np.zeros((q, p+1))
        for j in range(p+1):
            o = np.delete(np.arange(p+1), j); D = np.prod(xi[j]-xi[o]); f[:, j] = np.prod(x[:, None]-xi[o], 1)/D
            d[:, j] = sum(np.prod(x[:, None]-xi[o[o != m]], 1) for m in o)/D
        e = np.r_[0, np.geomspace(r1, rmax, n)]; h = np.diff(e); s.r = ((e[:-1]+e[1:])/2+np.outer(x, h)/2).T.ravel(); s.w = np.outer(h, w/2).ravel()
        s.B, s.D = np.zeros((2, n*q, n*p+1))
        for k in range(n): a = slice(k*q, k*q+q), slice(k*p, k*p+p+1); s.B[a], s.D[a] = f, d*2/h[k]
        s.K = s.D.T@(s.D*s.w[:, None])
    def span(s, l, kappa=None):
        """basis functions in use; next to a point nucleus W needs functions that vanish faster than r when l > 0"""
        return slice(1, -1) if l == 0 or kappa is None else slice(s.p+1, -1)
    def matrices(s, l, V, kappa=None):
        """S, T, V, and W for the Dirac quantum number kappa = -1 (s1/2), 1 (p1/2), -2 (p3/2), ..."""
        B, D = s.B[:, s.span(l, kappa)], s.D[:, s.span(l, kappa)]; G = lambda X, f: X.T@(X*(s.w*f)[:, None])
        m = [G(B, 1+0*s.r), (G(D, 1+0*s.r)+l*(l+1)*G(B, s.r**-2))/2, G(B, V)]
        return m if kappa is None else m+[G(D+kappa*B/s.r[:, None], V)]
    def resample(s, r, f): return CubicSpline(np.log(r), f)(np.log(s.r))

def levels(H, M, first, last):
    """levels first..last (from 0) of H x = E M x"""
    d = 1/np.sqrt(np.diag(M)); w, x = sl.eigh(H*d*d[:, None], M*d*d[:, None], subset_by_index=[first, last]); return w, x*d[:, None]
def schroedinger(S, T, V, k, mass=1.): return levels(V+T/mass, S, 0, k-1)
def dirac(S, T, V, W, k, c=None):
    """lowest k electron levels: exactly one level per shadow lies below them (`sea_and_sky`)"""
    c = c or C; n, O = len(S), np.zeros_like(S); return levels(np.block([[V, T], [T, W/(4*c*c)-T]]), np.block([[S, O], [O, T/(2*c*c)]]), n, n+k-1)

def vxc(n, rel):
    """exchange-correlation potential: Vosko-Wilk-Nusair, with the MacDonald-Vosko factor for relativistic exchange"""
    n = np.maximum(n, 1e-30); v = -(3*n/np.pi)**(1/3)
    if rel: b = (3*np.pi**2*n)**(1/3)/C; v = v*np.where(b > 1e-4, 1.5*np.arcsinh(b)/(b*np.sqrt(1+b*b))-.5, 1-b*b)
    A, b, c, x0 = .0310907, 3.72744, 12.9352, -.10498; x = (3/(4*np.pi*n))**(1/6); X, X0, Q = x*x+b*x+c, x0*x0+b*x0+c, np.sqrt(4*c-b*b); a = np.arctan(Q/(2*x+b))
    e = A*(np.log(x*x/X)+2*b/Q*a-b*x0/X0*(np.log((x-x0)**2/X)+2*(b+2*x0)/Q*a)); R = Q*Q+(2*x+b)**2
    return v+e-x/6*A*(2/x-(2*x+b)/X-4*b/R-b*x0/X0*(2/(x-x0)-(2*x+b)/X-4*(b+2*x0)/R))
def kappas(l): return [-1] if l == 0 else [l, -l-1]
def name(n, l, k=None): return f"{n}{'spdf'[l]}"+("" if k is None or l == 0 else f"{2*abs(k)-1}/2")

def scf(Z, shells, rel):
    """self-consistent atom; shells[l] = electrons in the levels of angular momentum l. Returns levels, r V(r), mesh."""
    m = Radial(3e-7 if rel else 1e-3); r, N, Xs, Rs = m.r, sum(map(sum, shells)), [], []
    t = r*Z**(1/3)/.8853; f = Z-np.maximum(1, Z/(1+.02747*t**.5+1.243*t-.1486*t**1.5+.2302*t**2+.007298*t**2.5+.006944*t**3))
    for _ in range(60):
        V, rho, lev = (f-Z)/r, 0, {}
        for l, o in enumerate(shells):
            for k in (kappas(l) if rel else [None]) if o else []:
                j = m.span(l, k); mats = m.matrices(l, V, k)
                if rel:
                    lev[l, k], x = dirac(*mats, len(o)); h = len(x)//2; small = (m.D[:, j]+k*m.B[:, j]/r[:, None])@x[h:]/(2*C)
                    rho = rho+((m.B[:, j]@x[:h])**2+small**2)@(np.array(o)*abs(k)/(2*l+1))
                else: lev[l, k], x = schroedinger(*mats, len(o)); rho = rho+(m.B[:, j]@x)**2@np.array(o, float)
        u = np.zeros(len(m.K)); u[-1] = N; b = m.B.T@(m.w*rho/r)-m.K[:, -1]*N; u[1:-1] = np.linalg.solve(m.K[1:-1, 1:-1], b[1:-1])
        res = m.B@u+r*vxc(rho/(4*np.pi*r*r), rel)-f; w = np.sqrt(m.w/(r+.01))
        if np.linalg.norm(w*res) < 1e-6: return lev, f-Z, m
        Xs, Rs = (Xs+[f])[-7:], (Rs+[res])[-7:]; f = f+.4*res
        if len(Xs) > 1:                                     # Anderson mixing
            dX, dR = np.diff(Xs, axis=0).T, np.diff(Rs, axis=0).T; f = f-(dX+.4*dR)@np.linalg.lstsq(dR*w[:, None], (res*w), rcond=1e-9)[0]
    raise RuntimeError("no convergence")

def filled(s, p, d, f=0, ns=2, np_=0):
    """closed shells 1s..s, 2p..p, 3d..d, 4f..f with ns electrons in the last s shell and np_ in a new p shell"""
    return [[2]*(s-1)+[ns], [6]*(p-1)+([np_] if np_ else []), [10]*(d-2)]+([[14]*(f-3)] if f else [])
ATOMS = {"H": (1, [[1]])}
for Z0, row, sh in ((29, "Cu Zn Ga Ge", (4, 3, 3)), (47, "Ag Cd In Sn", (5, 4, 4)), (79, "Au Hg Tl Pb", (6, 5, 5, 4))):
    for i, x in enumerate(row.split()): ATOMS[x] = Z0+i, filled(*sh, ns=min(i+1, 2), np_=max(i-1, 0))
# NIST atomic reference data, LDA and RLDA: https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations
# level: without relativity, then with it for j = l-1/2 (or s) and j = l+1/2
NIST = {"Au": """1s -2683.508245 -2942.788882|2s -447.888973 -519.426078|2p -430.725701 -498.421027 -431.864681|3s -104.824516 -122.648439
|3p -96.707000 -113.151177 -98.448596|3d -81.511751 -82.619014 -79.440709|4s -22.078357 -26.590306|4p -18.578652 -22.530703 -18.994015
|4d -12.131815 -12.329462 -11.667413|4f -3.486824 -3.080939 -2.940841|5s -3.113936 -3.966374|5p -2.002495 -2.642732 -2.036180
|5d -0.304738 -0.297880 -0.241534|6s -0.162334 -0.222547""",
"Ag": """1s -900.324578 -925.100814|2s -129.859807 -136.360076|2p -120.913351 -126.908805 -120.522583|3s -23.678437 -24.991112
|3p -20.067630 -21.201871 -20.073878|3d -13.367803 -13.309422 -13.081156|4s -3.223090 -3.480046|4p -2.086602 -2.280871 -2.092419
|4d -0.298706 -0.294880 -0.274268|5s -0.157407 -0.172527""",
"Pb": """1s -2901.078061 -3209.559491|2s -488.843335 -574.220773|2p -470.877785 -551.761782 -472.409787|3s -116.526852 -137.902276
|3p -107.950391 -127.717013 -109.992083|3d -91.889924 -93.196164 -89.401978|4s -25.753330 -31.188199|4p -21.990564 -26.770858 -22.420348
|4d -15.030026 -15.202782 -14.386516|4f -5.592532 -4.998502 -4.813673|5s -4.206797 -5.264036|5p -2.941657 -3.748596 -2.927281
|5d -0.902393 -0.839121 -0.743864|6s -0.357187 -0.448677|6p -0.141831 -0.176692 -0.121877"""}

class Atom:
    def __init__(s, symbol):
        s.symbol, (s.Z, s.shells) = symbol, ATOMS[symbol]; (s.nr, s.f0, s.m0), (s.rel, s.f1, s.m1) = scf(s.Z, s.shells, 0), scf(s.Z, s.shells, 1)
    def nist(s):
        """largest deviation from the NIST tables and number of levels compared"""
        d = []
        for row in NIST[s.symbol].replace("\n", "").split("|"):
            lab, *e = row.split(); n, l = int(lab[0]), "spdf".index(lab[1]); got = [s.nr[l, None]]+[s.rel[l, k] for k in kappas(l)]
            d += [abs(a[n-l-1]-float(b)) for a, b in zip(got, e)]
        return max(d), len(d)
    def table(s):
        """for each level: energy without relativity, direct effect only, indirect effect only, both, and the mass"""
        g0, g1 = s.m0.resample(s.m1.r, s.f1), s.m1.resample(s.m0.r, s.f0)
        for l, o in enumerate(s.shells):
            S, T, V = s.m0.matrices(l, g0/s.m0.r); ind = schroedinger(S, T, V, len(o))[0]
            for k in kappas(l):
                direct = dirac(*s.m1.matrices(l, g1/s.m1.r, k), len(o))[0]
                for i in range(len(o)):
                    e = s.rel[l, k][i]; m = brentq(lambda m: levels(V+T/m, S, i, i)[0][0]-e, .99, 1.4, xtol=1e-10)
                    yield name(i+l+1, l, k), s.nr[l, None][i], direct[i], ind[i], e, m
    def regular(s, r1=1e-5):
        """(level, Dirac, IORA, ZORA) in the atom's own potential, one common basis. IORA and ZORA are computed from M x = u (H - b M) x with b below
        all levels. There the huge kinetic energies of the basis do no harm: the rounding error is 1e-11 hartree instead of 3e-5."""
        m = Radial(r1); V = m.resample(s.m1.r, s.f1)/m.r; g = 2*C*C; b = -2.*s.Z**2; low = lambda H, M, n: b-1/levels(-M, H-b*M, 0, n-1)[0]
        for l, o in enumerate(s.shells):
            for k in kappas(l):
                S, T, U, W = m.matrices(l, V, k); d = 1/np.sqrt(np.diag(T)); X = d[:, None]*np.linalg.solve((T-W/(2*g))*d*d[:, None], T*d[:, None]); H, n = U+sym(T@X), len(o)
                for i, e in enumerate(zip(dirac(S, T, U, W, n)[0], low(H, S+sym(X.T@T@X)/g, n), low(H, S, n))): yield (name(i+l+1, l, k), *e)

# ---------------------------------------------------------------- hydrogen-like ions and the dive
def hydrogen(Z, n, kappa, c=C): return c*c*((1+(Z/c/(n-abs(kappa)+np.sqrt(kappa**2-(Z/c)**2)))**2)**-.5-1)
def heavy_ion(Z, l=0, kappa=-1):
    """one electron and a nucleus that is a uniform sphere of radius 1.2 (2.5 Z)^(1/3) fm"""
    R = 1.2*(2.5*Z)**(1/3)/52917.721; m = Radial(R/20, 30/Z**.5, 22); return m.matrices(l, np.where(m.r < R, -Z/(2*R)*(3-(m.r/R)**2), -Z/m.r), kappa)
def sunk(Z, l=0, kappa=-1):
    """electron levels below -2c^2, counted by an ordinary graph (`dive`)"""
    S, T, V, W = heavy_ion(Z, l, kappa); g = 2*C*C; d = 1/np.sqrt(np.diag(S)); return int((np.linalg.eigvalsh(sym(V+g*S+T@np.linalg.solve(-W/(2*g), T))*d*d[:, None]) < 0).sum())
def critical_charge(l=0, kappa=-1, a=160, b=200): return brentq(lambda Z: dirac(*heavy_ion(Z, l, kappa), 1)[0][0]+2*C*C, a, b, xtol=1e-3)

def loops(symbols=tuple(x for x in ATOMS if x != "H")):
    """valence loops in eV without and with relativity, to be used in a graph drawn by hand"""
    for x in symbols:
        a = Atom(x); n = len(a.shells[0]); row = []
        for l, i in ((2, len(a.shells[2])-1), (0, n-1), (1, n-2)):
            if i < len(a.shells[l]): row.append((name(i+l+1, l), EV*a.nr[l, None][i], *(EV*a.rel[l, k][i] for k in kappas(l))))
        yield x, row

if __name__ == "__main__":
    import sys
    if "loops" in sys.argv:
        print("valence loops in eV: without relativity -> with it (j = l-1/2, j = l+1/2)")
        for x, row in loops(): print(f"  {x:3s}"+"   ".join(f"{lab} {e0:7.2f} -> "+", ".join(f"{e:7.2f}" for e in e1) for lab, e0, *e1 in row))
        raise SystemExit
    print("theorems on random graphs: trials, violations, strict cases")
    for k, v in laws().items(): print(f"  {k:22s}{v[0]:6d}{v[1]:4d}{v[2]:7d}"); assert v[1] == 0
    m = Radial(1e-7); err = max(abs(dirac(*m.matrices(l, -Z/m.r, k), n-l)[0][-1]/hydrogen(Z, n, k)-1) for Z in (47, 79, 92) for l, k, n in ((0, -1, 1), (0, -1, 2), (1, 1, 2), (1, -2, 2), (2, -3, 3)))
    print(f"hydrogen-like ions, Z = 47, 79, 92: largest relative error against the exact Dirac levels {err:.0e}"); assert err < 1e-7
    for symbol in NIST:
        a = Atom(symbol); d, n = a.nist(); print(f"\n{symbol}: {n} levels, largest deviation from NIST {d:.0e} hartree\n  level     without      direct    indirect        both   extra mass")
        T = {}; assert d < 2e-5                               # rounding: up to 1e-5, it changes with the LAPACK library
        for lab, *e, m in a.table(): T[lab] = e, m; print(f"  {lab:6s}"+"".join(f"{x:12.4f}" for x in e)+f"{100*(m-1):10.2f} %")
        if symbol != "Pb":
            s, d = ("6s", "5d5/2") if symbol == "Au" else ("5s", "4d5/2"); print("  gap from d5/2 to s in eV:", *(f"{w} {EV*(T[s][0][i]-T[d][0][i]):.2f}" for i, w in enumerate(("without", "direct only", "indirect only", "both"))), sep="  ")
        else: print("  gap from 6s to the first 6p in eV:", *(f"{w} {EV*(T['6p1/2'][0][i]-T['6s'][0][i]):.2f}" for w, i in (("without", 0), ("with", 3))), sep="  ")
        if symbol == "Au":
            R = list(a.regular()); assert all(z < i+1e-9 and i < d+1e-6 for _, d, i, z in R)      # rounding: 1e-11 for ZORA and IORA, 1e-7 for Dirac
            print(f"  ZORA <= IORA <= Dirac in all {len(R)} levels;  1s: ZORA {R[0][3]-R[0][1]:.1f}, IORA {R[0][2]-R[0][1]:.1f};  6s: ZORA {R[5][3]-R[5][1]:.5f}")
    z = critical_charge(); assert (sunk(z-1), sunk(z+1)) == (0, 1); print(f"\n1s reaches -2c^2 at Z = {z:.1f} (nucleus of finite size); levels below the edge at Z = {z-1:.0f}, {z+1:.0f}: {sunk(z-1)}, {sunk(z+1)};  2p1/2 follows at Z = {critical_charge(1, 1, 175, 200):.1f}")
