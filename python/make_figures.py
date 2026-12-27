"""Regenerate every figure in ../figures (deterministic)."""
import os, numpy as np, scipy.linalg as sl
from draw import *
from vifx import GEOM, vectors, d_row, d_count, count_at
from organomet import SYS, run, split, carbonyl
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "figures")
ES = -10.0
def save(f, n): f.savefig(os.path.join(OUT, n+".png")); plt.close(f); print("wrote", n)

def fig_geometry():
    names = ["ML2 linear", "ML4 tetrahedral", "ML4 square planar", "ML5 trig. bipyramid", "ML5 square pyramid", "ML6 octahedral", "ML9 tricapped prism"]
    f = plt.figure(figsize=(14.5, 4.1))
    for k, g in enumerate(names):
        a = f.add_subplot(1, 7, k+1, projection="3d"); V = np.array([np.array(v)/np.linalg.norm(v) for v in vectors(g)])
        for v in V: a.plot(*np.c_[np.zeros(3), v], color="#A9A9A4", lw=2)
        a.scatter(*V.T, s=70, color=INK, depthshade=False); a.scatter(0, 0, 0, s=190, color=ABOVE, depthshade=False)
        a.set_axis_off(); a.set_box_aspect((1, 1, 1), zoom=1.45); a.view_init(18, 32); [s((-1, 1)) for s in (a.set_xlim, a.set_ylim, a.set_zlim)]
        L, r, nb, c, ok = d_count(vectors(g)); B = np.array([d_row(v) for v in V]).T; seen = (B**2).sum(1) > 1e-9
        a.set_title(g, fontsize=10.5, weight="bold", y=1.02)
        x0 = (k+.5)/7
        for i, nm in enumerate(["z²", "x²−y²", "xy", "xz", "yz"]):
            x = x0+(i-2)*.021
            f.patches.append(plt.matplotlib.patches.Ellipse((x, .2), .0125, .044, transform=f.transFigure, fc=ABOVE if seen[i] else MID, ec="none"))
            f.text(x, .125, nm, ha="center", fontsize=6.3, color=MUTE)
        f.text(x0, .045, f"{2*c} e⁻" + ("  = 18 rule" if ok else ""), ha="center", fontsize=11, weight="bold")
    f.subplots_adjust(0, .2, 1, .86, 0, 0)
    f.suptitle("Which d orbitals does the ligand set see?  Orange: pushed up.  Grey: nonbonding.  Number: strict capacity 2(L + 5 − rank)", fontsize=12, y=1.0)
    save(f, "geometry")

def fig_staircase():
    f, ax = plt.subplots(1, 3, figsize=(13, 3.9))
    for a, nm in zip(ax, ["Cr(CO)6", "Fe(C5H5)2", "Ni(CO)4"]):
        H, S, e, ne = run(*SYS[nm]); E = np.linspace(-18, -6, 361); N = [count_at(H, S, x)[0] for x in E]
        a.step(E, N, color=BELOW, lw=2, where="post"); P = ne//2
        a.axhline(P, color=MUTE, lw=1, ls=":"); a.axvspan(e[P-1], e[P], color=ABOVE, alpha=.13, lw=0)
        a.text(-17.8, P+.5, f"{P} electron pairs", fontsize=9, color=MUTE); a.text((e[P-1]+e[P])/2, min(N)+.4, "gap", ha="center", color=ABOVE, fontsize=10)
        a.set_title(nm, weight="bold", fontsize=11); a.set_xlabel("reference energy E (eV)")
    ax[0].set_ylabel("orbitals below E\n(VIF reduction of H − E·S)")
    f.suptitle("Counting without diagonalising: the plateau at the gap is the electron count", fontsize=12, y=1.02); f.tight_layout(); save(f, "staircase")

def eff(H, S, E):
    Ed, d, o = split(H, S); M = H-E*S; C = M[np.ix_(d, o)]
    D = M[np.ix_(d, d)]-C@np.linalg.solve(M[np.ix_(o, o)], C.T); return np.linalg.eigvalsh((D+D.T)/2), int((np.linalg.eigvalsh(M[np.ix_(o, o)]) < 0).sum())

def fig_effective():
    exp = {"Cr(CO)6": 6, "Cr(C6H6)2": 6, "Fe(C5H5)2": 6, "Fe(CO)5": 8, "Mn(CO)5-": 8, "Ni(CO)4": 10}
    f, a = plt.subplots(figsize=(9, 4)); lab = []
    for y, nm in enumerate(reversed(exp)):
        H, S, e, ne = run(*SYS[nm]); w, nq = eff(H, S, ES); n = int((w < 0).sum()); lab.append(nm); assert 2*(n+nq) == ne
        print("  ", nm, "rest", nq, "+ d signs", n, "= pairs", ne//2, "| formal d count", exp[nm])
        jit = np.zeros(5)
        for i in range(1, 5):
            if abs(np.arcsinh(w[i])-np.arcsinh(w[i-1])) < .06: jit[i] = jit[i-1]+.17
        a.scatter(w, y+jit, s=75, c=[BELOW if x < 0 else ABOVE for x in w], ec="white", lw=1.2, zorder=3)
        a.text(1.01, y, f"{nq} (rest) + {n} (d signs) = {nq+n} pairs", transform=a.get_yaxis_transform(), va="center", fontsize=9.5)
    a.set_xscale("symlog", linthresh=1, linscale=.7); a.axvline(0, color=INK, lw=1); a.set_yticks(range(6), lab); a.set_ylim(-.5, 5.8)
    a.set_xlabel("eigenvalues of the effective d matrix at E* = −10 eV (eV, symlog)"); a.spines["left"].set_visible(False); a.tick_params(axis="y", length=0, labelcolor=INK)
    a.text(.02, 1.0, "● below E*", color=BELOW, transform=a.transAxes, fontsize=10); a.text(.17, 1.0, "● above E*", color=ABOVE, transform=a.transAxes, fontsize=10)
    a.set_title("Five signs on the metal complete the electron count", weight="bold", fontsize=12, pad=16); save(f, "effective_d")

def octa(X, r, tail=None):
    a = [("Cr", (0, 0, 0))]
    for v in vectors("ML6 octahedral"):
        u = np.array(v); a.append((X, u*r))
        if tail: a.append((tail[0], u*(r+tail[1])))
    return a
def pushpull():
    L = {"Cl⁻": (octa("Cl", 2.35), -6), "F⁻": (octa("F", 1.90), -6), "CN⁻": (octa("C", 2.05, ("N", 1.16)), -6), "CO": (octa("C", 1.91, ("O", 1.14)), 0)}
    res = {}
    for nm, (at, q) in L.items():
        H, S, e, ne = run(at, q); Ed, d, o = split(H, S); M = H-Ed*S; lig = list(range(9, len(H)))
        w, V = sl.eigh(H[np.ix_(lig, lig)], S[np.ix_(lig, lig)]); C = M[np.ix_(d, lig)]@V
        # t2g: the d combinations with the three smallest sigma couplings = eigenvectors orthogonal to s,p and eg by symmetry
        T = C@C.T; ev, U = np.linalg.eigh(T); x = U[:, 0]     # weakest coupled = t2g (threefold)
        c = x@C; res[nm] = (float(sum(c[i]**2/(Ed-w[i]) for i in range(len(w)) if w[i] < Ed)), float(sum(c[i]**2/(w[i]-Ed) for i in range(len(w)) if w[i] > Ed)), ev)
        # observed splitting: the levels with largest d weight
        W, X = sl.eigh(H, S); pop = np.array([(X[d, i]*(S@X)[d, i]).sum() for i in range(len(W))])
        top = np.sort(W[np.argsort(-pop)[:5]]); res[nm] += (top,)
    return res
def fig_pushpull():
    R = pushpull(); f, a = plt.subplots(1, 2, figsize=(11.5, 3.9), gridspec_kw={"width_ratios": [1.5, 1]})
    for y, (nm, (pu, pl, ev, top)) in enumerate(R.items()):
        print("  ", nm, f"push {pu:.3f} pull {pl:.3f} net {pu-pl:+.3f}  d-levels {np.round(top,2)} split {top[3:].mean()-top[:3].mean():.2f}")
        a[0].barh(y+.17, pu, .3, color=ABOVE); a[0].barh(y-.17, -pl, .3, color=BELOW)
        a[0].plot([pu-pl]*2, [y-.38, y+.38], color=INK, lw=2.5)
        s = top[3:].mean()-top[:3].mean(); a[1].barh(y, s, .5, color=MUTE); a[1].text(s+.05, y, f"{s:.2f}", va="center", fontsize=10)
    a[0].axvline(0, color=INK, lw=.8); a[0].set_yticks(range(len(R)), R); a[1].set_yticks(range(len(R)), R)
    a[0].set_xlabel("shift of $t_{2g}$ at the bare d energy (eV)"); a[0].set_title("orange: donor push   blue: acceptor pull   black: net", fontsize=10)
    a[1].set_xlabel("$t_{2g}$–$e_g$ splitting in the same model (eV)"); a[1].set_title("resulting splitting", fontsize=10)
    f.suptitle("CrL₆: push against pull (extended Hückel)", weight="bold", fontsize=12); f.tight_layout(); save(f, "push_pull")

def fig_spin():
    pair = lambda t, e: max(t-3, 0)+max(e-2, 0)
    f, a = plt.subplots(1, 2, figsize=(11, 3.9)); x = np.linspace(0, 2, 200)
    for t, c, n in ((4, ABOVE, "high spin $t_{2g}^4e_g^2$  (4 unpaired)"), (5, MID, "intermediate $t_{2g}^5e_g^1$"), (6, BELOW, "low spin $t_{2g}^6$  (0 unpaired)")):
        a[0].plot(x, (6-t)*x+pair(t, 6-t), color=c, lw=2, label=n)
    a[0].axvline(1, color=MUTE, ls=":", lw=1); a[0].legend(frameon=False, fontsize=9); a[0].set_xlabel("splitting / pairing energy  Δ/P"); a[0].set_ylabel("energy / P"); a[0].set_title("d⁶", weight="bold")
    un = lambda t, e: min(t, 6-t)+min(e, 4-e); hi, lo = [], []
    for N in range(1, 11):
        cf = [(t, N-t) for t in range(7) if 0 <= N-t <= 4]
        for D, out in ((.5, hi), (1.5, lo)): out.append(un(*min(cf, key=lambda c: D*c[1]+pair(*c))))
    n = np.arange(1, 11); a[1].bar(n-.2, hi, .36, color=ABOVE, label="weak field (Δ < P)"); a[1].bar(n+.2, lo, .36, color=BELOW, label="strong field (Δ > P)")
    a[1].set_xticks(n, [f"d{k}" for k in n]); a[1].set_ylabel("unpaired electrons"); a[1].set_ylim(0, 6.6); a[1].legend(frameon=False, fontsize=9, ncol=2); a[1].set_title("they differ only for d4–d7", weight="bold"); f.tight_layout(); save(f, "spin")

def fig_spin_states():
    import spin as sp
    sets = {k: [(sp.levels(v), v[2]) for v in d.values()] for k, d in (("training (4)", sp.TRAIN), ("test (19)", sp.TEST), ("fresh (16)", sp.FRESH))}
    Js = np.arange(0, 6.01, .1); f, a = plt.subplots(1, 2, figsize=(12, 4.2), gridspec_kw={"width_ratios": [1, 1.25]})
    for (k, d), c, ls in zip(sets.items(), (MID, BELOW, ABOVE), ("--", "-", "-")):
        y = [100*np.mean([sp.moment(l, J) == m for l, m in d]) for J in Js]; a[0].plot(Js, y, color=c, lw=2, ls=ls, label=k)
    iv = sp.fit(); J = round(sum(iv)/2, 2); a[0].axvline(J, color=INK, lw=1, ls=":"); a[0].text(J+.06, 3, f"J used = {J}", fontsize=9)
    a[0].set_ylim(0, 104); a[0].set_xlabel("exchange constant J (eV)"); a[0].set_ylabel("complexes with correct spin (%)"); a[0].legend(frameon=False, fontsize=9, loc="lower center", bbox_to_anchor=(.36, .1))
    a[0].set_title("accuracy against the one parameter", fontsize=10.5)
    cell = {}
    for D, c in ((sp.TEST, BELOW), (sp.FRESH, ABOVE)):
        for nm, v in D.items(): cell.setdefault((v[2], sp.moment(sp.levels(v), J)), []).append((nm, c))
    a[1].plot([-.5, 5.5], [-.5, 5.5], color="#C9C9C4", lw=1)
    for (x, y), L in cell.items():
        for i, (nm, c) in enumerate(L): a[1].scatter(x-.3+.2*(i % 4), y+.27-.18*(i//4), s=42, color=c, ec="white", zorder=3)
        if x != y: a[1].text(x, y+.42, ", ".join(n for n, _ in L), ha="center", fontsize=8.5)
    a[1].set_xlabel("unpaired electrons, experiment"); a[1].set_ylabel("predicted"); a[1].set_xlim(-.6, 5.6); a[1].set_ylim(-.6, 5.6)
    a[1].set_title("blue: test   orange: fresh   off the line: wrong", fontsize=10.5)
    f.suptitle("Spin states from one exchange constant", weight="bold", fontsize=12); f.tight_layout(); save(f, "spin_states")

def fig_rings():
    f, a = plt.subplots(figsize=(10, 3.7))
    for N in range(3, 13):
        w = np.round(2*np.cos(2*np.pi*np.arange(N)/N), 9); u, c = np.unique(w, return_counts=True)
        for x, k in zip(u, c):
            for j in range(k): a.plot(N+np.array([-.13, .13])+(j-(k-1)/2)*.36, [-x, -x], lw=3, solid_capstyle='butt', color=BELOW if x > 1e-9 else ABOVE if x < -1e-9 else MID)
        if N % 4 == 0: a.axvspan(N-.45, N+.45, color=MID, alpha=.15, lw=0)
    a.set_xticks(range(3, 13)); a.set_xlabel("ring size N"); a.set_ylabel("π level (units of |β|)"); a.set_title("Rings: a nonbonding level appears exactly when 4 divides N", weight="bold", fontsize=12); save(f, "rings")

def fig_spin_orbit():
    from test_many import osmium, pair_levels
    f, a = plt.subplots(1, 3, figsize=(13.5, 4.3), gridspec_kw={"width_ratios": [1, 1, 1.15]})
    P = np.array([[0, 1], [.87, -.5], [-.87, -.5]]); mids = [(0, 1, "k"), (1, 2, "i"), (2, 0, "j")]
    for i, j, t in mids:
        a[0].plot(*P[[i, j]].T, color=ABOVE, lw=3, zorder=1); m = (P[i]+P[j])/2; a[0].text(*(m*1.42), t, ha="center", va="center", fontsize=16, style="italic", color=INK)
    a[0].scatter(*P.T, s=130, color=INK, zorder=2)
    for p, t, d in zip(P, ("yz", "zx", "xy"), ((0, .2), (.05, -.24), (-.05, -.24))): a[0].text(*(p+d), t, ha="center", va="center", fontsize=12)
    a[0].set_xlim(-1.4, 1.4); a[0].set_ylim(-1.05, 1.45); a[0].set_aspect("equal"); a[0].axis("off"); a[0].set_title("Spin–orbit coupling joins the three t2g\norbitals of one atom into a ring", fontsize=11)
    for x, (lev, ne, nm) in enumerate((((-2, 1, 1), 2, "Hückel ring\n(cyclopropenyl)"), ((-1, -1, 2), 4, "Möbius ring"), ((-1, -1, 2), 4, "t2g shell\n(units of ζ/2)"))):
        for k, e in enumerate(lev):
            dx = (k-(1.5 if lev[0] == -2 else .5))*.42 if e == lev[1] else 0; low = e < 0
            a[1].plot([x+dx-.17, x+dx+.17], [e, e], color=BELOW if low else ABOVE, lw=3, solid_capstyle="butt")
            if low: a[1].text(x+dx, e+.06, "↑↓", ha="center", fontsize=12)
        a[1].text(x, -2.75, f"{ne} electrons\nclose the shell", ha="center", fontsize=9.5)
    a[1].set_xticks(range(3), ("Hückel ring\n(cyclopropenyl)", "Möbius ring", "t2g shell\n(units of ζ/2)")); a[1].set_ylim(-3, 2.5); a[1].set_xlim(-.6, 2.6); a[1].set_ylabel("level"); a[1].set_title("and it is a Möbius ring", fontsize=11)
    zs = np.linspace(0, .6, 13); L = []
    for z in zs: Q, S, ne = osmium(z); L.append(pair_levels(Q, S)[ne//2-2:ne//2+1])
    L = np.array(L); a[2].plot(zs, L[:, :2], color=BELOW, lw=2); a[2].plot(zs, L[:, 2], color=ABOVE, lw=2)
    a[2].axvline(.496, color=MUTE, ls=":", lw=1); a[2].text(.485, L.max()+.02, "ζ = 4000 cm⁻¹", ha="right", fontsize=9)
    a[2].text(.3, L[6, 0]-.1, "two filled pairs (4 electrons)", color=INK, fontsize=9, ha="center", va="top"); a[2].text(.28, L[6, 2]+.06, "empty pair", color=INK, fontsize=9, ha="right")
    a[2].set_ylim(L.min()-.12, L.max()+.08); a[2].set_xlabel("spin–orbit constant ζ of osmium (eV)"); a[2].set_ylabel("level (eV)"); a[2].set_title("[OsCl₆]²⁻, extended Hückel + ζ l·s:\na gap opens at four t2g electrons", fontsize=11)
    f.tight_layout(); save(f, "spin_orbit")

def fig_many_electron():
    from multiplet import hamiltonian, spins, moment
    from test_many import star
    f, a = plt.subplots(1, 3, figsize=(13.5, 4.2)); v, Lp = .5, 2.; e = Lp/2-np.hypot(Lp/2, v); N = np.arange(1, 21)
    low = lambda M: np.linalg.eigvalsh(M)[0]
    a[0].plot(N, [1]*20, color=INK, lw=2, label="exact"); a[0].plot(N, [low(star(n, v, Lp))/(n*e) for n in N], color=ABOVE, lw=2, label="one excited pair at a time")
    a[0].plot(N, [low(star(n, v, Lp+(n-1)*e))/(n*e) for n in N], "o", color=BELOW, ms=5, label="same graph, dressed loops")
    a[0].set_ylim(0, 1.12); a[0].set_xticks((1, 5, 10, 15, 20)); a[0].set_xlabel("number of independent electron pairs"); a[0].set_ylabel("fraction of the correlation energy"); a[0].legend(frameon=False, fontsize=9, loc="lower left"); a[0].set_title("Truncation loses correlation,\none dressing restores it", fontsize=11)
    D = np.arange(10, 36, .5)
    for n, c, ls in ((4, BELOW, "-"), (5, ABOVE, "-"), (6, BELOW, "--"), (7, ABOVE, "--")):
        y = []
        for d in D: w, X = np.linalg.eigh(hamiltonian(n, d, 1, 4.5)); y.append(spins(n, None, w[:1], X[:, :1])[0]-1)
        a[1].step(D, y, where="mid", color=c, lw=2, ls=ls, label=f"d{n}")
    a[1].set_ylim(-.3, 6.4); a[1].set_xlabel("field strength Δ/B  (C = 4.5 B)"); a[1].set_ylabel("unpaired electrons (2S)"); a[1].legend(frameon=False, fontsize=9, ncol=4, loc="upper center"); a[1].set_title("Exact d-shell: all Slater determinants\nas one graph", fontsize=11)
    z = np.linspace(50, 6000, 40); a[2].plot(z, [moment(4, 30000, 500, 2250, x, 208.5) for x in z], color=BELOW, lw=2)
    a[2].axhline(8**.5, color=MUTE, ls=":", lw=1); a[2].text(6000, 8**.5+.06, "spin only, two unpaired", ha="right", fontsize=9); a[2].set_ylim(0, 4.2); a[2].set_xlabel("spin–orbit constant ζ (cm⁻¹)"); a[2].set_ylabel("effective moment, 300 K (μB)"); a[2].set_title("Low-spin d4: strong spin–orbit\ncoupling quenches the magnet", fontsize=11)
    f.tight_layout(); save(f, "many_electron")

def fig_ring_bound():
    from rings import MOL, survey, chain_ring
    names = ["butadiene", "cyclobutadiene", "benzene", "naphthalene", "azulene", "pentalene", "biphenyl", "phenalenyl", "anthracene", "pyrene", "coronene"]
    R = [survey(MOL[k], 400 if len(MOL[k]) < 30 else 200) for k in names]; y = np.arange(len(names))[::-1]
    f, a = plt.subplots(1, 3, figsize=(14.5, 4.6), gridspec_kw={"width_ratios": [1.25, 1, 1]})
    a[0].barh(y, [r[2] for r in R], .62, color="#D9D9D4", label="proved limit f"); a[0].plot([r[3] for r in R], y, "o", color=BELOW, ms=8, label="largest shift found")
    a[0].plot([r[1] for r in R], y, "|", color=ABOVE, ms=14, mew=2.5, label="number of rings"); a[0].set_yticks(y, names); a[0].set_xlabel("electron pairs crossing an energy"); a[0].set_xlim(0, 7.4)
    a[0].legend(frameon=False, fontsize=9, loc="upper right"); a[0].set_title("Any twist moves at most f pairs", fontsize=11)
    t = np.linspace(0, 2*np.pi, 121)
    for ax, M, c in ((a[1], 4, BELOW),):
        L = np.array([np.linalg.eigvalsh(-np.array([[np.exp(1j*(x/M)*(1 if (j-i) % M == 1 else -1)) if (j-i) % M in (1, M-1) else 0 for j in range(M)] for i in range(M)])) for x in t])
        for k in range(M): ax.plot(t/np.pi, L[:, k], color=c, lw=2)
        ax.axhline(0, color=MUTE, ls=":", lw=1); ax.set_xticks((0, 1, 2), ("0\nHückel", "π\nMöbius", "2π\nHückel")); ax.set_xlabel("total twist of the ring"); ax.set_ylabel("level (units of |β|)")
    a[1].set_title("Cyclobutadiene: one ring, so one pair\ncrosses zero (1 below becomes 2)", fontsize=11)
    for x, ring in enumerate((False, True)):
        p, q = chain_ring(ring); a[2].plot(np.arange(len(p)), abs(q-p), color=(BELOW, ABOVE)[x], lw=2, label=("chain of 4 atoms", "ring of 4 atoms")[x])
    a[2].legend(frameon=False, fontsize=9); a[2].set_xlabel("many-electron state (4 electrons, U = 4, V = 1)"); a[2].set_ylabel("energy change by the twist (|β|)"); a[2].set_title("Interacting electrons: spin–orbit direction\nis invisible without a ring", fontsize=11)
    f.tight_layout(); save(f, "ring_bound")

def fig_correlated():
    from correlated import check, hubbard, ring, ground, hueckel
    rng = np.random.default_rng(0); f, a = plt.subplots(1, 3, figsize=(14.5, 4.4))
    t = np.linspace(0, 1, 21)
    for n, c, nm in ((3, BELOW, "6 electrons (4n+2)"), (2, ABOVE, "4 electrons (4n)")):
        for U, ls in ((0, "-"), (4, "--")):
            W = hubbard(6, n, n, U); y = []
            for x in t: u = np.ones(6, complex); u[-1] = np.exp(1j*np.pi*x); y.append(ground(ring(6, n, n, np.ones(6), u, u, W))[0])
            y = np.array(y); a[0].plot(t, y-y.min(), color=c, ls=ls, lw=2, label=f"{nm}, U = {U}")
    a[0].set_xticks((0, .5, 1), ("Hückel", "half turn", "Möbius")); a[0].set_xlabel("twist of a six-membered ring"); a[0].set_ylabel("energy above the minimum (|β|)"); a[0].set_ylim(-.03, 2.1); a[0].legend(frameon=False, fontsize=8.5, loc="upper center", ncol=2)
    a[0].set_title("One ring, no side atoms: repulsion\nweakens the rule, never reverses it", fontsize=11)
    Us = np.linspace(0, 12, 13)
    D = np.array([check(6, 3, 3, np.ones(6), hubbard(6, 3, 3, U), rng, 0)[1:] for U in Us])
    a[1].fill_between(Us, 0, D[:, 1], color="#D9D9D4", label="proved window"); a[1].plot(Us, D[:, 0], color=BELOW, lw=2, label="exact stabilisation"); a[1].set_ylim(0, 1.2); a[1].set_xlabel("electron repulsion U (|β|)"); a[1].set_ylabel("E(Möbius) − E(Hückel)  (|β|)")
    a[1].legend(frameon=False, fontsize=9); a[1].set_title("Benzene-like ring, six electrons:\nlimit is exact at U = 0", fontsize=11)
    N = np.arange(3, 31); lev = lambda L, s: 2*np.sort(-2*np.cos((2*np.arange(L)+s)*np.pi/L))
    H = np.arange(6, 31, 4); a[2].plot(N, 2*N*(1-np.cos(np.pi/N)), color=MUTE, lw=2, label="proved cap, any interaction"); a[2].plot(H, [lev(L, 1)[:L//2].sum()-lev(L, 0)[:L//2].sum() for L in H], "o", color=BELOW, label="no repulsion, 4n+2 rings")
    a[2].set_ylim(0, 3.2); a[2].set_xlabel("ring size L (equal bonds)"); a[2].set_ylabel("stabilisation (|β|)"); a[2].legend(frameon=False, fontsize=9); a[2].set_title("Aromatic stabilisation must fade\nat least as 1/L", fontsize=11)
    f.tight_layout(); save(f, "correlated_ring")

def fig_polycycle():
    import polycycle as pc
    f, a = plt.subplots(1, 3, figsize=(14.5, 4.5)); L, E, R = pc.SK["4+6 fused"]; one = np.ones(len(E)); t = np.linspace(0, 1, 13); six = E.index(tuple(sorted(R[1][2:4])))
    for U, ls in ((0, "-"), (4, "--")):
        for same, c, nm in ((True, BELOW, "same twist (magnetic)"), (False, ABOVE, "opposite twist (spin–orbit)")):
            if U == 0 and not same: continue
            y = []
            for x in t: u = one.astype(complex); u[six] = np.exp(1j*np.pi*x); y.append(pc.energy(L, 4, 4, E, one, u, u if same else u.conj(), np.full(L, float(U))))
            y = np.array(y); a[0].plot(t, y-y[0], color=c if U else MUTE, ls=ls, lw=2, label=f"{nm}, U = {U}" if U else "either, U = 0")
    a[0].set_xticks((0, .5, 1), ("none", "half turn", "Möbius")); a[0].set_xlabel("twist of the six-membered ring"); a[0].set_ylabel("energy change (|β|)"); a[0].legend(frameon=False, fontsize=8.5); a[0].set_title("Fused 4+6 rings, 8 electrons: spin–orbit\ntwist never beats the magnetic one", fontsize=11)
    cl = pc.sign_classes(E, R); Us = (0, 1, 2, 4, 6, 8); sty = {(-1, 1): (BELOW, "-"), (1, 1): (ABOVE, "-"), (-1, -1): (BELOW, "--"), (1, -1): (ABOVE, "--")}; Y = {k: np.array([pc.energy(L, 4, 4, E, one, s, s, np.full(L, float(U))) for U in Us]) for k, s in cl.items()}; m = np.min(list(Y.values()), 0); N = {1: "Hückel", -1: "Möbius"}
    for k, y in Y.items(): a[1].plot(Us, y-m, color=sty[k][0], ls=sty[k][1], lw=2, label=f"4-ring {N[k[0]]}, 6-ring {N[k[1]]}")
    a[1].set_xlabel("repulsion U (|β|)"); a[1].set_ylabel("energy above the lowest (|β|)"); a[1].legend(frameon=False, fontsize=8.5); a[1].set_title("Equal bonds, equal U: each ring keeps\nits own rule (4n Möbius, 4n+2 Hückel)", fontsize=11)
    S = pc.free_survey(); nm = list(S)[::-1]; y = np.arange(len(nm)); val = [100*S[k][0]/S[k][1] for k in nm]; col = [ABOVE if "*" in k else BELOW for k in nm]
    a[2].hlines(y, 0, val, color=col, lw=3); a[2].scatter(val, y, color=col, s=50, zorder=3); a[2].set_yticks(y, [k.replace("*", "\n(buried atom)") for k in nm], fontsize=9); a[2].set_xlim(-.5, 16)
    for q, w in zip(y, val): a[2].text(w+.5, q, f"{w:.1f} %", va="center", fontsize=9)
    a[2].set_xlabel("violations of the ring-by-ring rule, U = 0"); a[2].set_title("Without repulsion it fails only\nwhen an atom is buried inside", fontsize=11)
    f.tight_layout(); save(f, "polycycle")

def fig_ring_reversal():
    import ring_reversal as rr
    from concurrent.futures import ProcessPoolExecutor
    P = plt.matplotlib.patches; f = plt.figure(figsize=(14.5, 5.6)); a = f.add_axes((.01, .07, .3, .76)); b = f.add_axes((.41, .13, .57, .66))
    a.set_xlim(-2.3, 2.3); a.set_ylim(-5.6, 2.2); a.set_aspect("equal"); a.set_axis_off()
    for y0, strong in ((0, False), (-3.9, True)):
        c = [(-1, y0), (1, y0)]; l = [(0, y0+.85), (0, y0-.85)]; col = BELOW if strong else ABOVE
        for p in c:
            for q in l: a.plot(*zip(p, q), color="#C9C9C4" if strong else INK, lw=2, ls=(0, (2, 2)) if strong else "-", zorder=1)
        for q, d in zip(l, (1, -1)): a.plot([q[0], q[0]+1.15], [q[1], q[1]+.35*d], color=INK, lw=4, zorder=1); a.add_patch(P.Circle((q[0]+1.15, q[1]+.35*d), .16, fc="white", ec=INK, lw=1.5, zorder=3))
        for p in c: a.add_patch(P.Circle(p, .3, fc="#D9D9D4" if strong else "white", ec=INK, lw=1.8, zorder=3)); a.annotate("", (p[0], p[1]+.23), (p[0], p[1]-.23), arrowprops=dict(arrowstyle="-|>", color=INK, lw=1.8), zorder=4)
        for q in l: a.add_patch(P.Circle(q, .2, fc=col, ec="white", lw=1.5, zorder=3))
        a.text(-2.25, y0+1.72, "strong repulsion, U > 2τ" if strong else "weak repulsion, U < 2τ", fontsize=10.5, weight="bold")
        a.text(0, y0-1.62, "centres frozen: the ring counts 2 atoms → Hückel" if strong else "the ring counts all 4 atoms → Möbius", ha="center", fontsize=9.5)
        if not strong: a.text(1.42, y0+.02, "centre\n(U)", fontsize=8.5, color=MUTE, va="center"); a.text(.42, y0+1.22, "τ", fontsize=11); a.text(1.38, y0+1.12, "side atom", fontsize=8.5, color=MUTE); a.text(-.3, y0+1.13, "linker", fontsize=8.5, color=MUTE, ha="center")
    lo, hi = .02, 20; C = {"Hückel": BELOW, "Möbius": ABOVE}
    for y, m in enumerate(range(2, 9)):
        e = [lo, *rr.flips(m), hi]
        for k, (x0, x1) in enumerate(zip(e, e[1:])):
            w = rr.winner(m, (x0*x1)**.5); n = 2*m-2*k; b.barh(y, x1-x0, left=x0, height=.62, color=C[w], ec="white", lw=2, zorder=2)
            if np.log(x1/x0) > .45: b.text((x0*x1)**.5, y+.01, n, ha="center", va="center", color="white", fontsize=10.5, weight="bold", zorder=4)
    with ProcessPoolExecutor(3) as pool: got = rr.survey(pool)
    for (m, u, g), x in got.items(): b.plot(u, m-2-.31, "^", ms=8, color=C["Möbius" if x > 0 else "Hückel"], mec="white", mew=1.3, zorder=5, clip_on=False)
    b.set_xscale("log"); b.set_xlim(lo, hi); b.set_ylim(6.6, -.75); b.set_yticks(range(7), [f"{2*m} atoms" for m in range(2, 9)]); b.tick_params(axis="y", length=0, labelcolor=INK); b.spines["left"].set_visible(False)
    b.set_xticks((.02, .1, 1, 10), ("0.02", "0.1", "1", "10")); b.set_xlabel("repulsion on the centres, U / 2τ"); b.set_ylabel("ring of centres and linkers")
    b.legend(handles=[P.Patch(color=BELOW, label="Hückel ring lower"), P.Patch(color=ABOVE, label="Möbius ring lower"), plt.Line2D([], [], marker="^", ls="", ms=8, color=MUTE, mec="white", label="exact diagonalisation (same colours)")], frameon=False, ncol=3, fontsize=9.5, loc="lower left", bbox_to_anchor=(-.01, 1.0))
    b.set_title("Number in a bar: ring size whose usual rule applies", fontsize=11, pad=32, loc="left")
    f.suptitle("Growing repulsion acts as if the ring lost two atoms at a time", fontsize=14, weight="bold", y=.985); save(f, "ring_reversal")

def fig_relativity():
    import dirac as dc
    P = plt.matplotlib.patches; f = plt.figure(figsize=(14, 11.2)); GOLD, SEA = "#D9D9D4", "#EDEDE9"
    a, b, c, c2, d = (f.add_axes(r) for r in ((.02, .53, .45, .36), (.575, .565, .4, .31), (.06, .06, .115, .36), (.2, .06, .25, .36), (.575, .06, .4, .36)))
    # the move
    a.set_xlim(-1.3, 10.7); a.set_ylim(-1.0, 6.7); a.set_aspect("equal"); a.set_axis_off(); L = dict(solid_capstyle="round", zorder=1)
    for x in (1.1, 4.1): a.plot([x, x], [4.3, 1.3], color=INK, lw=2.2, **L); a.add_patch(P.Circle((x, 1.3), .4, fc="#5A5A55", ec="white", lw=2, zorder=3))
    a.plot([1.1, 4.1], [4.3]*2, color=INK, lw=2.2, **L); a.plot([1.1, 4.1], [1.3]*2, color=ABOVE, lw=4, **L)
    for x, r in ((1.1, .4), (4.1, .4), (7.4, .58), (9.8, .58)): a.add_patch(P.Circle((x, 4.3), r, fc=BELOW, ec="white", lw=2, zorder=3))
    a.plot([7.4, 9.8], [4.3]*2, color=INK, lw=2.2, **L); a.annotate("", (6.55, 4.3), (4.85, 4.3), arrowprops=dict(arrowstyle="-|>", color=INK, lw=2)); a.text(5.68, 4.62, "remove the\nshadows first", ha="center", fontsize=10.5)
    a.text(2.6, 5.05, "orbitals", ha="center", fontsize=11.5, weight="bold"); a.text(.85, 2.8, "kinetic\nenergy", ha="right", va="center", fontsize=10); a.text(2.6, 2.35, "spin–orbit\ncoupling:\na quaternion", ha="center", va="center", fontsize=10)
    a.text(2.6, .42, "shadows, near −2c²", ha="center", va="center", fontsize=11.5, weight="bold"); a.text(2.6, -.12, "each one counts as one filled level", ha="center", va="center", fontsize=10, color=MUTE)
    a.text(8.6, 5.25, "ordinary graph,\nheavier electron", ha="center", fontsize=11.5, weight="bold"); a.text(8.6, 3.15, "mass = 1 + (E − V) / 2c²", ha="center", va="center", fontsize=12); a.text(8.6, 2.2, "V: between the lowest and the\nhighest potential the shadows see", ha="center", va="center", fontsize=10, color=MUTE)
    a.set_title("One new rule: every orbital has a shadow", fontsize=12.5, weight="bold", loc="left", x=.02)
    # extra mass
    au = dc.Atom("Au"); T = {k: (e, 100*(m-1)) for k, *e, m in au.table()}; rows = ["s", "p1/2", "p3/2", "d3/2", "d5/2", "f5/2", "f7/2"]
    for y, r in enumerate(rows):
        b.axhline(y, color="#E4E4DF", lw=1, zorder=0)
        row = sorted((m, k) for k, (_, m) in T.items() if k[1:] == r); lift, last = 0, -9
        for m, k in row:
            lift = {0: -.36, -.36: .36, .36: 0}[lift] if m-last < .36 else 0; last = m
            b.plot(m, y+lift, "o", ms=12.5, color=ABOVE if k in ("6s", "5d3/2", "5d5/2") else BELOW, mec="white", mew=1.5, zorder=3); b.text(m, y+lift, k[0], color="white", ha="center", va="center", fontsize=8.5, weight="bold", zorder=4)
    b.set_ylim(6.6, -.7); b.set_xlim(-.3, 13.5); b.set_yticks(range(7), ["s", "p½", "p³⁄₂", "d³⁄₂", "d⁵⁄₂", "f⁵⁄₂", "f⁷⁄₂"]); b.tick_params(axis="y", length=0, labelcolor=INK, labelsize=12); b.spines["left"].set_visible(False); b.set_xlabel("extra mass of the electron (%)")
    b.set_title("How much heavier are the electrons of gold?", fontsize=12.5, weight="bold", loc="left", x=-.08, pad=26); b.text(-.08, 1.03, "number in a dot: main shell n", transform=b.transAxes, fontsize=10, color=MUTE)
    b.legend(handles=[plt.Line2D([], [], marker="o", ls="", ms=11, color=x, mec="white", label=l) for x, l in ((ABOVE, "valence"), (BELOW, "core"))], frameon=False, ncol=1, loc="lower right", fontsize=10)
    # silver and gold
    ag = {k: e for k, *e, _ in dc.Atom("Ag").table()}
    for ax, tab, s, dd, cols, tt in ((c, ag, "5s", "4d", (0, 3), "Silver"), (c2, {k: v[0] for k, v in T.items()}, "6s", "5d", (0, 1, 2, 3), "Gold")):
        for k, col in ((s, ABOVE), (dd+"3/2", BELOW), (dd+"5/2", BELOW)):
            y = [dc.EV*tab[k][i] for i in cols]
            for x, v in enumerate(y): ax.plot([x-.3, x+.3], [v, v], color=col, lw=3.2, solid_capstyle="butt", zorder=3)
            for x in range(len(y)-1): ax.plot([x+.3, x+.7], y[x:x+2], color=col, lw=1, alpha=.55, zorder=2)
        for x in (0, len(cols)-1):
            lo, hi = dc.EV*tab[dd+"5/2"][cols[x]], dc.EV*tab[s][cols[x]]; big = hi-lo > 1
            if big: ax.annotate("", (x, hi-.04), (x, lo+.04), arrowprops=dict(arrowstyle="<->", color=INK, lw=1.2, shrinkA=0, shrinkB=0))
            ax.text(x+.07 if big else x, (lo+hi)/2 if big else hi+.16, f"{hi-lo:.2f}", fontsize=10.5, va="center" if big else "bottom", ha="left" if big else "center", weight="bold")
        ax.set_ylim(-11.9, -3.2); ax.set_xlim(-.45, len(cols)-.55); ax.set_xticks(range(len(cols)), ["without", "with"] if len(cols) == 2 else ["without", "mass\nonly", "screening\nonly", "with\nboth"], fontsize=10); ax.tick_params(axis="x", length=0, labelcolor=INK); ax.set_title(tt, fontsize=11.5)
    c.set_ylabel("level (eV)"); c2.set_yticklabels([]); c2.spines["left"].set_visible(False); c2.tick_params(axis="y", length=0)
    c2.legend(handles=[plt.Line2D([], [], color=x, lw=3.2, label=l) for x, l in ((ABOVE, "valence s"), (BELOW, "valence d"))], frameon=False, loc="lower right", fontsize=10); f.text(.025, .462, "Without relativity gold has the d–s gap of silver (eV)", fontsize=12.5, weight="bold")
    # 1s against Z
    g = 2*dc.C**2; Z = np.linspace(1, 137, 300); E = dc.hydrogen(Z, 1, -1)/g; z0 = dc.critical_charge(); zz = np.r_[np.linspace(60, z0-.4, 24), z0]
    d.axhspan(-1.14, -1, color=SEA, zorder=0); d.text(4, -1.07, "the sea: shadow levels", va="center", fontsize=10.5, color=MUTE)
    d.plot(np.linspace(1, 175, 200), -np.linspace(1, 175, 200)**2/2/g, color=MID, lw=2); d.plot(Z, E, color=BELOW, lw=2.4); d.plot(Z, E/(1+E), color=ABOVE, lw=2)
    d.plot(zz, [dc.dirac(*dc.heavy_ion(z), 1)[0][0]/g for z in zz], color=BELOW, lw=2, ls=(0, (4, 2))); d.plot(z0, -1, "o", ms=9, color=BELOW, mec="white", mew=1.5, zorder=5, clip_on=False)
    d.annotate(f"1s dives at Z = {z0:.0f}", (z0, -1), (118, -1.07), fontsize=10.5, va="center", ha="left"); d.axvline(79, color="#C9C9C4", lw=1, zorder=0); d.text(78, -.93, "gold", ha="right", fontsize=10, color=MUTE)
    for x, y, s_, col, ha in ((140, -.2, "Schrödinger", MUTE, "left"), (112, -.36, "Dirac,\npoint nucleus", BELOW, "right"), (158, -.5, "Dirac, nucleus\nof real size", BELOW, "left"), (126, -.6, "ZORA", ABOVE, "right")): d.text(x, y, s_, color=INK, fontsize=10.5, ha=ha, va="center")
    d.set_xlim(0, 190); d.set_ylim(-1.14, .02); d.set_yticks((0, -.25, -.5, -.75, -1), ("0", "−0.25", "−0.5", "−0.75", "−1")); d.set_xlabel("nuclear charge Z"); d.set_ylabel("1s level of a one-electron ion, E / 2c²"); d.set_title("1s level: ZORA below Dirac, Dirac below Schrödinger", fontsize=12.5, weight="bold", loc="left", x=-.08)
    f.suptitle("Relativity gives every orbital a shadow and every electron some extra mass", fontsize=15.5, weight="bold", y=.965); save(f, "relativity")

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    print(storyboard("C1=CC2=CC=CC=C12", os.path.join(OUT, "reduction.png"), "Benzocyclobutadiene"))
    print(storyboard("C1=CC2=CC=CC2=C1", os.path.join(OUT, "reduction_pentalene.png"), "Pentalene"))
    fig_geometry(); fig_staircase(); fig_effective(); fig_pushpull(); fig_spin(); fig_spin_states(); fig_rings(); fig_spin_orbit(); fig_many_electron(); fig_ring_bound(); fig_correlated(); fig_polycycle(); fig_ring_reversal(); fig_relativity()
