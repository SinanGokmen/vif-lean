"""Figures of the one law: a count changes only where a level touches E.
    python law_figures.py                 all of them
    python law_figures.py one_law magnet  only these"""
import os, sys, numpy as np
from draw import *
P = plt.matplotlib.patches
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "figures")
ROOM, GREEN, STAR, OPEN = "#F1F1ED", "#009E73", "#009E73", "#CC79A7"     # STAR, OPEN: the two colours of the atoms
def save(f, n): f.savefig(os.path.join(OUT, n + ".png")); plt.close(f); print("wrote", n)


# ---- one picture for all roads: lines are levels, dashed lines are walls, the big sign names the room --------
def rooms(ax, x, levels, walls, names, ylim, title, sub, xlabel, lw=2.):
    edge = [x[0], *walls, x[-1]]
    for i, n in enumerate(names):
        if i % 2: ax.axvspan(edge[i], edge[i + 1], color=ROOM, lw=0, zorder=0)
        ax.text((edge[i] + edge[i + 1]) / 2, .965, n, transform=ax.get_xaxis_transform(), ha="center", va="top", fontsize=17, weight="bold", zorder=5, bbox=dict(fc=ROOM if i % 2 else "white", ec="none", pad=2.5))
    ax.axhline(0, color=INK, lw=1, zorder=1); top = ylim[0] + .86 * (ylim[1] - ylim[0])
    for y in levels:
        y = np.where(y > top, np.nan, y)                     # the strip at the top belongs to the names
        ax.plot(x, np.where(y <= 0, y, np.nan), color=BELOW, lw=lw, zorder=3, solid_capstyle="butt"); ax.plot(x, np.where(y >= 0, y, np.nan), color=ABOVE, lw=lw, zorder=3, solid_capstyle="butt")
    for w in walls: ax.axvline(w, color=INK, lw=1.3, ls=(0, (3.2, 2.2)), zorder=2); ax.plot(w, 0, "o", ms=8, color=INK, mec="white", mew=1.6, zorder=6, clip_on=False)
    ax.set_xlim(x[0], x[-1]); ax.set_ylim(*ylim); ax.set_xlabel(xlabel); ax.set_title(title, fontsize=13, weight="bold", loc="left", pad=24); ax.text(0, 1.035, sub, transform=ax.transAxes, fontsize=10, color=MUTE)


def road_energy():
    A = np.roll(np.eye(6), 1, 0); e = np.linalg.eigvalsh(-A - A.T); x = np.linspace(-3, 3, 601)
    return x, [q - x for q in e], [-2, -1, 1, 2], "0 1 3 5 6".split(), (-3, 4)


def road_reaction(k=2):
    from reactions import ring_graph
    t = np.linspace(0, 1, 401); s = np.array([np.sort(np.linalg.svd(ring_graph(q, k, 1), compute_uv=False)) for q in t])
    if k == 2: s[:, 0] = abs(1 - 2 * t)
    return t, [z * y for y in s.T for z in (-1, 1)]


def road_place(k=.1):
    import radicals as r
    p = r.hexagons(r.GOBLET); s, _, (A, c) = r.steps(p, k, np.pi / 2); u = p[:, 1]; x = np.linspace(u.min() - .8, u.max() + .8, 361)
    e = np.array([np.linalg.eigvalsh(r.probe(A, c, u - q, k)) for q in x]); w = [q for q, *_ in s]; n = [str(int((e[abs(x - q).argmin()] < 0).sum())) for q in (x[0], 0, x[-1])]
    return x, [y for y in e.T if abs(y).min() < .8], w, n, (-.75, 1.05)


def road_wave():
    import metal as m
    s = m.Metal(*m.GOLD, 1).scf(); way = "LGXWKG"; pts = [np.array(m.POINTS[q], float) for q in way]; K, x, tick = [], [], [0.]
    pts[-2:] = [np.array((.75, 0, .75)), np.zeros(3)]        # K next to W = (1/2, 0, 1)
    for a, b in zip(pts, pts[1:]): L = np.linalg.norm(b - a); t = np.linspace(0, 1, int(130 * L), endpoint=False); K.append(a + t[:, None] * (b - a)); x.append(tick[-1] + t * L); tick.append(tick[-1] + L)
    K, x = np.concatenate(K), np.concatenate(x); e = m.EV * (s.bands(s.par, s.lines(K), False) - s.mu); N = (e < 0).sum(1); i = np.flatnonzero(np.diff(N))
    return x, list(e.T[::2]), [(x[j] + x[j + 1]) / 2 for j in i], [str(N[0]), *(str(N[j + 1]) for j in i)], (-10.8, 8), tick, way


def road_light(E=-5.):
    import dirac as d
    real, x, y = d.C, np.linspace(0, 1, 11), []; Z, sh = d.ATOMS["Au"]
    for q in x:
        d.C = real / np.sqrt(q) if q else real; lev = d.scf(Z, sh, int(q > 0))[0]
        y.append([lev[2, 2 if q else None][2], lev[2, -3 if q else None][2], lev[0, -1 if q else None][5]])
    d.C = real; y = d.EV * np.array(y) - E; f = np.linspace(0, 1, 401); y = [np.polyval(np.polyfit(x, a, 6), f) for a in y.T]
    return f, y, [f[abs(y[2]).argmin()]], ["10", "12"], (-3.9, 2.4)


def road_repulsion(name="trimethylenemethane"):
    from magnet import MOLECULES, hamiltonian
    L, lines, _ = MOLECULES[name]; U = np.linspace(0, 12, 121); out = []
    for u in U:
        e = [list(np.linalg.eigvalsh(hamiltonian(L, lines, np.full(L, u), a).toarray())) for a in (2, 3, 4)]
        for q in e[1]: e[0].pop(int(np.argmin(np.abs(np.array(e[0]) - q))))    # the states left with M = 0 only are singlets
        out.append([max(min(e[0]) - e[1][0], 0), e[2][0] - e[1][0]])
    return U, list(np.array(out).T)


def fig_one_law():
    f, ax = plt.subplots(2, 3, figsize=(14.6, 9.6)); (a, b, c), (g, h, r) = ax
    x, y, w, n, lim = road_energy(); rooms(a, x, y, w, n, lim, "Energy", "benzene: the walls are its levels", "reference energy E (|β|)"); a.set_ylabel("levels of the graph H − E·S")
    x, y = road_reaction(); rooms(b, x, y, [.5], ["sign +", "sign −"], (-1.35, 1.75), "Reaction", "two ethylenes to cyclobutane: a wall, so forbidden", "progress of the reaction"); b.set_ylabel("level − E (|β|)")
    x, y, w, n, lim = road_place(); rooms(c, x, y, w, n, lim, "Place", "Clar goblet: each wall is a hidden radical", "position of the moving line (bond lengths)"); c.set_ylabel("level − E (|β|)")
    x, y, w, n, lim, tick, way = road_wave(); rooms(g, x, y, w, n, lim, "Wave vector", "gold crystal: the count changes, so gold is a metal", "way through the wave vectors"); g.set_xticks(tick, [q.replace("G", "Γ") for q in way]); g.set_ylabel("level − Fermi energy (eV)")
    x, y, w, n, lim = road_light(); rooms(h, x, y, w, n, lim, "Speed of light", "gold atom: relativity pulls 6s below E", "strength of relativity, (137 / c)²"); h.set_ylabel("level − E (eV), E = −5 eV")
    for q, i, t, dy in ((.03, 2, "6s", .17), (.82, 1, "5d$_{5/2}$", .3), (.86, 0, "5d$_{3/2}$", .17)): h.text(q, y[i][abs(x - q).argmin()] + dy, t, fontsize=10)
    x, y = road_repulsion(); rooms(r, x, y, [], ["spin 1"], (-.55, 4.3), "Repulsion", "trimethylenemethane: no wall for U > 0, the spin stays 1", "repulsion U (|β|)"); r.set_ylabel("energy − lowest energy (|β|)")
    for q, i, t, dy in ((8.3, 1, "spin 2", .14), (8.3, 0, "spin 0", .14)): r.text(q, y[i][abs(x - q).argmin()] + dy, t, fontsize=10)
    f.legend(handles=[plt.Line2D([], [], color=BELOW, lw=2.4, label="level below E"), plt.Line2D([], [], color=ABOVE, lw=2.4, label="level above E"),
                      plt.Line2D([], [], color=INK, lw=1.3, ls=(0, (3.2, 2.2)), marker="o", ms=8, mec="white", mew=1.6, label="wall: a level touches E"), plt.Line2D([], [], ls="", marker="$12$", ms=17, color=INK, label="name of the room")],
             frameon=False, ncol=4, fontsize=11, loc="upper center", bbox_to_anchor=(.5, .945), handlelength=2.6, columnspacing=2.6)
    f.suptitle("One law, six roads: a count changes only where a level touches E", fontsize=17, weight="bold", y=.985); f.subplots_adjust(.05, .065, .985, .81, .2, .5); save(f, "one_law")


def fig_reactions():
    import reactions as r
    f = plt.figure(figsize=(14.8, 5.5)); a, b, m, c = (f.add_axes(q) for q in ((.045, .13, .175, .63), (.25, .13, .175, .63), (.49, .13, .2, .63), (.815, .13, .175, .63)))
    for ax, k, n, w, t, sub in ((a, 2, ["sign +", "sign −"], [.5], "[2+2]: a wall", "two nonbonding orbitals, forbidden"), (b, 3, ["sign +"], [], "[4+2]: no wall", "Diels–Alder, allowed")):
        x, y = road_reaction(k); rooms(ax, x, y, w, n, (-1.3, 1.6), t, sub, "progress of the reaction")
    a.set_ylabel("level − E (|β|)"); b.set_yticklabels([])
    T, F = np.linspace(0, 1, 121), np.linspace(-1, 1, 121); G = r.gap_map(2, 1, T, np.pi * F); hue = plt.matplotlib.colors.LinearSegmentedColormap.from_list("blue", ["#06283D", "#0B5C8C", "#4C9CCB", "#A9D2EA", "#EAF4FA"])
    im = m.imshow(G, origin="lower", extent=(0, 1, -1, 1), aspect="auto", cmap=hue, vmin=0, vmax=1); t = np.linspace(.02, .98, 100)
    m.plot([.02, .98], [0, 0], color="white", lw=2, ls=(0, (3, 2))); m.plot(t, .62 * np.sin(np.pi * t), color="white", lw=2.4); m.plot(.5, 0, "o", ms=11, color=ABOVE, mec="white", mew=1.8)
    m.annotate("wall", (.5, 0), (.5, -.2), ha="center", va="top", color="white", fontsize=11, weight="bold"); m.text(.5, .7, "way around, never\na level at E", ha="center", va="bottom", fontsize=9.5, color=INK)
    m.set_xlabel("progress of the reaction"); m.set_ylabel("phase of the closing bond (π)"); m.set_title("With phases a wall is only a point", fontsize=13, weight="bold", loc="left", pad=24); m.text(0, 1.035, "[2+2] ring: the ban holds for real bonds only", transform=m.transAxes, fontsize=10, color=MUTE)
    for q in m.spines.values(): q.set_visible(False)
    q = f.add_axes((.70, .13, .008, .63)); bar = f.colorbar(im, cax=q); bar.outline.set_visible(False); q.tick_params(length=0); q.set_ylabel("distance of the nearest level from E (|β|)")
    U = np.linspace(0, 16, 33)
    for k, col, nm, y0 in ((2, ABOVE, "[2+2]", 1.7), (3, BELOW, "[4+2]", .35)): y = [r.cost(k, .5, u) for u in U]; c.semilogy(U, y, color=col, lw=2.2, label=nm)
    c.set_xlabel("repulsion U (|β|)"); c.set_ylabel("E(wrong ring) − E(right ring) (|β|)"); c.set_xlim(0, 16); c.grid(axis="y", color="#E4E4DF", lw=.8); c.set_axisbelow(True); c.legend(frameon=False, loc="upper right", fontsize=11)
    c.set_title("Repulsion never reverses the rule", fontsize=13, weight="bold", loc="left", pad=24); c.text(0, 1.035, "price of the wrong ring, half way", transform=c.transAxes, fontsize=10, color=MUTE)
    f.suptitle("The Woodward–Hoffmann rule is a sign: reactant and product are in one room, or a wall stands between them", fontsize=15, weight="bold", y=1.0); save(f, "reactions")


def molecule(ax, p, A, c, w=None, size=700, base=5.5):
    for i, j in zip(*np.nonzero(np.triu(A))): ax.plot(*p[[i, j]].T, color="#B9B9B3", lw=1.6, zorder=1, solid_capstyle="round")
    col = np.where(c > 0, STAR, OPEN); ax.scatter(*p.T, s=base ** 2, c=col, zorder=3, lw=0, clip_on=False)
    if w is not None: ax.scatter(*p.T, s=size * w, c=col, zorder=2, lw=0, alpha=.55, clip_on=False)
    ax.set_axis_off()


def fig_radicals(k=.1):
    import radicals as r
    f = plt.figure(figsize=(14.6, 6.9)); W = (.235, .335, .235); x0 = (.055, .36, .76)
    names = (("triangulene", "Triangulene", "two radicals of the same colour: parallel spins"), ("Clar goblet", "Clar goblet", "whole count 19 = 19, yet two radicals of different colours: opposite spins"), ("coronene", "Coronene", "no wall, no radical"))
    for (nm, t, sub), x, w in zip(names, x0, W):
        p = r.hexagons(r.MOLECULES[nm]); s, (z, N), (A, c) = r.steps(p, k, np.pi / 2, 260); q = np.stack([p[:, 1], -p[:, 0]], 1); lim = (z[0] - .5, z[-1] + .5)
        a, b = f.add_axes((x, .37, w, .4)), f.add_axes((x, .1, w, .2)); molecule(a, q, A, c, sum(o for *_, o in s) if s else None, 1500); a.set_xlim(*lim); u = (lim[1] - lim[0]) * .4 * 6.9 / (w * 14.6) / 2; a.set_ylim(-u, u)
        for y, d, o in s:
            f.add_artist(P.ConnectionPatch((y, 0), (y, 1), b.get_xaxis_transform(), a.get_xaxis_transform(), color=INK, lw=1.2, ls=(0, (3.2, 2.2)), zorder=1))
        for xa, d in [(y, int(np.sign((o * c).sum()))) for y, _, o in s]:                                 # spin: up on starred, down on unstarred atoms
            a.annotate("", (xa, 1.09 + .06 * d), (xa, 1.09 - .06 * d), xycoords=a.get_xaxis_transform(), arrowprops=dict(arrowstyle="-|>", lw=2.6, color=INK, mutation_scale=17), annotation_clip=False)
        b.step(z, N, where="mid", color=INK, lw=2); b.set_xlim(*lim); lo, hi = N.min(), N.max(); b.set_ylim(lo - .7, max(hi, lo + 1) + .7); b.set_yticks(range(int(lo), int(max(hi, lo + 1)) + 1)); b.grid(axis="y", color="#E4E4DF", lw=.8); b.set_axisbelow(True); b.set_xlabel("position of the moving line (bond lengths)")
        for y, *_ in s: b.plot(y, (N[z < y][-1] + N[z > y][0]) / 2, "o", ms=8, color=INK, mec="white", mew=1.5, zorder=4)
        if nm == "triangulene": b.set_ylabel("count below E")
        f.text(x, .905, t, fontsize=13, weight="bold"); f.text(x, .87, sub, fontsize=10, color=MUTE)
    f.legend(handles=[plt.Line2D([], [], ls="", marker="o", ms=9, color=STAR, label="starred atoms"), plt.Line2D([], [], ls="", marker="o", ms=9, color=OPEN, label="unstarred atoms"), plt.Line2D([], [], ls="", marker="o", ms=17, color="#BDBDB7", label="disc: share of the unpaired electron"), plt.Line2D([], [], color=INK, lw=1.2, ls=(0, (3.2, 2.2)), label="wall")],
             frameon=False, ncol=4, fontsize=10.5, loc="lower center", bbox_to_anchor=(.5, -.045), columnspacing=2.4)
    f.suptitle("A moving line counts the radicals and shows where they sit", fontsize=16, weight="bold", y=1.0); save(f, "radicals")


def fig_magnet():
    import magnet as g
    f = plt.figure(figsize=(14.8, 6.0)); h = [np.array([np.sin(k * np.pi / 3), np.cos(k * np.pi / 3)]) for k in range(6)]
    for y0, nm, t, j, turn in ((.46, "m-xylylene", "m-xylylene: 5 and 3, two spins are left over", 2, -1), (.04, "p-xylylene", "p-xylylene: 4 and 4, no spin is left over", 3, 1.5)):
        L, lines, _ = g.MOLECULES[nm]; p = np.array(h + [2 * h[0], 2 * h[j]]); c = g.colours(L, lines); c = c * (1 if (c > 0).sum() >= (c < 0).sum() else -1); A = np.zeros((L, L), int)
        for i, q, _ in lines: A[i, q] = A[q, i] = 1
        t0 = turn * np.pi / 3; p = p @ np.array([[np.cos(t0), -np.sin(t0)], [np.sin(t0), np.cos(t0)]]); a = f.add_axes((.02, y0, .25, .34)); molecule(a, p, A, c, base=11); a.set_aspect("equal")
        for (x, y), s in zip(p, c): a.annotate("", (x, y + .36 * s), (x, y - .36 * s), arrowprops=dict(arrowstyle="-|>", lw=2.3, color=INK, mutation_scale=14, shrinkA=0, shrinkB=0), zorder=5)
        a.set_xlim(-2.6, 2.6); a.set_ylim(-1.5, 1.5); f.text(.03, y0 + .355, t, fontsize=11)
    f.text(.03, .9, "Neighbours point opposite ways", fontsize=13, weight="bold")
    b = f.add_axes((.335, .13, .22, .70))
    for nm, col, mk, dx in (("m-xylylene", ABOVE, "o", -.05), ("p-xylylene", BELOW, "s", .05)):
        L, lines, _ = g.MOLECULES[nm]; E = g.floors(L, lines, np.full(L, 4.)); M = np.arange(L + 1) - L / 2; i = abs(M) <= 3; b.plot(M[i], (E - E.min())[i], color=col, lw=1.6, alpha=.5); b.plot(M[i] + dx, (E - E.min())[i], mk, ms=9, color=col, mec="white", mew=1.3, label=nm, zorder=3)
    b.axhline(0, color="#C9C9C4", lw=1, zorder=0); b.set_xlabel("spin along an axis"); b.set_ylabel("lowest energy − ground state (|β|)"); b.set_xticks(range(-3, 4)); b.legend(frameon=False, loc="upper center", fontsize=11)
    b.set_title("Flat exactly between the two numbers", fontsize=13, weight="bold", loc="left", pad=24); b.text(0, 1.035, "exact diagonalisation, U = 4|β|", transform=b.transAxes, fontsize=10, color=MUTE)
    c = f.add_axes((.80, .13, .185, .70))
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()): gap = g.real_molecules()
    nm = list(gap); c.barh(range(len(nm)), [gap[n] for n in nm], height=.55, color=BELOW); c.set_yticks(range(len(nm)), nm); c.tick_params(axis="y", length=0, labelcolor=INK); c.set_ylim(len(nm) - .4, -1.); c.spines["left"].set_visible(False)
    for y, n in enumerate(nm):
        cc = g.colours(*g.MOLECULES[n][:2]); d = abs(int(cc.sum())); c.text(gap[n] + .03, y, f"{gap[n]:.2f}", va="center", fontsize=9.5); c.text(-.93, y, g.half(d), transform=plt.matplotlib.transforms.blended_transform_factory(c.transAxes, c.transData), va="center", ha="center", fontsize=11, weight="bold")
    c.text(-.93, -.7, "spin", transform=plt.matplotlib.transforms.blended_transform_factory(c.transAxes, c.transData), ha="center", va="center", fontsize=10, color=MUTE); c.set_xlim(0, 1.9); c.set_xlabel("price of one more turned spin (|β|)")
    c.set_title("Ten real molecules", fontsize=13, weight="bold", loc="left", pad=24, x=-.98); c.text(-.98, 1.035, "count = exact diagonalisation = experiment", transform=c.transAxes, fontsize=10, color=MUTE)
    f.legend(handles=[plt.Line2D([], [], ls="", marker="o", ms=10, color=STAR, label="starred atoms"), plt.Line2D([], [], ls="", marker="o", ms=10, color=OPEN, label="unstarred atoms")], frameon=False, ncol=2, fontsize=10.5, loc="lower left", bbox_to_anchor=(.02, -.045))
    f.suptitle("The spin of a molecule is a count, for any repulsion", fontsize=16, weight="bold", y=1.03); save(f, "magnet")


def fig_gold_colour():
    import colour as c
    R = c.everything(); f = plt.figure(figsize=(14.4, 5.9)); a = f.add_axes((.05, .15, .41, .66))
    for lab, col in zip(c.LABELS, (BELOW, ABOVE, GREEN)): a.plot(c.LAM, 100 * R["Au", lab]["R"], color=col, lw=2.2, label=lab)
    t = np.array([q for q in c.MEASURED["Au"] if .38 < q[0] < .78]); n = t[:, 1] + 1j * t[:, 2]; a.plot(1000 * t[:, 0], 100 * abs((n - 1) / (n + 1)) ** 2, "o", ms=7, color=INK, mec="white", mew=1.2, label="measured (Johnson and Christy)")
    a.set_xlim(380, 780); a.set_ylim(30, 102); a.set_xlabel("wavelength (nm)", labelpad=6); a.set_ylabel("reflected light (%)"); a.grid(axis="y", color="#E4E4DF", lw=.8); a.set_axisbelow(True); a.tick_params(axis="x", length=0, pad=15); a.legend(frameon=False, loc="lower right", fontsize=10.5)
    M = np.array([[3.2404542, -1.5371385, -.4985314], [-.969266, 1.8760108, .041556], [.0556434, -.2040259, 1.0572252]]); sp = np.clip((M @ c.cmf(np.linspace(380, 780, 400))).T, 0, None); sp /= sp.max(1, keepdims=True) + .12
    q = f.add_axes((.05, .125, .41, .018)); q.imshow(sp[None] ** .6, aspect="auto"); q.set_axis_off(); f.text(.05, .855, "How gold reflects light", fontsize=13, weight="bold")
    b = f.add_axes((.51, .09, .48, .76)); b.set_xlim(0, 4); b.set_ylim(0, 2.2); b.set_axis_off(); b.add_patch(P.FancyBboxPatch((0, .02), 3.98, 1.98, boxstyle="round,pad=0,rounding_size=.05", fc="#77777A", ec="none"))
    for i, (m, nm) in enumerate((("Au", "Gold"), ("Ag", "Silver"))):
        b.text(.1, 1.9 - i * .98, nm, color="white", weight="bold", fontsize=12, va="center")
        for j, lab in enumerate(c.LABELS):
            x, y = .1 + j * .97, 1.29 - i * .98; b.add_patch(P.FancyBboxPatch((x, y), .84, .52, boxstyle="round,pad=0,rounding_size=.05", fc=c.hexcode(c.srgb(R[m, lab]["R"])), ec="none")); b.text(x + .42, y - .05, lab.replace("with relativity, ", "with relativity,\n").replace("without ", "without\n"), ha="center", va="top", color="white", fontsize=9.6, linespacing=1.15)
    f.text(.51, .855, "Colour of a flat mirror in daylight", fontsize=13, weight="bold")
    f.text(.51, .035, "The density approximation leaves the d levels too high (second column). The third column puts them where\nphotoemission finds them; no colour was used to fix this shift.", fontsize=10, color=MUTE, va="center"); f.suptitle("Without relativity gold would look like silver", fontsize=16, weight="bold", y=.98); save(f, "gold_colour")


def head(a, title, sub): a.set_title(title, fontsize=13, weight="bold", loc="left", pad=24); a.text(0, 1.035, sub, transform=a.transAxes, fontsize=10, color=MUTE); a.grid(axis="y", color="#E4E4DF", lw=.8); a.set_axisbelow(True)


def fig_energy_floor():
    import floor as g
    f, (a, b) = plt.subplots(1, 2, figsize=(14.4, 5.6), gridspec_kw=dict(wspace=.2, left=.05, right=.985, top=.81, bottom=.12))
    E = g.hubbard(Us=np.linspace(0, 8, 33)); U = E[:, 0]; a.fill_between(U, E[:, 1], E[:, 4], color=ROOM, lw=0)
    for k, col, lab in ((4, ABOVE, "Hartree–Fock (never too low)"), (3, INK, "exact"), (1, BELOW, "read from the drawing (never too high)")): a.plot(U, E[:, k], color=col, lw=2.4, label=lab)
    a.set_xlim(0, 8); a.set_ylim(-9.2, .6); a.set_xlabel("repulsion of two electrons on one atom, U (|β|)"); a.set_ylabel("energy of the π electrons (|β|)"); head(a, "An energy read from the drawing", "benzene; every dot adds U/4 − √(U²/16 + sum of the squares of its lines)"); a.legend(frameon=False, loc="lower right", fontsize=10.5)
    q = a.inset_axes([.05, .6, .16, .36]); t = np.radians(30 + 60 * np.arange(7)); q.plot(np.cos(t), np.sin(t), color=INK, lw=1.6, clip_on=False); q.plot(np.cos(t[1:]), np.sin(t[1:]), "o", ms=7, color=INK, mec=INK, clip_on=False); q.set_aspect("equal"); q.set_axis_off()
    I = np.linspace(0, 1, 301); b.fill_between(I, 4 * I * (1 - I), 1.14, color=ROOM, lw=0); b.plot(I, 4 * I * (1 - I), color=INK, lw=2.4); rng = np.random.default_rng(3); r = []
    for _ in range(450):
        L = int(rng.integers(2, 5)); n, m = (int(rng.integers(1, L + 1)) for _ in "ab"); d = g.one_body(L, n).shape[2], g.one_body(L, m).shape[2]; P = (rng.normal(size=d) + 1j * rng.normal(size=d)) * rng.random(d) ** rng.integers(0, 9); P /= np.linalg.norm(P); x, y, i = g.read(P, L, n, m); x = x + y; r += list(zip(i, (abs(x) ** 2).sum(1) - abs(np.diag(x)) ** 2))
    b.plot(*np.transpose(r), "o", ms=3.4, color="#B9B9B3", mec="none", label="random states"); marks = []
    for k, (kind, col) in enumerate((("ethylene", ABOVE), ("allyl radical", GREEN), ("butadiene", OPEN), ("benzene", BELOW))):
        h = g.pi_system(kind)[0] / g.BETA; L = len(h); pts = []
        for u in (0, 1, 2, 4, 8, 14): x, y, i = g.read(g.exact(h, np.diag(np.full(L, float(u))), (L + 1) // 2, L // 2)[1], L, (L + 1) // 2, L // 2); x = x + y; pts += list(zip(i, (abs(x) ** 2).sum(1) - np.diag(x) ** 2))
        b.plot(*np.transpose(pts), "o", ms=7, color=col, mec="white", mew=1., label=kind, zorder=4)
    b.set_xlim(0, 1); b.set_ylim(0, 1.14); b.set_xlabel("ionic weight of the atom, I (share of the structures in which it is empty or doubly filled)"); b.set_ylabel("sum of the squares of its bond orders"); b.text(.5, 1.08, "no state here: sum of p² ≤ 4 I (1 − I)", ha="center", va="center", fontsize=10.5)
    head(b, "No ions, no bonds", "ground states without and with repulsion (U = 0 to 14 |β|), and random states"); b.grid(False); h, l = b.get_legend_handles_labels(); b.legend(h[1:] + h[:1], l[1:] + l[:1], frameon=False, loc="center", fontsize=10.5, bbox_to_anchor=(.63, .59), handletextpad=.3)
    f.suptitle("A bond costs ionic weight, and this puts a floor under the energy", fontsize=16, weight="bold", y=1.0); save(f, "energy_floor")


def fig_mueller():
    import contextlib, io, floor as g, mueller_atom as m
    f, (a, b, c) = plt.subplots(1, 3, figsize=(14.8, 5.4), gridspec_kw=dict(wspace=.27, left=.055, right=.98, top=.79, bottom=.13)); E = g.hubbard(Us=np.linspace(0, 10, 31)); U = E[:, 0]
    a.axhline(0, color=INK, lw=2.4); a.plot(U, E[:, 4] - E[:, 3], color=ABOVE, lw=2.4); a.plot(U, E[:, 2] - E[:, 3], color=BELOW, lw=2.4); a.set_xlim(0, 10); a.set_ylim(-1.25, 1.35); a.set_xlabel("repulsion on the atoms, U (|β|)"); a.set_ylabel("energy − exact energy (|β|)")
    a.text(9.8, .1, "exact", ha="right", va="bottom", fontsize=10.5); a.text(6.5, .74, "Hartree–Fock", ha="left", va="bottom", fontsize=10.5); a.text(U[21], (E[:, 2] - E[:, 3])[21] - .1, "Müller", ha="center", va="top", fontsize=10.5); head(a, "Yes, if electrons repel on one atom only", "benzene; proved for every molecule and state")
    R = np.linspace(2.9, 8, 40); e = np.array([1000 * (g.exact(*g.pair(r)[:2], 2, 2)[0] - 2 * g.pair(r)[2]) for r in R]); b.plot(R, e, color=INK, lw=2.4); b.axhline(0, color=BELOW, lw=2.4); P0 = [(r, 1000 * (g.mueller_minimum(*g.pair(r)[:2], 4, tries=3) - 2 * g.pair(r)[2])) for r in (3.5, 5., 6.5)]
    b.plot(*np.transpose(P0), "o", ms=8, color=BELOW, mec="white", mew=1.4, clip_on=False); b.set_xlim(2.9, 8); b.set_ylim(-4.4, 1.); b.set_xlabel("distance (Å)"); b.set_ylabel("energy − two single molecules (meV)"); b.text(5., .16, "Müller: no attraction", fontsize=10.5, ha="left"); b.text(3.62, -2.2, "exact: van der Waals attraction", fontsize=10.5, ha="left"); head(b, "No, for two molecules side by side", "π electrons of two ethylene molecules; proved")
    with contextlib.redirect_stdout(io.StringIO()): Z = m.along_Z((17, 18.5, 20, 22.5, 25, 28, 32, 37, 43, 50, 60, 75, 100, 150, 300, 5000))
    x, t, u = np.r_[1 / Z[:-1, 0], 0], Z[:, 1], Z[:, 2]; c.plot(x, t, color=INK, lw=2.4); c.plot(x, u, color=BELOW, lw=2.4); s = 1 / 51.5; c.axvspan(0, s, color=ROOM, lw=0, zorder=0); c.set_xlim(1 / 17, 0); c.set_ylim(-.4425, -.394); tick = (20, 30, 50, 100); c.set_xticks([1 / q for q in tick] + [0], [str(q) for q in tick] + ["∞"])
    c.set_xlabel("nuclear charge Z"); c.set_ylabel("correlation energy (hartree)"); c.text(1 / 21, -.3988, "true energy", ha="left", va="bottom", fontsize=10.5); c.text(1 / 21.5, -.4335, "Müller (floor)", ha="left", va="top", fontsize=10.5); c.annotate("", (.0014, t[-1]), (.0014, u[-1]), arrowprops=dict(arrowstyle="<->", color=INK, lw=1.2, shrinkA=2, shrinkB=2)); c.text(.0026, -.4195, "0.019", ha="right", va="center", fontsize=10.5)
    c.text(s / 2, -.3965, "Müller too high", ha="center", va="center", fontsize=10.5); head(c, "No, for an ion with ten electrons", "one nucleus, no relativity; proved for large Z")
    f.suptitle("Is Müller’s energy always too low? A question of 2007", fontsize=16, weight="bold", y=1.0); save(f, "mueller")


def fig_two_circles():
    from mueller_circles import gain
    f, (a, b) = plt.subplots(1, 2, figsize=(12.6, 5.2), gridspec_kw=dict(width_ratios=(1.08, 1), wspace=.16, left=.02, right=.985, top=.79, bottom=.13)); a.axis("off"); a.set_aspect("equal"); a.set_xlim(-1.32, 1.32); a.set_ylim(-.82, .92)
    at = lambda t, up: (np.cos(t), .25 * np.sin(t) + (.5 if up else -.2)); T = np.linspace(0, 2 * np.pi, 400)
    for up in (0, 1): a.plot(*at(T, up), color="#C9C9C4", lw=1.1, zorder=1); a.plot(*at(np.linspace(0, 2 * np.pi, 72, endpoint=False), up), "o", ms=3.6, color=MID, mec="none", zorder=2)
    E = [at(3.75, 0), at(5.75, 0), at(4.55, 1)]
    for i, j in ((0, 1), (0, 2), (1, 2)): a.plot(*zip(E[i], E[j]), color=INK, lw=1.2, ls=(0, (4, 3)), zorder=3)
    for (x, y), s, c, (dx, dy) in zip(E, "↑↓↑", (BELOW, ABOVE, BELOW), ((-.02, -.17), (.05, -.17), (0, .16))): a.plot(x, y, "o", ms=17, color=c, mec="white", mew=1.8, zorder=5); a.text(x, y - .005, s, color="white", fontsize=13, weight="bold", ha="center", va="center", zorder=6)
    a.text(0, -.72, "true energy: 3 pairs.  Müller: half a partner for each electron, so 3/2", ha="center", va="center", fontsize=10.5); a.text(1.06, .5, "one electron", fontsize=10, color=MUTE, ha="left", va="center"); a.text(1.06, -.2, "two electrons", fontsize=10, color=MUTE, ha="left", va="center")
    head(a, "Two circles of nuclei", "the circle acts like one more spin")
    g = np.linspace(.004, .6, 120); b.axhspan(-1.6, 0, color=ROOM, lw=0, zorder=0); b.axhline(0, color=INK, lw=1, zorder=1)
    for N, c, (x, y) in ((2, MID, (.47, .345)), (3, BELOW, (.05, -.56)), (4, ABOVE, (.05, -1.32))): b.plot(g, [gain(N, q) for q in g], color=c, lw=2.4, label=f"{N} electrons", zorder=3); b.plot(0, -N * (N - 2) / 6, "o", ms=8, color=c, mec="white", mew=1.4, zorder=4, clip_on=False)
    b.set_xlim(0, .6); b.set_ylim(-1.6, .6); b.set_xlabel("strength of the repulsion, g"); b.set_ylabel("true energy − Müller’s energy, (ln L)² hartree"); b.text(.585, -1.5, "Müller too high", ha="right", va="bottom", fontsize=10.5); b.legend(frameon=False, loc="lower center", fontsize=10.5, bbox_to_anchor=(.62, .1))
    head(b, "Too high from three electrons on", "circles of radius L / Z, L → ∞"); f.suptitle("Three electrons are enough", fontsize=16, weight="bold", y=1.0); save(f, "two_circles")


ALL = {k[4:]: v for k, v in list(globals().items()) if k.startswith("fig_")}
if __name__ == "__main__":
    for n in sys.argv[1:] or ALL: ALL[n]()
