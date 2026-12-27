"""Cover and explanatory pictures of the front page, in plain language.
    python docs/visuals/make_visuals.py                all of them
    python docs/visuals/make_visuals.py cover 03       only these

Black is the true energy, blue is Mueller's energy, orange is Hartree-Fock. The numbers in the charts are computed here with the programs in python/.
"""
import os, sys
from itertools import combinations
import numpy as np
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "..", "python"))
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Ellipse, FancyArrowPatch, FancyBboxPatch, Rectangle

INK, MUTE, FAINT, ROOM, BLUE, ORANGE, GREEN = "#22221F", "#5F5F5A", "#C9C9C4", "#F4F4F0", "#0072B2", "#D55E00", "#009E73"


# ---- drawing ------------------------------------------------------------------------------------------------------------
def page(w, h, title=None, sub=None):
    """a white page of w x h inches; one unit is one inch"""
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 13, "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": FAINT, "xtick.color": MUTE, "ytick.color": MUTE, "axes.spines.top": False,
                         "axes.spines.right": False, "savefig.dpi": 150, "savefig.bbox": None, "figure.facecolor": "white"})
    f = plt.figure(figsize=(w, h)); a = f.add_axes([0, 0, 1, 1]); a.set_xlim(0, w); a.set_ylim(0, h); a.axis("off")
    if title: say(a, .4, h - .3, title, 21, weight="bold", va="top")
    if sub: say(a, .4, h - .82, sub, 14, color=MUTE, va="top")
    return f, a


def say(a, x, y, s, size=13, **k): return a.text(x, y, s, fontsize=size, **{"ha": "left", "va": "center", "color": INK, "linespacing": 1.35, **k})
def card(a, x, y, w, h): a.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=.14", fc=ROOM, ec="none", zorder=0))
def link(a, p, q, color=INK, lw=2., ls="-", z=2): a.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, ls=ls, zorder=z, solid_capstyle="round")
def arrow(a, p, q, color=MUTE, lw=1.2, size=13, style="-|>", z=2): a.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=size, color=color, lw=lw, shrinkA=0, shrinkB=0, zorder=z))
def ring(n, x, y, r, turn=90.): t = np.radians(turn + 360 / n * np.arange(n)); return [(x + r * np.cos(u), y + r * np.sin(u)) for u in t]
def number(x, digits, sign=""): return f"{x:{sign}.{digits}f}".replace("-", "−")


def electron(a, x, y, spin="", r=.15):
    a.add_patch(Circle((x, y), r, fc=INK, ec="white", lw=1.6, zorder=5))
    if spin: d = .62 * r * (1 if spin in ("u", "up") else -1); arrow(a, (x, y - d), (x, y + d), "white", 1.8, 60 * r, z=6)


def atoms(a, p, who, R, r):
    """atoms as circles, each with its electrons: "" none, "u" one, "ud" two"""
    for q, s in zip(p, who):
        a.add_patch(Circle(q, R, fc="white", ec=MUTE, lw=1.4, zorder=3))
        for k, c in enumerate(s): electron(a, q[0] + (k - (len(s) - 1) / 2) * 2.06 * r, q[1], c, r)


def mark(a, x, y, good, r=.17):
    """a tick or a cross in a disc"""
    a.add_patch(Circle((x, y), r, fc=GREEN if good else ORANGE, ec="none", zorder=5)); q = [[(-.5, .02), (-.12, -.36), (.52, .38)]] if good else [[(-.38, -.38), (.38, .38)], [(-.38, .38), (.38, -.38)]]
    for s in q: a.plot(*zip(*[(x + r * u, y + r * v) for u, v in s]), color="white", lw=2.6, zorder=6, solid_capstyle="round", solid_joinstyle="round")


def bars(a, x, y, too_high, w=.95):
    """two levels on an energy axis: the true energy and Mueller's"""
    arrow(a, (x, y - .62), (x, y + .72)); say(a, x - .12, y + .03, "energy", 11, color=MUTE, rotation=90, ha="center")
    for s, c, d in (("true", INK, -.27 if too_high else .27), ("Müller", BLUE, .27 if too_high else -.27)): link(a, (x + .19, y + d), (x + .15 + w, y + d), c, 5, z=3); say(a, x + .17 + w / 2, y + d + .19, s, 12, ha="center")


def chart(f, x, y, w, h, title, sub=None):
    """axes with the lower left corner at x, y (inches)"""
    W, H = f.get_size_inches(); a = f.add_axes([x / W, y / H, w / W, h / H]); a.grid(axis="y", color="#E4E4DF", lw=.9); a.set_axisbelow(True); a.tick_params(labelsize=12)
    f.text(x / W, (y + h + (.47 if sub else .2)) / H, title, fontsize=14.5, weight="bold", va="bottom")
    if sub: f.text(x / W, (y + h + .18) / H, sub, fontsize=12, color=MUTE, va="bottom")
    return a


def save(f, n): f.savefig(os.path.join(HERE, n + ".png")); plt.close(f); print("wrote", n)


# ---- the pictures -------------------------------------------------------------------------------------------------------------
def pic_cover():
    f, a = page(12.8, 6.4); say(a, .55, 5.84, "Is Müller’s energy always too low?", 32, weight="bold")
    say(a, .55, 5.02, "In 1984 Müller gave a cheap formula for the energy of electrons. In calculations it comes out\nbelow the true energy. Is this a law? The question is from 2007. Here are the answers.", 15.5, color=MUTE)
    for x, head, good, word, note in ((.55, "2 electrons", 1, "Always", "proved in 2007 by Frank, Lieb,\nSeiringer and Siedentop"), (4.55, "3 or more electrons", 0, "Not always", "for some nuclei it is too high\n(proof on paper, not yet\npeer-reviewed)"),
                                      (8.55, "Hubbard model", 1, "Always", "any number of electrons, if they\nrepel only on the same atom\n(proved in Lean 4)")):
        card(a, x, .5, 3.7, 3.88); say(a, x + .25, 4.03, head, 18, weight="bold"); bars(a, x + 2.13, 2.76, not good); mark(a, x + .42, 1.62, good); say(a, x + .72, 1.62, word, 21, weight="bold"); say(a, x + .25, 1.3, note, 11.8, color=MUTE, va="top")
    p = [(.97, 2.76), (1.97, 2.76)]; link(a, *p)
    for q, s in zip(p, "ud"): electron(a, *q, s)
    p = ring(4, 5.4, 2.76, .62, 45)
    for q, r in combinations(p, 2): link(a, q, r)
    for q, s in zip(p, "udud"): electron(a, *q, s)
    p = ring(6, 9.52, 2.76, .6)
    for i in range(6): link(a, p[i], p[i - 1], FAINT, 3, z=1)
    atoms(a, p, ("ud", "u", "", "d", "ud", ""), .2, .087); say(a, .55, .24, "paper, proofs and programs: github.com/SinanGokmen/vif-lean", 11, color=MUTE); save(f, "cover")


def pic_01():
    from mueller_atom import helium
    mu, hf = helium(); true = -2.9037; assert mu < true < hf
    f, a = page(12, 5.45, "1 · A cheap number below the truth", "The exact energy needs all electrons at once, Müller’s formula only one small table.\nIf it were always too low, two cheap calculations would trap the truth between them.")
    for x, name, size in ((.4, "exact", "10³⁰ numbers"), (3.35, "Müller", "10⁶ numbers")): card(a, x, .62, 2.75, 3.33); say(a, x + 1.375, 3.62, name, 15, weight="bold", ha="center"); say(a, x + 1.375, 1.0, size, 17, weight="bold", ha="center")
    p = ring(10, 1.775, 2.3, .88)
    for q, r in combinations(p, 2): link(a, q, r, MUTE, .8)
    for q in p: electron(a, *q, r=.12)
    n = 9; k = np.arange(n); T = np.exp(-abs(np.subtract.outer(k, k)) / 1.4) * (.55 + .45 * np.cos(np.subtract.outer(k, k) * 1.2) ** 2); d = 1.8 / n
    for i in k:
        for j in k: a.add_patch(Rectangle((3.825 + j * d, 3.2 - (i + 1) * d), d * .92, d * .92, fc=BLUE, alpha=float(.08 + .92 * T[i, j]), ec="none"))
    say(a, 3.25, .32, "ten electrons on a grid of 10 × 10 × 10 points", 11.5, color=MUTE, ha="center")
    say(a, 7., 3.8, "Helium as an example", 14.5, weight="bold"); say(a, 7., 3.5, "energy in hartree", 12, color=MUTE); arrow(a, (7.3, .62), (7.3, 3.2)); say(a, 7.13, 1.9, "energy", 11.5, color=MUTE, rotation=90, ha="center")
    y = lambda e: .9 + 1.95 * (e - mu) / (hf - mu)
    for e, c, name, note in ((hf, ORANGE, "Hartree–Fock", "always too high"), (true, INK, "true energy", ""), (mu, BLUE, "Müller", "always too low?")):
        link(a, (8.25, y(e)), (9.3, y(e)), c, 5); say(a, 8.08, y(e), number(e, 2), 13, ha="right"); say(a, 9.5, y(e) + (.12 if note else 0), name, 13.5, weight="bold"); note and say(a, 9.5, y(e) - .13, note, 12, color=MUTE)
    save(f, "01_the_question")


def pic_02():
    f, a = page(12, 6., "2 · Why it can fail: a count", "Electrons avoid each other, and every pair that does so lowers the energy.\nMüller’s formula gives each electron one partner. From three electrons on it misses pairs.")
    X, Y = (3.05, 4.75, 6.45), (3.32, 1.45); say(a, .4, Y[0], "in reality:\nevery pair", 15, weight="bold"); say(a, .4, Y[1], "Müller:\none partner\nper electron", 15, weight="bold")
    for x, n in zip(X, (2, 3, 4)):
        say(a, x, 4.4, f"{n} electrons", 13, ha="center", color=MUTE)
        for y, exact in zip(Y, (1, 0)):
            card(a, x - .77, y - .86, 1.54, 1.72); p = [(x - .42, y + .14), (x + .42, y + .14)] if n == 2 else ring(3, x, y + .06, .47) if n == 3 else ring(4, x, y + .14, .55, 45)
            for i, j in combinations(range(n), 2):
                if exact or n < 4 or (i, j) in ((0, 1), (2, 3)): link(a, p[i], p[j], INK if exact else BLUE, 2.4, (0, (1.6, 1.6)) if n == 3 and not exact else "-")
            for q, s in zip(p, "udud"): electron(a, *q, s, .135)
            t = n * (n - 1) // 2 if exact else n / 2; say(a, x, y - .67, {1: "1 pair", 1.5: "1½ pairs"}.get(t, f"{t:.0f} pairs"), 13, weight="bold", ha="center")
    say(a, X[1], .32, "dotted: half a partner each", 11.5, color=MUTE, ha="center")
    b = chart(f, 8., .92, 3.65, 3.25, "The gap grows"); n = np.arange(1, 7); m = np.linspace(1, 6, 100); pairs = lambda q: q * (q - 1) / 2; k = m >= 2; b.fill_between(m[k], m[k] / 2, pairs(m[k]), color=ROOM, lw=0)
    for y, c in ((pairs, INK), (lambda q: q / 2, BLUE)): b.plot(m, y(m), color=c, lw=2.6, zorder=3); b.plot(n, y(n), "o", ms=8, color=c, mec="white", mew=1.4, clip_on=False, zorder=4)
    b.set_xlim(.8, 6.2); b.set_ylim(0, 16); b.set_xticks(n); b.set_yticks([0, 5, 10, 15]); b.set_xlabel("number of electrons", fontsize=12.5); b.set_ylabel("pairs", fontsize=12.5)
    b.text(4.5, 11.2, "in reality", ha="right"); b.text(5.6, 1.3, "Müller", ha="center"); b.text(5.25, 6.1, "missing\npairs", fontsize=12.5, ha="center", va="center", color=MUTE)
    b.annotate("equal only for 2", (2, 1), (1.05, 5.7), fontsize=12.5, color=MUTE, arrowprops=dict(arrowstyle="-", color=MUTE, lw=1.1, shrinkB=6)); save(f, "02_a_count")


def pic_03():
    from mueller_circles import one_to_four
    T = one_to_four(); f, a = page(12, 5.45, "3 · A small example: four atoms, three electrons", "Electrons move along their row. They repel each other on the same atom and on facing atoms.\nMüller’s formula is too low for one electron, exact for two and too high from three on.")
    x, y = (1.45, 4.3), (3.1, 1.35); card(a, .4, .5, 4.95, 3.45)
    for v in y: arrow(a, (x[0] + .5, v), (x[1] - .5, v), FAINT, 5, 16, "<|-|>", 1); say(a, sum(x) / 2, v + .27, "moves", 12, color=MUTE, ha="center")
    for u, side in zip(x, (-1, 1)): link(a, (u, y[0] - .45), (u, y[1] + .45), MUTE, 2, (0, (2, 2)), 1); say(a, u + .14 * side, sum(y) / 2, "repel", 12, color=MUTE, ha="left" if side > 0 else "right")
    atoms(a, [(u, v) for v in y for u in x], ("u", "d", "u", ""), .4, .2)
    b = chart(f, 6.75, 1.05, 4.95, 2.5, "Müller’s energy minus the true energy"); b.axhspan(0, .15, color=ROOM, lw=0, zorder=0); b.grid(False); b.axhline(0, color=INK, lw=1.4, zorder=4)
    for N, e, m in T: d = m - e; b.bar(N, d, width=.56, color=BLUE, zorder=3); b.text(N, max(d, 0) + .006 if N > 1 else d - .006, "0" if N == 2 else number(d, 3, "+"), ha="center", va="bottom" if N > 1 else "top", weight="bold")
    b.set_xlim(.4, 4.6); b.set_ylim(-.055, .15); b.set_xticks([1, 2, 3, 4], ["1\nelectron", "2\nelectrons", "3\nelectrons", "4\nelectrons"], fontsize=12); b.set_yticks([]); b.spines[["left", "bottom"]].set_visible(False); b.tick_params(length=0)
    b.text(.5, .137, "Müller too high", fontsize=12.5, color=MUTE, va="center"); b.text(4.5, -.036, "Müller too low", fontsize=12.5, color=MUTE, va="center", ha="right")
    say(a, .4, .22, f"3 electrons: true {number(T[2][1], 3)}, Müller {number(T[2][2], 3)} (hopping = repulsion = 1). That Müller is too high here is proved in Lean 4.", 11.5, color=MUTE); save(f, "03_small_example")


def pic_04():
    import floor as g
    f, a = page(12, 5.45, "4 · What the formula does not see", "The electrons of two molecules swing in step, and this pulls the molecules together (London 1930).\nMüller’s formula misses this attraction.")
    card(a, .4, .5, 4.95, 3.45); say(a, 2.875, 3.63, "grey: electron clouds of two molecules side by side", 11.5, ha="center", color=MUTE); arrow(a, (2.6, 2.35), (3.15, 2.35), FAINT, 4, 16)
    for x0, s, when in ((1.65, 1, "now"), (4.1, -1, "a moment later")):
        for side in (-1, 1):
            x, t = x0 + .42 * side, -s * side; a.add_patch(Ellipse((x, 2.35 + .27 * t), .52, 1.35, fc="#BFBFB9", ec="none", alpha=.75, zorder=2)); link(a, (x, 1.85), (x, 2.85), INK, 2.4, z=3)
            for v in (1.85, 2.85): a.add_patch(Circle((x, v), .1, fc=INK, ec="white", lw=1.2, zorder=4))
            arrow(a, (x + .38 * side, 2.35 - .33 * t), (x + .38 * side, 2.35 + .33 * t), INK, 1.8, 14)
        say(a, x0, .9, when, 12.5, ha="center", color=MUTE)
    true = lambda r: 1000 * (g.exact(*g.pair(r)[:2], 2, 2)[0] - 2 * g.pair(r)[2]); mueller = lambda r: 1000 * (g.mueller_minimum(*g.pair(r)[:2], 4, tries=3) - 2 * g.pair(r)[2])
    R = np.linspace(2.9, 8, 40); e = np.array([true(r) for r in R]); assert max(e) < 0 and max(abs(mueller(r)) for r in (3.5, 5., 6.5)) < .01
    b = chart(f, 6.65, 1.05, 5.05, 2.24, "Two ethylene molecules", "energy change when they come together (meV)"); b.plot(R, e, color=INK, lw=3); b.axhline(0, color=BLUE, lw=3); b.set_xlim(2.9, 8); b.set_ylim(-4.4, .9); b.set_yticks([0, -1, -2, -3, -4]); b.set_xlabel("distance (Å)", fontsize=12.5)
    b.text(5.3, .16, "Müller: no attraction", va="bottom"); b.text(3.9, -1.5, "true: attraction", va="center"); say(a, .4, .22, "Model of the π electrons with repulsion between all atoms. The difference is proved in Lean 4.", 11.5, color=MUTE); save(f, "04_what_it_misses")


def pic_05():
    f, a = page(12, 5.45, "5 · Which nuclei make it fail?", "With the true electric forces it is too high for these three (proof on paper, not yet peer-reviewed).\nThey are far from chemistry. About ordinary molecules nothing is claimed.")
    X = 2.2, 6., 9.8; plus = lambda q, r: (a.add_patch(Circle(q, r, fc="#8A8A84", ec="white", lw=1.2, zorder=4)), link(a, (q[0] - .5 * r, q[1]), (q[0] + .5 * r, q[1]), "white", 2, z=5), link(a, (q[0], q[1] - .5 * r), (q[0], q[1] + .5 * r), "white", 2, z=5))
    for x, head, note, by in zip(X, ("3 electrons", "4 or more electrons", "10 electrons"), ("very many nuclei of charge 1\non two circles", "stretched pairs of nuclei, huge charge,\nat most as many nuclei as electrons", "one nucleus of large charge\n(in numbers from about 50 on)"), ("too high by as much as one wants", "too high by as much as one wants", "too high by up to 0.019 hartree")):
        card(a, x - 1.8, .55, 3.6, 3.4); say(a, x, 3.63, head, 15, weight="bold", ha="center"); say(a, x, 1.36, note, 12, ha="center", color=MUTE); say(a, x, .85, by, 11.8, ha="center", weight="bold")
    t = np.radians(np.arange(0, 360, 8)); on = lambda y, deg: (X[0] + 1.2 * np.cos(np.radians(deg)), y + .27 * np.sin(np.radians(deg)))
    for y in (2.98, 2.18): a.add_patch(Ellipse((X[0], y), 2.4, .54, fc="none", ec=FAINT, lw=1.2, zorder=1)); a.plot(X[0] + 1.2 * np.cos(t), y + .27 * np.sin(t), "o", ms=4, color="#8A8A84", zorder=2)
    for q, c in ((on(2.98, 255), "u"), (on(2.18, 215), "u"), (on(2.18, 325), "d")): electron(a, *q, c, .13)
    for x in (X[1] - .6, X[1] + .6):
        link(a, (x, 1.95), (x, 3.21), FAINT, 3, z=1); [plus((x, y), .12) for y in (1.92, 3.24)]; electron(a, x, 2.76, "u", .13); electron(a, x, 2.4, "d", .13)
    c = X[2], 2.58; plus(c, .16)
    for n, r in ((2, .36), (8, .72)):
        a.add_patch(Circle(c, r, fc="none", ec=FAINT, lw=1.4, zorder=1))
        for k, q in enumerate(ring(n, *c, r, 90 if n == 2 else 112.5)): electron(a, *q, "ud"[k % 2], .1)
    say(a, .4, .25, "grey: nuclei; black: electrons", 11.5, color=MUTE); save(f, "05_which_nuclei")


def pic_06():
    import floor as g
    f, a = page(12, 5.45, "6 · Where it never fails", "In Hubbard’s model electrons repel each other only on the same atom. At most two fit on an atom,\nso one partner is enough.")
    card(a, .4, .5, 4.95, 3.45); p = ring(6, 2.875, 2.225, 1.15)
    for i in range(6): link(a, p[i], p[i - 1], FAINT, 5, z=1)
    atoms(a, p, ("ud", "u", "", "d", "ud", ""), .37, .15); say(a, 2.875, 2.225, "six atoms,\nsix electrons", 12, ha="center", color=MUTE)
    E = g.hubbard(Us=np.linspace(0, 10, 31)); U, hf, mu = E[:, 0], E[:, 4] - E[:, 3], E[:, 2] - E[:, 3]; assert hf.min() > -1e-9 and mu.max() < 1e-9
    b = chart(f, 6.65, 1.05, 5.05, 2.24, "Benzene as an example", "energy minus true energy (in units of the hopping)"); b.set_xlim(0, 10); b.set_ylim(-1.15, 1.2); b.set_yticks([-1, -.5, 0, .5, 1], ["−1", "−0.5", "0", "0.5", "1"]); b.set_xlabel("strength of the repulsion on an atom", fontsize=12.5)
    b.axhline(0, color=INK, lw=3); b.plot(U, hf, color=ORANGE, lw=3); b.plot(U, mu, color=BLUE, lw=3); b.text(9.9, .07, "true", ha="right"); b.text(6.3, .78, "Hartree–Fock"); b.text(6.5, mu[20] - .09, "Müller", ha="center", va="top")
    say(a, .4, .22, "Proved in Lean 4 for every arrangement of atoms, every number of electrons and every state.", 11.5, color=MUTE); save(f, "06_where_it_never_fails")


def pic_counting():
    from fractions import Fraction as F
    from draw import steps
    M = [[F(-1) if (i - j) % 6 in (1, 5) else F(0) for j in range(6)] for i in range(6)]; S = list(steps(M)); w = np.linalg.eigvalsh(np.array(M, float)); below = int((w < -1e-9).sum()); assert S[-1][3] == [below, 0, 6 - below] == [3, 0, 3]
    f, a = page(12, 5.1, "Counting electrons by drawing", "Erase a line together with its two dots: that is one bonding and one antibonding level.\nThe neighbours get a new line. Repeat until nothing is left.")
    for k, (A, v, act, t) in enumerate(S):
        x0 = 1.3 + 2. * k; card(a, x0 - .9, .75, 1.8, 2.8); p = ring(6, x0, 2.4, .7); hot = set(S[k + 1][2][1:]) if k + 1 < len(S) else set()
        for i, j in combinations(v, 2):
            if A[i][j]: link(a, p[i], p[j], ORANGE if hot == {i, j} else INK, 4.5 if hot == {i, j} else 2.4, "-" if A[i][j] < 0 else (0, (2.2, 1.6)))
        for i in range(6): a.add_patch(Circle(p[i], .1 if i in v else .06, fc=INK if i in v else FAINT, ec="white", lw=1.2, zorder=4))
        say(a, x0, 1.12, f"{t[0]} + {t[2]}", 17, weight="bold", ha="center")
        if k + 1 < len(S): arrow(a, (x0 + .91, 2.4), (x0 + 1.09, 2.4), lw=1.5, size=15)
    say(a, .4, .36, "bonding + antibonding levels found so far; orange: the line erased next; dashed: a new line with the opposite sign", 11.5, color=MUTE)
    x0, y0 = 9.75, 2.1; say(a, x0, 3.45, "levels of benzene", 13, weight="bold", ha="center"); arrow(a, (x0 - 1.15, .8), (x0 - 1.15, 3.25)); say(a, x0 - 1.3, y0, "energy", 11.5, color=MUTE, rotation=90, ha="center"); link(a, (x0 - 1., y0), (x0 + 1., y0), MUTE, 1.2, (0, (3, 3)))
    for e in sorted({round(float(q), 6) for q in w}):
        n = int((abs(w - e) < 1e-4).sum()); y = y0 + .5 * e
        for x in x0 + (np.arange(n) - (n - 1) / 2) * .95:
            link(a, (x - .34, y), (x + .34, y), BLUE if e < 0 else ORANGE, 4)
            if e < 0: electron(a, x - .14, y, "u", .11); electron(a, x + .14, y, "d", .11)
    for y, s in ((y0 + .75, "antibonding"), (y0 - .75, "bonding")): say(a, x0 + .98, y + .1, "3", 17, weight="bold"); say(a, x0 + .98, y - .15, s, 11.5, color=MUTE)
    save(f, "counting")


ALL = {k[4:]: v for k, v in list(globals().items()) if k.startswith("pic_")}
if __name__ == "__main__":
    for n in sys.argv[1:] or ALL: ALL[n]()
