"""Figures of the paper. The numbers come from the programs in ../python (mueller_circles, mueller_cases, mueller_atom).
    python make_figures.py"""
import contextlib, io, os, sys
import numpy as np
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "python"))
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mueller_circles import gain
import mueller_atom, mueller_cases as cases

BLUE, RED, GREEN, GREY, INK, MUTE, ROOM = "#0072B2", "#D55E00", "#009E73", "#8A8A85", "#22221F", "#5F5F5A", "#F1F1ED"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 7.2, "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": "#B9B9B4", "xtick.color": MUTE, "ytick.color": MUTE, "axes.linewidth": .7,
                     "xtick.major.width": .7, "ytick.major.width": .7, "xtick.major.size": 2.6, "ytick.major.size": 2.6, "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42, "mathtext.fontset": "dejavusans"})


def head(a, letter, title, x=None, y=.925): a.figure.text(a.get_position().x0 if x is None else x, y, f"({letter})  {title}", fontsize=7.6, weight="bold", ha="left", va="bottom")
def grid(a): a.grid(axis="y", color="#E4E4DF", lw=.6); a.set_axisbelow(True)
def electron(a, x, y, s, c): a.plot(x, y, "o", ms=9.5, color=c, mec="white", mew=1., zorder=5); a.text(x, y - .004, s, color="white", fontsize=7.5, weight="bold", ha="center", va="center", zorder=6)
def blank(a, xl, yl): a.axis("off"); a.set_xlim(*xl); a.set_ylim(*yl); a.set_aspect("equal")


def figure_1():
    f, (a, b, c) = plt.subplots(1, 3, figsize=(7.05, 1.98), gridspec_kw=dict(width_ratios=(1, 1.05, 1.12), wspace=.1, left=.005, right=.99, top=.885, bottom=.17))
    blank(a, (-1.05, 2.75), (-1.32, 1.3)); q = [(np.cos(t), np.sin(t)) for t in np.pi / 4 + np.pi / 2 * np.arange(4)]; q = [(.72 * x, .72 * y) for x, y in q]; col = (BLUE, RED, BLUE, RED); s = "↑↓↑↓"
    for i in range(4):
        for j in range(i): a.plot(*zip(q[i], q[j]), color=INK, lw=1., zorder=2)
    for x0 in (0, 1.75):
        for (x, y), k, m in zip(q, s, col): electron(a, x + x0, y, k, m)
    for i, j in ((0, 1), (2, 3)): a.plot([q[i][0] + 1.75, q[j][0] + 1.75], [q[i][1], q[j][1]], color=INK, lw=1., zorder=2)
    a.text(0, -1.0, "true energy", ha="center"); a.text(0, -1.25, "N(N − 1)/2 pairs", ha="center", color=MUTE); a.text(1.75, -1.0, "Müller’s energy", ha="center"); a.text(1.75, -1.25, "N/2 partners", ha="center", color=MUTE); head(a, "a", "Every pair, or one partner", .008)
    blank(b, (-1.2, 1.2), (-.83, .83)); at = lambda t, up: (np.cos(t), .23 * np.sin(t) + (.44 if up else -.22)); T = np.linspace(0, 2 * np.pi, 300)
    for up in (0, 1): b.plot(*at(T, up), color="#C9C9C4", lw=.7, zorder=1); b.plot(*at(np.linspace(0, 2 * np.pi, 64, endpoint=False), up), "o", ms=1.7, color=GREY, mec="none", zorder=2)
    E = [at(3.75, 0), at(5.75, 0), at(4.55, 1)]
    for i, j in ((0, 1), (0, 2), (1, 2)): b.plot(*zip(E[i], E[j]), color=INK, lw=.9, ls=(0, (4, 3)), zorder=3)
    for (x, y), k, m in zip(E, "↑↓↑", (BLUE, RED, BLUE)): electron(b, x, y, k, m)
    b.text(0, -.63, "radius L/Z,  nuclei of charge 1", ha="center"); b.text(0, -.79, "the circle acts like one more spin", ha="center", color=MUTE); head(b, "b", "Three electrons on two circles", .335)
    g = np.linspace(.004, .6, 100); c.axhspan(-1.6, 0, color=ROOM, lw=0, zorder=0); c.axhline(0, color=INK, lw=.7, zorder=1)
    for N, m in ((2, GREY), (3, BLUE), (4, RED)): c.plot(g, [gain(N, x) for x in g], color=m, lw=1.5, label=f"N = {N}", zorder=3); c.plot(0, -N * (N - 2) / 6, "o", ms=4.4, color=m, mec="white", mew=.8, zorder=4, clip_on=False)
    c.set_xlim(0, .6); c.set_ylim(-1.6, .6); c.set_xlabel("strength of the repulsion, g", labelpad=2); c.set_ylabel("$(E_0-E^M)\\,/\\,(\\ln L)^2$   (hartree)", labelpad=2); grid(c); c.text(.585, -1.53, "Müller too high", ha="right", va="bottom"); c.legend(frameon=False, loc="lower center", bbox_to_anchor=(.62, .1), handlelength=1.6, labelspacing=.3)
    p = c.get_position(); c.set_position([p.x0 + .035, p.y0, p.width - .035, p.height]); head(c, "c", "The limit of large L"); f.savefig(os.path.join(HERE, "figures", "fig1.pdf")); f.savefig(os.path.join(HERE, "figures", "fig1.png"), dpi=220); plt.close(f)


def figure_2():
    f, (a, b, c) = plt.subplots(1, 3, figsize=(7.05, 2.1), gridspec_kw=dict(width_ratios=(1, 1, 1.12), wspace=.46, left=.078, right=.992, top=.885, bottom=.17))
    L = [(8, 20), (9, 22), (10, 24), (11, 26), (12, 28), (13, 30), (14, 32), (15, 34), (16, 36)]; extra = cases.second_order([(0., 0., 0.)], "aug-cc-pvqz")[0] / 2; d = np.array([-cases.difference(cases.pairs_of_nuclei(*x), "aug-cc-pvqz", 2) for x in L]); l = np.array([x[0] for x in L])
    a.semilogy(l, d, "-o", color=BLUE, lw=1.5, ms=3.6, mec="white", mew=.6, label="4 electrons"); k = d > extra; a.semilogy(l[k], d[k] - extra, "-s", color=RED, lw=1.5, ms=3.6, mec="white", mew=.6, label="5 electrons"); a.set_ylim(8e-4, 3); a.set_xlim(7.5, 16.5); a.set_xlabel("bond length ℓ", labelpad=2); a.set_ylabel("$E^M-E_0$   (hartree)", labelpad=2); grid(a); a.legend(frameon=False, loc="upper left", handlelength=1.8, labelspacing=.3, borderpad=0)
    i = a.inset_axes([.64, .05, .36, .36]); i.axis("off"); i.set_aspect("equal"); i.set_xlim(-.45, 2.1); i.set_ylim(-.75, 1.25)
    for x in (0, 1.6): i.plot([x, x], [0, 1], color="#C9C9C4", lw=1., zorder=1); i.plot([x, x], [0, 1], "o", ms=3.4, color=GREY, mec="none", zorder=2)
    i.text(-.14, .5, "ℓ", ha="right", va="center"); i.text(.8, -.12, "2ℓ + 4", ha="center", va="top"); head(a, "a", "Stretched pairs")
    with contextlib.redirect_stdout(io.StringIO()): Z = mueller_atom.along_Z((17, 18.5, 20, 22.5, 25, 28, 32, 37, 43, 50, 60, 75, 100, 150, 300, 5000))
    x, t, u = np.r_[1 / Z[:-1, 0], 0], Z[:, 1], Z[:, 2]; s = 1 / 51.5; b.axvspan(0, s, color=ROOM, lw=0, zorder=0); b.plot(x, t, color=INK, lw=1.5, label="true energy"); b.plot(x, u, color=BLUE, lw=1.5, label="Müller’s energy, at least"); b.set_xlim(1 / 17, 0); b.set_ylim(-.4425, -.392)
    tick = (20, 30, 50, 100); b.set_xticks([1 / q for q in tick] + [0], [str(q) for q in tick] + ["∞"]); b.set_xlabel("nuclear charge Z", labelpad=2); b.set_ylabel("correlation energy   (hartree)", labelpad=2); grid(b); b.legend(frameon=False, loc="lower right", handlelength=1.4, labelspacing=.3, borderpad=0, fontsize=6.6, bbox_to_anchor=(1.03, 0)); b.text(s / 2, -.3945, "Müller\ntoo high", ha="center", va="top", fontsize=6.8); head(b, "b", "One nucleus, ten electrons")
    rows = [r for n in (2, 3) for r in cases.one_nucleus(n)]; N = np.array([r[0] for r in rows]); y = np.array([r[1] - r[2] for r in rows]); full = y < 1e-6
    c.bar(N[~full], y[~full], color=BLUE, width=.72, zorder=3); c.plot(N[full], [0] * full.sum(), "o", ms=4.6, color=RED, mec="white", mew=.8, zorder=5, clip_on=False); c.set_xlim(2.2, 28.9); c.set_ylim(0, .162); c.set_xticks([3, 10, 20, 28]); c.set_xlabel("number of electrons N", labelpad=2); c.set_ylabel("$(E_0-E^M)\\,/\\,Z$   (hartree)", labelpad=2); grid(c)
    for n in (10, 28): c.annotate("0", (n, .002), (n, .02), ha="center", va="bottom", fontsize=7.2, color=INK)
    head(c, "c", "One nucleus, first order"); f.savefig(os.path.join(HERE, "figures", "fig2.pdf")); f.savefig(os.path.join(HERE, "figures", "fig2.png"), dpi=220); plt.close(f)
    print("4 electrons:", dict(zip(l, np.round(-d, 4))), " one more electron:", round(extra, 4)); print("Z -> infinity:", t[-1], u[-1], " first order:", dict(zip(N, np.round(y, 3))))


if __name__ == "__main__": figure_1(); figure_2()
