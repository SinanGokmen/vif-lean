"""Draw the VIF reduction of any pi hydrocarbon, step by step.
    python draw.py "C1=CC2=CC=CC=C12" out.png
Every step is one of the two moves proved in lean/VifGeneral/Algorithm.lean."""
import sys
from fractions import Fraction as F
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
BELOW, MID, ABOVE, INK, MUTE = "#0072B2", "#8A8A85", "#D55E00", "#22221F", "#6B6B66"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "text.color": INK, "axes.labelcolor": INK,
                     "axes.edgecolor": "#C9C9C4", "xtick.color": MUTE, "ytick.color": MUTE, "axes.spines.top": False,
                     "axes.spines.right": False, "savefig.dpi": 170, "savefig.bbox": "tight", "figure.facecolor": "white"})

def pi_graph(smiles):
    """adjacency (beta = -1) and 2D coordinates of the sp2 carbons"""
    from rdkit import Chem
    from rdkit.Chem import AllChem
    m = Chem.MolFromSmiles(smiles)
    if m is None: raise SystemExit("could not read SMILES")
    AllChem.Compute2DCoords(m)
    keep = [a.GetIdx() for a in m.GetAtoms() if a.GetIsAromatic() or a.GetHybridization() == Chem.HybridizationType.SP2]
    if any(m.GetAtomWithIdx(i).GetSymbol() != "C" for i in keep): raise SystemExit("only carbon pi systems are supported")
    ix = {k: i for i, k in enumerate(keep)}; A = [[F(0)]*len(keep) for _ in keep]
    for b in m.GetBonds():
        i, j = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        if i in ix and j in ix: A[ix[i]][ix[j]] = A[ix[j]][ix[i]] = F(-1)
    P = np.array([list(m.GetConformer().GetAtomPosition(k))[:2] for k in keep])
    return A, P

def steps(M):
    """yield (matrix, alive, action, tally) for each move"""
    M = [r[:] for r in M]; v = list(range(len(M))); t = [0, 0, 0]
    yield [r[:] for r in M], v[:], None, t[:]
    while v:
        i = next((k for k in v if M[k][k] != 0), None)
        if i is not None:
            d = M[i][i]; v.remove(i); t[0 if d < 0 else 2] += 1
            for x in v:
                for y in v:
                    if x <= y: M[x][y] = M[y][x] = M[x][y]-M[x][i]*M[i][y]/d
            act = ("loop", i, None)
        else:
            e = [(x, y) for k, x in enumerate(v) for y in v[k+1:] if M[x][y] != 0]
            if not e:
                t[1] += len(v); yield [r[:] for r in M], v[:], ("dots", None, None), t[:]; return
            deg = lambda x: sum(M[x][y] != 0 for y in v)
            a, b = min(e, key=lambda p: deg(p[0])*deg(p[1])); r = M[a][b]
            v.remove(a); v.remove(b); t[0] += 1; t[2] += 1
            old = [q[:] for q in M]
            for x in v:
                for y in v: M[x][y] = old[x][y]-(old[x][a]*old[b][y]+old[x][b]*old[a][y])/r
            act = ("edge", a, b)
        yield [r[:] for r in M], v[:], act, t[:]

def storyboard(smiles, out, title=""):
    A, P = pi_graph(smiles); S = list(steps(A)); n = len(S); col = min(n, 5); row = -(-n//col)
    fig, ax = plt.subplots(row, col, figsize=(2.7*col, 2.9*row+.5), squeeze=False)
    pad = .9
    for k, a in enumerate(ax.flat):
        a.set_axis_off()
        if k >= n: continue
        M, v, act, t = S[k]
        nxt = S[k+1][2] if k+1 < n else None
        hot = set(x for x in (nxt or ())[1:] if x is not None)
        for i, x in enumerate(v):
            for y in v[i+1:]:
                if M[x][y] == 0: continue
                h = hot == {x, y}
                a.plot(*P[[x, y]].T, color=ABOVE if h else INK, lw=3 if h else 1.6, ls="-" if M[x][y] < 0 else (0, (3, 2)), zorder=1)
                if abs(M[x][y]) != 1:
                    q = P[[x, y]].mean(0); a.text(*q, str(abs(M[x][y])), fontsize=8, ha="center", va="center", bbox=dict(fc="white", ec="none", pad=1))
        gone = [x for x in range(len(P)) if x not in v]
        a.scatter(*P[gone].T, s=14, color="#DDDDD8", zorder=0)
        last = act and act[0] == "dots"
        a.scatter(*P[v].T, s=90 if last else 42, color=MID if last else INK, zorder=2)
        for x in v:
            if M[x][x] != 0: a.annotate(("+" if M[x][x] > 0 else "−")+(str(abs(M[x][x])) if abs(M[x][x]) != 1 else ""), P[x], (6, 6), textcoords="offset points", fontsize=11, color=ABOVE, weight="bold")
        a.set_xlim(P[:, 0].min()-pad, P[:, 0].max()+pad); a.set_ylim(P[:, 1].min()-pad, P[:, 1].max()+pad); a.set_aspect("equal")
        a.set_title("start" if k == 0 else {"edge": "line removed", "loop": "loop removed", "dots": "only dots left"}[act[0]], fontsize=10)
        a.text(.5, -.04, f"bonding {t[0]}   nonb. {t[1]}   antib. {t[2]}", transform=a.transAxes, ha="center", fontsize=8.5, color=MUTE)
    b, z, c = S[-1][3]
    fig.suptitle(f"{title or smiles}: {b} bonding, {z} nonbonding, {c} antibonding", fontsize=13, weight="bold", y=1.0)
    fig.text(.5, -.02, "orange line = removed next.  solid = attractive, dashed = sign-reversed coupling", ha="center", fontsize=9, color=MUTE)
    fig.tight_layout(); fig.savefig(out); plt.close(fig)
    return b, z, c
if __name__ == "__main__":
    if len(sys.argv) < 2: raise SystemExit(__doc__)
    print(storyboard(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "reduction.png"))
