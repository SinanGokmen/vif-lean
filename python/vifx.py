"""Generalised VIF: exact graph reduction for H - E*S, and d-electron counting.

The two moves are the ones proved sound and complete in lean/VifGeneral/Algorithm.lean.
This Python code is an independent implementation of those moves (it is tested, not verified).
"""
from fractions import Fraction as F
import numpy as np


def reduce_graph(M, names=None, log=None, tol=0):
    """LPI = (below, at, above) of a symmetric matrix. Exact for int/Fraction input (tol=0);
    for floats give tol > 0 and the largest available pivot is used."""
    M = [list(r) for r in M]
    v = list(range(len(M)))
    names = names or [str(i) for i in v]
    below = above = 0
    while v:
        i = max(v, key=lambda k: abs(M[k][k]))
        pairs = [(abs(M[a][b]), a, b) for k, a in enumerate(v) for b in v[k + 1:]]
        off, a, b = max(pairs, default=(0, None, None))
        d = M[i][i]
        # Bunch-Parlett threshold for floats; exact arithmetic takes any loop first
        if abs(d) > tol and (tol == 0 or abs(d) >= 0.64 * off):
            v.remove(i)
            below, above = below + (d < 0), above + (d > 0)
            for x in v:
                for y in v:
                    if M[x][i] and M[i][y]:
                        M[x][y] -= M[x][i] * M[i][y] / d
            if log is not None:
                log.append(f"loop {names[i]} ({d}) -> {'below' if d < 0 else 'above'}")
        elif off > tol:
            # general 2x2 block; with zero loops this is exactly the `edge` move
            p, r, s = M[a][a], M[a][b], M[b][b]
            det = p * s - r * r
            v.remove(a); v.remove(b)
            below += 1; above += 1        # det < 0 here
            for x in v:
                for y in v:
                    xa, xb, ay, by = M[x][a], M[x][b], M[a][y], M[b][y]
                    M[x][y] -= (s * xa * ay - r * (xa * by + xb * ay) + p * xb * by) / det
            if log is not None:
                log.append(f"line {names[a]}-{names[b]} ({r}) -> one below, one above")
        else:
            if log is not None:
                log.append("dots: " + ", ".join(names[k] for k in v) + " -> nonbonding")
            break
    return below, len(v), above


def count_at(H, S, E, tol=1e-9):
    """Orbitals (below, at, above) energy E for the generalised problem H c = E S c."""
    return reduce_graph(np.asarray(H) - E * np.asarray(S), tol=tol)


def level(H, S, k, lo, hi, eps=1e-6):
    """k-th orbital energy (k = 1, 2, ...) found only by counting (bisection)."""
    while hi - lo > eps:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if count_at(H, S, mid)[0] >= k else (mid, hi)
    return (lo + hi) / 2


# ---- metal complexes: sigma ligands along direction vectors -------------------------------
D = ["z2", "x2-y2", "xy", "xz", "yz"]


def d_row(v):
    """d-sigma couplings; common factors sqrt(3) dropped (allowed by the scaling rule)."""
    x, y, z = v
    return [2 * z * z - x * x - y * y, x * x - y * y, x * y, x * z, y * z]


GEOM = {
    "ML2 linear": [(0, 0, 1), (0, 0, -1)],
    "ML3 trigonal planar": [(2, 0, 0), (-1, "r3", 0), (-1, "-r3", 0)],
    "ML4 tetrahedral": [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)],
    "ML4 square planar": [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)],
    "ML5 trig. bipyramid": [(2, 0, 0), (-1, "r3", 0), (-1, "-r3", 0), (0, 0, 2), (0, 0, -2)],
    "ML5 square pyramid": [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1)],
    "ML6 octahedral": [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)],
    "ML6 trig. prism": [(2, 0, c) for c in (1.5, -1.5)] + [(-1, s, c) for s in ("r3", "-r3") for c in (1.5, -1.5)],
    "ML8 cube": [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)],
    "ML8 sq. antiprism": [(1, 0, .6), (-1, 0, .6), (0, 1, .6), (0, -1, .6)]
    + [(a, b, -.6) for a in ("h", "-h") for b in ("h", "-h")],
    "ML9 tricapped prism": [(2, 0, c) for c in (1.9, -1.9)] + [(-1, s, c) for s in ("r3", "-r3") for c in (1.9, -1.9)]
    + [(-2, 0, 0), (1, "r3", 0), (1, "-r3", 0)],
}
_C = {"r3": 3 ** .5, "-r3": -3 ** .5, "h": .5 ** .5, "-h": -.5 ** .5}


def vectors(name):
    return [tuple(float(_C.get(c, c)) for c in v) for v in GEOM[name]]


def d_count(vecs):
    """(L, rank B_d, nonbonding d, orbitals <= d level, 18-electron criterion met?)"""
    B = np.array([d_row(np.array(v) / np.linalg.norm(v)) for v in vecs]).T
    r = int(np.linalg.matrix_rank(B, tol=1e-9))
    L = len(vecs)
    return L, r, 5 - r, L + 5 - r, L == r + 4


if __name__ == "__main__":
    print("benzcyclobutadiene, exact reduction")
    E = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 1)]
    A = [[F(0)] * 8 for _ in range(8)]
    for i, j in E:
        A[i][j] = A[j][i] = F(-1)          # beta < 0: 'below' = bonding
    log = []
    print(reduce_graph(A, log=log)); print("\n".join(log))
    print(f"\n{'geometry':22s} L  r_d nonb_d  e-count(strict)  window(e-)  18e?")
    for g in GEOM:
        L, r, nb, k, ok = d_count(vectors(g))
        print(f"{g:22s} {L}  {r}    {nb}      {2*k:3d}            {2*k}-{2*(L+5)}     {'yes' if ok else '-'}")
