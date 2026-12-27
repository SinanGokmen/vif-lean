"""When repulsion reverses the ring rule.

The one-ring rule (4n + 2 atoms: Hueckel, 4n: Moebius) does not carry over to rings with side atoms once electrons repel.
1. Counterexamples, the first proved exactly in lean/VifGeneral/RingRuleFails.lean.
2. The law. Take a ring of m centres (repulsion U, parallel spins) and m linkers, where each linker is held by a side atom with
   strength tau. For weak ring bonds t the part of the energy that feels the twist phi is
       E(phi) = (2/pi) cos(phi) prod(t) J_m(U/2, tau),   J_m = -2 pi Res_{z = tau} [ z / ((z^2 - tau^2)(z + U/2)) ]^m .
   Its sign changes floor(m/2) times as U grows. This is fourth, sixth, ... order perturbation theory, checked here
   against exact diagonalisation.
3. Rings of closed-shell parts keep the usual rule at every repulsion (same order, same check)."""
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import comb, pi
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from polycycle import hops, occ, energy

SQ = [(0, 1), (1, 2), (2, 3), (0, 3)]
# name, atoms, spin-up electrons, lines, bonds, repulsions, line reversed in the molecule that the rule prefers, line reversed in the winner
EXAMPLES = [
    ("square + 1 side atom (Lean)", 5, 3, SQ+[(3, 4)], (2, 2, 3, 3, 5), (60, 2, 60, 2, 2), (0,), ()),
    ("square + 2 side atoms, singlet", 6, 3, SQ+[(3, 4), (0, 5)], (1.9, .65, .75, .45, .45, 4.4), (.5, .2, 17, .2, .4, 19), (1,), ()),
    ("two fused squares", 6, 3, SQ+[(3, 4), (4, 5), (0, 5)], (7, .1, 1, 18, 10, .1, 3.9), (12, 12, .5, .5, 18, .7), (3,), (4,)),
    ("equal U on all atoms", 6, 4, SQ+[(1, 4), (3, 5)], (.01,)*4+(.193,)*2, (1,)*6, (0,), ()),
]
def pair(L, a, lines, b, U, rule, other):
    """lowest energies of the molecule that the rule prefers and of its rival"""
    out = []
    for flipped in (rule, other):
        s = np.ones(len(lines)); s[list(flipped)] = -1; out.append(energy(L, a, L-a, lines, np.array(b, float), s, s, np.array(U, float)))
    return out

# ---- the law
def poly(m):
    """integer polynomial p with J_m(u, 1) = -2 pi p(u) / (2^(2m-1) (1+u)^(2m-1)), lowest degree first"""
    neg = lambda k: (-1)**k*comb(m+k-1, k)                      # binomial(-m, k)
    p = [0]*m
    for i in range(m):
        for j in range(m-i):
            k = m-1-i-j; c = comb(m, i)*neg(j)*neg(k)*2**(m-1-j)
            for q in range(m-k): p[q] += c*comb(m-1-k, q)       # times (1+u)^(m-1-k)
    return p
def J(m, u): return -2*pi*sum(c*u**q for q, c in enumerate(poly(m)))/(2**(2*m-1)*(1+u)**(2*m-1))
def flips(m):
    """values of U/(2 tau) at which the preferred twist changes, certified by exact signs between them"""
    p = poly(m)
    while p[-1] == 0: p.pop()
    r = np.roots(p[::-1]); r = np.sort(r[(abs(r.imag) < 1e-9) & (r.real > 0)].real)
    t = [F(0)]+[F((x+y)/2) for x, y in zip(r, r[1:])]+[F(r[-1]*2)]; s = [sum(c*x**q for q, c in enumerate(p)) > 0 for x in t]
    assert len(r) == m//2 and all(x != y for x, y in zip(s, s[1:])); return r
def usual(m): return "Hückel" if m % 2 else "Möbius"             # ring of 2m atoms
def winner(m, u): return "Möbius" if J(m, u) > 0 else "Hückel"

# ---- exact diagonalisation
def ground(L, a, c, lines, b, U):
    A, B = hops(L, a, lines, b, np.ones(len(b))).real, hops(L, c, lines, b, np.ones(len(b))).real
    H = (sp.kron(A, sp.identity(B.shape[0]))+sp.kron(sp.identity(A.shape[0]), B)+sp.diags(((occ(L, a)*U)@occ(L, c).T).ravel())).tocsr()
    if H.shape[0] < 1000: return np.linalg.eigvalsh(H.toarray())[0]
    return eigsh(H, k=1, which="SA", tol=0, ncv=40, v0=np.random.default_rng(1).normal(size=H.shape[0]))[0][0]
def exact(args):
    """[E(Hueckel) - E(Moebius)] / (2 prod t) for m centres, U/(2 tau) = u, ring bonds g, tau = 1"""
    m, u, g = args; n = 2*m; lines = [(i, (i+1) % n) for i in range(n)]+[(2*k+1, n+k) for k in range(m)]
    b = np.array([g]*n+[1.]*m); f = b.copy(); f[0] = -g; U = np.zeros(3*m); U[0:n:2] = 2*u
    return (ground(3*m, n, m, lines, b, U)-ground(3*m, n, m, lines, f, U))/(2*g**n)
POINTS = [(2, .3, .03), (2, .8, .03), (2, 1.25, .03), (2, 4, .05), (3, .1, .03), (3, .25, .05), (3, .45, .05), (3, 3, .1), (4, .1, .07), (4, 1, .12), (4, 5, .3)]
def closed(args):
    """four pairs of atoms joined in a ring through one atom each"""
    tau, U = args; g = .05; lines = SQ+[(k, k+4) for k in range(4)]; b = np.array([g]*4+list(tau)); f = b.copy(); f[0] = -g
    return (ground(8, 4, 4, lines, b, np.array(U))-ground(8, 4, 4, lines, f, np.array(U)))/(2*g**4)
def survey(pool):
    """slow cases first, so that they run side by side"""
    order = sorted(POINTS, key=lambda p: -p[0]); return dict(zip(order, pool.map(exact, order)))

if __name__ == "__main__":
    print("the ring rule fails with side atoms and repulsion (E of the preferred molecule - E of its rival, positive = failure)")
    for nm, L, a, lines, b, U, rule, other in EXAMPLES:
        x, y = pair(L, a, lines, b, U, rule, other); assert x-y > 1e-10; print(f"  {nm:32s} {x:.6f} - ({y:.6f}) = {x-y:.2e}")
    x, y = pair(*EXAMPLES[0][1:]); assert y < -41.908 < x
    print("flips of the rule with growing U/(2 tau):")
    for m in range(2, 23):
        r = flips(m); assert winner(m, 0) == usual(m)
        if m < 9: print(f"  ring of {2*m:2d}: {usual(m)} at U = 0, flips at {', '.join(f'{x:.4f}' for x in r)}, then {winner(m, 1e6)}")
    rng = np.random.default_rng(2); tests = [((1.,)*4, (U,)*8) for U in (.5, 2., 8., 20.)]+[(tuple(np.exp(rng.uniform(-.7, .7, 4))), tuple(np.exp(rng.uniform(-2, 3, 8)))) for _ in range(6)]
    with ProcessPoolExecutor(3) as pool:
        got = survey(pool); cl = list(pool.map(closed, tests))
    print("exact diagonalisation against the law, [E(Hueckel) - E(Moebius)] / (2 prod t):")
    for (m, u, g), x in sorted(got.items()):
        y = 2/pi*J(m, u); assert x*y > 0 and abs(x-y) < .25*abs(y); print(f"  ring of {2*m}, U/(2 tau) = {u:<5} exact {x: .6f}  law {y: .6f}  {winner(m, u)}")
    assert min(cl) > 0; print(f"four closed-shell pairs in a ring: Moebius preferred in {len(cl)}/{len(cl)}, as the usual rule says; smallest value {min(cl):.6f}")
