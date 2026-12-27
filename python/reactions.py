"""Reactions as walks between rooms.

A concerted reaction exchanges double bonds around rings of atoms. Reactant and product are two pairings of
starred with unstarred atoms. If they lie in different rooms, some level must touch E on every way through real
bonds, and the reaction is forbidden. lean/VifGeneral/Reactions.lean proves that this is the Woodward-Hoffmann
rule, that phases remove the ban, and that repulsion keeps the energetic order.
    python reactions.py
"""
import numpy as np
from scipy.optimize import brentq
from vifx import reduce_graph
import correlated as co


# ---- the rule ----------------------------------------------------------------------------------------------
def allowed(components):
    """components: (electrons, face), face 's' or 'a'. Odd number of (4q+2)s and (4r)a components: allowed."""
    return sum((n % 4 == 2 and f == "s") or (n % 4 == 0 and f == "a") for n, f in components) % 2 == 1


def pairing(pairs, star, unstar, turned=()):
    B = np.zeros((len(star), len(unstar)))
    for i, j in pairs:
        if i not in star: i, j = j, i
        B[star.index(i), unstar.index(j)] = -1. if (i, j) in turned or (j, i) in turned else 1.
    return B


def decide(reactant, product, turned=()):
    """Any concerted reaction between two sets of electron pairs, given as lists of atom pairs; `turned` are the
    bonds that close with a phase turn. Returns (allowed?, sizes of the rings through which the pairs move)."""
    near = {}
    for i, j in list(reactant) + list(product):
        near.setdefault(i, []).append(j); near.setdefault(j, []).append(i)
    colour, rings = {}, []
    for a in sorted(near):
        if a in colour: continue
        colour[a] = 1; stack = [a]; size = 0
        while stack:
            x = stack.pop(); size += 1
            for y in near[x]:
                if y not in colour: colour[y] = -colour[x]; stack.append(y)
        rings.append(size)
    star = [a for a in sorted(near) if colour[a] > 0]; unstar = [a for a in sorted(near) if colour[a] < 0]
    s = np.linalg.det(pairing(reactant, star, unstar, turned)) * np.linalg.det(pairing(product, star, unstar, turned))
    return s > 0, [r for r in rings if r > 2]


def ring_pairs(k):
    """reactant and product pairs of a ring of 2k atoms"""
    return [(2 * i, 2 * i + 1) for i in range(k)], [(2 * i + 1, (2 * i + 2) % (2 * k)) for i in range(k)]


# name: components, outcome under thermal conditions in the textbooks
REACTIONS = {
    "Diels-Alder [4s+2s]": ([(4, "s"), (2, "s")], True),
    "ethylene dimer [2s+2s]": ([(2, "s"), (2, "s")], False),
    "ketene [2s+2a]": ([(2, "s"), (2, "a")], True),
    "[4s+4s] cycloaddition": ([(4, "s"), (4, "s")], False),
    "[6s+4s] cycloaddition": ([(6, "s"), (4, "s")], True),
    "[8s+2s] cycloaddition": ([(8, "s"), (2, "s")], True),
    "butadiene, conrotatory": ([(4, "a")], True),
    "butadiene, disrotatory": ([(4, "s")], False),
    "hexatriene, disrotatory": ([(6, "s")], True),
    "hexatriene, conrotatory": ([(6, "a")], False),
    "Cope [2s+2s+2s]": ([(2, "s"), (2, "s"), (2, "s")], True),
    "[1,3] H shift, same face": ([(2, "s"), (2, "s")], False),
    "[1,3] C shift, inversion": ([(2, "a"), (2, "s")], True),
    "[1,5] H shift, same face": ([(2, "s"), (4, "s")], True),
    "[1,7] H shift, opposite": ([(2, "s"), (6, "a")], True),
    "[1,7] H shift, same face": ([(2, "s"), (6, "s")], False),
}


def table():
    print("thermal reactions: rule, room of reactant and product, crossing on the direct way")
    for nm, (comp, known) in REACTIONS.items():
        k = sum(n for n, _ in comp) // 2; tau = (-1) ** sum(f == "a" for _, f in comp)
        R, P = ring_pairs(k); same, _ = decide(R, P, [(0, 2 * k - 1)] if tau < 0 else [])
        n0 = nonbonding_on_the_way(k, tau)
        assert allowed(comp) == same == known and (n0 == 0) == same, nm
        print(f"  {nm:26s} {k} pairs, {'Hueckel' if tau > 0 else 'Moebius'} ring:  {'allowed  ' if same else 'forbidden'}  {'no level touches E' if same else f'{n0} nonbonding orbitals on the way'}")


# ---- walls -------------------------------------------------------------------------------------------------
def ring_graph(t, k, tau, phase=0.):
    """starred x unstarred bonds of a ring of 2k atoms, breaking bonds 1 - t, forming bonds t"""
    B = np.zeros((k, k), complex if phase else float)
    for i in range(k):
        B[i, i] += 1 - t; B[i, (i + 1) % k] += t * ((tau * np.exp(1j * phase)) if i == k - 1 and phase else (tau if i == k - 1 else 1.))
    return B


def alt(B): return np.block([[np.zeros(B.shape), -B], [-B.T, np.zeros(B.shape)]])


def nonbonding_on_the_way(k, tau):
    """walk along the direct way; at a change of room count the nonbonding orbitals with the two moves"""
    g = np.linspace(0, 1, 402); d = [np.linalg.det(ring_graph(t, k, tau)) for t in g]
    for a, b, x, y in zip(g, g[1:], d, d[1:]):
        if x * y < 0:
            t = brentq(lambda t: np.linalg.det(ring_graph(t, k, tau)), a, b, xtol=1e-15)
            return reduce_graph(alt(ring_graph(t, k, tau)), tol=1e-7)[1]
    return 0


def test_rule(n=20000, seed=0):
    """product of the breaking bonds against product of the forming bonds, for random bonds; random ways"""
    rng = np.random.default_rng(seed); bad = 0
    for _ in range(n):
        k = int(rng.integers(1, 7)); o, e = rng.uniform(0, 2, (2, k)); tau = rng.choice([1, -1])
        B = np.diag(o) + 0.
        for i in range(k): B[i, (i + 1) % k] += e[i] * (tau if i == k - 1 else 1)
        bad += abs(np.linalg.det(B) - (o.prod() + (-1) ** (k - 1) * tau * e.prod())) > 1e-9
    assert bad == 0
    ways = 0
    for _ in range(300):                                     # forbidden: every random way through real bonds crosses
        k = int(rng.integers(2, 6)); tau = -1 if (k - 1) % 2 == 0 else 1
        s = [np.sign(np.linalg.det(ring_graph(t, k, tau))) for t in (0, 1)]; assert s[0] != s[1]
        N = rng.normal(size=(2, k, k)); way = lambda t: ring_graph(t, k, tau) + np.sin(np.pi * t) * N[0] + np.sin(2 * np.pi * t) * N[1]
        d = np.array([np.linalg.slogdet(way(t))[0] for t in np.linspace(0, 1, 400)]); ways += (d[1:] != d[:-1]).any()
    assert ways == 300
    print(f"\ndeterminant of the ring: {n} random rings, 0 wrong; forbidden: {ways} of 300 random ways cross a wall")


# ---- two reactions at once, and phases ---------------------------------------------------------------------
def two_at_once(c):
    """two forbidden [2+2] reactions side by side with bonds of strength c between the partners: smallest |level| on the way"""
    g = np.linspace(0, 1, 801); out = []
    for t in g:
        B = np.zeros((4, 4)); B[:2, :2] = B[2:, 2:] = ring_graph(t, 2, 1); w = c * np.sin(np.pi * t)
        B[:2, 2:] = w * np.eye(2); B[2:, :2] = w * np.array([[0, 1], [1, 0]]); out.append(np.linalg.svd(B, compute_uv=False)[-1])
    return min(out)


def gap_map(k, tau, T, PHI):
    return np.array([[np.linalg.svd(ring_graph(t, k, tau, p) if p else ring_graph(t, k, tau).astype(complex), compute_uv=False)[-1] for t in T] for p in PHI])


def around():
    print("\nround the wall, forbidden [2s+2s], smallest |level| on the way (in |beta|):")
    for p in (0, .25, .5, 1.):                               # the phase is switched on and off again on the way
        m = min(np.linalg.svd(ring_graph(t, 2, 1, p * np.pi * np.sin(np.pi * t)).astype(complex), compute_uv=False)[-1] for t in np.linspace(0, 1, 801))
        print(f"  largest phase {p:4.2f} pi: {m:.4f}"); assert (m > 1e-3) == (p > 0)
    a, b = two_at_once(0.), two_at_once(.4); assert a < 1e-9 < .1 < b
    ok, rings = decide([(0, 1), (2, 3), (4, 5), (6, 7)], [(1, 2), (3, 0), (5, 6), (7, 4)]); assert ok and rings == [4, 4]
    print(f"two forbidden [2+2] reactions at once: same room. Without bonds between the partners {a:.4f}, with bonds 0.4 {b:.4f}")


# ---- repulsion ---------------------------------------------------------------------------------------------
def bonds(k, t): b = np.empty(2 * k); b[0::2] = 1 - t; b[1::2] = t; return b


def cost(k, t, U, spin=0):
    """E(forbidden) - E(allowed) for a ring of 2k atoms at the point t of the reaction"""
    L = 2 * k; a, c = k + spin, k - spin; W = co.hubbard(L, a, c, U) - U * (a + c) / 2
    good, bad = (co.hueckel(L), co.moebius(L)) if a % 2 else (co.moebius(L), co.hueckel(L))
    return co.ground(co.ring(L, a, c, bonds(k, t), bad, bad, W))[0] - co.ground(co.ring(L, a, c, bonds(k, t), good, good, W))[0]


def repulsion(n=120, seed=3):
    rng = np.random.default_rng(seed); low = {0: np.inf, 1: np.inf}
    for spin in (0, 1):
        for _ in range(n):
            k = int(rng.integers(2, 4)); L = 2 * k; a, c = k + spin, k - spin; b = rng.uniform(0, 2, L)
            W = rng.choice([0, 1, 10, 40]) * rng.normal(size=len(co.configs(L, a)) * len(co.configs(L, c)))
            good, bad = (co.hueckel(L), co.moebius(L)) if a % 2 else (co.moebius(L), co.hueckel(L))
            low[spin] = min(low[spin], co.ground(co.ring(L, a, c, b, bad, bad, W))[0] - co.ground(co.ring(L, a, c, b, good, good, W))[0])
    assert min(low.values()) > -1e-9
    print(f"\nrepulsion: {n} + {n} rings with random bonds and random interactions; smallest E(forbidden) - E(allowed):")
    print(f"  ground state {low[0]:.1e}, triplet (rule reversed) {low[1]:.1e}: never negative")
    for k, nm in ((2, "[2+2]"), (3, "[4+2]")):
        print(f"  {nm} in the middle of the reaction, U = 0, 4, 8, 16:", *(f"{cost(k, .5, U):.4f}" for U in (0, 4, 8, 16)))


if __name__ == "__main__":
    table(); test_rule(); around(); repulsion()
