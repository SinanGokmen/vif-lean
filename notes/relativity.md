# Relativity: every orbital has a shadow

How the Dirac equation becomes a VIF graph, what it does to the levels, and how to use it by hand.
Tags: **[Lean]** proved in `lean/VifGeneral/Dirac*.lean`, **[paper]** derived here by hand,
**[numerics]** computed with `python/dirac.py` or `python/dirac_molecule.py`.

Units are atomic, energies are measured from the rest energy of the electron, and g = 2c² ≈ 37558 hartree.

## The graph

The Dirac equation gives every electron a large and a small component. Expand the large one in orbitals χ and the
small one in their *shadows* (σ·p)χ/2c. At energy E the graph is

    [ V − E S            T               ]     S, V, T : overlap, potential, kinetic energy of the orbitals
    [    T      W/2g − T − (E/g) T       ]     W = (σ·p) V (σ·p)

- An orbital keeps its usual loop, but without kinetic energy.
- Its line to the shadow *is* the kinetic energy.
- Lines between shadows are quaternions: W_ij = ∫V ∇χᵢ·∇χⱼ + iσ·∫V ∇χᵢ×∇χⱼ. This is the only place where spin enters. The second
  term is the spin–orbit coupling.

The count of this graph is the number of Dirac levels below, at and above E in the chosen basis (`graph_counts_levels`
[Lean]). A graph with quaternionic lines has a real form with the same structure, so everything below also holds with spin
(`spin_orbit_graph` [Lean]).

## The move: remove the shadows first

Let a and b be the lowest and the highest potential the shadows see (the extreme values of ⟨V⟩ over all combinations of
shadows). If b < 2c² + E, all shadow levels lie below E. Then

    count(graph with shadows) = one level below E per shadow + count( V − E S + T Q⁻¹ T ),     Q = T + (2E T − W)/2g

(`shadow_count` [Lean]). What remains is an ordinary graph on the orbitals.

## The electron gets heavier

**Mass theorem** (`mass_theorem`, `mass_of_a_level` [Lean]). The number of electron levels below E lies between the numbers
for two Schrödinger electrons in the same potential, with masses

    1 + (E − b)/2c²   and   1 + (E − a)/2c².

If E is itself a Dirac level, there is a mass between these two for which the Schrödinger electron has a level exactly at E.

*Why.* For any shadow vector z, zᵀQz lies between these two masses times the value without relativity. Since
yᵀQ⁻¹y = max over z of (2 zᵀy − zᵀQz), the kinetic energy T Q⁻¹ T lies between T divided by the larger and T divided by the
smaller mass. A larger form has fewer negative directions, so the counts are ordered.

The theorem needs no particular basis and no expansion in 1/c. In the local form 1 + (E − V)/2c² this mass is familiar from
scalar-relativistic calculations. The theorem says how it controls the levels.

## Why s goes down and d goes up

- **Direct effect: down.** For an electron in an attractive field b ≤ 0, so its mass is at least 1 + E/2c². For a valence level this is
  1 minus a few parts per million (`direct_effect` [Lean]). In a given field relativity therefore cannot raise a valence level noticeably, not
  even with spin–orbit coupling. At the ionisation limit it never loses a bound level (`never_unbinds` [Lean]).
- **Indirect effect: up.** If the inner shells shrink, they screen the nucleus better at every distance, and no level goes
  down (`shells_shrink`, `indirect_effect` [Lean], for the classical repulsion of spherical shells).

Gold and silver, valence levels in eV [numerics, local density approximation]:

| | without | mass only | screening only | both | extra mass |
|---|---|---|---|---|---|
| Au 6s | −4.42 | −6.96 | −3.78 | −6.06 | 4.7 % |
| Au 5d³⁄₂ | −8.29 | −11.42 | −5.56 | −8.11 | 1.2 % |
| Au 5d⁵⁄₂ | −8.29 | −9.55 | −5.56 | −6.57 | 0.5 % |
| Ag 5s | −4.28 | −4.92 | −4.08 | −4.69 | 1.7 % |
| Ag 4d⁵⁄₂ | −8.13 | −8.48 | −7.14 | −7.46 | 0.2 % |

"Mass only" is the Dirac equation in the nonrelativistic field, "screening only" the Schrödinger equation in the relativistic one. The extra mass is
the one that gives the Schrödinger electron the same level in the same relativistic field.

- Every level in the table goes down when only the mass changes, as `direct_effect` requires.
- Every level goes up when only the screening changes. `indirect_effect` proves this for the classical repulsion of the inner shells. The
  field used here also contains exchange and correlation, which the theorem does not cover, so this part is an observation.
- The gap from d⁵⁄₂ to s is 3.88 eV in gold and 3.84 eV in silver without relativity, and 0.52 and 2.77 eV with it.

## Adding dots

- Without its shadow an orbital has no kinetic energy. Even with poor shadows the electron levels never fall below those of the bare
  potential V (`collapse` [Lean]).
- One more shadow never lowers an electron level (`more_shadows` [Lean]). One more orbital never raises one (`more_orbitals` [Lean]).
  Together these are the minimax principle of the Dirac equation in a finite basis, stated as counting.
- An orbital that comes with its own shadow combines the two, so it can move a level either way. This is the known failure of variational
  bounds with kinetic balance ([Dyall & Fægri 1990](https://doi.org/10.1016/0009-2614%2890%2985321-3)).
- A higher potential never lowers a level (`potential_monotone` [Lean]).
- If orbitals and shadows change places and the potential changes sign, the count is the same with below and above exchanged. The shadow
  levels are the positron levels seen from the other side (`charge_conjugation` [Lean]).

## Floors: ZORA, IORA and any other guess

Replace the true shadow by X times the orbital, with any matrix X. This gives an ordinary eigenproblem for the electrons alone, and each
of its levels lies at or below the Dirac level (`trial_floor` [Lean]). The true shadow reaches the Dirac value (`trial_exact` [Lean]).
Two choices of X in common use give, for all levels with E ≤ 0,

    ZORA ≤ IORA ≤ Dirac        (`regular_order` [Lean]).

For E ≥ 0 the ZORA level is not below the Dirac level (`zora_above` [Lean]). In the field of the gold atom ZORA is 289 hartree too low for 1s and
IORA 17 [numerics]. For the 6s level both are off by less than 0.001 eV.

## Hydrogen-like ions with two dots

Take one orbital and one shadow with the same radial function r^(γ−1) e^(−Zr), γ² = 1 − Z²/c². The integrals are
⟨V⟩ = −Z²/γ and line = cZ/γ [paper]. The two levels of this graph are the exact Dirac 1s energy c²(γ − 1) and one shadow level
(`hydrogen_two_dots` [Lean]). Two consequences:

- The mass of the 1s electron is 2/(1 + γ) (`hydrogen_mass` [Lean]). For Z = 79 this is 10 % extra. The usual estimate
  1/√(1 − v²/c²) with v = Z gives 22 %. The mean radius shrinks by ⅔ (1 − γ) = 12 %, where that estimate gives 18 % [paper].
- The exact 1s energy is the geometric mean of the Schrödinger and the ZORA energy (`hydrogen_geometric_mean` [Lean]).

## Size of the effect

- Multiply every nuclear charge by Z and shrink the molecule by Z. The count at Z²E is then that of the original molecule at E
  with c replaced by c/Z (`z_squared_law` [Lean]). So relativity depends on Z/c only.
- For large enough c the count is that of the ordinary graph, plus one level per shadow (`nonrelativistic_limit` [Lean]).
- If only r combinations of shadows feel relativity, at most r levels cross any energy (`few_heavy_orbitals` [Lean]).

## Using it by hand

A valence graph does not need shadows. Three steps are enough:

1. Take the loops from the table below instead of the nonrelativistic ones. For a p or d shell use the average over its pairs as the loop,
   (E(p½) + 2 E(p³⁄₂))/3 or (2 E(d³⁄₂) + 3 E(d⁵⁄₂))/5.
2. Join the orbitals of the shell by spin–orbit lines.
   - *p shell:* a triangle with (ζ/2) k from x to y, (ζ/2) i from y to z and (ζ/2) j from z to x, where ζ = ⅔ (E(p³⁄₂) − E(p½)). One pair of levels
     goes down by ζ and two go up by ζ/2.
   - *t2g shell:* the same triangle with the opposite sign on every line, where ζ = ⅖ (E(d⁵⁄₂) − E(d³⁄₂)). One pair goes up by ζ and two go down by ζ/2
     (`t2g_triangle`, `t2g_count` [Lean]; with −ζ in place of ζ they cover the p shell).
   - *whole d shell:* `d_spin_orbit()` in `python/quatvif.py` returns the lines for ζ = 1.
3. Reduce with the same two moves.

Valence loops in eV, without → with relativity (`python dirac.py loops` [numerics, local density approximation]):

| | d | d³⁄₂, d⁵⁄₂ | s | s | p | p½, p³⁄₂ |
|---|---|---|---|---|---|---|
| | *without* | *with* | *without* | *with* | *without* | *with* |
| Cu | −5.50 | −5.50, −5.23 | −4.68 | −4.84 | | |
| Zn | −10.86 | −10.67, −10.31 | −6.06 | −6.21 | | |
| Ga | −20.03 | −19.72, −19.26 | −8.93 | −9.15 | −2.77 | −2.82, −2.69 |
| Ge | −30.40 | −29.95, −29.36 | −11.61 | −11.92 | −4.08 | −4.18, −3.98 |
| Ag | −8.13 | −8.02, −7.46 | −4.28 | −4.69 | | |
| Cd | −12.80 | −12.36, −11.66 | −5.56 | −5.94 | | |
| In | −19.88 | −19.27, −18.41 | −7.90 | −8.46 | −2.77 | −2.92, −2.60 |
| Sn | −27.35 | −26.56, −25.52 | −10.05 | −10.77 | −3.93 | −4.19, −3.73 |
| Au | −8.29 | −8.11, −6.57 | −4.42 | −6.06 | | |
| Hg | −12.31 | −11.26, −9.41 | −5.58 | −7.10 | | |
| Tl | −18.36 | −16.98, −14.77 | −7.76 | −9.76 | −2.76 | −3.38, −2.30 |
| Pb | −24.56 | −22.83, −20.24 | −9.72 | −12.21 | −3.86 | −4.81, −3.32 |

The s loop drops by 0.16 eV in copper, 0.41 eV in silver and 1.64 eV in gold. In lead the gap from 6s to the first 6p level grows from
5.86 to 7.40 eV, which is the inert pair. These are orbital levels of free neutral atoms. Do not mix them with the parameters of another
Hückel scheme.

## Whole molecules

`dirac_molecule.py` builds the graph with shadows for any molecule from Gaussian orbitals. For AuH with all 80 electrons it has 249 orbitals and 249
shadows. In the middle of the gap the two moves find 289 pairs of levels below: 249 shadows and 40 electron pairs. For AgH they find
179 + 24 [numerics]. The potential is the sum of the two atomic ones.

## Where it ends

At E = −2c² the shadows no longer lie below an electron level that has sunk that deep. In an attractive potential an ordinary graph,
V + 2c² S + 2g T(−W)⁻¹T, counts the sunken levels (`dive` [Lean]). For one electron and a nucleus of finite size (radius
1.2 A^⅓ fm, A = 2.5 Z) the 1s level dives at Z = 169.7 and 2p½ at 182.6 [numerics].

## Spin–orbit coupling and many electrons

If the coupling is added to the lines of a graph, it never raises the ground state, for any number of electrons and any interaction of
their positions (`spin_orbit_never_raises` [Lean]). *Why.* Take the best state without coupling and its three copies in which all spins are
turned by half a turn about x, y or z. The interaction does not notice the turns, and the coupling averages to zero over the four states. Their average
energy with coupling is therefore the energy without it, and at least one of the four lies at or below.
