# One law: a count changes only when a level touches E

Tags: **[Lean]** proved in `lean/VifGeneral`, **[paper]** derived here by hand, **[numerics]** computed with the Python programs.

## 1. The law

A graph M has levels below, at and above E. The three numbers are its count, Sinanoğlu's level pattern index (LPI).

Two facts are enough. A level that lies strictly below E stays there under every small change of the graph (`negIdx_open` [Lean]), and the same is true
above E (`posIdx_open` [Lean]). The three numbers always add up to the number of dots (`counts_sum` [Lean]). So as long as no level lies
at E, neither number can change. It does not matter what is changed: a bond, an energy, a place, a wave vector or the speed of light (`one_law`,
`one_law_family` [Lean]).

Level by level: if level number j is above E in one graph and below E in another, then on every continuous way between them there is a graph in which this level
lies exactly at E (`level_touches`, `path_touches` [Lean]).

**Rooms.** The converse holds too. Two graphs without a level at E can be deformed into each other without touching E if and only if their counts are equal
(`same_room` [Lean]). The reason: a change of orbitals can be done little by little (`drawing_is_deforming` [Lean]), and at the end every graph is a set of
separate dots with loops ±1. So the count is the complete name of a room, and there is no further rule of this kind for general graphs. Inside a
smaller family of graphs there can be more names:

- If a symmetry is kept, every symmetry species has its own count (`same_room_species` [Lean]).
- Alternant molecules with n starred and n unstarred atoms always have the count (n, 0, n). For real bonds one more thing is conserved, the sign of det B, where
  B is the matrix of bonds between the two kinds of atoms (`alternant_rooms` [Lean]).
- If bonds may carry phases, this sign is lost and only one room is left (`one_room_with_phases` [Lean]).

In physics these are zero-dimensional cases of the classes known as the tenfold way.

## 2. Energy

**The area law.** Fill all levels up to μ. The energy gained, the sum of μ − ε over the filled levels, is the area under the count between the bottom of the
spectrum and μ (`area_law` [Lean]). The count comes from moves on the graph, so the energy needs no levels either. A molecule whose count is nowhere smaller is
at least as stable (`more_count_more_stable` [Lean]).

**Graphs that depend on E.** Whenever something is removed from a graph, the rest depends on E: hidden orbitals, the shadows of the Dirac equation, a surface
under a molecule, the atoms of a crystal. The graph is then no longer H − E·S, but as long as E does not pass a level of the removed part, every loop still falls when
E rises. That is enough. Between a and b the count rises by the number of levels with a ≤ E < b, each taken as often as it is degenerate (`count_is_levels` [Lean]). There are finitely many of them
(`levels_finite` [Lean]). Two graphs with the same levels, however different they look, have the same count (`same_levels_same_count` [Lean]).

The proof uses the law alone. Just below a level the count is still the old one. Just above it the level is included completely, because everything at or below E
has fallen past it (`falls_past` [Lean]). Between levels nothing changes.

## 3. Reactions

A ring of 2(m + 1) atoms has double bonds o₀ … oₘ in the reactant and e₀ … eₘ in the product. Let N be the number of its (4q+2)ₛ and (4r)ₐ components. Then

    det B = o₀ o₁ ⋯ oₘ − (−1)ᴺ · e₀ e₁ ⋯ eₘ                                  (`det_ringB` [Lean])

- **N odd:** a sum of positive numbers. No level touches E, however strong or weak the bonds are (`allowed_never_touches` [Lean]).
- **N even:** a difference that changes sign on the way. At some moment both products are equal, and there at least two orbitals are nonbonding. The molecule
  is a diradical (`forbidden_must_touch` [Lean]).

This is the rule of Woodward and Hoffmann, and `woodward_hoffmann` [Lean] states it as "if and only if" for *all* ways through real bonds between starred
and unstarred atoms, not only the direct one.

**Several rings.** A Kekulé structure is a pairing of starred with unstarred atoms, and the sign of its determinant is the sign of a permutation. Going from one
pairing to another changes the sign once for every ring with 4q atoms (`kekule_rule` [Lean]). Two forbidden [2+2] reactions side by side therefore lie in the
same room. To use this, the partners must be linked while they react: without bonds between them the smallest distance of a level from E is 0, with bonds of 0.4 |β| it is
0.4 |β| [numerics].

**Round the wall.** With phases the wall of the [2+2] reaction shrinks to a point (`phases_lift_the_ban` [Lean]). If the closing bond gets a phase of
0, π/4, π/2 or π on the way, the nearest level stays 0, 0.20, 0.38 or 0.67 |β| away from E [numerics]. A magnetic field gives such phases only when a good part
of a flux quantum passes through the ring. For a ring of a few Å² that means 10⁴ to 10⁵ tesla.

**With repulsion.** A sign cannot survive repulsion, but an order of energies does. Take a ring with any bonds, k electron pairs and any interaction that depends on
the positions of all electrons. If N is odd, the ring closed in this way has the lowest energy of all ways to close it (`rule_with_repulsion` [Lean]). For the triplet state the
same holds if N is even (`rule_reversed_for_triplet` [Lean]). As long as the ring is open, both ways are the same molecule (`open_ring_same` [Lean]).
The price of the wrong ring, half way through the reaction, in |β| [numerics]:

| U / \|β\| | 0 | 4 | 8 | 16 |
|---|---|---|---|---|
| [2+2] | 0.828 | 0.092 | 0.016 | 0.002 |
| [4+2] | 0.536 | 0.016 | 0.0008 | < 0.0001 |

Repulsion weakens the rule quickly but does not reverse it.

**Tests** [numerics]: 16 textbook reactions, all right. 20,000 random rings against the formula, none wrong. 300 random ways for forbidden reactions, all cross a wall.
240 rings with random bonds and interactions, the inequality always holds.

## 4. Radicals

Give starred atoms the loop φ and unstarred atoms the loop −φ, where φ is any function of the place. The graph is

    [ φ    T  ]
    [ Tᵀ  −φ  ]        T : bonds between starred and unstarred atoms

If φ > 0 on all atoms, there are N° levels below E, and if φ < 0 on all atoms, there are N* (`count_outside` [Lean]). Both numbers do not depend on the bonds. Now let φ be the
distance from a line, times a small factor κ, and move the line across the molecule. By the law each of the N* − N° extra levels passes through E on the way
(`every_radical_is_met` [Lean]).

- **Hidden radicals.** If N* = N° but the count is different somewhere inside, there is an unpaired orbital on the way in and another one on the way out
  (`hidden_radicals` [Lean]).
- **Counting by cutting.** Without any calculation: the count inside a region is the count of its atoms, up to the number of atoms needed to touch all bonds that
  cross its border (`count_by_cutting` [Lean]).
- **What a step is.** At a step there is an orbital that is near E and near the line. The product of its distance from E and its width in space is at most half the
  largest sum of bonds at an atom times the bond length (`step_orbital` [Lean]), an uncertainty relation read backwards.

| Molecule | Atoms | N* − N° | Radicals met along the molecule (bond lengths) | At least, by cutting |
|---|---|---|---|---|
| phenalenyl | 13 | 1 | 0.0 | 1 |
| triangulene | 22 | 2 | −1.0, +1.0 | 2 |
| [4]triangulene | 33 | 3 | −1.8, −0.1, +1.9 | 3 |
| [5]triangulene | 46 | 4 | −2.5, −1.1, +0.8, +2.9 | 4 |
| Clar's goblet | 38 | 0 | −3.0, +3.0 | 1 |
| coronene | 24 | 0 | none | 0 |
| pentacene | 22 | 0 | none | 0 |

The two radicals of the goblet sit on atoms of different colours: 98 % of the first on starred atoms, 98 % of the second on unstarred ones. The places do not depend on
κ (0.02 to 0.4) [numerics]. The larger ones have been made on surfaces: triangulene by [Pavliček et al. 2017](https://doi.org/10.1038/nnano.2016.305),
[4]triangulene by [Mishra et al. 2019](https://doi.org/10.1021/jacs.9b05319), [5]triangulene by [Su et al. 2019](https://doi.org/10.1126/sciadv.aav7717), and the
goblet by [Mishra et al. 2020](https://doi.org/10.1038/s41565-019-0577-9), who found opposite spins.

## 5. The spin of a molecule

With repulsion between the electrons one-electron levels lose their meaning. What remains is a count of atoms.

**Theorem** (Lieb 1989; `spin_of_a_molecule`, `spin_is_a_count` [Lean]). Take a connected molecule with atoms of two colours, bonds of any strength between different colours, any
repulsion Uᵢ > 0 on the atoms, and one electron per atom. The lowest energy is reached exactly for the numbers of spin-up electrons between N° and N*, and for each of
them by one state only. These states are the directions of one spin S = |N* − N°| / 2.

The steps of the proof, all in Lean (`Magnet*`):

1. For spin down count holes instead of electrons. The repulsion turns into an attraction, and a state of the molecule becomes a matrix Ψ: rows are the places of the spin-up electrons,
   columns the places of the spin-down holes.
2. Replacing Ψ by its absolute value (ΨΨ†)^½ never raises the energy. So a lowest state can be chosen positive.
3. The molecule is connected and every atom repels. A positive lowest state then contains every covalent structure, one electron on each atom, with a positive weight. Two different lowest states
   could be combined to one without this property, so there is only one.
4. Turning a spin commutes with the Hamiltonian. Between N° and N* the energy is flat, outside it rises at every step (`order_of_spins` [Lean]).
5. Going back from holes to electrons gives a sign for each colour. Spins on the same colour are parallel, on different colours opposite (`parallel_or_opposite` [Lean]).

| Molecule | N*, N° | Spin: count = exact = experiment | Price of one more turned spin, U = 4 \|β\| |
|---|---|---|---|
| allyl | 2, 1 | 1/2 | 1.24 \|β\| |
| cyclobutadiene, square | 2, 2 | 0 | 0.30 |
| trimethylenemethane | 3, 1 | 1 | 1.63 |
| pentadienyl | 3, 2 | 1/2 | 0.92 |
| benzene | 3, 3 | 0 | 0.77 |
| tetramethyleneethane | 3, 3 | 0 | 0.06 |
| benzyl | 4, 3 | 1/2 | 0.86 |
| o-xylylene | 4, 4 | 0 | 0.26 |
| m-xylylene | 5, 3 | 1 | 1.01 |
| p-xylylene | 4, 4 | 0 | 0.25 |

Experiments: trimethylenemethane is a triplet ([Dowd 1966](https://doi.org/10.1021/ja00963a039)), and so is m-xylylene ([Wright & Platz 1983](https://doi.org/10.1021/ja00341a057),
[Wenthold et al. 1997](https://doi.org/10.1021/ja9623830)). Tetramethyleneethane is a singlet by a small margin ([Clifford et al. 1998](https://doi.org/10.1039/a707322d)), which fits the
smallest number in the table. Cyclobutadiene is a singlet, and the square is the transition state between its two rectangles
([Whitman & Carpenter 1982](https://doi.org/10.1021/ja00387a065)). Allyl, pentadienyl and benzyl are radicals with one unpaired electron. Benzene, o- and p-xylylene have closed shells.

Tests [numerics]: 60 random molecules with random bonds and a different repulsion on every atom. The energy is flat exactly between the two colour numbers, and 516 pairs of spins all have the predicted direction.

## 6. Crystals and the colour of gold

**Metals.** In a crystal the graph depends on the wave vector k, and its lines are complex numbers or quaternions. The law says: if the count differs at two wave vectors, some
wave vector has a level exactly at E, and the crystal conducts (`metal_of_count` [Lean]). With both spins alike every count is even. The average count is the number
of electrons per cell. If this number is odd, the count cannot be the same everywhere (`odd_cell_is_metal` [Lean]).

**The graph of gold** (`metal.py`, `lattice.py`) is built in four steps.

1. *Loops* come from the atom: the radial Dirac equation inside a sphere around each nucleus, self-consistent, in the local density approximation.
2. *Lines* come from the lattice: free waves between the spheres, made short by screening. They are pure geometry and the same for every fcc metal.
3. The f orbitals lie far above and are removed with move 1. Nine dots per atom are left, one s, three p and five d, with quaternion lines. These are the nine orbitals of the 18-electron rule.
4. Loops and lines depend on E. `count_is_levels` says that the count is still right. For drawing bands the graph is taken at two energies and written as H − E·O.

The two moves on this energy-dependent graph give the same count as the levels of H − E·O in all 339 cases tried [numerics]. At 4,000 random wave vectors 10 electrons lie below the Fermi energy at half
of them and 12 at the other half, 10.99 on average. The same is true for silver. Both are metals.

**Levels** of gold in eV from the Fermi level [numerics]. PBE and measured values are from [Rangel et al. 2012](https://arxiv.org/abs/1203.4508), Table II.

| Point | here | PBE | here, d loops lowered | measured |
|---|---|---|---|---|
| Γ | −10.01 | −10.19 | −9.21 | |
| | −5.30 | −5.67 | −6.01 | −6.01 |
| | −4.09 | −4.46 | −4.80 | −4.68 |
| | −2.92 | −3.27 | −3.62 | −3.71 |
| L | −7.44 | −7.74 | −7.80 | −7.80 |
| | −5.46 | −5.79 | −6.16 | −6.20 |
| | −4.29 | −4.61 | −4.98 | −5.00 |
| | −2.27 | −2.61 | −2.94 | −3.20 |
| | −1.57 | −1.90 | −2.26 (used) | −2.30 |
| | −1.41 | −1.37 | −0.61 | −1.00 |

The local density approximation puts the d levels of both metals too high. The third column lowers the d loops of gold by 1.5 eV. This number was chosen so that one level, marked "used", falls on the measured
one. For silver it is 1.9 eV, fixed by the highest d level at X. The 16 other measured levels of the two metals then come out with a mean error of 0.13 eV (0.95 eV before) and a largest error of 0.39 eV. No colour was
used. Before the shift silver agrees with plane-wave levels in the same approximation ([Marini et al. 2002](https://arxiv.org/abs/cond-mat/0206322), Table I) within 0.15 eV.

**Why gold and not silver.** The highest d level at X lies below the Fermi level by [numerics]:

| Crystal | eV |
|---|---|
| silver, without relativity | 3.13 |
| gold, without relativity | 3.07 |
| gold, only heavier electrons | 1.95 |
| gold, only better screening | 2.07 |
| gold, both | 0.99 |

Without relativity gold would be a second silver. Two effects of similar size, the heavier s electron and the better screening of the d electrons, push the d levels up until jumps out of them absorb blue light.

**Colour** (`colour.py`). The line from an orbital to its shadow is its velocity, v = cα. All jumps at all wave vectors give the dielectric function, then the reflectivity of a flat mirror, then its colour in
daylight. As a check, these velocities agree with the slopes of the bands within 1 % [numerics].

| Mirror | without relativity | with relativity | d loops lowered | measured |
|---|---|---|---|---|
| gold | `#fcfcf8` white | `#d1c1b9` pinkish grey | `#fcf8b5` pale yellow | `#ffdea2` |
| silver | `#fdfcf9` white | `#f9fed0` faint yellow | `#fdfdfc` white | `#fefdfc` |

The measured columns use the optical constants of [Johnson & Christy 1972](https://doi.org/10.1103/PhysRevB.6.4370). The computed edge of gold lies a little too far in the blue, so its yellow is paler than the real one.

## 7. The speed of light

Relativity is the road along 1/c². Every orbital has a shadow with a level near −2c², and the shadows are removed first. The [note on relativity](relativity.md) follows this road: the electron gets heavier
(`mass_theorem` [Lean]) and no bound level is lost (`never_unbinds` [Lean]). In the atom of gold the 6s level moves down and the 5d levels move up. On the way the count at −5 eV rises from 10 to 12 (figure in [the README](../README.md#the-law)).

## 8. What the law does not say

The law says whether a level has to touch E. It does not say how long this takes or what it costs, so it gives no barrier heights. A reaction in the same room can still be slow for other reasons, and a real
molecule can avoid a forbidden way by other mechanisms, for example in steps. The [list of limits](checks.md#limits) goes through the single theorems.
