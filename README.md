# vif-lean

![Is Müller's energy always too low? Two electrons: always. Three or more: not always. Hubbard model: always.](docs/visuals/cover.png)

**Müller's formula of 1984 gives the energy of electrons cheaply. Is it always too low? For one and two electrons yes, from three on not always.**

This repository has two parts:

1. [Müller's energy in six pictures](#müllers-energy-in-six-pictures): the answer to a question that Frank, Lieb, Seiringer and Siedentop left
   open in 2007.
2. [Counting electrons by drawing](#counting-electrons-by-drawing): Oktay Sinanoğlu's method as theorems, from benzene to the colour of gold.

The proofs in `lean/` are checked by Lean 4 with Mathlib, without `sorry`, and an audit lists the axioms behind the 263 main theorems. The answer
for real electric forces is proved on paper. The numbers are computed in Python.

- Paper on the first part: [paper/main.pdf](paper/main.pdf) (10 pages, not yet peer-reviewed)
- Author: Sinan Gökmen, Istanbul Technical University (gokmens23@itu.edu.tr)

## Müller's energy in six pictures

**1. A cheap number below the truth.** Electrons repel each other, so the exact energy depends on all of them at once. For ten electrons on a
coarse grid this takes 10³⁰ numbers. Müller's formula needs one table of 10⁶ numbers. Another cheap method, Hartree–Fock, is never too low.
Müller's formula came out too low in calculations. If this were a law, the two would trap the true energy of every molecule. Frank, Lieb,
Seiringer and Siedentop [asked in 2007](https://arxiv.org/abs/0705.1587) whether it is one, and proved it for two electrons.

![The exact energy of ten electrons needs 10³⁰ numbers, Müller's formula 10⁶. For helium the true energy lies between Müller's and Hartree–Fock.](docs/visuals/01_the_question.png)

**2. Why it can fail: a count.** Electrons avoid each other, and every pair that does so lowers the energy. N electrons make N(N − 1)/2 pairs. In
Müller's formula every electron has one partner, which makes N/2 pairs. The two counts agree only for N = 2. From three electrons on, the
formula misses pairs. Ordinary atoms and molecules hide this, because the formula finds too much energy for the pairs that it has.

![Pairs of electrons in reality and in Müller's formula: 1 and 1 for two electrons, 3 and 1½ for three, 6 and 2 for four.](docs/visuals/02_a_count.png)

**3. A small example.** Take two rows of two atoms. The electrons move along their row. They repel each other on the same atom and on facing atoms.
With three electrons the true energy is 1 − √7 = −1.646 and Müller's is (6 − 3√17)/4 = −1.592. It is too high, and Lean has checked this
(`three_electrons`).

![Four atoms with three electrons. Müller's energy is too low for one electron, exact for two and too high for three and four.](docs/visuals/03_small_example.png)

**4. What the formula does not see.** Two neutral molecules attract each other, because their electrons swing in step. London explained this in
1930. That formulas of this kind miss the attraction is [known since 2002](https://doi.org/10.1063/1.1446028). In a model of two molecules side by
side it puts the true energy below Müller's, which is proved in Lean (`Pair.every_pair`).

![The electrons of two ethylene molecules swing in step. The true energy falls when the molecules come together, Müller's does not.](docs/visuals/04_what_it_misses.png)

**5. Which nuclei make it fail?** With the true electric forces there are such nuclei for every number of electrons from three on. The example for
three electrons has very many nuclei on two circles. From four on, at most as many nuclei as electrons are enough, but their charge is huge. With ten
electrons a single nucleus of large charge will do. All this is far from chemistry and says nothing against the formula for ordinary molecules. An
[earlier preprint](https://doi.org/10.5281/zenodo.24884934) by Xiuzhi Yang (December 2026) claims a counterexample with three electrons and many
nuclei, with another construction.

![Three electrons on two circles of nuclei, four electrons on two stretched pairs of nuclei, ten electrons around one nucleus.](docs/visuals/05_which_nuclei.png)

**6. Where it never fails.** In Hubbard's model electrons repel each other only on the same atom, and at most two fit on an atom. So one partner is
enough. Müller's energy is never too high there, for every molecule, every number of electrons and every state. This is proved in Lean
(`mueller_below`).

![Six electrons on the ring of benzene. For every strength of the repulsion Müller's energy lies below the true one and Hartree–Fock above it.](docs/visuals/06_where_it_never_fails.png)

### What is proved, and how

| Electrons | They repel each other | Müller's energy is | Proof |
|---|---|---|---|
| two | by electric forces | never too high | known, [Frank et al. 2007](https://arxiv.org/abs/0705.1587); for finite sets of points also in Lean (`two_electrons`) |
| any number | only on the same atom | never too high | Lean (`mueller_below`) |
| three | on the same atom and on facing atoms (picture 3) | too high | Lean (`three_electrons`) |
| four, in two molecules | on all atoms (picture 4) | too high | Lean (`Pair.every_pair`) |
| every number from three on | by electric forces | too high for some nuclei, by as much as one wants | [paper](paper/main.pdf), not yet peer-reviewed |
| ten, around one nucleus of large charge | by electric forces | too high | paper; a program proves the sign with exact fractions |
| those of ordinary molecules | by electric forces | not decided here | |

The main inequality of the paper, a floor under Müller's energy, is proved in Lean for finite sets of points (`mueller_correlation`).
The paper has the complete proofs, the [note](notes/mueller.md) more detail. The pictures are drawn by
[make_visuals.py](docs/visuals/make_visuals.py), which also computes the numbers in the charts.

## Counting electrons by drawing

A molecule is a graph: dots are orbitals, lines are interactions. Oktay Sinanoğlu found that the bonding, nonbonding and antibonding
orbitals can be counted by redrawing this graph, without computing a single eigenvalue (Valency Interaction Formula, VIF, 1984).

![Benzene is reduced to nothing in three steps. Each step finds one bonding and one antibonding level.](docs/visuals/counting.png)

Benzene disappears in three steps. Each step finds one bonding and one antibonding level. So there are three of each, and the six electrons fill
the three bonding ones. This part turns his rules into theorems and builds on them: reactions, radicals, magnetism, crystals and relativity.

### The law

![One law, six roads](figures/one_law.png)

Choose an energy E. The *count* of a graph is the number of its levels below, at and above E.

> **A count changes only when a level touches E.**

Picture all graphs as one large house. The graphs with a level at E are the walls, and the count is the name of the room. There is no other
name: two graphs can be deformed into each other without touching a wall if and only if their counts are equal (`same_room`). Sinanoğlu's
moves never leave a room (`drawing_is_deforming`). The rest depends on the road you take through the house.

| Road | A wall is | What follows | Lean |
|---|---|---|---|
| energy | a level | the count is the number of levels, and the area under it is the energy that the electrons gain | `count_is_levels`, `area_law` |
| a reaction | a diradical | the Woodward–Hoffmann rules, for any bond strengths | `woodward_hoffmann` |
| a place in the molecule | an unpaired electron | how many radicals there are, and where they sit | `every_radical_is_met` |
| the wave vector of a crystal | the Fermi surface | an odd number of electrons per cell makes a metal | `odd_cell_is_metal` |
| the speed of light | a level that relativity moves across E | electrons get heavier, and no bound level is lost | `mass_theorem`, `never_unbinds` |
| the repulsion between electrons | never met | the spin of a molecule is a count of the graph without repulsion | `spin_is_a_count` |

The [note on the law](notes/one_law.md) explains each road, the proofs and the numbers.

### Reactions

![Reactions](figures/reactions.png)

A concerted reaction moves double bonds around a ring of atoms. The way from reactant to product meets a wall exactly when the molecule is a
diradical at some moment (`touches_iff`).

- **The rule.** Reactant and product lie in the same room if and only if the number of (4q+2)ₛ and (4r)ₐ components is odd
  (`woodward_hoffmann`). This is the general rule of Woodward and Hoffmann. It needs no symmetry, no special bond strengths and no
  particular path: if the reaction is forbidden, *every* way through real bonds meets a diradical.
- **Several rings at once.** One Kekulé structure can turn into another without a diradical if and only if the number of rings with 4q atoms
  is even (`kekule_rule`). Two forbidden reactions can therefore be allowed when they happen together.
- **With repulsion.** A ring closed as the rule asks never has a higher energy than the same ring closed in another way, for any
  bond strengths and any repulsion (`rule_with_repulsion`). In the triplet state the rule turns round (`rule_reversed_for_triplet`).
- **A door in the wall.** If lines carry phases, every forbidden reaction between closed shells can be led around the wall
  (`phases_lift_the_ban`). A magnetic field would need 10⁴ to 10⁵ tesla for this, so it is a statement about the rooms, not a recipe.

### Radicals

![Radicals](figures/radicals.png)

Colour the atoms alternately (starred, unstarred). Give starred atoms the loop +φ and unstarred atoms −φ, where φ is the signed distance from
a line. Far from the molecule the count is a plain count of atoms (`count_outside`). Now move the line across the molecule. Every one of the
N* − N° extra levels has to pass through E, and the place where it does shows where the unpaired electron sits (`every_radical_is_met`).

The line also finds radicals that the usual count misses (`hidden_radicals`). Clar's goblet has 19 starred and 19 unstarred atoms, so no
electron seems to be left over. The line still meets one radical at each end, on atoms of different colours. The two spins are opposite, as
[observed in 2020](https://doi.org/10.1038/s41565-019-0577-9).

### The spin of a molecule

![Spin of a molecule](figures/magnet.png)

Take a connected molecule whose bonds join only atoms of different colours, with one electron per atom, bonds of any strength and any repulsion
Uᵢ > 0 on the atoms. Its spin is S = |N* − N°| / 2. This is Lieb's theorem of 1989, proved here from the anticommutation rules of the electrons
upwards (`spin_of_a_molecule`). The proof also gives:

- every further pair of parallel spins costs energy (`order_of_spins`);
- spins on atoms of the same colour are parallel and on atoms of different colours opposite, however far apart (`parallel_or_opposite`);
- seen from outside, the graph *without* repulsion has N° levels below and N* levels above E, so the spin of the interacting molecule is a
  count (`spin_is_a_count`).

For ten real molecules, from allyl to the xylylenes, the count, exact diagonalisation and experiment agree.

### Crystals and the colour of gold

![Colour of gold](figures/gold_colour.png)

In a crystal the graph depends on the wave vector. If the count differs at two wave vectors, there is a third one with a level exactly at E,
and the crystal is a metal (`metal_of_count`). An odd number of electrons per cell always leads to this, as long as both spins see the same
graph (`odd_cell_is_metal`).

`metal.py` builds the graph of gold from the Dirac equation of its atom. It has nine dots per atom, one s, three p and five d, the same nine
orbitals that stand behind the 18-electron rule, joined by quaternion lines. Below the Fermi energy it counts 10 electrons at half of the
wave vectors and 12 at the other half, 11 on average: a metal.

The same graph gives the colour (`colour.py`). Without relativity gold would reflect almost all visible light, like silver. Relativity raises
the d levels, and blue light is absorbed. The density approximation leaves the d levels too high, so they are lowered by one number per metal,
fixed by one measured level. This puts 16 other measured levels of gold and silver in place, with a mean error of 0.13 eV, and gold turns
yellow. The yellow is paler than that of the real metal.

### A floor under the energy

![A bond costs ionic weight](figures/energy_floor.png)

Trial functions give energies that are too high. A number that is certainly too low is harder to get. The drawing of the molecule contains one.

- **No ions, no bonds.** Let I be the weight of the structures in which an atom is empty or doubly filled. The squares of its bond orders add up
  to at most 4 I (1 − I), in every state of every molecule with one orbital per atom (`bonds_need_ions`).
- **The energy from the drawing.** Every dot contributes U/4 − √(U²/16 + d²), where U is the repulsion on the atom and d² the sum of the squares
  of its lines. The sum lies below the energy of every state (`hand_floor`). `drawing_floor` includes loops, repulsion between all atoms and any
  number of electrons. For ethylene the number is exact at every repulsion (`line_is_sharp`).
- **Hückel theory with a guarantee.** A better floor needs only the matrix of charges and bond orders. It is Müller's expression of 1984
  (`mueller_below`, `guaranteed_floor`).

The [note on energy floors](notes/energy_floor.md) has the numbers for seven molecules.

### How many rooms are there?

| Graphs without a level at E | Rooms | Name of the room | Lean |
|---|---|---|---|
| any graph with n dots | n + 1 | the count | `same_room` |
| graphs with symmetry species | one factor per species | one count per species | `same_room_species` |
| alternant molecules, real bonds | 2 | the sign of det B | `alternant_rooms` |
| alternant molecules, bonds with phases | 1 | none | `one_room_with_phases` |

B is the matrix of bonds from starred to unstarred atoms, with equally many of both. The third row is the Woodward–Hoffmann rule, the last one
the door in the wall.

### More results

These [chapters](notes/results.md) came first, each with its own figure.

- **Metals and ligands.** The 18-electron rule as the rank of a matrix (`eighteen_iff_strong`), the push and pull of ligands (`push_pull`), and
  when an electron flips its spin (`spin_flip`).
- **Spin–orbit coupling.** With quaternions on the lines the two moves still count exactly (`algorithm_spin_orbit`). The t2g shell of one
  atom is a three-membered Möbius ring (`t2g_moebius`).
- **Many electrons.** Kramers pairs, Hund's first rule and exact folding (`kramers_many_electron`, `hund_first_rule`, `fold_excited`).
- **Rings.** Let f be the smallest number of atoms whose removal leaves no ring. No Möbius turn, magnetic field or spin–orbit coupling moves more
  than f electron pairs across any energy (`ring_bound`). Hückel's rule holds on a ring for any interaction that depends on the positions of the
  electrons (`correlated_hueckel`). With repulsion it can fail as soon as a side atom is attached (`ring_rule_fails`).
- **Relativity.** Every orbital gets a shadow with a level near −2c² ([note](notes/relativity.md)). Removing the shadows leaves an ordinary
  graph with a heavier electron (`mass_theorem`). ZORA ≤ IORA ≤ Dirac for every bound level (`regular_order`).
- **The algorithm.** Two moves, removing a dot with a loop and removing a line between dots without loops, always finish with the correct
  count, in any order and at any energy (`algorithm_correct`).

![Reducing pentalene to dots](figures/reduction_pentalene.png)

## Theorem map

| Topic | Files in `lean/VifGeneral` |
|---|---|
| Counting | `Inertia` (Sylvester's law), `Levels` (the two rules with overlap), `Algorithm`, `EnergyGraph` (loops and lines that depend on the energy) |
| The law | `Rooms` (the law, the rooms and their names), `Roads` (area law, metals) |
| Reactions | `Reactions` |
| Radicals | `Radicals`, `Hydrocarbon` |
| Spin of a molecule | `Magnet`, `MagnetLowest`, `MagnetSpin`, `MagnetRule`, `MagnetElectrons` |
| Metals and ligands | `Metal`, `Strong`, `Pi`, `Competition`, `Geometry`, `Spin`, `Exchange` |
| Spin–orbit coupling | `Quaternion`, `SpinOrbit` |
| Many electrons | `ManyElectron`, `Pairs`, `Fermion` |
| Rings | `RingBound`, `ManyElectronGauge`, `CorrelatedRing`, `SpinReflection`, `RepulsionWindow`, `SignObstruction`, `Elimination`, `RingRuleFails` |
| Relativity | `Dirac`, `DiracMass`, `DiracLaws`, `DiracSpin` |
| Energy floors | `OneOrbital`, `DoubleOccupancy`, `EnergyFloor`, `Guarantee`, `TrialLevels`, `Ionic`, `IonicBonds`, `HandFloor`, `DrawingFloor`, `Ethylene` |
| Müller's energy from below, and where its floor ends | `Partner`, `TwoElectrons`, `TwoRows`, `ThreeSpins`, `TwoMolecules`, `EveryPair` |

`Audit.lean` prints the axioms behind the 263 main theorems. Only the three standard ones of Lean occur (`propext`, `Classical.choice`, `Quot.sound`).

## Run it

    pip install -r requirements.txt
    cd python
    python draw.py "C1=CC2=CC=CC=C12" out.png   # reduction of any carbon pi system, from SMILES
    python reactions.py                         # sixteen textbook reactions, rings with repulsion
    python radicals.py                          # where the radicals of seven hydrocarbons sit
    python magnet.py                            # spin of ten molecules, exact diagonalisation
    python metal.py                             # gold and silver crystals as graphs
    python colour.py                            # their colour, with and without relativity
    python floor.py                             # energy floors of seven pi systems
    python mueller_atom.py                      # ten electrons around one nucleus against Müller's energy
    python mueller_proof.py                     # the sign behind it, proved with exact fractions
    python mueller_circles.py                   # three electrons on two circles of nuclei
    python mueller_cases.py                     # other nuclei and other shells (needs pyscf)
    python law_figures.py                       # the figures of the second part
    python ../docs/visuals/make_visuals.py      # the cover and the plain pictures of this page
    python ../paper/make_figures.py             # the figures of the paper (needs pyscf)
    python make_figures.py                      # the figures of the notes

    cd ../lean && lake exe cache get && lake build && lake env lean Audit.lean

The other programs, the tests and their results are listed in [checks and limits](notes/checks.md).

## Limits

The [full list](notes/checks.md#limits) goes through every chapter. The main points:

- Reactions, radicals and the spin theorem use one orbital per atom and atoms of two colours. The spin theorem needs one electron per atom and
  allows repulsion on the atoms only, not between neighbours.
- The reaction rule says whether a wall must be crossed. It does not give the height of a barrier. With repulsion it is proved for a single
  ring, and the two energies may be equal.
- The metal theorem assumes that both spins see the same graph. Mott insulators and magnetic order are outside.
- The energy floors use one orbital per atom. The answer for Coulomb repulsion is proved on paper and not yet reviewed. Its nuclei have large
  charges, or for three electrons an enormous number. It says nothing against Müller's expression for neutral molecules.
- The crystals use atomic spheres and the local density approximation. The shift of the d levels comes from photoemission, not from the theory.
- The ring bound is about one-electron levels, and Hückel's rule with interactions about a single ring.
- The relativistic part is the one-electron Dirac equation in a mean field, without Breit and QED terms.
- The Python programs apply the proved rules but are not verified themselves.

## What was known, and what is added

Most of the physics here is known. The contribution is the common frame, the formal proofs and the statements in the last column. Short
literature searches did not find these elsewhere, but they were not exhaustive.

| Topic | Known | Added here |
|---|---|---|
| Counting by drawing | VIF and its rules: Sinanoğlu (*Theor. Chim. Acta* 65, 1984; 68, 251, 1985); with overlap: [Alia 2010](https://doi.org/10.3390/sym2031559) | proof that the two moves always finish with the right count, at any energy, also with quaternions |
| Rooms | classes of matrices with a gap, the "tenfold way": [Altland & Zirnbauer 1997](https://doi.org/10.1103/PhysRevB.55.1142), [Kitaev 2009](https://doi.org/10.1063/1.3149495) | formal proofs for finite graphs, and their reading as chemistry |
| Graphs that depend on E | the counting algorithm of [Wittrick & Williams 1971](https://doi.org/10.1093/qjmam/24.3.263) | a formal proof from the law alone |
| Reactions | Woodward & Hoffmann; Dewar, Zimmerman; signs of Kekulé structures: [Dewar & Longuet-Higgins 1952](https://doi.org/10.1098/rspa.1952.0184); topological forms with symmetry: [Muechler 2018](https://arxiv.org/abs/1812.08814), [Li et al. 2024](https://arxiv.org/abs/2407.21756), [Repaka et al. 2026](https://doi.org/10.1021/acs.jpca.6c04534); correlated electrons: [Mejuto-Zaera & Fabrizio 2026](https://arxiv.org/abs/2602.17164) | "if and only if" without symmetry, over all ways through real bonds; the rule for several rings; an inequality for every repulsion |
| Radicals | N* − N° nonbonding orbitals: [Longuet-Higgins 1950](https://doi.org/10.1063/1.1747618); the probe is the spectral localizer of [Loring & Schulz-Baldes](https://arxiv.org/abs/1701.07455) | its use for molecules: every radical is met, hidden radicals, counting by cutting |
| Spin of a molecule | [Lieb 1989](https://doi.org/10.1103/PhysRevLett.62.1201); directions of the spins: [Shen, Qiu & Tian 1994](https://doi.org/10.1103/PhysRevLett.72.1280); order of the spins: Shen 1996, see [this review](https://arxiv.org/abs/1712.02694) | formal proofs, with a different repulsion on every atom; the reading as a count |
| Energy floors | without repulsion: McClelland 1971, [Arizmendi & Juárez-Romero](https://arxiv.org/abs/1805.05483); Gutzwiller's reduction factor: [Brinkman & Rice 1970](https://doi.org/10.1103/PhysRevB.2.4302) | floors with repulsion, for every state; the limit that ionic weight sets to bond orders |
| Müller's energy | the question, two electrons, and the root of the matrix read as a pair of particles: [Frank et al. 2007](https://arxiv.org/abs/0705.1587); no dispersion in functionals of this kind: [Cioslowski & Pernal 2002](https://doi.org/10.1063/1.1446028); a first counterexample is claimed by [Yang 2026](https://doi.org/10.5281/zenodo.24884934) | yes for repulsion on the atoms; no for every number of electrons from three on, without any bound, and for one nucleus with ten electrons |
| Crystals | bands and metals: [Wilson 1931](https://doi.org/10.1098/rspa.1931.0162); screened lines: [Andersen & Jepsen 1984](https://doi.org/10.1103/PhysRevLett.53.2571); two energies: [Andersen & Saha-Dasgupta 2000](https://doi.org/10.1103/PhysRevB.62.R16219) | a formal proof for any family of graphs; gold as nine quaternion dots |
| Colour of gold | [Christensen & Seraphin 1971](https://doi.org/10.1103/PhysRevB.4.3321), [Pyykkö 2008](https://doi.org/10.1039/b708613j), [Glantschnig & Ambrosch-Draxl 2010](https://doi.org/10.1088/1367-2630/12/10/103048) | nothing new in the physics; computed from the graph |
| Rings, relativity, metal complexes | see [sources of the earlier chapters](notes/checks.md#sources-of-the-earlier-chapters) | the ring bound with quaternions at any energy, the exact counterexample with repulsion, the mass theorem |

Written with AI assistance (Claude). MIT licence.
