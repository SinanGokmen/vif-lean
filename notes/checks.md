# Checks, limits and sources

## Programs

All programs are in `python/`. They use fixed random seeds and stop with an error if a check fails.

| Program | What it does |
|---|---|
| `test_vifx.py` | algorithm and theorems against diagonalisation |
| `reactions.py`, `radicals.py`, `magnet.py` | the three chapters on molecules in the [note on the law](one_law.md) |
| `lattice.py`, `metal.py`, `colour.py` | lines of an fcc crystal, gold and silver as graphs, their colour |
| `floor.py` | [energy floors](energy_floor.md): random states, seven π systems, two ethylene molecules, more than two spin states |
| `mueller_atom.py` | [Müller's energy](mueller.md) for filled shells around one nucleus, high and finite charge |
| `mueller_proof.py` | the sign for ten electrons, proved with exact fractions |
| `mueller_circles.py` | three electrons on two circles of nuclei: the limit with Bethe's equations, and circles of finite size; two rows of two atoms with one to four electrons |
| `mueller_cases.py` | equal nuclei on regular polygons, stretched pairs, one more nucleus far away, partly filled shells; needs PySCF |
| `holdout.py` | electron count of 18 complexes at a fixed threshold |
| `spin.py` | spin states of 39 complexes |
| `test_many.py` | spin–orbit coupling and exact d-shell states |
| `rings.py` | ring bound on eleven hydrocarbons |
| `correlated.py` | interacting rings, exact diagonalisation |
| `polycycle.py` | fused rings: reflection inequality, ring-by-ring rule |
| `ring_reversal.py` | where repulsion reverses the ring rule |
| `dirac.py` | relativity: laws on random graphs, Ag, Au and Pb against NIST; `dirac.py loops` prints relativistic loops of twelve elements |
| `dirac_molecule.py` | Th₂¹⁷⁹⁺, AgH and AuH with their shadows |
| `draw.py`, `make_figures.py`, `law_figures.py`, `../docs/visuals/make_visuals.py` | drawings and figures |

## Checks

These are tests, not proofs. The Python code applies the proved moves but is not itself verified.

### The law

- Reactions: 16 of 16 textbook reactions. The formula for the ring agrees with the determinant for 20,000 random rings. 300 of 300 random ways for forbidden reactions cross a
  wall. The inequality with repulsion holds for 120 rings in the ground state and 120 in the triplet state.
- Radicals: 1,500 random alternant graphs with random places. The count outside, the cut rule and all 2,997 levels that must be met are as proved.
- Spin of a molecule: 60 random molecules of 3 to 6 atoms, repulsions 0.2 to 10, different on every atom. 516 pairs of spins have the predicted direction. Ten real molecules agree with experiment.
- Lines of a crystal: the ten two-centre lines agree with the published table to 3·10⁻¹³. Screening clusters with a radius of 1.8 and 2.35 lattice constants give the same lines within 0.4 %.
- Gold crystal: 339 counts with the two moves on the energy-dependent graph agree with the levels of H − E·O. The occupied levels at Γ and L differ from plane-wave PBE levels by −0.04 to
  +0.37 eV. The Fermi surface along 100 has 1.14 times the radius of the free-electron sphere.
- Silver crystal: nine levels agree with plane-wave levels in the same approximation within 0.15 eV.
- One shift of the d loops per metal, fixed by one measured level: the 16 other measured levels have a mean error of 0.13 eV and a largest error of 0.39 eV.
- Velocities from the lines to the shadows agree with the slopes of the bands: ratio 1.01 for occupied states and 0.99 up to 4 eV above the Fermi level.

- Energy floors: 800 random states of 2 to 4 atoms with complex lines, loops, random repulsion and 0 to 8 electrons satisfy the four inequalities; the smallest slack is −10⁻¹⁴ (rounding). For seven
  π systems the floors lie below the exact energy and Hartree–Fock above it.
- Müller's energy: see the [checks of that note](mueller.md#10-checks).

### Earlier chapters

- 2,000 random graphs and matrix pairs: the reduction agrees with diagonalisation every time.
- Five hydride complexes with extended Hückel matrices: the hypotheses of `nonbonding_d_strong`
  hold and the counts match.
- A filling threshold of −10 eV was chosen on 6 complexes, then frozen for 18 others. All 15
  closed-shell complexes (thirteen 18-electron, two 16-electron) give the right count. The other
  three are open-shell. The threshold is specific to this Hückel parametrisation.
- Spin states with one exchange constant J, fixed on 4 complexes: 19 of 19 on the test set and 12 of
  16 on a fresh set. Without exchange the scores are 7 of 19 and 7 of 16. The test set is not blind: a first
  version scored 14 of 19 there, and seeing its errors led to restricting exchange to d orbitals. The
  fresh set was run after that change. It fails for VCl₆³⁻, V(CN)₆³⁻, NiF₆²⁻ and Cr(C₅H₅)₂.
- Spin–orbit reduction: 1,500 random quaternionic graphs agree with diagonalisation. In extended Hückel
  [OsCl₆]²⁻ the gap at the Fermi level goes from 0 to 0.74 eV when ζ = 4000 cm⁻¹ is added.
- Exact d¹–d⁹ configuration graphs (up to 252 determinants, Racah B and C, octahedral field, spin–orbit
  coupling): 108 of 108 counts agree with diagonalisation. The d² free-ion terms are reproduced, and with
  C = 4.5 B low spin starts at Δ/B = 27, 28.5, 19 and 21.25 for d⁴–d⁷.
- Two chromium(III) ions, B obtained from the first two absorption bands. [Cr(NH₃)₆]³⁺: B = 651 cm⁻¹, against 650
  in [course notes](https://www.chm.uri.edu/weuler/chm501/lectures/lecture15.html) that use the same bands. [Cr(H₂O)₆]³⁺
  (17400, 24600 cm⁻¹): predicted third band 38529 cm⁻¹, observed 37800.
- Ring bound: 200–400 random twists of each of eleven hydrocarbons, no violation. The limit f is reached in every one
  except coronene (3 found, limit 4). For four interacting electrons on four sites the largest change of any level is
  10⁻¹⁴ in a chain and 0.75 |β| in a ring.
- Interacting rings: 93 rings with random bonds and random many-body interactions, and half-filled Hubbard rings up to
  U = 16, all satisfy the rule and the cap. Random spin–orbit twists of a 5-ring do too.
- Many rings: the reflection inequality holds for 23 random alternant molecules. Without repulsion the ring-by-ring rule holds
  in 2,000 of 2,000 cases without buried atoms (up to 16 atoms) and fails in 77 of 1,200 with one. With moderate random repulsion it held in
  175 of 175 cases without buried atoms. That sample was too mild: a wider search found the reversals.
- Reversals: four molecules in which the rival of the usual rule is lower, among them two fused squares, a six-atom singlet and one with equal U on
  all atoms. The law for centres and linkers has the right sign at 11 of 11 points for rings of 4, 6 and 8 (up to 245,025
  configurations). Its values are within 5 % at 10 points and 20 % at the last. The predicted double flip of the 8-ring is seen. Ten rings of four closed-shell pairs all keep
  the usual rule, for U up to 20 times the pair bond.
- Relativity on random graphs: 14 laws, 1,400 to 6,000 cases each, no violation. Spin–orbit coupling never raised the ground state in 400 random
  interacting cases.
- Relativistic atoms: hydrogen-like ions agree with the exact Dirac levels to 2·10⁻⁸ (relative). All 100 orbital levels of Ag, Au and Pb agree with
  the [NIST tables](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations) within 2·10⁻⁵ hartree, which is about the rounding error. ZORA ≤ IORA ≤ Dirac
  holds for all 22 levels of gold. For the outermost levels IORA and Dirac differ by less than the rounding error of the Dirac levels, 10⁻⁷ hartree.
- Relativistic molecules: Th₂¹⁷⁹⁺ (one electron, two nuclei) gives −9504.741 hartree with 396 orbitals. The value of Kullie et al., quoted
  [here](https://arxiv.org/abs/1112.1043), is −9504.757.

## Limits

### The law

- The rooms are rooms of one-electron graphs. The law says whether a level must touch E, not how high a barrier is.
- `woodward_hoffmann` and `kekule_rule` treat alternant systems with real bonds between starred and unstarred atoms, one orbital per atom, at half filling. "All ways" means all ways
  inside this family. Loops on the atoms or bonds within one colour open further ways.
- `rule_with_repulsion` is proved for a single ring with nonnegative bonds and an interaction of the positions. It orders two energies, which may be equal.
- Leading a reaction round the wall needs phases of order one on a bond. No laboratory field gives this for a small ring.
- The radical theorems use alternant molecules. The position of a step is exact for the graph with the probe. `step_orbital` bounds how far this is from an orbital of the free molecule.
- The spin theorem needs one electron per atom, two colours, one orbital per atom and repulsion on the atoms only. Heteroatoms with different loops, odd rings and repulsion between neighbours are
  outside. Real molecules only approximate this model.
- `odd_cell_is_metal` assumes that both spins see the same graph and that nothing orders. Mott insulators and magnets are outside. In gold spin–orbit coupling mixes the spins. There
  the counts are even because every level is a Kramers pair at every wave vector (time reversal and inversion), and `metal_of_count` applies to the counts 10 and 12.
- `count_is_levels` is stated for real symmetric graphs. Quaternion lines enter through their real form, as in `Quaternion`.
- The crystals use atomic spheres, the local density approximation and no surface. The d levels of gold come out up to 0.37 eV higher than plane-wave PBE levels. The shift of the d loops is one empirical number per
  metal, taken from photoemission.
- The colour of gold is paler than measured, because the computed edge lies a little too far in the blue. The broadening of the levels (0.1 eV) is an assumption.

- The energy floors use one orbital per atom, and between the atoms only a part of the repulsion. They are floors of the total energy, not of energy differences.
- The answer to the question about Müller's energy has [its own list of limits](mueller.md#9-limits). The most important one: the Coulomb part is proved on paper. Lean checks its main inequality, and the cases of two and three electrons, only for finite sets of points.

### Earlier chapters

- `Exchange` and `spin.py` are a mean-field model. `multiplet.py` has the full multiplets but only for one ideal
  octahedral ion with Δ, B, C and ζ given as input. The two are not yet joined into one calculation.
  For d² the exact solver gives a triplet at every Δ/B from 1 to 60, which the mean-field model misses for
  VCl₆³⁻ and V(CN)₆³⁻.
- The ring bound is a one-electron theorem, for an orthogonal basis or for twists that keep the lengths of `H − E·S`.
  Its pair-count form is false with interactions: for U = 8, V = −3 a Möbius turn of a 4-ring changes the electron number
  from 0 to 4 at μ = −3.26. What survives are the energy bounds.
- The correlated Hückel rule is proved for a single ring without side chains and for fixed numbers of up and down electrons.
  Extending it to spin–orbit twists that mix the spins, and to all spin sectors at once, uses a short argument on paper.
- `SpinReflection` allows only on-site repulsion and lines between the two atom classes: no five-membered rings, no
  repulsion between neighbours. Its spin–orbit twists keep the spin axis fixed.
- The reversal law has one orbital per atom, weak ring bonds and parallel centre spins. It says nothing yet about real M₂L₂ or M₃L₃
  cores. With equal U on all atoms the known reversal needs very weak ring bonds (about 0.015 U or less). A search over
  six-atom molecules with equal U and equal numbers of starred and unstarred atoms found none. Whether one exists is open.
- The one-electron energy bound of `RingBound` is loose (benzene: at most 4 |β|, found 1.07).
- `t2g4_closed` counts one-electron levels. Repulsion competes with the coupling in real ions.
- `truncated_misses` and `dressed_exact` treat identical pairs that do not interact, with one excited state each.
- The number of configurations grows exponentially. Counting on that graph is exact, not cheap.
- The relativistic part is the one-electron Dirac equation in a given or mean field, without Breit and QED terms. The levels of atoms use the
  local density approximation. They are not excitation energies.
- The hydrides use the sum of two atomic potentials, without self-consistency.
- `indirect_effect` treats inner shells as classical spherical charges, without exchange and correlation. That the shells shrink is an assumption
  of the theorem. The calculations confirm it.
- `spin_orbit_never_raises` is about coupling added to the lines of a graph. In the exact Dirac graph the spin sits in the denominators, and the
  theorem does not cover that.
- The upper mass bound needs the lowest potential that the shadows see. For a point nucleus this number depends on the basis and has no limit
  when ever tighter functions are added.
- `hydrogen_two_dots` proves the algebra. Its integrals are on paper.
- J is only bounded from below by the training complexes (about 1.45 eV and up). The value used, 3.72 eV,
  is the middle of the scanned range, not a measured exchange constant.
- Bond lengths are rounded, idealised literature-like values. They carry some information about the spin state.
- The `Spin` module is the textbook Δ-versus-P model, kept separate from `Exchange`.
- The strict count is a lower value for four- and five-coordinate complexes, where weakly
  antibonding d orbitals are also filled: it gives 14 for square-planar PtH₄²⁻, which has 16.
- `pi_acceptor` assumes that σ and π bonding use different d orbitals. Real Cr(CO)₆ violates this,
  because the filled π orbitals of CO also interact; `effective_d` and `push_pull` still apply.
- `effective_d` splits the count into ligand and d parts, but the d part need not equal the
  formal d-electron count.

## Sources of the earlier chapters

VIF and its two rules are due to O. Sinanoğlu (*Theor. Chim. Acta* 65, 1984; 68, 251, 1985). Using a
reference energy with overlap appears in J. Alia, *Symmetry* 2, 1559 (2010). Sylvester's law, Schur
complements, Kramers' theorem, Hund's first rule, the size-consistency problem of truncated configuration
interaction and its pair dressing (Sinanoğlu's many-electron theory, *J. Chem. Phys.* 36, 706 (1962), and later
coupled-pair methods), the j = 1/2 and 3/2 splitting of t2g, the alternant pairing theorem, the ring rule and the Δ versus P argument are
classical. Graphs with unit-quaternion lines are studied in mathematics as quaternion unit gain graphs, and removing
spin–orbit coupling on open chains by a gauge change is known in physics. For unweighted graphs at zero energy, related bounds on
[inertia](https://arxiv.org/abs/2108.01443) and rank use the matching and cyclomatic numbers, and the equivalence of open
[Rashba–Hubbard and Hubbard chains](https://arxiv.org/abs/1406.7293) is known. For flux through a ring, the parity rule and the variational upper bound go back to Leggett, with proofs and
the case with spin in [Waintal et al.](https://arxiv.org/abs/0804.1689) (2008). `CorrelatedRing` is a machine-checked chemical
form of these, with independent phases for the two spins and an explicit cap. `SpinReflection` uses the
spin-reflection method of Lieb (1989). His [flux-phase theorem](https://arxiv.org/abs/cond-mat/9410025) (1994) proves the best flux for
reflection-symmetric planar systems, with repulsion. `ring_rule_fails` shows that the symmetry cannot simply be dropped. The determinant argument without
repulsion is in the spirit of Lieb and Loss, [*Fluxes, Laplacians, and Kasteleyn's theorem*](https://arxiv.org/abs/cond-mat/9209031) (1993).
Hubbard rings with a Möbius twist are studied by [Muechler et al.](https://arxiv.org/abs/1409.6732) (2014). That parallel spins
reverse the ring rule is Baird's rule (1972) for triplet states, and a local spin that reverses the sign of a coupling is known from
[π junctions](https://en.wikipedia.org/wiki/Pi_Josephson_junction). A short search did not find the counterexample, the flip count ⌊m/2⌋ or the
inequality for unequal twists of the two spins.

Most of the physics of the relativistic part is textbook material: shadows by kinetic balance
([Stanton & Havriliak 1984](https://doi.org/10.1063/1.447865)), the minimax principle ([Talman 1986](https://doi.org/10.1103/PhysRevLett.57.1091), rigorous without a basis in
[Dolbeault, Esteban & Séré](https://arxiv.org/abs/2206.11679)), a floor from an
approximate shadow for the ground state ([Kutzelnigg 1997](https://doi.org/10.1016/S0301-0104%2897%2900240-1)), ZORA and its exact relation to the Dirac levels of
hydrogen-like ions ([van Leeuwen et al. 1994](https://doi.org/10.1063/1.467819)), IORA ([Dyall & van Lenthe 1999](https://doi.org/10.1063/1.479395)), the
local mass 1 + (E − V)/2c² ([Koelling & Harmon 1977](https://doi.org/10.1088/0022-3719/10/16/019)), direct and indirect effects
([Rose, Grant & Pyper 1978](https://doi.org/10.1088/0022-3700/11/7/016), [Schwarz et al. 1989](https://doi.org/10.1088/0953-4075/22/10/008)), monotonicity
in the potential ([Hall](https://arxiv.org/abs/0808.0486)) and the chemistry of gold ([Pyykkö 2008](https://doi.org/10.1039/b708613j)). A short search did not
find the mass theorem as an inequality for level counts in any finite basis, the order ZORA ≤ IORA ≤ Dirac for general potentials, or
machine-checked proofs of these statements.
