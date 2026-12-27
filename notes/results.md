# Results on molecules, rings and relativity

These chapters were written before the [one law](one_law.md). Each stands on its own. Names in brackets are theorems in `lean/VifGeneral`, proved without `sorry`.

## Counting electrons around a metal

Take a metal with five d orbitals and L σ-donor
ligands. At the d energy, exactly L orbitals lie below and exactly 5 − r are nonbonding, where
r is the number of d orbitals the ligands can see (`nonbonding_d_strong`). Filling these
orbitals takes 18 electrons if and only if exactly four ligand combinations are invisible to d
(`eighteen_iff_strong`). Octahedral and tricapped-prismatic complexes satisfy this
(`octahedral_18`, `tricapped_18`).

![Geometries](../figures/geometry.png)

## Push against pull

The shift of the d shell equals the push from filled ligand levels minus
the pull from empty ones (`push_pull`), and only its sign matters for the count (`shell_sign`).
In extended Hückel numbers for CrL₆ this gives Cl⁻ < F⁻ < CN⁻ < CO, the order of the
spectrochemical series.

![Push and pull](../figures/push_pull.png)

## Spin of one metal atom

Each spin gets its own copy of the graph, and exchange shifts the d orbitals of the two
copies in opposite directions. The number of unpaired electrons is then the number of effective d
levels lying within the exchange shift of the filling energy (`unpaired_window`), so a single metal
never has more than five (`unpaired_le`). Flipping one more spin pays off exactly when the orbital
gap is below an exchange threshold (`spin_flip`, `spin_flip_weighted`). For an octahedron the
threshold is 3J for d⁴ and d⁵ and 2J for d⁶ and d⁷ (`octahedral_thresholds`).

![Spin states](../figures/spin_states.png)

## Spin–orbit coupling

Let every line carry a quaternion instead of a number. One vertex is then one
Kramers pair, no spin copies are needed, and the same two moves still count levels exactly
(`algorithm_spin_orbit`). Two consequences:

- Without a ring, the direction of the coupling is invisible: a forest has the levels of the
  ordinary real graph with the same line lengths (`forest_spin_orbit`).
- The t2g shell of a single metal atom *is* a ring. Its three orbitals are joined by lines i, j, k, and
  the levels are those of a three-membered Möbius ring (`t2g_triangle`, `t2g_moebius`). Möbius
  rings close with 4n electrons, so four t2g electrons close the shell for any coupling strength
  (`t2g4_closed`). This is the one-electron picture of nonmagnetic low-spin d⁴ ions of heavy metals.

![Spin-orbit coupling](../figures/spin_orbit.png)

## Many electrons

Now let every vertex be a whole electron configuration. The theorems hold for any
interaction in a finite set of configurations:

- With an odd number of electrons and time-reversal symmetry, every level is at least doubly
  degenerate, whatever the interaction (`kramers_many_electron`).
- Excited configurations above E can be folded away exactly (`fold_excited`), and a bounded interaction
  can only move the state count inside a proved window (`interaction_window`).
- With positive exchange integrals of any size, the lowest states of singly occupied orbitals are
  exactly those of maximal spin (`hund_first_rule`).
- For N ≥ 2 independent electron pairs, a graph that excites one pair at a time always misses
  correlation energy (`truncated_misses`). Adding the energy of the other pairs to its loops gives a
  level at exactly the right energy (`dressed_exact`).

![Many electrons](../figures/many_electron.png)

## The ring bound

A *twist* changes the direction of the lines of a molecule (sign, phase or quaternion) but not
their lengths. Spin–orbit hopping, a magnetic field and a Möbius turn are all twists. Let f be the smallest
number of atoms whose removal leaves no ring.

- A twist of any strength moves at most f electron pairs across any energy, and changes the number of
  nonbonding orbitals by at most 2f (`ring_bound`). Both limits are reached for every f (`ring_bound_sharp`).
- If one atom lies on every ring, closed shells differ by at most two electrons (`two_electron_rule`). This is
  the step between the 4n + 2 and 4n rules, and it also covers naphthalene, azulene and pentalene.
- A twist never lowers the lowest level below that of the in-phase molecule (`in_phase_lowest`), and its effect on the
  filled energy is bounded by 2f times the filled bandwidth (two electrons per level), whatever the number of atoms (`molecule_twist_energy`).
- Without rings, the direction of spin–orbit hopping is invisible to *every* many-electron energy, for any
  interaction that depends on positions only (`forest_many_electron`).

![Ring bound](../figures/ring_bound.png)

## Hückel's rule for interacting electrons

Take one ring with any bond strengths, any number of electrons of
each spin, and any interaction W that depends on the positions of all electrons (Coulomb, Hubbard, heteroatoms,
many-body terms). Starting from fermion operators with proved anticommutation relations (`car`, `car'`):

- With an odd number of electrons of each spin (4n + 2 in a singlet), no twist has a lower energy than the
  Hückel ring (`correlated_hueckel`). With an even number of each (4n), none beats the Möbius ring
  (`correlated_moebius`). Repulsion can weaken the rule but never reverse it.
- The stabilisation is capped: 0 ≤ E(other) − E(favoured) ≤ (1 − cos π/L) · (kinetic energy), for every
  interaction (`stabilisation_cap`, `aromatic_window`). For equal bonds b it is at most π²b/L (`size_law`). The cap
  is an equality for benzene without repulsion.
- In any molecule, with any number of rings, a twist changes the energy of a state by at most b(|Δu| + |Δv|) summed over the
  twisted lines (`molecule_twist_bound`), so a Möbius turn of one line costs at most 4b.

![Correlated ring](../figures/correlated_ring.png)

## Interacting electrons on many rings

With branches and fused rings electrons can exchange places, and the one-ring
argument fails. Reading the state as a matrix (rows: spin up, columns: spin down) gets around the shape of the
molecule. For every alternant molecule, with any rings and side chains, any bond strengths and any on-site repulsions U_i ≥ 0:

- A twist u for spin up and v for spin down is never better than the average of "u for both" and "v for both"
  (`spin_reflection`, `reflection_bound`).
- At half filling a spin–orbit twist therefore never beats the magnetic twist of the same size
  (`magnetic_beats_spin_orbit`).
- No charge state lies below the half-filled ones in the particle–hole symmetric form, so the fundamental gap is
  not negative (`half_filling_lowest`).
- Two electrons of opposite spin prefer the in-phase molecule for *any* shape and any interaction, alternant or not
  (`two_electron_any_shape`).

![Many rings](../figures/polycycle.png)

## Repulsion can reverse the ring rule

On a bare ring it never does. One might expect the same for every ring of a larger alternant
molecule, as long as no atom is buried inside. Without repulsion that is right: with the usual signs every term of det(s + iT) is positive (an
argument on paper). With repulsion it is false.

- The smallest exception is a square with one side atom: ring bonds 2, 2, 3, 3, side bond 5, repulsions 60, 2, 60, 2, 2. The rule asks for
  Möbius. The Hückel molecule has a state below −41.908, and no state of the Möbius molecule gets that low, for any numbers of up and
  down electrons (`ring_rule_fails`; energies in the particle–hole symmetric form). The numbers are exact: an integer elimination with proved rounding bounds (`elim_sound`) runs inside
  the Lean kernel.
- Weak repulsion is harmless. If the usual signs win by a margin m without repulsion, they still win while
  ∑ Uᵢ/4 ≤ m (`weak_repulsion_window`). For equal bonds β and equal U this covers U ≤ 0.71 |β| in benzene and 0.23 |β| in naphthalene.
- The one-ring proof cannot be extended. At an atom with three neighbours, no basis gives all three hops a favourable sign, whatever the
  bonds (`no_sign_free_basis`).

*What decides.* This part is perturbation theory on paper ([derivation](ring_reversal.md)), checked by exact diagonalisation and not proved in Lean.
Let m strongly repelling atoms with parallel spins (centres) alternate with m linkers, each held by a side atom with strength τ. For weak
ring bonds the square reverses its rule at exactly U = 2τ, and the six-membered ring at U = 2τ/3. A ring of 2m atoms flips at most ⌊m/2⌋ times as U
grows, as if it lost two atoms at each flip, and ends with the rule for m atoms (m + 1 if m is odd). If all parts of the ring are closed shells, the usual rule holds at
every U. In this limit it is unpaired spins that break the rule.

![Ring reversal](../figures/ring_reversal.png)

## Relativity

In the Dirac equation every orbital comes with a second, small component. In the graph this is a second dot, its
*shadow*, with a level near −2c², far below all chemistry. The line from an orbital to its shadow is the kinetic energy. Lines between
shadows are quaternions, and they carry the spin–orbit coupling (`spin_orbit_graph`). Remove the shadows first: each counts as one
filled level (`shadow_count`), and an ordinary VIF graph is left.

- The electron gets heavier. Every level E of what is left is exactly the level of a Schrödinger electron with a mass between
  1 + (E − V_max)/2c² and 1 + (E − V_min)/2c², where V_min and V_max are the lowest and highest potential that the shadows see
  (`mass_theorem`, `mass_of_a_level`).
- In a given attractive field relativity cannot raise a valence level by more than a few parts per million of its kinetic energy, and it never
  loses a bound level (`direct_effect`, `never_unbinds`). What pushes d and f levels up is screening: if inner shells shrink, no level goes
  down (`indirect_effect`).
- The common approximations are floors: ZORA ≤ IORA ≤ Dirac for every level at negative energy, in any basis (`regular_order`). So is any other
  guess for the shadows (`trial_floor`).
- The effect depends on Z/c only (`z_squared_law`) and vanishes for large c (`nonrelativistic_limit`). If only r combinations of shadows feel it, at
  most r levels cross any energy (`few_heavy_orbitals`). Levels that sink below −2c² are counted by an ordinary graph (`dive`).
- Spin–orbit lines never raise the ground state, for any number of electrons and any interaction of their positions (`spin_orbit_never_raises`).

![Relativity](../figures/relativity.png)

*In numbers* (computed, not proved). The 6s electron of gold is 4.7 % heavier. In the same field this alone takes its level from −3.8 to −6.1 eV.
Without relativity the gap from 5d⁵⁄₂ to 6s would be 3.88 eV, almost the same as in silver (3.84). With it the gaps are 0.52 and 2.77 eV. For AuH with all 80
electrons the two moves count 289 pairs of levels below the gap: 249 shadows and 40 electron pairs. The [note](relativity.md) explains the
construction and has a table of relativistic loops for twelve elements, to be used in graphs drawn by hand.

## The algorithm

Two moves, removing a looped vertex and removing a loop-free line, always
finish, in any order, with the correct count at any reference energy (`algorithm_correct`).

![Counting orbitals](../figures/staircase.png)
