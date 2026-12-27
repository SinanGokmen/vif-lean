# A floor under the energy

Tags: **[Lean]** proved in `lean/VifGeneral`, **[numerics]** computed with `python/floor.py`.

![A bond costs ionic weight](../figures/energy_floor.png)

Trial functions give energies that are too high. A number that is certainly too low is harder to get. This note reads one from the drawing of the molecule, with
electron repulsion included. There is one orbital per atom, and the electrons may be in any state.

## 1. No ions, no bonds

Look at one atom in the structures of a molecule. It is *ionic* in a structure if it is empty or carries two electrons. Let $I$ be the total weight of these structures and $p_{ij}$ the bond orders, both spins added. Then

```math
\sum_{j\ne i} p_{ij}^2 \;\le\; 4\,I_i\,(1-I_i) .
```

This is `bonds_need_ions` [Lean]. It holds for every state of every molecule, whatever the forces are. An atom that is never empty and never doubly filled has no bond orders at all (`no_ions_no_bonds` [Lean]). A bond therefore costs ionic weight, and ionic weight costs
repulsion. The ground states of alternant hydrocarbons without repulsion reach the limit, and so does ethylene with any repulsion.

With one electron per atom, $I = 2d$, where $d$ is the chance to find two electrons on the atom, and the right side is $8d(1-2d)$. This number is known: Gutzwiller's approximation reduces the motion of the electrons by it
([Brinkman and Rice 1970](https://doi.org/10.1103/PhysRevB.2.4302)). There it is an approximation for solids. Here it is a strict limit for the bond orders of any molecule.

## 2. An energy read from the drawing

**Hydrocarbons.** Let $U$ be the repulsion of two electrons on one atom and $d_i^2$ the sum of the squares of the bonds at atom $i$. Every state has at least the energy

```math
\sum_i\left(\frac U4 - \sqrt{\frac{U^2}{16} + d_i^2}\right) .
```

This is `hand_floor` [Lean]. The proof needs two lines. By section 1 the bonds of an atom give at most $2d_i\sqrt{I(1-I)}$, and its repulsion costs $UI/2$. The best compromise over $I$ is the bracket.

- For ethylene the line is the exact energy at every repulsion (`line_is_sharp` [Lean]).
- Without repulsion it is known from graph theory: the energy of a graph is at most the sum of the square roots of its degrees (Arizmendi and Juárez-Romero 2016, Theorem 3.1 [here](https://arxiv.org/abs/1805.05483)). This implies McClelland's inequality of 1971 (`mcclelland` [Lean]).

**Any drawing.** Dots may have loops $\alpha_i$ (heteroatoms), electrons on different atoms may repel each other, and the number of electrons $N$ is free. Let $V$ be the matrix of repulsions and $W_i$ numbers such that $V - \mathrm{diag}(W)$ has no
negative eigenvalue. Choose any level $\mu$ and put $a_i = \alpha_i - \mu$, $A_i = W_i/2 - |a_i|$. Then

```math
E \;\ge\; \mu N + \sum_i\left(a_i + \frac{A_i}2 - \sqrt{\frac{A_i^2}4 + d_i^2}\right) .
```

This is `drawing_floor` [Lean]. Every dot contributes a number that depends only on its own loop, lines and repulsion. A line may also be divided unequally between its two ends, which changes nothing in the energy and can raise the floor (`split_lines` [Lean]). Charges are counted from one electron per atom, so
the energy zero is that of neutral atoms far apart.

## 3. Hückel theory with a guarantee

A better floor comes from Müller's expression of 1984, which needs only the one-electron matrix. For repulsion on the atoms it never exceeds the energy (`mueller_below` [Lean]). The part of a repulsion between all atoms that sits on the atoms can be used in the same way (`mueller_ppp` [Lean]).
Because the expression is convex, any trial matrix turns it into an ordinary Hückel problem whose lowest levels, added up, are a certain floor (`guaranteed_floor` [Lean]). No many-electron calculation is needed.

## 4. Numbers

π electrons with repulsion between all atoms (β = −2.4 eV, $U$ = 11.26 eV, Ohno's formula), in eV [numerics]:

| Molecule | drawing | lines divided | Müller | **exact** | Hartree–Fock |
|---|---|---|---|---|---|
| ethylene | −3.308 | −3.308 | −3.308 | **−3.308** | −2.971 |
| allyl radical | −6.353 | −5.712 | −5.325 | **−4.727** | −4.444 |
| butadiene | −9.312 | −8.891 | −8.582 | **−7.477** | −6.776 |
| hexatriene | −15.088 | −14.550 | −13.742 | **−11.711** | −10.692 |
| benzene | −17.724 | −17.724 | −16.609 | **−14.023** | −13.227 |
| benzyl radical | −20.555 | −19.572 | −18.267 | **−15.160** | −14.358 |
| naphthalene | −31.615 | −31.403 | −29.126 | **−24.026** | −22.637 |

The first three columns are floors, the last one is a ceiling. In the ground states of the first six molecules the best atom reaches 93 to 100 % of the limit of section 1. The inequalities were also tested on 800 random states with complex lines, loops, random repulsion and 0 to 8 electrons.

## 5. Limits

- One orbital per atom. For atoms with several orbitals section 1 holds for each orbital, but nothing was worked out.
- With repulsion between the atoms only its part on the atoms is used. This is why the best floor lies 15 to 21 % below the exact energy for the larger molecules. The full expression of Müller would be better, but then it is no longer a floor: see the [note on Müller's energy](mueller.md).
- Tighter floors exist. Variational calculations with the two-electron matrix give them by semidefinite programming, at a much higher cost.
- The floor is a total energy. It says nothing reliable about small differences between isomers.
