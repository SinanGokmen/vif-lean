# Is Müller's energy always too low?

A question of 2007 about atoms and molecules, and what can be proved about it.

Tags: **[Lean]** proved in `lean/VifGeneral`, **[paper]** proved here by hand, **[fractions]** proved by a program that computes with exact fractions,
**[numerics]** computed.

![Three answers](../figures/mueller.png)

## 1. The question

In 1984 Müller proposed to compute the energy of a molecule from its one-electron matrix $\gamma$ alone, the matrix of charges and bond orders:

```math
E^M(\gamma) = \mathrm{Tr}\,h\gamma + \frac12\iint\frac{\rho(x)\rho(y)}{|x-y|} - \frac12\iint\frac{|\sqrt{\gamma}(x,y)|^2}{|x-y|}.
```

Here $h$ is the energy of one electron in the field of the nuclei and $\rho$ is the density. $E^M(N)$ is the lowest value over all matrices with eigenvalues between
0 and 1 and trace $N$. Frank, Lieb, Seiringer and Siedentop studied this expression in [2007](https://arxiv.org/abs/0705.1587). They wrote that it "appears to satisfy
$E^M(N) \le E_0(N)$ for all electron numbers $N$", where $E_0$ is the true energy, and proved this for $N = 2$: "The situation for $N>2$ is open." Later papers call it a
[belief](https://arxiv.org/abs/1810.09039) or a [conjecture](https://arxiv.org/abs/2603.15301). It would be useful. Hartree–Fock and configuration interaction give energies that are too high, and
a cheap energy that is certainly too low would turn them into an interval.

**Answer.** The inequality holds for all nuclei if and only if $N \le 2$. For every $N \ge 3$ there are nuclei for which Müller's energy is too high, and by as much as one wants.
So it cannot be repaired by a constant that depends only on $N$.

| Electrons | Is $E^M \le E_0$? | Proof |
|---|---|---|
| 2 electrons, any nuclei | yes | Frank, Lieb, Seiringer, Siedentop 2007; for a finite set of points and any positive repulsion `two_electrons` [Lean] |
| 3 electrons, nuclei of charge 1 on two circles | **no**, without limit | Theorem 2 (c) [paper]; the smallest model of it `three_electrons` [Lean] |
| any number $N \ge 4$, at most $N$ nuclei with large charge | **no**, without limit | Theorem 2 (b) [paper] |
| 10 electrons, one nucleus with large charge | **no** | Theorem 3 [paper, fractions] |
| 3 to 27 electrons except 10, one nucleus with large charge | yes | section 7 [numerics] |
| repulsion on the atoms only (Hubbard's model), any graph, number of electrons and state | yes | `mueller_below`, `mueller_floor` [Lean] |
| $\pi$ electrons with repulsion between the atoms, two ethylene molecules side by side | **no** | `Pair.every_pair` [Lean] |

(For $N = 1$ insert the true orbital.)

**Who was first.** The first text that claims a counterexample is by [Xiuzhi Yang](https://doi.org/10.5281/zenodo.24884934) (public since 6 December 2026): three electrons and a large, unspecified number of
nuclei of charge 1. The author says that it has not been reviewed or checked by others. We have not checked it either, and the proofs below do not use it. Yang puts the three electrons into three regions that do
not overlap but carry almost the same distribution of charge. There they act like three spin states. We had read this before we found part (c) of Theorem 2, which uses the same idea in another arrangement, with another proof.
The other counterexamples are of a different kind: one atom, and at most $N$ nuclei for $N \ge 4$ electrons. The question is also listed as open
problem [PC-90884](https://github.com/OpenRSI-Foundation/physics-commons/issues/7723) of Physics Commons.

## 2. Every pair, or one partner

Let the nuclei have the charges $Z z_k$ at the places $R_k/Z$, with $z_k$ and $R_k$ fixed, and let $Z$ grow. In lengths of $1/Z$ and energies of $Z^2$ the repulsion between
electrons is weak: its strength is $\lambda = 1/Z$. Let $h = -\frac12\Delta - \sum_k z_k/|x-R_k|$ have the levels
$\varepsilon_1 < \varepsilon_2 \le \dots \le \varepsilon_M < \varepsilon_{M+1}$ with real orbitals $\varphi_i$ ($\varepsilon_{M+1}$ is the next level or the edge of the continuum). There are $q$ spin states, $q = 2$ for electrons, and
$N = qM$ electrons fill the first $M$ levels. Write $i, j$ for filled and $a, b$ for empty orbitals, continuum included, and

```math
\langle ij|ab\rangle = \iint \frac{\varphi_i(x)\varphi_a(x)\,\varphi_j(y)\varphi_b(y)}{|x-y|}, \qquad K_{ab} = \sum_j \langle ab|jj\rangle \quad\text{(exchange operator)}.
```

**Theorem 1** [paper]. For $Z \to \infty$, in hartree,

```math
E_0 - E^M \;\longrightarrow\; S_M - S_T,\qquad
S_T = \frac12\sum_{ijab}\frac{\langle ij|ab\rangle\,(q^2\langle ij|ab\rangle - q\langle ij|ba\rangle)}{\varepsilon_a+\varepsilon_b-\varepsilon_i-\varepsilon_j},\qquad
S_M = \frac q2\sum_{ab}\frac{K_{ab}^2}{\varepsilon_a+\varepsilon_b-2\varepsilon_M}.
```

If $S_T > S_M$, the inequality $E^M \le E_0$ is false for all sufficiently large $Z$.

Both sums are correlation energies, measured from Hartree–Fock. In $S_T$ every pair of electrons $i, j$ avoids each other in its own way. In $S_M$ there is one matrix $K$ for all: each electron has
a single partner, its exchange hole. For two electrons ($M = 1$, $q = 2$) this is the same, $S_T = S_M$. With more electrons the number of pairs grows faster than the number of partners.

## 3. Proof of Theorem 1

Units as above. $C, c > 0$ are constants that do not depend on $\lambda$. Hardy's inequality is used to see that the potentials and exchange operators below are bounded.

**Step 1: Hartree–Fock orbitals.** For a projection $P$ of rank $M$ let $v_P$ be the potential of its density and $k_P$ the operator with the kernel $P(x,y)/|x-y|$. Mapping $P$ to
the projection on the first $M$ levels of $h + \lambda(q v_P - k_P)$ is a contraction near the projection of $h$, because the change is multiplied by $\lambda$ and the gap $\varepsilon_{M+1}-\varepsilon_M$ is positive. The
fixed point $P$ depends analytically on $\lambda$ and commutes with $F = h + \lambda(qv - k)$. From here on $P$, $Q = 1-P$, $v$, $k$ belong to it. With $D_0 = \mathrm{Tr} (vP)$ and $X_0 = \mathrm{Tr} (kP)$ put

```math
E_{HF} = q\,\mathrm{Tr}\,hP + \tfrac12\lambda q^2D_0 - \tfrac12\lambda qX_0 .
```

**Step 2: the true energy from above.** Take the determinant $\Phi$ of the orbitals of $P$ and add $\lambda\chi$, where $\chi$ contains double excitations from $P$ to $Q$ with a fixed amplitude. One-electron operators do not
connect $\Phi$ and $\chi$, the repulsion $W$ does. So

```math
E_0 \le E_{HF} + \lambda^2\bigl(2\langle\chi|W|\Phi\rangle + \langle\chi|H_0 - w|\chi\rangle\bigr) + C\lambda^3 ,
```

where $H_0$ is the sum of the $h$ and $w = q\sum_i\varepsilon_i$ its value for $\Phi$ at $\lambda = 0$. The lowest value of the bracket over all amplitudes is $-S_T$.

**Step 3: Müller's energy from below.** Let $\gamma$ be any admissible matrix. Read $\psi = \sqrt\gamma$ as a function of two particles. Its norm is $\lVert\psi\rVert^2 = \mathrm{Tr} \gamma = N$. Three facts:

- $\mathrm{Tr} (h\gamma) = \frac12\langle\psi|h_1+h_2|\psi\rangle$, and the last term of $E^M(\gamma)$ is $-\frac\lambda2\langle\psi|1/r_{12}|\psi\rangle$.
- Coulomb repulsion is positive, so $\frac12 D(\rho,\rho) \ge q D(\rho,\rho_P) - \frac12q^2D_0$, where $D$ is the double integral and $\rho_P$ the density of $P$.
- $\gamma \le 1$, so $\mathrm{Tr} (B\gamma) \le q \mathrm{Tr} B$ for every operator $B \ge 0$ on the range of $P$.

Together, for every such $B$,

```math
E^M(\gamma) \ge \tfrac12\langle\psi|T|\psi\rangle - q\,\mathrm{Tr}\,B - \tfrac12\lambda q^2D_0, \qquad (1)
```

where $T = g_1 + g_2 - \lambda/r_{12}$ with $g = h + \lambda qv + B$: two particles that *attract* each other. (Frank, Lieb, Seiringer and Siedentop already read $\sqrt\gamma$ in this way. They dropped the classical term and found the energy $-N/8$ without nuclei. New here are
the tangent, the penalty $B$ and step 4.) Nothing was assumed about $\gamma$. In particular $E^M(N)$ is at least $\frac N2t$ minus the two constants, where $t$ is the lowest level of $T$.

**Step 4: the choice of B.** Let $B = \mu P - FP - \frac12\lambda PkP$, with $\mu$ the largest eigenvalue of $FP + \frac12\lambda PkP$ on the range of $P$. Then $B \ge 0$ and $\mu = \varepsilon_M + O(\lambda)$. Read the kernel $P(x,y)$ as a function of two
particles. Multiplying it by $1/r_{12}$ gives the kernel of $k$. So

```math
TP = 2FP + 2B + \lambda(kP + Pk - k) = 2\mu P - \lambda\,QkQ . \qquad (2)
```

The two constants in (1) are $E_{HF} - qM\mu$, whatever $\mu$ is. Hence for every admissible $\gamma$, with any number $N$ of electrons,

```math
E^M(\gamma) \ge E_{HF} + \mu(N-qM) + \tfrac12\langle\psi|T-2\mu|\psi\rangle . \qquad (3)
```

**Step 5: the last term of (3).** At $\lambda = 0$ the lowest level of $T$ is $2\varepsilon_M$. It belongs to all of $P\otimes P$, and the rest of the spectrum lies above it by the gap. A function in $P\otimes P$ is a matrix $s$. With
$1/|x-y| = \int d\nu(p) e^{ip(x-y)}$, $d\nu \ge 0$, and $f_p = Pe^{ipx}P$,

```math
\langle s|T|s\rangle - 2\mu\|s\|^2 = \frac\lambda2\int d\nu(p)\,\|f_ps - sf_p\|^2 \ge 0 .
```

This is zero only if $s$ commutes with $PgP$ for every function $g(x)$, and then with the projection on the vector $\varphi(x) = (\varphi_1(x),\dots,\varphi_M(x))$ for every point $x$. These matrices $s$ form an algebra closed under adjoints, so let
$s$ be Hermitian. Every $\varphi(x)$ is an eigenvector of $s$. It never vanishes, because $\varphi_1 > 0$, and it is continuous. So its eigenvalue is the same at all points. The vectors $\varphi(x)$ span the whole space, so $s$ is a multiple of 1. In other
words, on the part of $P\otimes P$ orthogonal to the function $P$ we have $T - 2\mu \ge c\lambda$.

$T$ does not act on the spin, so take $\psi$ for each pair of spin indices separately and split it into $\alpha P/\sqrt M + s + w$, with $s$ in $P\otimes P$ orthogonal to $P$ and $w$ outside $P\otimes P$. By (2), $P$ is coupled only to $w$, through $-\lambda QkQ$. The coupling between $s$ and $w$ is at most
$C\lambda\lVert s\rVert\lVert w\rVert$, which costs $c\lambda\lVert s\rVert^2 + C\lambda\lVert w\rVert^2$ and is paid by the two diagonal parts. What remains is

```math
\langle\psi|T-2\mu|\psi\rangle \ge -\frac{\lambda^2}{M}\,|\alpha|^2\sum_{ab}\frac{K_{ab}^2}{\varepsilon_a+\varepsilon_b-2\varepsilon_M} - C\lambda^3\|\psi\|^2 .
```

The sum of the $|\alpha|^2$ over the spins is at most $\lVert P\psi P\rVert^2 \le \mathrm{Tr} P\gamma \le qM$. So (3) becomes

```math
E^M(\gamma) \ge E_{HF} + \mu(N-qM) - \lambda^2S_M - C\lambda^3(1+N) \qquad\text{for every admissible } \gamma. \qquad (4)
```

With $N = qM$, steps 2 and 5 give $E_0 - E^M \le \lambda^2(S_M - S_T) + o(\lambda^2)$, in units of $Z^2 = \lambda^{-2}$ hartree. This is all that the counterexamples need.

Steps 3 to 5 have an exact counterpart for a finite set of points instead of space, with any one-electron matrix and any positive repulsion. Lean checks it: (1) is `partner_floor`, (2) is `shell`, the constants are `shell_constant`, the
sum of squares is `inside_shell`, and (4) is `mueller_correlation`, there without an error term.

**Step 6: equality.** The true energy has an ordinary perturbation series, because the filled shell is not degenerate, and its second-order term beyond Hartree–Fock is $-S_T$. For Müller's energy take $\sqrt\gamma = P + \lambda d - \lambda^2z$ for
each spin, with $d_{ab} = K_{ab}/(\varepsilon_a+\varepsilon_b-2\varepsilon_M)$, which is a positive matrix, and $z \ge 0$ on the level $\varepsilon_M$ with $2 \mathrm{Tr} z = \mathrm{Tr} d^2$. This $\gamma$ is admissible up to higher order and has the energy $E_{HF} - \lambda^2S_M + O(\lambda^3)$. ∎

## 4. Every number of electrons from three on

**Theorem 2** [paper].

(a) Let $M \ge 2$. Put $M$ nuclei of charge $Z$ on the corners of a regular polygon with side $r/Z$ (two points for $M = 2$) and take $2M$ electrons. If $r$ is large enough, then $E_0 < E^M$ for all sufficiently large $Z$. For large $r$ the limit of
$E_0 - E^M$ is

```math
-4C_6\sum_{\text{pairs}} \frac1{R^6} + \dots,\qquad C_6 = 6.499\ldots,
```

where $R/Z$ is the distance of two nuclei and $C_6$ the constant of two hydrogen atoms.

(b) For every $N \ge 4$ and every number $a$ there are at most $N$ nuclei such that $E_0 < E^M - a$ hartree for $N$ electrons.

(c) For $N = 3$ and every number $a$ there are finitely many nuclei, all of charge 1, such that $E_0 < E^M - a$ hartree.

Part (a) is the attraction that London found in 1930, here between closed shells. That expressions of Müller's kind do not contain it was shown by [Cioslowski and Pernal in 2002](https://doi.org/10.1063/1.1446028). Two helium atoms are nevertheless no
counterexample. Müller's energy of a single helium atom is already 0.015 hartree too low [numerics], several hundred times the attraction. This error goes to zero when the nuclear charge grows, and the attraction does not.

In part (b) every atom is replaced by a stretched molecule. Its electrons are easy to move from one end to the other, and the attraction grows without limit. In part (c) the electrons move on two circles.

*Proof of (a).* For large $r$ the first $M$ levels lie close to $-\frac12$, up to a common shift of order $1/r$, and are separated from the others by a fixed gap. So the kernel of $P$ decays exponentially, with constants that do not depend on $r$ (Combes–Thomas). $P$ has orthonormal orbitals $A_1,\dots,A_M$, one
at each nucleus, which are carried into each other by the rotations and decay exponentially. By symmetry they have the same energy, and the matrix elements of $h$ between them are $O(e^{-cr})$. So all $\varepsilon_i$ in the sums may be replaced by one number $\varepsilon$. Let
$G = (h_1+h_2-2\varepsilon)^{-1}$ on $Q\otimes Q$ and let $u_{kl}$ be the part of $A_k(x)A_l(y)/|x-y|$ in $Q\otimes Q$. For $q = 2$

```math
S_T - S_M = \sum_{k\ne l}\Bigl(2\langle u_{kl}|G|u_{kl}\rangle - \langle u_{kl}|G|u_{lk}\rangle - \langle u_{kk}|G|u_{ll}\rangle\Bigr) + O(e^{-cr}) .
```

The terms with $k = l$ cancel. In the last two products the functions live in different corners of six-dimensional space, and the kernel of $G$ decays exponentially, so they are $O(e^{-cr})$. The first is positive. Test it with
$\eta = zA_k(x) z'A_l(y)$, where $z$ and $z'$ are the coordinates of the two electrons perpendicular to the plane of the nuclei (for $M = 2$: to any plane that contains both). The orbitals of $P$ are even in $z$, so $\eta$ lies in $Q\otimes Q$. The overlap $\langle\eta|u_{kl}\rangle$ is the interaction of two dipoles, $c/R^3$ to leading order, and therefore
$\langle u_{kl}|G|u_{kl}\rangle \ge c/R^6$. A power beats an exponential. London's expansion gives $C_6/R^6$ for this product. ∎

*Proof of (b), even number of electrons.* Let $N = 2M$. Put nuclei of charge $Z$ at $(p_k, \pm\frac\ell2)/Z$, where $p_1,\dots,p_M$ are the corners of a regular polygon with side $s$ in the plane $z = 0$: a rectangle for four electrons, a prism for more. $c, C > 0$ and $\kappa > 0$ do not depend on $\ell$ and $s$.
One electron has $2M$ levels near $-\frac12$ and a fixed gap above them. $M$ of the levels are even and $M$ are odd under the reflection $z \to -z$. As in (a) there are orthonormal orbitals that decay exponentially, now one even $A_k$ and one odd $B_k$ for each pair $k$ of nuclei. Let $e_A$ and
$e_B$ be their energies and $\delta = e_B - e_A$. Between different pairs all matrix elements are at most $Ce^{-4\kappa s}$.

*How far apart?* All nuclei are equivalent, so $\delta \le Ce^{-c\ell}$. For $s \to \infty$ and fixed $\ell$, $\delta$ goes to the distance of the two lowest levels of a single pair. This is positive, because the lowest state has no change of sign. So there is a smallest
$s \ge C\ell$ with $\delta \ge e^{-\kappa s'}$ for all $s' \ge s$. Take this one. Either $s = C\ell$ or $\delta = e^{-\kappa s}$, and in both cases

```math
e^{-\kappa s} \le \delta \le Ce^{-cs} . \qquad (5)
```

The even levels lie within $C\delta^4$ of $e_A$, the odd ones within $C\delta^4$ of $e_B$. So the $M$ even levels are the lowest, the shell is closed, and Theorem 1 applies. If all $\varepsilon_i$ are replaced by $e_A$, the two sums change by at most $C\delta^4/\delta^2$. Therefore, with
$u_{kl}$ and $G$ as above and $\varepsilon = e_A$,

```math
S_T - S_M = \sum_{k\ne l}\Bigl(2\langle u_{kl}|G|u_{kl}\rangle - \langle u_{kl}|G|u_{lk}\rangle - \langle u_{kk}|G|u_{ll}\rangle\Bigr) + O(\delta^2) .
```

Split $G$ into its part on the functions $B_m(x)B_n(y)$ and the rest. The rest has a fixed gap. It is positive, its kernel decays exponentially, and so it adds only $O(e^{-cs})$ to the last two products. On the functions $B_mB_n$ we have $G = \frac1{2\delta} + O(\delta^2)$, and the overlap of $B_mB_n$ with
$u_{kl}$ is $O(\delta^4)$ unless $m = k$ and $n = l$. So the last two products are $o(1)$, and

```math
S_T - S_M \ge \frac1\delta\sum_{k\ne l}V_{kl}^2 - o(1),\qquad V_{kl} = \iint\frac{A_k(x)B_k(x)\,A_l(y)B_l(y)}{|x-y|} .
```

$A_kB_k$ is half the difference of two unit charges at the ends of pair $k$. It has the dipole $\frac\ell2 + O(1)$, so $V_{kl} \ge c\ell^2/s^3$. With (5) the sum is at least $c\ell^4s^{-6}e^{cs}$, which has no bound for $\ell \to \infty$. ∎

*Proof of (b), odd number of electrons.* Let $N = 2M+1$. Take a prism as above with $S_T - S_M \ge a+1$. Add one nucleus of charge $\zeta Z$ at the distance $r/Z$. The trial state with $2M$ electrons on the prism and one at the new nucleus shows that for $r \to \infty$

```math
E_0 \le E_{HF} - \lambda^2S_T - \tfrac12\zeta^2 + o(\lambda^2) .
```

For Müller's energy use (1) for all nuclei together. The reference density is that of the shell plus $\varphi^2$, where $\varphi$ is the lowest orbital of the new nucleus alone. The penalty $B$ stays the one of the prism. Near the new nucleus the pair operator is
$T' = g_1' + g_2' - \lambda/r_{12}$ with $g' = -\frac12\Delta - \zeta/|x| + \lambda v'$, where $x$ is measured from this nucleus and $v'$ is the potential of $\varphi^2$. Its lowest level is

```math
t' = -\zeta^2 + \lambda D' - \lambda^2S' + O(\lambda^3),\qquad D' = \iint\frac{\varphi(x)^2\varphi(y)^2}{|x-y|},\qquad S' = \sum_{ab}\frac{\langle11|ab\rangle^2}{\varepsilon_a+\varepsilon_b-2\varepsilon_1} .
```

(Excitations of one particle do not appear in second order: $v'$ and $1/r_{12}$ cancel there.) **Choose $\zeta$ so that $t' = 2\mu$.** Then an electron has the same price at both places. This is possible, because $t'$ depends continuously on $\zeta$, is close to 0 for small $\zeta$ and goes to $-\infty$ for large $\zeta$.

Now cut space with smooth functions into the neighbourhoods of the two groups and the rest. This costs $O(r^{-2})$. Let $\psi = \sqrt\gamma$ for any admissible $\gamma$.

- One particle in the rest: there $h \ge -\frac12\Delta - C/r$, and $-\frac12\Delta - \lambda/|x-y| \ge -\frac12\lambda^2$. For the other particle $g \ge \mu - C/r$. So $T - 2\mu \ge -\mu - \frac12\lambda^2 - C/r > 0$.
- The particles near different groups: $T - 2\mu \ge -C/r$, because $g \ge \mu$ at the prism ($PgP = \mu P + \frac12\lambda PkP$, everything else lies higher) and $g' \ge \mu$ at the new nucleus (its lowest level is $-\frac12\zeta^2 + \lambda D' + O(\lambda^2)$, above $\frac12t'$).
- Both near the new nucleus: $T - 2\mu \ge -C/r$ by the choice of $\zeta$.
- Both near the prism: step 5. It uses $\gamma \le 1$ but not the number of electrons.

The constants add up as in (3), and for $r \to \infty$ every admissible $\gamma$ with $N$ electrons satisfies

```math
E^M(\gamma) \ge E_{HF} - \lambda^2S_M + \mu - \tfrac12\lambda D' - C\lambda^3 = E_{HF} - \lambda^2S_M - \tfrac12\zeta^2 - \tfrac12\lambda^2S' - C\lambda^3 .
```

So the limit of $E_0 - E^M$ is at most $S_M - S_T + \frac12S'$, and $S' = 0.0467$ hartree for every $\zeta$. ∎

A single electron is thus 0.0233 hartree too low in Müller's theory. It must be paid once, and four electrons on stretched pairs pay more than that. For three electrons we found nothing similar with a few nuclei. Part (c) needs many. `mueller_cases.py` computes the limits in Gaussian orbitals [numerics]. For part (a) the ratio to London's formula with $C_6$ and $C_8$ goes to 1:

| Electrons | $r = 16$ | $r = 20$ | $r = 24$ |
|---|---|---|---|
| 4 | −1.51·10⁻⁶ (0.91) | −4.17·10⁻⁷ (0.98) | −1.40·10⁻⁷ (0.99) |
| 6 | −4.78·10⁻⁶ (0.96) | −1.27·10⁻⁶ (0.99) | −4.20·10⁻⁷ (1.00) |
| 8 | −6.47·10⁻⁶ (0.92) | −1.78·10⁻⁶ (0.99) | −5.95·10⁻⁷ (1.00) |
| 10 | −8.15·10⁻⁶ (0.93) | −2.21·10⁻⁶ (0.99) | −7.37·10⁻⁷ (1.00) |

These numbers are small. For part (b), four electrons on two pairs of nuclei with the bond $\ell/Z$ at the distance $s/Z$ (hartree):

| $\ell$ | $s$ | four electrons | $-2V^2/\delta$ | five electrons, one more nucleus far away |
|---|---|---|---|---|
| 8 | 20 | −0.0013 | −0.0016 | +0.022 |
| 10 | 24 | −0.0072 | −0.0075 | +0.016 |
| 12 | 28 | −0.035 | −0.038 | −0.012 |
| 14 | 32 | −0.20 | −0.21 | −0.18 |
| 16 | 36 | −1.19 | −1.21 | −1.17 |

For finite $Z$ the repulsion must be weaker than the splitting $\delta$, which is about $4\ell e^{-\ell-1}$. With $\ell = 12$ and $s = 28$, full configuration interaction lies 0.023 hartree below the floor (3) for $Z = 3\cdot10^4$ and 0.035 hartree for $Z = 10^5$, both in the same finite basis.

*Proof of (c).* Fix a small number $g > 0$. Take two circles of radius $L/Z$ with the same axis in parallel planes at the distance $d/Z$, and put $2\pi LZ$ nuclei of charge 1 on each, equally spaced. Let $L \to \infty$ with
$d = (\ln L)^2$ and $Z = 1/\lambda = L\ln L/g$. In the units of section 2 the circles have the radius $L$ and the distance $d$, they carry the charge 1 per length, and the nuclei are $\lambda$ apart. $c, C > 0$ do not depend on $L$. Two electrons go
to the first circle, one to the second.

*One electron.* Smear the charge of the nuclei uniformly over the circles. The potential changes by at most $C(\lambda/r)^4$ at distances $r \ge \lambda$ from the circles, and closer to them by $\lambda$ over the distance from the next nucleus and a logarithm. This gives
$|\langle f|V'-V|f\rangle| \le C\lambda^2\ln\frac1\lambda\bigl(\lVert f\rVert^2+\lVert\nabla f\rVert^2\bigr)$, which is $o(L^{-2})$. Close to a circle the attraction is $2\ln r$ plus a constant. So across the circle an electron has one lowest state, and the others lie higher by a fixed amount.
Passing from one circle to the other costs a factor $e^{-cd}$, which is smaller than every power of $1/L$. Let $\Phi_1$ and $\Phi_2$ be the lowest states across the two circles, cut off at the distance $d/3$, $\Pi$ the projection on them, $e$ the lowest level of $h$ and $\varphi$ the angle around the axis.
The distance $\rho$ from the axis satisfies $\rho^{-2} \ge (L+d)^{-2}\Pi$. (For a positive operator $A$ and a unit vector $\Phi$ one has $A \ge |\Phi\rangle\langle\Phi|/\langle\Phi|A^{-1}|\Phi\rangle$.) Hence

```math
h - e \ge c(1-\Pi) + \frac{1-o(1)}{2L^2}(-\partial_\varphi^2)\Pi - o(L^{-2}). \qquad (6)
```

*Two electrons.* Average the repulsion $\lambda/|x-y|$ over the densities $\Phi_f^2$ and $\Phi_{f'}^2$ of two circles or of the same one. This leaves a function of the angle between the electrons. Its integral over the angle is $\frac{2\lambda}L(\ln L + O(\ln d))$, and outside
every fixed angle it is at most $C\lambda/L$. So $L^2$ times this function goes to $2g\delta(\varphi-\varphi')$, **for electrons on the same circle and on different circles alike**. At this scale the circle is one more spin.

*The true energy from above.* The three electrons differ in the circle or in the spin. So their positions may be chosen like those of three different particles, and antisymmetry costs nothing. With the states $\Phi_1, \Phi_1, \Phi_2$ across the circles and any function of the three angles,

```math
E_0 \le 3e + L^{-2}(E_3(g) + o(1)),
```

where $E_3(g)$ is the lowest level of three particles on a circle with the energy $-\frac12\sum\partial_i^2 + 2g\sum_{i \lt j}\delta(\varphi_i-\varphi_j)$. Lieb and Liniger solved this model in 1963.

*Müller's energy from below.* Use (1) with $B = 0$ and a reference density of $\frac32$ electrons on each circle, uniform along it. Its potential $v'$ satisfies $\lambda v' \le C/L^2$, and averaged over $\Phi_1^2$ or $\Phi_2^2$ it gives $\lambda v' = (3g/\pi + o(1))L^{-2}$.
Let $T = h_1 + h_2 + \lambda v_1' + \lambda v_2' - \lambda/r_{12}$ and split a function $\psi$ of two particles into $u = (\Pi\otimes\Pi)\psi$ and $w = \psi - u$. By (6) the part $w$ costs $c\lVert w\rVert^2$, and $\lambda v'$ is too small for its mixed terms to matter. Because $1/r_{12}$ is positive,

```math
\langle\psi|\tfrac\lambda{r_{12}}|\psi\rangle \le (1+\epsilon)\langle u|\tfrac\lambda{r_{12}}|u\rangle + (1+\tfrac1\epsilon)\langle w|\tfrac\lambda{r_{12}}|w\rangle, \qquad
\langle w|\tfrac1{r_{12}}|w\rangle \le \|w\|\,\|\nabla_1w\| .
```

The gradient is bounded for every normalised $\psi$ whose energy is not far above the minimum, because $-\Delta \le 4(h-e)+C$. So the last term is paid by $c\lVert w\rVert^2$, up to $C_\epsilon\lambda^2 = o(L^{-2})$. What remains is $u$. $\Phi_1$ and $\Phi_2$ do not overlap, so the four pairs of circles do not mix, and each of them is a pair of
particles on one circle that attract each other on contact:

```math
T \ge 2e + L^{-2}\Bigl(\frac{6g}\pi - \kappa^2 - o(1)\Bigr), \qquad \kappa\tanh\pi\kappa = g .
```

Here $-\kappa^2$ is the lowest level of $-\frac12\partial_1^2 - \frac12\partial_2^2 - 2g\delta(\varphi_1-\varphi_2)$. The constant in (1) is $\frac32$ times the averaged $\lambda v'$, so for every admissible $\gamma$ with three electrons

```math
E^M(\gamma) \ge 3e + L^{-2}\Bigl(\frac{9g}{2\pi} - \frac32\kappa^2 - o(1)\Bigr) .
```

*Compare.* For small $g$ second-order perturbation theory gives $E_3(g) = \frac{3g}\pi - 3\cdot\frac{g^2}3 + O(g^3)$, one term for each of the three pairs, and $\frac32\kappa^2 = \frac{3g}{2\pi} + \frac32\cdot\frac{g^2}3 + O(g^3)$, half a term for each electron.
The first orders cancel. In hartree, that is times $Z^2$ with $Z/L = \ln L/g$,

```math
E_0 - E^M \le -\Bigl(\frac12 - O(g) - o(1)\Bigr)(\ln L)^2 . \qquad ∎
```

![Three electrons on two circles](../figures/two_circles.png)

On the limiting circle both energies are known exactly: the true one from Bethe's equations, and for Müller's the lower bound is attained. `mueller_circles.py` compares them, in units of $(\ln L)^2$ hartree [numerics]:

| $g$ | 0 | 0.05 | 0.1 | 0.2 | 0.3 | 0.5 |
|---|---|---|---|---|---|---|
| 2 electrons | 0 | +0.028 | +0.056 | +0.112 | +0.169 | +0.282 |
| 3 electrons | −0.500 | −0.420 | −0.345 | −0.209 | −0.085 | +0.140 |
| 4 electrons, two on each circle | −1.333 | −1.153 | −0.997 | −0.734 | −0.513 | −0.143 |

Two electrons stay on the right side, as they must. The logarithm grows slowly, so $L$ and the number $2\pi LZ$ of nuclei on a circle must be enormous. (The radius itself, $g/\ln L$ bohr, is small.) With the exact Coulomb integrals and $g = 0.1$ the sign appears between $L = 10^6$ and $10^9$. If the charge of one circle is changed a little, so that an electron has the same price on both,
it appears near $L = 1000$ (for $g = 0.02$: −1.2 hartree there, −8 at $L = 10^4$) [numerics].

All counterexamples of this section, and the next one, have the same reason, and it is a count: $N(N-1)/2$ pairs against $N/2$ partners.

## 5. Ten electrons around one nucleus

**Theorem 3** [paper, fractions]. For one nucleus of charge $Z$ and ten electrons, $E_0 < E^M$ for all sufficiently large $Z$. The limit of $E_0 - E^M$ is below −0.0100 hartree.

The five filled orbitals are 1s, 2s and 2p of hydrogen, so $M = 5$ and $\varepsilon_M = -\frac18$. Theorem 1 leaves one sign to prove, $S_T > S_M$. `mueller_proof.py` does it with integrals that are exact fractions:

```math
S_T \ge 0.42560, \qquad S_M \le 0.41556, \qquad S_T - S_M \ge 0.01004 .
```

*The true sum from below.* Let $v$ collect the numbers $\langle ij|ab\rangle$ and let $D$ multiply by the denominators. $S_T = \langle v|D^{-1}(2-\Pi)|v\rangle$, where $\Pi$ exchanges $a$ and $b$. Since $2-\Pi$ is positive and commutes with $D$, every trial function $t$ gives
$S_T \ge 2\langle t|(2-\Pi)v\rangle - \langle t|D(2-\Pi)t\rangle$ (Hylleraas). The trial functions are Laguerre functions made orthogonal to 1s, 2s and 2p, with $l \le 8$.

*Müller's sum from above.* Let $A = h_1+h_2+\frac14$ on $Q\otimes Q$. For every $x$ in $Q\otimes Q$

```math
S_M = \langle K|A^{-1}|K\rangle = 2\langle x|K\rangle - \langle x|A|x\rangle + \langle K-Ax|A^{-1}|K-Ax\rangle .
```

The last term is the error of the trial function and must be bounded from above. $K$ conserves the angular momentum $l$. For $l = 0, 1$ the lowest empty level is $-\frac1{18}$, so $A \ge \frac5{36}$. For $l \ge 2$ use Hardy's inequality and
$-\frac1r+\frac18 \ge -\frac2{r^2}$ (the difference is a square). With $m = (l+\frac12)^2-4$ this gives $A \ge \frac m2(r_1^{-2}+r_2^{-2}) \ge m/(r_1r_2)$. The parts of 0.41556 are

| | hartree |
|---|---|
| trial functions, $l \le 8$ | 0.40783 |
| their error | 0.00503 |
| $8 < l \le 60$, $x = 0$ | 0.00265 |
| $l > 60$, $x = 0$, with a simple bound on $K_l$ (below) | 0.00005 |

For the last line write $r$ and $R$ for the smaller and the larger radius, $u$ for the radial functions and $\rho = u_{1s}^2+u_{2s}^2+3u_{2p}^2$. Then

```math
|K_l| \le \sqrt{\rho(r)\rho(R)}\;\frac{r^{\,l-1}}{(2l-1)\,R^{\,l}}, \qquad \rho \le 1.35, \qquad \int r\rho\,dr = 22.5 .
```

Floating-point numbers only suggest the trial functions. Whatever they are, the bounds hold. ∎

The values themselves come from `mueller_atom.py` [numerics], for one, two, three and four filled shells:

| Electrons | $-S_T$ | $-S_M$ | limit of $E_0 - E^M$ |
|---|---|---|---|
| 2 | −0.0467 | −0.0467 | 0 |
| 10 | −0.4286 | −0.4099 | −0.0188 |
| 28 | −1.6422 | −1.5711 | −0.0710 |
| 60 | −4.2894 | −4.1255 | −0.1639 |

The first number for ten electrons is known: [Whittingham and Burke](https://dft.uci.edu/pubs/WB05.pdf) (2005) give −0.4282 from high-precision data of others.

**From which charge on?** The proof does not say. For finite $Z$ the floor $\frac N2t$ minus the two constants, with the choice of step 4, can be computed without perturbation theory, and the true energies are known. Correlation energies in hartree [numerics]:

| $Z$ | 20 | 30 | 40 | 50 | 60 | 80 | 100 | 200 | 400 |
|---|---|---|---|---|---|---|---|---|---|
| true energy (fit of the same source) | −0.4017 | −0.4097 | −0.4141 | −0.4167 | −0.4186 | −0.4209 | −0.4223 | −0.4252 | −0.4267 |
| Müller's energy is at least | −0.4333 | −0.4234 | −0.4194 | −0.4172 | −0.4158 | −0.4142 | −0.4132 | −0.4114 | −0.4106 |

The order changes near $Z = 50$. All this is about Schrödinger's equation. In real ions of this charge relativity is a much larger effect.

## 6. More than two spin states

**Theorem 4** [paper]. For $q \ge 3$ spin states, $q$ electrons and any arrangement of nuclei, the limit of $E_0 - E^M$ is

```math
-\frac{q(q-2)}2\sum_{ab}\frac{\langle 11|ab\rangle^2}{\varepsilon_a+\varepsilon_b-2\varepsilon_1} < 0 .
```

This is Theorem 1 with $M = 1$, where $K_{ab} = \langle 11|ab\rangle$. For one nucleus the sum is 0.0467 hartree, so the limit is −0.070 for $q = 3$ and −0.187 for $q = 4$. For $q = 2$ it vanishes, as it must. Real electrons have two spin states, so this is not a statement about chemistry, but it shows the reason
most clearly: $q(q-1)/2$ pairs against $q/2$ partners. In a model with two atoms the same happens for three spin states (`ThreeSpins.mueller_too_high` [Lean]). For the electron gas at high density [Siedentop](https://arxiv.org/abs/2611.18018) (November 2026) found the expected order for $q = 2$ and the opposite one for $q \ge 5$.

## 7. Why tables of atoms and molecules do not show it

Tests on atoms and molecules always found Müller's energy too low. There are two reasons.

*Small charges.* For neutral atoms $1/Z$ is not small. Müller's functional gains too much energy inside each shell, and this hides the missing pairs. For ten electrons the order changes only near $Z = 50$.

*Open shells.* If the last shell is only partly filled, the two energies differ already in first order, that is by an amount proportional to $Z$. `mueller_cases.py` diagonalises the repulsion inside the shell and compares it with the minimum of Müller's expression
[numerics]:

| Electrons | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $(E_0 - E^M)/Z$ | 0.037 | 0.028 | 0.078 | 0.082 | 0.058 | 0.059 | 0.040 | 0 | 0.042 | 0.037 | 0.081 | 0.087 | 0.076 |

| Electrons | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $(E_0 - E^M)/Z$ | 0.073 | 0.060 | 0.037 | 0.119 | 0.139 | 0.141 | 0.131 | 0.108 | 0.102 | 0.085 | 0.063 | 0.036 | 0 |

All are positive except for the filled shells. So for highly charged ions with 3 to 28 electrons the inequality fails exactly at 10 and 28.

For an odd number of electrons there is a general reason [paper]. Let one electron be alone in a level that is not degenerate. In Müller's expression its exchange with a filled orbital carries the factor $\sqrt{1/2}$ for each spin instead of 1 for one of them, so $E^M$ is lower by $(\sqrt2-1)KZ$, where $K>0$ is the
exchange integral. This is why the odd electron of Theorem 2 has to be far away from the others.

## 8. What Lean checks

**The floor.** Steps 3 to 5 of the proof of Theorem 1, for a finite set of points, any one-electron matrix and any positive repulsion (`partner_floor` to `mueller_correlation`).

**Two electrons yes, three no.** For a finite set of points, any one-electron matrix and any positive repulsion, Müller's expression is never above the energy of a state of two electrons (`two_electrons`). This is the theorem of 2007 in a finite setting. The one-electron matrix of such a state is
admissible (`pauli`). For three electrons it fails. A small example is a picture of part (c): two rows of two atoms side by side, and electrons that move only along their row. They repel each other with the strength 1 on an atom and $u$ between the two atoms of a column. For $0.98 \le u \le 1$ three electrons, two in one row and one in the other,
have a state below Müller's expression for every one-electron matrix (`three_electrons`). At $u = 1$ both energies are simple numbers [paper]: the true one is $1-\sqrt7 = -1.646$, the lowest level of a matrix of size two, and Müller's is $\frac32-\frac34\sqrt{17} = -1.592$, where the floor (1) with $B = 0$ and equal charges is attained. `mueller_circles.py` computes both for other $u$.

The same model shows the count of section 2 with one to four electrons ($u = 1$, no two electrons alike in row and spin) [paper]. Müller's energy is $\frac{N^2}4 - \frac N4(1+\sqrt{17})$, and the
true energy is the lowest level of a matrix of size $N+1$:

| Electrons | Pairs | Partners | True energy | Müller's energy | Difference |
|---|---|---|---|---|---|
| 1 | 0 | ½ | −1.0000 | −1.0308 | −0.0308 |
| 2 | 1 | 1 | −1.5616 | −1.5616 | 0 |
| 3 | 3 | 3/2 | −1.6458 | −1.5923 | +0.0534 |
| 4 | 6 | 2 | −1.2473 | −1.1231 | +0.1242 |

Too low for one electron, equal for two, too high from three on.

**Repulsion on the atoms only.** In models with one orbital per atom and repulsion only between two electrons on the same atom, the answer is **yes** for any number of electrons. `mueller_below` proves it for every graph, every hopping (also with phases), every repulsion $U_i \ge 0$, every number of electrons and every state, not only the ground state. The expression is written with one matrix for each spin.
`mueller_floor` turns it into a floor that one can compute. The proof bounds the chance that two electrons meet on an atom from below, by a number read from $\gamma$ (`meet_floor`), and uses nothing but the anticommutation rule.

It ends where electrons on different atoms repel each other. Put two ethylene molecules side by side, without a bond between them. Müller's expression is exact for one of them (`Ethylene.one_molecule` with `Pair.blind_gen`), but the energy of two is just twice that of one (`Pair.mueller_blind`). The true energy is lower as soon as the repulsion between
facing atoms differs from the repulsion across the diagonal (`Pair.every_pair`). With usual parameters the attraction is 1.6 meV at 3.5 Å [numerics]. This is Theorem 2 in its smallest form, and here every step is checked by Lean.

The [note on energy floors](energy_floor.md) shows what the positive answer is good for.

## 9. Limits

- Theorems 1 to 4 are proved on paper and have not been reviewed. Lean checks the results of section 8, for finite sets of points and models, not the integrals and limits of the Coulomb problem.
- "Sufficiently large $Z$" is not made explicit. The value 50 is numerical.
- Nothing is claimed for neutral atoms and molecules. There all known calculations show $E^M < E_0$.
- The nuclei of part (c) are finitely many, but their number is astronomical, and nothing is claimed for three electrons and a few nuclei.
- The violations of Theorem 2 are large in hartree, but small against the total energy, which grows like $Z^2$.
- The energies are those of fixed nuclei without relativity. The repulsion between the nuclei is the same on both sides.

## 10. Checks

The programs stop with an error if a check fails. Among other things, `mueller_cases.py` tests two steps in random models with a few orbitals. For weak repulsion the full diagonalisation goes to $-S_T$ and the floor of steps 3 and 4 to
$-S_M$; in some of these models $S_T > S_M$, in others not. For a filled shell and one electron far away, the direct minimum of Müller's functional goes to the sum of the two floors, if both places have the same price for an electron. If the prices differ by a fixed
amount, it does not. `mueller_circles.py` tests the limit of part (c) against $-N(N-2)/6$ for small $g$, the Fourier coefficients of the repulsion against direct integration, and the two rows of section 8 against the exact numbers. Three further comparisons were made once, with code that is not kept here:

- Both sums for ten electrons in Gaussian orbitals agree with those in B-splines within 0.2 mhartree for $l \le 2$ and 0.8 mhartree for $l \le 3$.
- The floor for finite $Z$ and a direct minimisation of Müller's functional differ by 2·10⁻⁶ hartree at $Z = 300$ ($l \le 4$).
- `mueller_proof.py` against floating-point code: norms, orthogonality, angular factors, repulsion integrals and both sums at equal truncation. Trial functions spoiled on purpose still gave valid, only worse, bounds.

## 11. Sources

- A. M. K. Müller, [Phys. Lett. A 105, 446](https://doi.org/10.1016/0375-9601(84)91034-X) (1984).
- R. L. Frank, E. H. Lieb, R. Seiringer, H. Siedentop, [Phys. Rev. A 76, 052517](https://arxiv.org/abs/0705.1587) (2007): convexity, existence, the case of two electrons, the question. R. Seiringer, [Lett. Math. Phys. 80, 285](https://arxiv.org/abs/0704.1435) (2007): their pointwise inequality fails for three and more electrons.
- H. Siedentop, [arXiv:2603.15301](https://arxiv.org/abs/2603.15301) and [arXiv:2611.18018](https://arxiv.org/abs/2611.18018) (2026).
- X. Yang, [doi:10.5281/zenodo.24884934](https://doi.org/10.5281/zenodo.24884934) (December 2026).
- J. Cioslowski, K. Pernal, [J. Chem. Phys. 116, 4802](https://doi.org/10.1063/1.1446028) (2002): dispersion and functionals of the one-electron matrix.
- C. L. Benavides-Riveros, M. A. L. Marques, [arXiv:1810.09039](https://arxiv.org/abs/1810.09039): "it is believed that it constitutes an universal lower bound".
- E. H. Lieb, W. Liniger, [Phys. Rev. 130, 1605](https://doi.org/10.1103/PhysRev.130.1605) (1963): particles on a circle that repel each other on contact.
- T. K. Whittingham, K. Burke, [J. Chem. Phys. 122, 134108](https://dft.uci.edu/pubs/WB05.pdf) (2005): correlation energies of ions with ten electrons.
- Tests on atoms and molecules: [arXiv:0801.3439](https://arxiv.org/abs/0801.3439), [arXiv:0808.0564](https://arxiv.org/abs/0808.0564).
- That Müller's expression is exact for two equal atoms with two electrons in Hubbard's model is known: [arXiv:1509.01985](https://arxiv.org/abs/1509.01985).
