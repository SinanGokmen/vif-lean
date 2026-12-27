import VifGeneral.IonicBonds
/-! # An energy floor that fits on one line

Each atom contributes `U/4 - √(U²/16 + d²)`, where `d²` is the sum of the squares of the bonds at this atom. The sum
over the atoms lies below the energy of every state. Without repulsion it is the bound of Arizmendi and Juárez-Romero on
the total π-electron energy, which implies McClelland's; for ethylene it is the exact energy at every repulsion. The same line holds for
the Pariser–Parr–Pople model with repulsion between all atoms. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- sum of the squares of the bonds at atom `i`, averaged over the two spins -/
noncomputable def bondSq (hu hd : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (‖hu i j‖ ^ 2 + ‖hd i j‖ ^ 2)) / 2

/-- what one atom can contribute at most -/
noncomputable def atomFloor (U d2 : ℝ) : ℝ := U / 4 - √(U ^ 2 / 16 + d2)

/-- double occupancy, ionic weight and charge of an atom -/
lemma meet_ionic {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    2 * meet ψ i = ionic ψ i + ((bondU ψ i i).re + (bondD ψ i i).re) - 1 := by
  have a : (bondU ψ i i).re = ∑ x : Conf L, (if i ∈ x.1 then 1 else 0) * ‖ψ x‖ ^ 2 := by
    have h := weigh ψ (fun _ => 1) fun s => if i ∈ s then 1 else 0
    rw [← num_diag] at h
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, one_mul] at h
    rw [bondU_eq, ← h]
    unfold oneE num; rw [of_apply, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  have b : (bondD ψ i i).re = ∑ x : Conf L, (if i ∈ x.2 then 1 else 0) * ‖ψ x‖ ^ 2 := by
    have h := weigh ψ (fun s => if i ∈ s then 1 else 0) fun _ => 1
    rw [← num_diag] at h
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, mul_one] at h
    rw [bondD_eq, transpose_apply, ← h]
    unfold oneE num
    rw [of_apply, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have k : 2 * meet ψ i = ionic ψ i + ((bondU ψ i i).re + (bondD ψ i i).re) - wt ψ := by
    rw [a, b]
    unfold meet ionic wt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases p : i ∈ x.1 <;> by_cases q : i ∈ x.2 <;> simp [p, q]; ring
  rw [k, h1]

lemma ionic_nonneg (ψ : Conf L → ℂ) (i : Fin L) : 0 ≤ ionic ψ i :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
lemma ionic_le_one {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) : ionic ψ i ≤ 1 := by
  have : (1 : ℝ) = ∑ x : Conf L, ‖ψ x‖ ^ 2 := h1.symm
  rw [this]; exact Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; positivity]

/-- the bonds of one atom against its bond orders -/
lemma row_floor {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (hu hd : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) :
    -(2 * √(bondSq hu hd i) * √(ionic ψ i * (1 - ionic ψ i)))
      ≤ ∑ j ∈ Finset.univ.erase i, ((hu i j * bondU ψ j i).re + (hd i j * bondD ψ j i).re) := by
  have su : ∀ j, ‖bondU ψ j i‖ = ‖bondU ψ i j‖ := fun j => by
    rw [← (bondU_psd ψ).isHermitian.apply j i, norm_star]
  have sd : ∀ j, ‖bondD ψ j i‖ = ‖bondD ψ i j‖ := fun j => by
    rw [← (bondD_psd ψ).isHermitian.apply j i, norm_star]
  set s := Finset.univ.erase i
  have I0 : 0 ≤ ionic ψ i * (1 - ionic ψ i) := mul_nonneg (ionic_nonneg ψ i) (sub_nonneg.2 (ionic_le_one h1 i))
  have d0 : 0 ≤ bondSq hu hd i := by unfold bondSq; positivity
  -- Cauchy–Schwarz for the two spins together
  have cu := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖hu i j‖) fun j => ‖bondU ψ i j‖
  have cd := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖hd i j‖) fun j => ‖bondD ψ i j‖
  have bu := bonds_up h1 i
  have bd := bonds_down h1 i
  set A := ∑ j ∈ s, ‖hu i j‖ * ‖bondU ψ i j‖
  set B := ∑ j ∈ s, ‖hd i j‖ * ‖bondD ψ i j‖
  set a := ∑ j ∈ s, ‖hu i j‖ ^ 2
  set b := ∑ j ∈ s, ‖hd i j‖ ^ 2
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have a0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => by positivity
  have b0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => by positivity
  have ed : a + b = 2 * bondSq hu hd i := by unfold bondSq; rw [Finset.sum_add_distrib]; ring
  set J := ionic ψ i * (1 - ionic ψ i)
  have k1 : A ^ 2 ≤ a * J := cu.trans (mul_le_mul_of_nonneg_left bu a0)
  have k2 : B ^ 2 ≤ b * J := cd.trans (mul_le_mul_of_nonneg_left bd b0)
  have k3 : (A + B) ^ 2 ≤ (2 * √(bondSq hu hd i) * √J) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt d0, Real.sq_sqrt I0]
    nlinarith [sq_nonneg (A - B)]
  have k4 : A + B ≤ 2 * √(bondSq hu hd i) * √J := le_of_sq_le_sq k3 (by positivity)
  have k5 : -(A + B) ≤ ∑ j ∈ s, ((hu i j * bondU ψ j i).re + (hd i j * bondD ψ j i).re) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have m1 := (abs_le.1 (Complex.abs_re_le_norm (hu i j * bondU ψ j i))).1
    have m2 := (abs_le.1 (Complex.abs_re_le_norm (hd i j * bondD ψ j i))).1
    rw [norm_mul, su] at m1; rw [norm_mul, sd] at m2
    linarith
  linarith

/-- one atom: the best compromise between bonding and repulsion -/
lemma one_atom (U : ℝ) {d2 I : ℝ} (hd : 0 ≤ d2) (h0 : 0 ≤ I) (h1 : I ≤ 1) :
    atomFloor U d2 ≤ U * I / 2 - 2 * √d2 * √(I * (1 - I)) := by
  unfold atomFloor
  have hJ : 0 ≤ I * (1 - I) := mul_nonneg h0 (sub_nonneg.2 h1)
  have k : U / 4 * (1 - 2 * I) + √d2 * (2 * √(I * (1 - I))) ≤ √(U ^ 2 / 16 + d2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 := Real.sq_sqrt hd
    have e2 := Real.sq_sqrt hJ
    set x := √d2
    set y := √(I * (1 - I))
    have : (U / 4 * (1 - 2 * I) + x * (2 * y)) ^ 2 + (U / 4 * (2 * y) - x * (1 - 2 * I)) ^ 2
        = (U ^ 2 / 16 + x ^ 2) * ((1 - 2 * I) ^ 2 + 4 * y ^ 2) := by ring
    rw [e2, e1, show (1 - 2 * I) ^ 2 + 4 * (I * (1 - I)) = 1 by ring, mul_one] at this
    nlinarith [sq_nonneg (U / 4 * (2 * y) - x * (1 - 2 * I))]
  linarith

/-- **The energy floor on one line.** `hu` and `hd` hold the bonds (and, on the diagonal, the energies of the orbitals),
`U i` is the repulsion on atom `i`. No matrix has to be diagonalised. -/
theorem hand_floor (hu hd : Matrix (Fin L) (Fin L) ℂ) (U : Fin L → ℝ) {ψ : Conf L → ℂ} (h1 : wt ψ = 1) :
    ∑ i, (atomFloor (U i) (bondSq hu hd i) + (hu i i * bondU ψ i i).re + (hd i i * bondD ψ i i).re
      + U i * ((bondU ψ i i).re + (bondD ψ i i).re - 1) / 2) ≤ energy (hubH hu hd U) ψ := by
  rw [energy_hub]
  have t : ∀ h γ : Matrix (Fin L) (Fin L) ℂ, (trace (h * γ)).re = ∑ i, ∑ j, (h i j * γ j i).re := fun h γ => by
    simp only [trace, diag, mul_apply, Complex.re_sum]
  rw [t, t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have a := row_floor h1 hu hd i
  have b := one_atom (U i) (d2 := bondSq hu hd i) (by unfold bondSq; positivity) (ionic_nonneg ψ i) (ionic_le_one h1 i)
  have c := meet_ionic h1 i
  have : U i * meet ψ i = U i * ionic ψ i / 2 + U i * ((bondU ψ i i).re + (bondD ψ i i).re - 1) / 2 := by
    have : meet ψ i = (ionic ψ i + ((bondU ψ i i).re + (bondD ψ i i).re) - 1) / 2 := by linarith
    rw [this]; ring
  rw [this]; linarith

/-! ### Repulsion between all atoms: the Pariser–Parr–Pople model -/

/-- charge of atom `i` in a structure, measured from one electron per atom -/
noncomputable def chg (x : Conf L) (i : Fin L) : ℝ := (if i ∈ x.1 then 1 else 0) + (if i ∈ x.2 then 1 else 0) - 1
/-- energy of the charges -/
noncomputable def coul (V : Matrix (Fin L) (Fin L) ℝ) (x : Conf L) : ℝ := (∑ i, ∑ j, V i j * chg x i * chg x j) / 2
/-- the Pariser–Parr–Pople Hamiltonian; `V i j` is the repulsion between electrons on atoms `i` and `j` -/
noncomputable def pppH (hu hd : Matrix (Fin L) (Fin L) ℂ) (V : Matrix (Fin L) (Fin L) ℝ) : Matrix (Conf L) (Conf L) ℂ :=
  hubH hu hd 0 + diagonal fun x => (coul V x : ℂ)

lemma energy_ppp (hu hd : Matrix (Fin L) (Fin L) ℂ) (V : Matrix (Fin L) (Fin L) ℝ) (ψ : Conf L → ℂ) :
    energy (pppH hu hd V) ψ = energy (hubH hu hd 0) ψ + ∑ x, ‖ψ x‖ ^ 2 * coul V x := by
  unfold energy pppH
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  congr 1
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := Complex.conj_mul' (ψ x)
  rw [show conj (ψ x) * ((coul V x : ℂ) * ψ x) = (coul V x : ℂ) * (conj (ψ x) * ψ x) by ring, h, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- `W i` is a repulsion on the atoms alone that the full repulsion `V` never falls below -/
lemma coul_ge {V : Matrix (Fin L) (Fin L) ℝ} {W : Fin L → ℝ} (hV : (V - diagonal W).PosSemidef) (x : Conf L) :
    ∑ i, W i * chg x i ^ 2 / 2 ≤ coul V x := by
  have h := hV.dotProduct_mulVec_nonneg (chg x)
  rw [sub_mulVec, dotProduct_sub, star_trivial] at h
  have e1 : chg x ⬝ᵥ (V *ᵥ chg x) = 2 * coul V x := by
    unfold coul; simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : chg x ⬝ᵥ (diagonal W *ᵥ chg x) = 2 * ∑ i, W i * chg x i ^ 2 / 2 := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h; linarith

/-- Repulsion between all atoms is at least a repulsion on the atoms alone. -/
theorem ppp_ge_hub (hu hd : Matrix (Fin L) (Fin L) ℂ) {V : Matrix (Fin L) (Fin L) ℝ} {W : Fin L → ℝ}
    (hV : (V - diagonal W).PosSemidef) {ψ : Conf L → ℂ} (h1 : wt ψ = 1) :
    energy (hubH hu hd W) ψ - ∑ i, W i * ((bondU ψ i i).re + (bondD ψ i i).re - 1) / 2 ≤ energy (pppH hu hd V) ψ := by
  rw [energy_ppp, energy_hub, energy_hub]
  have k : ∑ x : Conf L, ‖ψ x‖ ^ 2 * ∑ i, W i * chg x i ^ 2 / 2 ≤ ∑ x, ‖ψ x‖ ^ 2 * coul V x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (coul_ge hV x) (by positivity)
  have e : ∑ x : Conf L, ‖ψ x‖ ^ 2 * ∑ i, W i * chg x i ^ 2 / 2 = ∑ i, W i * ionic ψ i / 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ionic
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold chg
    by_cases p : i ∈ x.1 <;> by_cases q : i ∈ x.2 <;> simp [p, q] <;> ring
  rw [e] at k
  have m : ∑ i, W i * meet ψ i - ∑ i, W i * ((bondU ψ i i).re + (bondD ψ i i).re - 1) / 2 = ∑ i, W i * ionic ψ i / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : meet ψ i = (ionic ψ i + ((bondU ψ i i).re + (bondD ψ i i).re) - 1) / 2 := by have := meet_ionic h1 i; linarith
    rw [this]; ring
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

/-- **The line for real π-electron theory.** Hydrocarbon with bonds `h`, repulsion `V` between all atoms, any number of
electrons, any state. -/
theorem hand_floor_ppp {h : Matrix (Fin L) (Fin L) ℂ} (h0 : ∀ i, h i i = 0) {V : Matrix (Fin L) (Fin L) ℝ} {W : Fin L → ℝ}
    (hV : (V - diagonal W).PosSemidef) {ψ : Conf L → ℂ} (h1 : wt ψ = 1) :
    ∑ i, (W i / 4 - √(W i ^ 2 / 16 + ∑ j, ‖h i j‖ ^ 2)) ≤ energy (pppH h h V) ψ := by
  have a := hand_floor h h W h1
  have b := ppp_ge_hub h h hV h1
  simp only [h0, zero_mul, Complex.zero_re, add_zero] at a
  rw [Finset.sum_add_distrib] at a
  have e : ∀ i, atomFloor (W i) (bondSq h h i) = W i / 4 - √(W i ^ 2 / 16 + ∑ j, ‖h i j‖ ^ 2) := fun i => by
    unfold atomFloor bondSq
    rw [← Finset.add_sum_erase Finset.univ (fun j => ‖h i j‖ ^ 2) (Finset.mem_univ i), h0, norm_zero]
    congr 3
    rw [Finset.sum_add_distrib]; ring
  simp only [e] at a
  linarith

/-- Müller's expression for the π-electron theory with repulsion between all atoms. -/
theorem mueller_ppp (hu hd : Matrix (Fin L) (Fin L) ℂ) {V : Matrix (Fin L) (Fin L) ℝ} {W : Fin L → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hV : (V - diagonal W).PosSemidef) {ψ : Conf L → ℂ} (h1 : wt ψ = 1) :
    mueller hu hd W (bondU ψ) (bondD ψ) - ∑ i, W i * ((bondU ψ i i).re + (bondD ψ i i).re - 1) / 2
      ≤ energy (pppH hu hd V) ψ :=
  (sub_le_sub_right (mueller_below hu hd hW h1) _).trans (ppp_ge_hub hu hd hV h1)

/-- **McClelland's inequality.** Without repulsion the line gives the known bound on the total π-electron energy: `n` atoms,
bonds with squares `d i` at atom `i`. -/
theorem mcclelland {d : Fin L → ℝ} (hd : ∀ i, 0 ≤ d i) : -√(L * ∑ i, d i) ≤ ∑ i, atomFloor 0 (d i) := by
  have e : ∑ i, atomFloor 0 (d i) = -∑ i, √(d i) := by
    unfold atomFloor; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by norm_num
  rw [e, neg_le_neg_iff]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin L => (1 : ℝ)) fun i => √(d i)
  simpa [Real.sq_sqrt (hd _)] using this
end VIF
