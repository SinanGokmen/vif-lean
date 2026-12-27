import VifGeneral.HandFloor
import VifGeneral.SignObstruction
/-! # Two molecules side by side: the attraction that Müller's expression does not see

Müller's expression is exact for the π electrons of one ethylene molecule. Put two of them side by side, without a
bond between them. The electrons of one molecule follow those of the other and the energy falls: this is the
van der Waals attraction. Müller's expression does not fall. It therefore lies above the true energy, and it stops being
a floor as soon as electrons on different atoms repel each other.

Atoms 0, 1 form the first molecule and 2, 3 the second; 0 faces 2 and 1 faces 3. Bonds have strength 1. Two electrons
repel with 5 on one atom, 2 on bonded or facing atoms and 1 across the diagonal. All numbers are exact. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- Müller's expression with repulsion `V` between all atoms, written with the roots `s`, `s'` of the one-electron matrices
of the two spins. The three sums are the bonds, the charges and the exchange. -/
noncomputable def muellerV (hu hd : Matrix (Fin L) (Fin L) ℂ) (V : Matrix (Fin L) (Fin L) ℝ) (s s' : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  (trace (hu * (s * s))).re + (trace (hd * (s' * s'))).re
  + (∑ i, ∑ j, V i j * (((s * s) i i).re + ((s' * s') i i).re - 1) * (((s * s) j j).re + ((s' * s') j j).re - 1)) / 2
  + (∑ i, V i i * (((s * s) i i).re + ((s' * s') i i).re) - ∑ i, ∑ j, V i j * (‖s i j‖ ^ 2 + ‖s' i j‖ ^ 2)) / 2

/-- With repulsion on the atoms alone this is the expression used before. -/
theorem muellerV_diagonal (hu hd : Matrix (Fin L) (Fin L) ℂ) (W : Fin L → ℝ) {γ γ' : Matrix (Fin L) (Fin L) ℂ}
    (h : γ.PosSemidef) (h' : γ'.PosSemidef) : muellerV hu hd (diagonal W) (CFC.sqrt γ) (CFC.sqrt γ')
      = mueller hu hd W γ γ' - ∑ i, W i * ((γ i i).re + (γ' i i).re - 1) / 2 := by
  obtain ⟨p, e⟩ := root_root h
  obtain ⟨p', e'⟩ := root_root h'
  have n : ∀ (s : Matrix (Fin L) (Fin L) ℂ), s.PosSemidef → ∀ i, ‖s i i‖ ^ 2 = (s i i).re ^ 2 := fun s hs i => by
    have := (Complex.nonneg_iff.1 (hs.diag_nonneg (i := i))).2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← this]; ring
  unfold muellerV mueller
  rw [e, e']
  have d : ∀ (f : Fin L → Fin L → ℝ), ∑ i, ∑ j, diagonal W i j * f i j = ∑ i, W i * f i i := fun f =>
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ (Ne.symm hj), zero_mul]) (by simp),
        diagonal_apply_eq]
  simp only [mul_assoc, d, diagonal_apply_eq, n _ p, n _ p']
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div, add_assoc, ← Finset.sum_add_distrib, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Pair

/-- the two bonds -/
def hZ : Fin 4 → Fin 4 → ℤ := ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]
/-- the repulsions -/
def VZ : Fin 4 → Fin 4 → ℤ := ![![5, 2, 2, 1], ![2, 5, 1, 2], ![2, 1, 5, 2], ![1, 2, 2, 5]]
def h : Matrix (Fin 4) (Fin 4) ℂ := of fun i j => (hZ i j : ℂ)
def V : Matrix (Fin 4) (Fin 4) ℝ := of fun i j => (VZ i j : ℝ)

/-- the repulsion is positive, as Coulomb repulsion is -/
theorem V_pos : V.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp [V, VZ]) fun x => ?_
  have : star x ⬝ᵥ (V *ᵥ x) = (10 * (x 0 + x 1 + x 2 + x 3) ^ 2 + 4 * (x 0 - x 1 + x 2 - x 3) ^ 2
      + 4 * (x 0 + x 1 - x 2 - x 3) ^ 2 + 2 * (x 0 - x 1 - x 2 + x 3) ^ 2) / 4 := by
    simp [dotProduct, mulVec, Fin.sum_univ_four, V, VZ]; ring
  rw [this]; positivity

/-! ### A state below -2 -/

/-- each molecule holds one electron of this spin -/
def T : Finset (Finset (Fin 4)) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
/-- amplitudes: 16 when both molecules are covalent, 8 when one is, 3 for parallel and 5 for opposite dipoles -/
def aZ (x : Conf 4) : ℤ :=
  if x.1 ∈ T ∧ x.2 ∈ T then
    if (0 ∈ x.1 ↔ 0 ∈ x.2) then (if (2 ∈ x.1 ↔ 2 ∈ x.2) then (if (0 ∈ x.1 ↔ 2 ∈ x.1) then 3 else 5) else 8)
    else (if (2 ∈ x.1 ↔ 2 ∈ x.2) then 8 else 16)
  else 0
def qZ (x : Conf 4) (i : Fin 4) : ℤ := (if i ∈ x.1 then 1 else 0) + (if i ∈ x.2 then 1 else 0) - 1
def kin (R S : Finset (Fin 4)) : ℤ := ∑ i, ∑ j, hZ i j * hopZ i j R S
/-- twice the Hamiltonian -/
def eZ (x y : Conf 4) : ℤ := (if x = y then ∑ i, ∑ j, VZ i j * qZ x i * qZ x j else 0)
  + 2 * ((if x.2 = y.2 then kin x.1 y.1 else 0) + (if x.1 = y.1 then kin x.2 y.2 else 0))

lemma run : ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, aZ x * eZ x y * aZ y = -6480 := by decide +kernel
lemma run' : ∑ x ∈ T ×ˢ T, aZ x ^ 2 = 1604 := by decide +kernel

lemma kin_cast (R S : Finset (Fin 4)) : (kin R S : ℝ) = ∑ i, ∑ j, (hZ i j : ℝ) * hop i j R S := by
  unfold kin; push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst e; have : hZ i i = 0 := by fin_cases i <;> rfl
    simp [this]
  · rw [hopZ_cast i j e]

lemma entry_cast (x y : Conf 4) : pppH h h V x y = (((eZ x y : ℝ) / 2 : ℝ) : ℂ) := by
  have k : ∑ i, ∑ j, ((hZ i j : ℝ) * hopU i j x y + (hZ i j : ℝ) * hopD i j x y)
      = (if x.2 = y.2 then (kin x.1 y.1 : ℝ) else 0) + (if x.1 = y.1 then (kin x.2 y.2 : ℝ) else 0) := by
    simp only [Finset.sum_add_distrib, kin_cast, hopU, hopD]
    congr 1 <;> split_ifs <;> simp
  have c : coul V x = (∑ i, ∑ j, (VZ i j : ℝ) * qZ x i * qZ x j) / 2 := by
    unfold coul; congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have q : ∀ i, chg x i = (qZ x i : ℝ) := fun i => by unfold chg qZ; push_cast; ring
    rw [q, q]; rfl
  unfold pppH
  rw [Matrix.add_apply, diagonal_apply]
  unfold hubH; rw [of_apply]
  have a : ∑ i, ∑ j, (h i j * (hopU i j x y : ℂ) + h i j * (hopD i j x y : ℂ))
      = ((∑ i, ∑ j, ((hZ i j : ℝ) * hopU i j x y + (hZ i j : ℝ) * hopD i j x y) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [a, k]
  unfold eZ
  by_cases e : x = y
  · subst e; simp only [ite_true, Pi.zero_apply, ite_self, Finset.sum_const_zero, c]; push_cast; ring
  · simp only [e, ite_false, add_zero]; push_cast; ring

/-- the state, not yet normalised -/
noncomputable def φ (x : Conf 4) : ℂ := ((aZ x : ℝ) : ℂ)

lemma aZ_off {x : Conf 4} (hx : x ∉ T ×ˢ T) : aZ x = 0 := by
  unfold aZ; rw [ite_eq_right]; rwa [Finset.mem_product] at hx

lemma energy_φ : energy (pppH h h V) φ = -3240 := by
  have e : energy (pppH h h V) φ = ∑ x, ∑ y, (aZ x : ℝ) * ((eZ x y : ℝ) / 2) * aZ y := by
    unfold energy
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply, RCLike.star_def, entry_cast, φ,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, ← Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun x _ hx =>
    Finset.sum_eq_zero fun y _ => by rw [aZ_off hx]; simp]
  have s : ∀ x, ∑ y, (aZ x : ℝ) * ((eZ x y : ℝ) / 2) * aZ y = ∑ y ∈ T ×ˢ T, (aZ x : ℝ) * ((eZ x y : ℝ) / 2) * aZ y := fun x =>
    (Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun y _ hy => by rw [aZ_off hy]; simp).symm
  simp only [s]
  have r := congrArg (fun z : ℤ => (z : ℝ)) run
  push_cast at r
  have : ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, (aZ x : ℝ) * ((eZ x y : ℝ) / 2) * aZ y
      = (∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, (aZ x : ℝ) * eZ x y * aZ y) / 2 := by
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [this, r]; norm_num

lemma wt_φ : wt φ = 1604 := by
  have e : wt φ = ∑ x, (aZ x : ℝ) ^ 2 := by
    unfold wt φ; exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e, ← Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun x _ hx => by rw [aZ_off hx]; simp]
  have r := congrArg (fun z : ℤ => (z : ℝ)) run'
  push_cast at r; rw [r]

lemma card_T : ∀ R ∈ T, R.card = 2 := by decide

/-- **The pair has a state with energy `-810/401 < -2`.** One molecule alone has the lowest energy `-1`. -/
theorem attraction : ∃ ψ : Conf 4 → ℂ, Sec 2 2 ψ ∧ wt ψ = 1 ∧ energy (pppH h h V) ψ = -(810 / 401) := by
  refine ⟨fun x => ((√1604)⁻¹ : ℝ) * φ x, fun x hx => ?_, ?_, ?_⟩
  · have : x ∈ T ×ˢ T := by
      by_contra n; exact hx (by simp [φ, aZ_off n])
    rw [Finset.mem_product] at this
    exact ⟨card_T _ this.1, card_T _ this.2⟩
  · have : wt (fun x => ((√1604)⁻¹ : ℝ) * φ x) = (√1604)⁻¹ ^ 2 * wt φ := by
      unfold wt; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this, wt_φ, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have : energy (pppH h h V) (fun x => ((√1604)⁻¹ : ℝ) * φ x) = (√1604)⁻¹ ^ 2 * energy (pppH h h V) φ := by
      unfold energy
      rw [show (fun x => (((√1604)⁻¹ : ℝ) : ℂ) * φ x) = (((√1604)⁻¹ : ℝ) : ℂ) • φ from rfl, mulVec_smul, star_smul,
        smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, sq]
    rw [this, energy_φ, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Müller's expression never falls below -2 -/

/-- one spin: half of its electrons times the energy of one molecule is the least it can give -/
lemma one_spin {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : sᴴ = s) :
    0 ≤ (trace (h * (s * s))).re + (∑ i, V i i * ((s * s) i i).re - ∑ i, ∑ j, V i j * ‖s i j‖ ^ 2) / 2
      + (trace (s * s)).re / 2 := by
  have sym : ∀ a b, s b a = conj (s a b) := fun a b => by
    have := congrFun (congrFun hs b) a; rw [conjTranspose_apply] at this; exact this.symm
  have d : ∀ a, (s a a).im = 0 := fun a => by
    have := congrArg Complex.im (sym a a); simp at this; linarith
  have nn : ∀ a b, ‖s a b‖ ^ 2 = (s a b).re ^ 2 + (s a b).im ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [nn, trace, diag, mul_apply, Fin.sum_univ_four, h, V, hZ, VZ, of_apply]
  rw [sym 0 1, sym 0 2, sym 0 3, sym 1 2, sym 1 3, sym 2 3]
  simp [Complex.mul_re, d]
  nlinarith [sq_nonneg ((s 0 0).re - 2 * (s 0 1).re), sq_nonneg ((s 1 1).re - 2 * (s 0 1).re),
    sq_nonneg ((s 2 2).re - 2 * (s 2 3).re), sq_nonneg ((s 3 3).re - 2 * (s 2 3).re), sq_nonneg (s 0 1).im,
    sq_nonneg (s 2 3).im, sq_nonneg ((s 0 2).re - (s 1 2).re), sq_nonneg ((s 0 2).im - (s 1 2).im),
    sq_nonneg ((s 0 3).re - (s 1 3).re), sq_nonneg ((s 0 3).im - (s 1 3).im), sq_nonneg ((s 0 2).re - (s 0 3).re),
    sq_nonneg ((s 0 2).im - (s 0 3).im), sq_nonneg ((s 1 2).re - (s 1 3).re), sq_nonneg ((s 1 2).im - (s 1 3).im),
    sq_nonneg (s 0 2).re, sq_nonneg (s 0 2).im, sq_nonneg (s 0 3).re, sq_nonneg (s 0 3).im, sq_nonneg (s 1 2).re,
    sq_nonneg (s 1 2).im, sq_nonneg (s 1 3).re, sq_nonneg (s 1 3).im]

/-- **Müller's expression does not see the attraction.** For four electrons it is never below `-2`, twice the energy of one
molecule. -/
theorem mueller_blind {s s' : Matrix (Fin 4) (Fin 4) ℂ} (hs : sᴴ = s) (hs' : s'ᴴ = s')
    (h4 : (trace (s * s)).re + (trace (s' * s')).re = 4) : -2 ≤ muellerV h h V s s' := by
  have a := one_spin hs
  have b := one_spin hs'
  have c := V_pos.dotProduct_mulVec_nonneg fun i => ((s * s) i i).re + ((s' * s') i i).re - 1
  have e : star (fun i => ((s * s) i i).re + ((s' * s') i i).re - 1) ⬝ᵥ (V *ᵥ fun i => ((s * s) i i).re + ((s' * s') i i).re - 1)
      = ∑ i, ∑ j, V i j * (((s * s) i i).re + ((s' * s') i i).re - 1) * (((s * s) j j).re + ((s' * s') j j).re - 1) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e] at c
  unfold muellerV
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- **Müller's expression is not a floor when electrons on different atoms repel each other.** Positive repulsion, real
electrons with two spin states, one orbital per atom, and yet a true state lies below every value of the expression. -/
theorem not_a_floor : ∃ ψ : Conf 4 → ℂ, Sec 2 2 ψ ∧ wt ψ = 1 ∧ ∀ s s' : Matrix (Fin 4) (Fin 4) ℂ, sᴴ = s → s'ᴴ = s' →
    (trace (s * s)).re + (trace (s' * s')).re = 4 → energy (pppH h h V) ψ + 8 / 401 ≤ muellerV h h V s s' := by
  obtain ⟨ψ, a, b, c⟩ := attraction
  refine ⟨ψ, a, b, fun s s' hs hs' h4 => ?_⟩
  have := mueller_blind hs hs' h4
  rw [c]; linarith
end Pair
end VIF
