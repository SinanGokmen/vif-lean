import VifGeneral.TwoMolecules
import VifGeneral.Ethylene
/-! # Every pair of ethylene molecules that feel each other

The counterexample of `TwoMolecules` is not a matter of well chosen numbers. Let two electrons repel with `U` on one atom,
`V₁` on bonded atoms, `W` on facing atoms and `W'` across the diagonal. As soon as `W ≠ W'`, however small the difference, the
pair has a state below every value of Müller's expression. One molecule alone is described exactly. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
namespace Pair

/-- repulsion between all atoms of the pair -/
def Vg (U V₁ W W' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := of ![![U, V₁, W, W'], ![V₁, U, W', W], ![W, W', U, V₁], ![W', W, V₁, U]]

/-! ### States of the pair -/

/-- both molecules covalent (0), one of them (1), parallel dipoles (2), opposite dipoles (3) -/
def ty (x : Conf 4) : Fin 4 :=
  if (0 ∈ x.1 ↔ 0 ∈ x.2) then (if (2 ∈ x.1 ↔ 2 ∈ x.2) then (if (0 ∈ x.1 ↔ 2 ∈ x.1) then 2 else 3) else 1)
  else (if (2 ∈ x.1 ↔ 2 ∈ x.2) then 1 else 0)
def kin2 (x y : Conf 4) : ℤ := (if x.2 = y.2 then kin x.1 y.1 else 0) + (if x.1 = y.1 then kin x.2 y.2 else 0)
def tab : Fin 4 → Fin 4 → ℤ := ![![0, -16, 0, 0], ![-16, 0, -8, -8], ![0, -8, 0, 0], ![0, -8, 0, 0]]
def many : Fin 4 → ℤ := ![4, 8, 2, 2]

lemma tab_ok : ∀ p q, ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, (if ty x = p ∧ ty y = q then kin2 x y else 0) = tab p q := by decide +kernel
lemma many_ok : ∀ p, ∑ x ∈ T ×ˢ T, (if ty x = p then 1 else 0) = many p := by decide +kernel

/-- a state with one amplitude for each kind of structure -/
noncomputable def st (A : Fin 4 → ℝ) (x : Conf 4) : ℂ := if x ∈ T ×ˢ T then ((A (ty x) : ℝ) : ℂ) else 0

lemma st_off (A : Fin 4 → ℝ) {x : Conf 4} (h : x ∉ T ×ˢ T) : st A x = 0 := ite_eq_right h
lemma st_on (A : Fin 4 → ℝ) {x : Conf 4} (h : x ∈ T ×ˢ T) : st A x = ((A (ty x) : ℝ) : ℂ) := ite_eq_left h

lemma by_type (f : Fin 4 → ℝ) : ∑ x ∈ T ×ˢ T, f (ty x) = ∑ p, (many p : ℝ) * f p := by
  have e : ∀ x, f (ty x) = ∑ p, (if ty x = p then (1 : ℝ) else 0) * f p := fun x => by simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← many_ok p]; push_cast; rfl

lemma wt_st' (A : Fin 4 → ℝ) : wt (st A) = 4 * A 0 ^ 2 + 8 * A 1 ^ 2 + 2 * A 2 ^ 2 + 2 * A 3 ^ 2 := by
  unfold wt
  rw [← Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun x _ hx => by rw [st_off A hx]; simp]
  have : ∀ x ∈ T ×ˢ T, ‖st A x‖ ^ 2 = (fun p => A p ^ 2) (ty x) := fun x hx => by
    rw [st_on A hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl this, by_type fun p => A p ^ 2]
  simp [Fin.sum_univ_four, many]

/-- energy of the charges for each kind of structure -/
lemma coul_ty (U V₁ W W' : ℝ) : ∀ x ∈ T ×ˢ T, coul (Vg U V₁ W W') x
    = ![0, U - V₁, 2 * (U - V₁) + 2 * (W - W'), 2 * (U - V₁) - 2 * (W - W')] (ty x) := by
  have key : ∀ a ∈ T, ∀ b ∈ T, coul (Vg U V₁ W W') (a, b)
      = ![0, U - V₁, 2 * (U - V₁) + 2 * (W - W'), 2 * (U - V₁) - 2 * (W - W')] (ty (a, b)) := by
    unfold T
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      · simp [coul, chg, Vg, Fin.sum_univ_four, ty]; try ring
  exact fun x hx => key x.1 (Finset.mem_product.1 hx).1 x.2 (Finset.mem_product.1 hx).2

lemma kin_entry (x y : Conf 4) : hubH h h 0 x y = ((kin2 x y : ℝ) : ℂ) := by
  have k : ∑ i, ∑ j, ((hZ i j : ℝ) * hopU i j x y + (hZ i j : ℝ) * hopD i j x y) = (kin2 x y : ℝ) := by
    unfold kin2; push_cast
    simp only [Finset.sum_add_distrib, kin_cast, hopU, hopD]
    congr 1 <;> split_ifs <;> simp
  unfold hubH; rw [of_apply]
  have a : ∑ i, ∑ j, (h i j * (hopU i j x y : ℂ) + h i j * (hopD i j x y : ℂ))
      = ((∑ i, ∑ j, ((hZ i j : ℝ) * hopU i j x y + (hZ i j : ℝ) * hopD i j x y) : ℝ) : ℂ) := by push_cast; rfl
  rw [a, k]; simp

lemma energy_st (U V₁ W W' : ℝ) (A : Fin 4 → ℝ) : energy (pppH h h (Vg U V₁ W W')) (st A)
    = -32 * A 0 * A 1 - 16 * A 1 * (A 2 + A 3) + 8 * (U - V₁) * A 1 ^ 2 + 4 * ((U - V₁) + (W - W')) * A 2 ^ 2
      + 4 * ((U - V₁) - (W - W')) * A 3 ^ 2 := by
  rw [energy_ppp]
  have k : energy (hubH h h 0) (st A) = -32 * A 0 * A 1 - 16 * A 1 * (A 2 + A 3) := by
    have e : energy (hubH h h 0) (st A) = ∑ x, ∑ y, (st A x).re * (kin2 x y : ℝ) * (st A y).re := by
      have r : ∀ x, st A x = (((st A x).re : ℝ) : ℂ) := fun x => by
        by_cases hx : x ∈ T ×ˢ T
        · rw [st_on A hx, Complex.ofReal_re]
        · rw [st_off A hx]; simp
      unfold energy
      simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply, RCLike.star_def, kin_entry]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [r x, r y, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_re]; ring
    rw [e, ← Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun x _ hx =>
      Finset.sum_eq_zero fun y _ => by rw [st_off A hx]; simp]
    have s : ∀ x, ∑ y, (st A x).re * (kin2 x y : ℝ) * (st A y).re = ∑ y ∈ T ×ˢ T, (st A x).re * (kin2 x y : ℝ) * (st A y).re :=
      fun x => (Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun y _ hy => by rw [st_off A hy]; simp).symm
    simp only [s]
    have t : ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, (st A x).re * (kin2 x y : ℝ) * (st A y).re
        = ∑ p, ∑ q, (tab p q : ℝ) * (A p * A q) := by
      have u : ∀ x ∈ T ×ˢ T, ∀ y ∈ T ×ˢ T, (st A x).re * (kin2 x y : ℝ) * (st A y).re
          = ∑ p, ∑ q, (if ty x = p ∧ ty y = q then (kin2 x y : ℝ) else 0) * (A p * A q) := fun x hx y hy => by
        rw [st_on A hx, st_on A hy, Complex.ofReal_re, Complex.ofReal_re]
        rw [Finset.sum_eq_single (ty x) (fun p _ hp => Finset.sum_eq_zero fun q _ => by simp [Ne.symm hp]) (by simp),
          Finset.sum_eq_single (ty y) (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
        simp; ring
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => u x hx y hy]
      calc _ = ∑ x ∈ T ×ˢ T, ∑ p, ∑ y ∈ T ×ˢ T, ∑ q, (if ty x = p ∧ ty y = q then (kin2 x y : ℝ) else 0) * (A p * A q) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ p, ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, ∑ q, (if ty x = p ∧ ty y = q then (kin2 x y : ℝ) else 0) * (A p * A q) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            calc _ = ∑ x ∈ T ×ˢ T, ∑ q, ∑ y ∈ T ×ˢ T, (if ty x = p ∧ ty y = q then (kin2 x y : ℝ) else 0) * (A p * A q) :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ q, ∑ x ∈ T ×ˢ T, ∑ y ∈ T ×ˢ T, (if ty x = p ∧ ty y = q then (kin2 x y : ℝ) else 0) * (A p * A q) :=
                  Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [← tab_ok p q]; push_cast; simp only [Finset.sum_mul]
    rw [t]; simp [Fin.sum_univ_four, tab]; ring
  have c : ∑ x, ‖st A x‖ ^ 2 * coul (Vg U V₁ W W') x
      = 8 * (U - V₁) * A 1 ^ 2 + 4 * ((U - V₁) + (W - W')) * A 2 ^ 2 + 4 * ((U - V₁) - (W - W')) * A 3 ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (T ×ˢ T)) fun x _ hx => by rw [st_off A hx]; simp]
    have : ∀ x ∈ T ×ˢ T, ‖st A x‖ ^ 2 * coul (Vg U V₁ W W') x
        = (fun p => A p ^ 2 * ![0, U - V₁, 2 * (U - V₁) + 2 * (W - W'), 2 * (U - V₁) - 2 * (W - W')] p) (ty x) := fun x hx => by
      rw [st_on A hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, coul_ty U V₁ W W' x hx]
    rw [Finset.sum_congr rfl this,
      by_type fun p => A p ^ 2 * ![0, U - V₁, 2 * (U - V₁) + 2 * (W - W'), 2 * (U - V₁) - 2 * (W - W')] p]
    simp [Fin.sum_univ_four, many]; ring
  rw [k, c]; ring

/-! ### Müller's expression -/

/-- one spin: `e` is the binding energy of one molecule, `e (u + e) = 4` -/
lemma one_spin_gen {U V₁ W W' e : ℝ} (he : 0 < e) (hu : e * (U - V₁ + e) = 4) (h1 : W ≤ U) (h2 : W' ≤ V₁)
    {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : sᴴ = s) :
    0 ≤ (trace (h * (s * s))).re + (∑ i, Vg U V₁ W W' i i * ((s * s) i i).re - ∑ i, ∑ j, Vg U V₁ W W' i j * ‖s i j‖ ^ 2) / 2
      + e * (trace (s * s)).re / 2 := by
  have sym : ∀ a b, s b a = conj (s a b) := fun a b => by
    have := congrFun (congrFun hs b) a; rw [conjTranspose_apply] at this; exact this.symm
  have d : ∀ a, (s a a).im = 0 := fun a => by
    have := congrArg Complex.im (sym a a); simp at this; linarith
  have nn : ∀ a b, ‖s a b‖ ^ 2 = (s a b).re ^ 2 + (s a b).im ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  -- inside a molecule: a complete square
  have inn : ∀ a b x y : ℝ, 0 ≤ e / 2 * (a ^ 2 + b ^ 2) - 2 * x * (a + b) + (U - V₁ + e) * (x ^ 2 + y ^ 2) := fun a b x y => by
    have k : U - V₁ + e = 4 / e := by field_simp; linarith
    have : e / 2 * (a ^ 2 + b ^ 2) - 2 * x * (a + b) + (U - V₁ + e) * (x ^ 2 + y ^ 2)
        = e / 2 * ((a - 2 * x / e) ^ 2 + (b - 2 * x / e) ^ 2) + 4 / e * y ^ 2 := by rw [k]; field_simp; ring
    rw [this]; positivity
  -- between the molecules: no bond, so nothing can be gained
  have out : ∀ a b c d : ℝ, 0 ≤ (U - W + e) * (a ^ 2 + d ^ 2) + (U - W' + e) * (b ^ 2 + c ^ 2) - 2 * (a + d) * (b + c) :=
    fun a b c d => by
      have p1 : e * (a ^ 2 + d ^ 2) ≤ (U - W + e) * (a ^ 2 + d ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have p2 : (U - V₁ + e) * (b ^ 2 + c ^ 2) ≤ (U - W' + e) * (b ^ 2 + c ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have k : U - V₁ + e = 4 / e := by field_simp; linarith
      have q : 0 ≤ e * (a ^ 2 + d ^ 2) + 4 / e * (b ^ 2 + c ^ 2) - 2 * (a + d) * (b + c) := by
        have : e * (a ^ 2 + d ^ 2) + 4 / e * (b ^ 2 + c ^ 2) - 2 * (a + d) * (b + c)
            = ((e * a - 2 * b) ^ 2 + (e * a - 2 * c) ^ 2 + (e * d - 2 * b) ^ 2 + (e * d - 2 * c) ^ 2) / (2 * e) := by
          field_simp; ring
        rw [this]; positivity
      rw [k] at p2; linarith
  have i1 := inn (s 0 0).re (s 1 1).re (s 0 1).re (s 0 1).im
  have i2 := inn (s 2 2).re (s 3 3).re (s 2 3).re (s 2 3).im
  have o1 := out (s 0 2).re (s 0 3).re (s 1 2).re (s 1 3).re
  have o2 := out (s 0 2).im (s 0 3).im (s 1 2).im (s 1 3).im
  simp only [nn, trace, diag, mul_apply, Fin.sum_univ_four, h, Vg, hZ, of_apply]
  rw [sym 0 1, sym 0 2, sym 0 3, sym 1 2, sym 1 3, sym 2 3]
  simp [Complex.mul_re, d]
  linarith

lemma blind_gen {U V₁ W W' e : ℝ} (he : 0 < e) (hu : e * (U - V₁ + e) = 4) (h1 : W ≤ U) (h2 : W' ≤ V₁)
    (hV : (Vg U V₁ W W').PosSemidef) {s s' : Matrix (Fin 4) (Fin 4) ℂ} (hs : sᴴ = s) (hs' : s'ᴴ = s')
    (h4 : (trace (s * s)).re + (trace (s' * s')).re = 4) : -(2 * e) ≤ muellerV h h (Vg U V₁ W W') s s' := by
  have a := one_spin_gen he hu h1 h2 hs
  have b := one_spin_gen he hu h1 h2 hs'
  have c := hV.dotProduct_mulVec_nonneg fun i => ((s * s) i i).re + ((s' * s') i i).re - 1
  have q : star (fun i => ((s * s) i i).re + ((s' * s') i i).re - 1) ⬝ᵥ (Vg U V₁ W W' *ᵥ fun i => ((s * s) i i).re + ((s' * s') i i).re - 1)
      = ∑ i, ∑ j, Vg U V₁ W W' i j * (((s * s) i i).re + ((s' * s') i i).re - 1) * (((s * s) j j).re + ((s' * s') j j).re - 1) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [q] at c
  have t : e * (trace (s * s)).re / 2 + e * (trace (s' * s')).re / 2 = 2 * e := by
    rw [← add_div, ← mul_add, h4]; ring
  unfold muellerV
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- **Every pair that feels each other.** `W ≠ W'` means that the dipoles of the two molecules interact. Then some state of the
pair lies strictly below every value of Müller's expression. -/
theorem every_pair {U V₁ W W' : ℝ} (hu : V₁ < U) (hw : W ≠ W') (h1 : W ≤ U) (h2 : W' ≤ V₁) (hV : (Vg U V₁ W W').PosSemidef) :
    ∃ ψ : Conf 4 → ℂ, Sec 2 2 ψ ∧ wt ψ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : Matrix (Fin 4) (Fin 4) ℂ, sᴴ = s → s'ᴴ = s' →
      (trace (s * s)).re + (trace (s' * s')).re = 4 → energy (pppH h h (Vg U V₁ W W')) ψ + δ ≤ muellerV h h (Vg U V₁ W W') s s' := by
  set u := U - V₁ with hu'
  have u0 : 0 < u := sub_pos.2 hu
  set r := √(u ^ 2 / 4 + 4) with hr
  have r2 : r ^ 2 = u ^ 2 / 4 + 4 := Real.sq_sqrt (by positivity)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  set e := r - u / 2 with he'
  have e0 : 0 < e := by
    have : u / 2 < r := lt_of_pow_lt_pow_left₀ 2 r0 (by rw [r2]; nlinarith)
    linarith
  have eu : e * (u + e) = 4 := by rw [he']; nlinarith
  set w := W - W' with hw'
  have w0 : w ≠ 0 := sub_ne_zero.2 hw
  set ε := w / (u + e) with hε
  have ue : 0 < u + e := by linarith
  set A : Fin 4 → ℝ := ![4, 2 * e, e ^ 2 * (1 - ε), e ^ 2 * (1 + ε)] with hA
  have A0 : A 0 = 4 := rfl
  have A1 : A 1 = 2 * e := rfl
  have A2 : A 2 = e ^ 2 * (1 - ε) := rfl
  have A3 : A 3 = e ^ 2 * (1 + ε) := rfl
  set n := wt (st A) with hn
  have n0 : 0 < n := by rw [hn, wt_st', A0]; positivity
  have key : energy (pppH h h (Vg U V₁ W W')) (st A) + 2 * e * n = -(8 * e ^ 4 * w ^ 2 / (u + e)) := by
    rw [hn, energy_st, wt_st', ← hu', ← hw', A0, A1, A2, A3]
    have hue : u = 4 / e - e := by field_simp; nlinarith
    have hwe : w = ε * (u + e) := by rw [hε]; field_simp
    rw [hwe, hue]; field_simp; ring
  refine ⟨fun x => (((√n)⁻¹ : ℝ) : ℂ) * st A x, fun x hx => ?_, ?_, 8 * e ^ 4 * w ^ 2 / (u + e) / n, by positivity, ?_⟩
  · have : x ∈ T ×ˢ T := by
      by_contra c; exact hx (by simp [st_off A c])
    rw [Finset.mem_product] at this
    exact ⟨card_T _ this.1, card_T _ this.2⟩
  · have : wt (fun x => (((√n)⁻¹ : ℝ) : ℂ) * st A x) = (√n)⁻¹ ^ 2 * n := by
      rw [hn]; unfold wt; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this, inv_pow, Real.sq_sqrt n0.le]; field_simp
  · intro s s' hs hs' h4
    have m := blind_gen e0 (by rw [← hu']; exact eu) h1 h2 hV hs hs' h4
    have : energy (pppH h h (Vg U V₁ W W')) (fun x => (((√n)⁻¹ : ℝ) : ℂ) * st A x)
        = (√n)⁻¹ ^ 2 * energy (pppH h h (Vg U V₁ W W')) (st A) := by
      unfold energy
      rw [show (fun x => (((√n)⁻¹ : ℝ) : ℂ) * st A x) = (((√n)⁻¹ : ℝ) : ℂ) • st A from rfl, mulVec_smul, star_smul,
        smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, sq]
    rw [this, inv_pow, Real.sq_sqrt n0.le]
    have k : n⁻¹ * energy (pppH h h (Vg U V₁ W W')) (st A) + 8 * e ^ 4 * w ^ 2 / (u + e) / n = -(2 * e) := by
      have : energy (pppH h h (Vg U V₁ W W')) (st A) = -(8 * e ^ 4 * w ^ 2 / (u + e)) - 2 * e * n := by linarith
      rw [this]; field_simp; ring
    linarith
end Pair

/-! ### One molecule alone -/
namespace Ethylene

/-- repulsion in one molecule: `U` on an atom, `V₁` between the two atoms -/
def V2 (U V₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := of ![![U, V₁], ![V₁, U]]

/-- **One molecule.** Its lowest energy is `u/2 - √(u²/4 + 4)` with `u = U - V₁`, for any repulsion. This is the number `-e` that
bounds Müller's expression per molecule in `blind_gen`, so for one molecule the expression is exact. -/
theorem one_molecule {U V₁ : ℝ} (h1 : 0 ≤ V₁) :
    (∀ ψ : Conf 2 → ℂ, wt ψ = 1 → (U - V₁) / 2 - √((U - V₁) ^ 2 / 4 + 4) ≤ energy (pppH h h (V2 U V₁)) ψ) ∧
    ∃ ψ : Conf 2 → ℂ, Sec 1 1 ψ ∧ wt ψ = 1 ∧ energy (pppH h h (V2 U V₁)) ψ = (U - V₁) / 2 - √((U - V₁) ^ 2 / 4 + 4) := by
  constructor
  · intro ψ w
    have p : (V2 U V₁ - diagonal fun _ => U - V₁).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp [V2]) fun x => ?_
      have : star x ⬝ᵥ ((V2 U V₁ - diagonal fun _ => U - V₁) *ᵥ x) = V₁ * (x 0 + x 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, V2, Matrix.sub_apply]; ring
      rw [this]; positivity
    have k := hand_floor_ppp (h := h) (Fin.forall_fin_two.2 ⟨h00, h11⟩) p w
    have e : ∀ i, ∑ j, ‖h i j‖ ^ 2 = 1 := Fin.forall_fin_two.2
      ⟨by rw [Fin.sum_univ_two, h00, h01]; norm_num, by rw [Fin.sum_univ_two, h10, h11]; norm_num⟩
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k
    have r : √((U - V₁) ^ 2 / 4 + 4) = 2 * √((U - V₁) ^ 2 / 16 + 1) := by
      rw [show (U - V₁) ^ 2 / 4 + 4 = 2 ^ 2 * ((U - V₁) ^ 2 / 16 + 1) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [r]; push_cast at k; linarith
  · obtain ⟨φ, a, b, c⟩ := line_is_sharp (U - V₁)
    refine ⟨φ, a, b, ?_⟩
    rw [line] at c
    rw [energy_ppp, ← c, energy_hub, energy_hub]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    unfold meet
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases z : φ x = 0
    · simp [z]
    · obtain ⟨c1, c2⟩ := a x z
      have one : ∀ R : Finset (Fin 2), R.card = 1 → R = {0} ∨ R = {1} := by decide
      obtain ⟨R, S⟩ := x
      rcases one R c1 with rfl | rfl <;> rcases one S c2 with rfl | rfl <;>
        · simp [coul, chg, V2, Fin.sum_univ_two]; try ring
end Ethylene
end VIF
