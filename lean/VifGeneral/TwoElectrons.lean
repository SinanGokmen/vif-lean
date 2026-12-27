import VifGeneral.Partner
/-! # Two electrons: Müller's expression is a floor

Frank, Lieb, Seiringer and Siedentop proved in 2007 that Müller's energy is never above the true energy of two electrons.
This is their theorem for a finite set of points, with any one-electron matrix and any positive repulsion (`two_electrons`).
The one-electron matrix of the state is among the admissible ones (`pauli`). Together with `TwoRows.three_electrons` this
draws the line: two electrons yes, three no.

`ψ x y` is the amplitude for one electron at `x` and the other at `y`. It changes its sign when the two are exchanged. The
step behind the theorem is `follow`: the average of `K x * K y` in `ψ` cannot be more negative than the same sum for the
positive root of `ψψᴴ` is positive. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.TwoElectrons
variable {X : Type} [Fintype X] [DecidableEq X]

/-- energy of two electrons with the wave function `ψ` -/
noncomputable def energy (h : Matrix X X ℂ) (W : Matrix X X ℝ) (ψ : Matrix X X ℂ) : ℝ :=
  2 * (trace (h * (ψ * ψᴴ))).re + ∑ x, ∑ y, W x y * ‖ψ x y‖ ^ 2

/-- a positive matrix `D` with `D² = H²` for a Hermitian matrix `H` dominates `-H` -/
lemma root_dominates {n : Type} [Fintype n] [DecidableEq n] {D H : Matrix n n ℂ} (hD : D.PosSemidef) (hH : Hᴴ = H)
    (e : D * D = H * H) : (D + H).PosSemidef := by
  have a : CFC.abs H = D := by
    unfold CFC.abs
    rw [star_eq_conjTranspose, hH, ← e]
    exact CFC.sqrt_mul_self D hD.nonneg
  have sa : IsSelfAdjoint H := hH
  rw [← a, CFC.abs_add_self H sa]
  have : (0 : Matrix n n ℂ) ≤ 2 • H⁺ := nsmul_nonneg (CFC.posPart_nonneg H) 2
  exact this.posSemidef

/-- the squares `‖M a b‖²` of a positive matrix form a positive matrix -/
lemma squares_nonneg {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef) (k : n → ℝ) :
    0 ≤ ∑ a, ∑ b, k a * k b * ‖M a b‖ ^ 2 := by
  have p := (posSemidef_iff_dotProduct_mulVec.1 (hM.hadamard hM.transpose)).2 (fun a => (k a : ℂ))
  have e : star (fun a => (k a : ℂ)) ⬝ᵥ ((M ⊙ Mᵀ) *ᵥ fun a => (k a : ℂ)) = ((∑ a, ∑ b, k a * k b * ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, hadamard_apply, transpose_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : M b a = conj (M a b) := by
      have := congrFun (congrFun hM.1 b) a; rw [conjTranspose_apply] at this; exact this.symm
    rw [h1, Complex.mul_conj', show star (k a : ℂ) = k a from Complex.conj_ofReal _]; ring
  rw [e] at p
  exact_mod_cast p

/-- **The two electrons cannot follow each other too closely.** -/
theorem follow {ψ r : Matrix X X ℂ} (anti : ψᵀ = -ψ) (hr : r.PosSemidef) (e : r * r = ψ * ψᴴ) (K : X → ℝ) :
    -(∑ x, ∑ y, K x * K y * ‖r x y‖ ^ 2) ≤ ∑ x, ∑ y, K x * K y * ‖ψ x y‖ ^ 2 := by
  -- the matrix `(r, ψ; ψᴴ, rᵀ)` is positive
  have e' : rᵀ * rᵀ = ψᴴ * ψ := by
    rw [← transpose_mul, e, transpose_mul, anti]
    have : ψᴴᵀ = -ψᴴ := by
      rw [show ψᴴᵀ = ψᵀᴴ by ext; simp, anti, conjTranspose_neg]
    rw [this]; simp
  obtain ⟨q, hq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.nonneg
  obtain ⟨q', hq'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.transpose.nonneg
  have D : (fromBlocks r 0 0 rᵀ).PosSemidef := by
    have : fromBlocks r 0 0 rᵀ = (fromBlocks q 0 0 q')ᴴ * fromBlocks q 0 0 q' := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, hq', ← star_eq_conjTranspose, ← star_eq_conjTranspose]
      conv_lhs => rw [hq]
      simp [star_eq_conjTranspose]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have M := root_dominates (H := fromBlocks 0 ψ ψᴴ 0) D (by rw [fromBlocks_conjTranspose]; simp)
    (by rw [fromBlocks_multiply, fromBlocks_multiply, e, e']; simp)
  rw [fromBlocks_add] at M
  have s := squares_nonneg M (Sum.elim K K)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, add_zero, zero_add, transpose_apply, conjTranspose_apply, norm_star, Finset.sum_add_distrib] at s
  have c1 : ∑ x, ∑ y, K x * K y * ‖ψ y x‖ ^ 2 = ∑ x, ∑ y, K x * K y * ‖ψ x y‖ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have c2 : ∑ x, ∑ y, K x * K y * ‖r y x‖ ^ 2 = ∑ x, ∑ y, K x * K y * ‖r x y‖ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [c1, c2] at s
  linarith

/-- the same with the averages of `K` taken off -/
theorem follow_mean {ψ r : Matrix X X ℂ} (anti : ψᵀ = -ψ) (one : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) (hr : r.PosSemidef) (e : r * r = ψ * ψᴴ)
    (K : X → ℝ) : 2 * (∑ x, K x * ((ψ * ψᴴ) x x).re) ^ 2 - ∑ x, ∑ y, K x * K y * ‖r x y‖ ^ 2 ≤ ∑ x, ∑ y, K x * K y * ‖ψ x y‖ ^ 2 := by
  set p : X → ℝ := fun x => ((ψ * ψᴴ) x x).re with hp
  set c := ∑ x, K x * p x with hc
  have row : ∀ x, ∑ y, ‖ψ x y‖ ^ 2 = p x := fun x => by
    simp only [hp, mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show ψ x y * star (ψ x y) = ψ x y * conj (ψ x y) from rfl, Complex.mul_conj']; norm_cast
  have col : ∀ y, ∑ x, ‖ψ x y‖ ^ 2 = p y := fun y => by
    rw [← row]; refine Finset.sum_congr rfl fun x _ => ?_
    have := congrFun (congrFun anti y) x
    rw [transpose_apply, neg_apply] at this; rw [this, norm_neg]
  have sym : ∀ x y, ‖r y x‖ = ‖r x y‖ := fun x y => by
    have := congrFun (congrFun hr.1 y) x; rw [conjTranspose_apply] at this; rw [← this, norm_star]
  have rowr : ∀ x, ∑ y, ‖r x y‖ ^ 2 = p x := fun x => by
    rw [show p x = ((r * r) x x).re by rw [e], mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : r y x = conj (r x y) := by
      have := congrFun (congrFun hr.1 y) x; rw [conjTranspose_apply] at this; exact this.symm
    rw [h1, Complex.mul_conj']; norm_cast
  have colr : ∀ y, ∑ x, ‖r x y‖ ^ 2 = p y := fun y => by
    rw [← rowr]; exact Finset.sum_congr rfl fun x _ => by rw [sym]
  have total : ∑ x, p x = 1 := by rw [← one]; exact Finset.sum_congr rfl fun x _ => (row x).symm
  have shift : ∀ f : X → X → ℝ, (∀ x, ∑ y, f x y = p x) → (∀ y, ∑ x, f x y = p y) →
      ∑ x, ∑ y, (K x - c) * (K y - c) * f x y = ∑ x, ∑ y, K x * K y * f x y - c ^ 2 := fun f h1 h2 => by
    have a1 : ∑ x, K x * ∑ y, f x y = c := by rw [hc]; exact Finset.sum_congr rfl fun x _ => by rw [h1]
    have a2 : ∑ x, ∑ y, K y * f x y = c := by
      rw [Finset.sum_comm, hc]; exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, h2]
    have a3 : ∑ x, ∑ y, f x y = 1 := by rw [← total]; exact Finset.sum_congr rfl fun x _ => h1 x
    have : ∀ x y, (K x - c) * (K y - c) * f x y = K x * K y * f x y - c * (K x * f x y) - c * (K y * f x y) + c ^ 2 * f x y := fun x y => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, a2, a3]; ring
  have f := follow anti hr e (fun x => K x - c)
  rw [shift _ row col, shift _ rowr colr] at f
  linarith

/-- **For two electrons Müller's expression is never above the true energy**, whatever the one-electron matrix `h`, the positive
repulsion `W` and the state are. `s` is the root of the one-electron matrix `2ψψᴴ` of the state. -/
theorem two_electrons (h : Matrix X X ℂ) {W : Matrix X X ℝ} (hW : W.PosSemidef) {ψ s : Matrix X X ℂ} (anti : ψᵀ = -ψ)
    (one : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) (hs : s.PosSemidef) (e : s * s = (2 : ℂ) • (ψ * ψᴴ)) : Partner.mueller h W s ≤ energy h W ψ := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  have Wx : ∀ x y, W x y = ∑ j, R j x * R j y := fun x y => by rw [hR]; simp [mul_apply, star_eq_conjTranspose]
  set c : ℝ := (Real.sqrt 2)⁻¹ with hc
  have c0 : 0 ≤ c := by positivity
  have cc : c * c = 1 / 2 := by rw [hc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hr : ((c : ℂ) • s).PosSemidef := hs.smul (by exact_mod_cast c0)
  have er : ((c : ℂ) • s) * ((c : ℂ) • s) = ψ * ψᴴ := by
    rw [smul_mul_smul_comm, e, smul_smul, show (c : ℂ) * c * 2 = 1 by rw [← Complex.ofReal_mul, cc]; push_cast; norm_num, one_smul]
  have nr : ∀ x y, ‖((c : ℂ) • s) x y‖ ^ 2 = ‖s x y‖ ^ 2 / 2 := fun x y => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two c, cc]; ring
  have d : ∀ x, Partner.dens s x = 2 * ((ψ * ψᴴ) x x).re := fun x => by
    unfold Partner.dens; rw [e]; simp
  have all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => follow_mean anti one hr er (fun x => R j x)
  have t1 : ∑ j, ∑ x, ∑ y, R j x * R j y * ‖ψ x y‖ ^ 2 = ∑ x, ∑ y, W x y * ‖ψ x y‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by rw [Wx, Finset.sum_mul]
  have t2 : ∑ j, ∑ x, ∑ y, R j x * R j y * ‖((c : ℂ) • s) x y‖ ^ 2 = (∑ x, ∑ y, W x y * ‖s x y‖ ^ 2) / 2 := by
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [nr]; rw [Wx, ← Finset.sum_mul]; ring
  have t3 : ∑ j, 2 * (∑ x, R j x * ((ψ * ψᴴ) x x).re) ^ 2 = Partner.coulomb W (Partner.dens s) (Partner.dens s) / 2 := by
    unfold Partner.coulomb
    simp only [d, Wx, pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_sub_distrib, t1, t2, t3] at all
  have kin : (trace (h * (s * s))).re = 2 * (trace (h * (ψ * ψᴴ))).re := by
    rw [e, Matrix.mul_smul, trace_smul]; simp
  unfold Partner.mueller energy
  rw [kin]; linarith

/-- **Pauli's rule for two electrons**: no orbital is occupied more than once, `2ψψᴴ ≤ 1` -/
theorem pauli {ψ : Matrix X X ℂ} (anti : ψᵀ = -ψ) (one : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    (1 - (2 : ℂ) • (ψ * ψᴴ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, conjTranspose_mul, conjTranspose_smul], fun v => ?_⟩
  set g : X → ℂ := fun y => ∑ x, ψ x y * conj (v x) with hg
  set n : ℝ := ∑ x, ‖v x‖ ^ 2 with hn
  set m : ℝ := ∑ y, ‖g y‖ ^ 2 with hm
  have sq : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.mul_conj']; push_cast; rfl
  have val : star v ⬝ᵥ ((1 - (2 : ℂ) • (ψ * ψᴴ)) *ᵥ v) = ((n - 2 * m : ℝ) : ℂ) := by
    have a : star v ⬝ᵥ v = (n : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hn]; push_cast
      exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]; exact_mod_cast sq (v x)
    have b : star v ⬝ᵥ ((ψ * ψᴴ) *ᵥ v) = (m : ℂ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec]
      simp only [dotProduct, hm]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : (star v ᵥ* ψ) y = g y := by
        simp only [vecMul, dotProduct, hg, Pi.star_apply]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      have h2 : (ψᴴ *ᵥ v) y = conj (g y) := by
        simp only [mulVec, dotProduct, hg, map_sum, map_mul, conjTranspose_apply, Complex.conj_conj]; rfl
      rw [h1, h2]; exact_mod_cast sq (g y)
    rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, a, b, smul_eq_mul]; push_cast; ring
  rw [val]
  have n0 : 0 ≤ n := by positivity
  have m0 : 0 ≤ m := by positivity
  -- compare `ψ` with the pair of the orbital `v` and its partner `g`
  have key : 0 ≤ n ^ 2 - 2 * n * m := by
    have cg : ∀ y, conj (g y) = ∑ x, conj (ψ x y) * v x := fun y => by simp [hg, map_sum]
    have S1 : ∑ x, ∑ y, conj (ψ x y) * (v x * g y) = (m : ℂ) := by
      rw [Finset.sum_comm, hm]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show ((‖g y‖ : ℂ)) ^ 2 = g y * conj (g y) from (Complex.mul_conj' _).symm, cg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have S2 : ∑ x, ∑ y, conj (ψ x y) * (v y * g x) = -(m : ℂ) := by
      rw [Finset.sum_comm, ← S1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ψ y x = -ψ x y := congrFun (congrFun anti x) y
      rw [this]; simp
    have ex : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := fun a b => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      have : (a * conj b).re = (conj a * b).re := by simp [Complex.mul_re]
      rw [this]
    have nm : ∑ x, ∑ y, ‖v x * g y‖ ^ 2 = n * m := by
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hn, hm]
    have nm' : ∑ x, ∑ y, ‖v y * g x‖ ^ 2 = n * m := by rw [Finset.sum_comm]; exact nm
    have S3 : ∑ x, ∑ y, ‖v x * g y - v y * g x‖ ^ 2 ≤ 2 * n * m := by
      have cross : 0 ≤ ∑ x, ∑ y, (conj (v x * g y) * (v y * g x)).re := by
        have : ∑ x, ∑ y, conj (v x * g y) * (v y * g x) = (∑ x, conj (v x) * g x) * conj (∑ x, conj (v x) * g x) := by
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [map_mul, Complex.conj_conj]; ring
        have h := congrArg Complex.re this
        rw [sq] at h
        simp only [Complex.re_sum, Complex.ofReal_re] at h
        rw [h]; positivity
      simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [nm, nm']; linarith
    have all : 0 ≤ ∑ x, ∑ y, ‖(n : ℂ) * ψ x y - (v x * g y - v y * g x)‖ ^ 2 := by positivity
    have mid : ∑ x, ∑ y, (conj ((n : ℂ) * ψ x y) * (v x * g y - v y * g x)).re = 2 * n * m := by
      have : ∑ x, ∑ y, conj ((n : ℂ) * ψ x y) * (v x * g y - v y * g x) = ((2 * n * m : ℝ) : ℂ) := by
        have e : ∀ x y, conj ((n : ℂ) * ψ x y) * (v x * g y - v y * g x)
            = n * (conj (ψ x y) * (v x * g y)) - n * (conj (ψ x y) * (v y * g x)) := fun x y => by
          rw [map_mul, Complex.conj_ofReal]; ring
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, S1, S2]; push_cast; ring
      have h := congrArg Complex.re this
      simpa only [Complex.re_sum, Complex.ofReal_re] using h
    have first : ∑ x, ∑ y, ‖(n : ℂ) * ψ x y‖ ^ 2 = n ^ 2 := by
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]
    simp only [ex ((n : ℂ) * ψ _ _), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at all
    rw [first, mid] at all
    nlinarith
  exact_mod_cast (by
    rcases n0.eq_or_lt with h | h
    · have : ∀ x, v x = 0 := fun x => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h.symm x (Finset.mem_univ x)
        simpa using this
      have : m = 0 := by rw [hm]; simp [hg, this]
      rw [this, ← h]; norm_num
    · nlinarith : (0 : ℝ) ≤ n - 2 * m)
end VIF.TwoElectrons
