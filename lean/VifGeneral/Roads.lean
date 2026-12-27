import VifGeneral.Rooms
import VifGeneral.RingBound
/-! # Two more roads of the same law: energy and crystals

* The energy of the electrons is the area under the count. The count is found by moves on the graph, so the
  energy needs no levels either.
* In a crystal the graph depends on the wave vector `k`. If the count is not the same for all `k`, a level
  lies exactly at `E`: the crystal is a metal. An odd number of electrons per cell always gives a metal. -/
set_option linter.unusedSectionVars false
open Matrix Module MeasureTheory
namespace VIF
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ## Energy -/

lemma integrable_step (d c μ : ℝ) : IntegrableOn (fun E => if d < E then (1 : ℝ) else 0) (Set.Ioc c μ) := by
  have : (fun E => if d < E then (1 : ℝ) else 0) = (Set.Ioi d).indicator fun _ => 1 := by
    ext E; simp [Set.indicator]
  rw [this]
  exact (integrableOn_const (by simp)).indicator measurableSet_Ioi

lemma count_steps {H S C : Matrix n n ℝ} {ε : n → ℝ} (hC : IsUnit C) (hS : Cᵀ * S * C = 1)
    (hH : Cᵀ * H * C = diagonal ε) (E : ℝ) :
    (negIdx (H - E • S) : ℝ) = ∑ i, if ε i < E then (1 : ℝ) else 0 := by
  have h := LPI_counts_levels H S C ε E hC hS hH
  simp only [LPI, Prod.mk.injEq] at h
  rw [h.1, Fintype.card_subtype, Finset.card_filter]; push_cast; rfl

/-- **Area law.** The energy that the electrons gain by filling all levels up to `μ` is the area under the
count between the bottom `c` of the spectrum and `μ`. -/
theorem area_law {H S C : Matrix n n ℝ} {ε : n → ℝ} (hC : IsUnit C) (hS : Cᵀ * S * C = 1)
    (hH : Cᵀ * H * C = diagonal ε) {c μ : ℝ} (hc : ∀ i, c ≤ ε i) :
    ∑ i, max (μ - ε i) 0 = ∫ E in Set.Ioc c μ, (negIdx (H - E • S) : ℝ) := by
  simp only [count_steps hC hS hH]
  rw [integral_finsetSum _ fun i _ => integrable_step (ε i) c μ]
  exact Finset.sum_congr rfl fun i _ => (layer _ _ _ (hc i)).symm

/-- A molecule whose count is nowhere smaller is at least as stable. -/
theorem more_count_more_stable {H S C H' S' C' : Matrix n n ℝ} {ε ε' : n → ℝ} (hC : IsUnit C)
    (hS : Cᵀ * S * C = 1) (hH : Cᵀ * H * C = diagonal ε) (hC' : IsUnit C') (hS' : C'ᵀ * S' * C' = 1)
    (hH' : C'ᵀ * H' * C' = diagonal ε') (μ : ℝ)
    (h : ∀ E ≤ μ, negIdx (H - E • S) ≤ negIdx (H' - E • S')) :
    ∑ i, max (μ - ε i) 0 ≤ ∑ i, max (μ - ε' i) 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (∀ i, c ≤ ε i) ∧ ∀ i, c ≤ ε' i := by
    obtain ⟨a, ha⟩ := (Set.finite_range ε).bddBelow
    obtain ⟨b, hb⟩ := (Set.finite_range ε').bddBelow
    exact ⟨min a b, fun i => (min_le_left _ _).trans (ha ⟨i, rfl⟩), fun i => (min_le_right _ _).trans (hb ⟨i, rfl⟩)⟩
  rw [area_law hC hS hH hc.1, area_law hC' hS' hH' hc.2]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun E hE => by exact_mod_cast h E hE.2
  · simp only [count_steps hC hS hH]
    exact integrable_finsetSum _ fun i _ => integrable_step (ε i) c μ
  · simp only [count_steps hC' hS' hH']
    exact integrable_finsetSum _ fun i _ => integrable_step (ε' i) c μ

/-! ## Crystals -/

/-- A graph with phases written as a real graph of twice the size. Every level occurs twice, once for each
direction of the spin, so the count is the number of electrons. -/
noncomputable def realify (M : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

lemma realify_mul (A B : Matrix n n ℂ) : realify (A * B) = realify A * realify B := by
  unfold realify; rw [fromBlocks_multiply]
  congr 1 <;> ext i j <;>
    simp only [map_apply, mul_apply, Matrix.add_apply, Matrix.neg_apply, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun k _ => by ring
lemma realify_star (A : Matrix n n ℂ) : realify Aᴴ = (realify A)ᵀ := by
  unfold realify; rw [fromBlocks_transpose]
  congr 1 <;> (ext; simp)
lemma realify_diagonal (d : n → ℝ) : realify (diagonal fun i => (d i : ℂ)) = diagonal (Sum.elim d d) := by
  unfold realify
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]
lemma realify_one : realify (1 : Matrix n n ℂ) = 1 := by
  have := realify_diagonal (n := n) fun _ => 1
  rw [show (diagonal fun _ : n => ((1 : ℝ) : ℂ)) = 1 by simp] at this
  rw [this, ← diagonal_one]; congr 1; ext (i | i) <;> rfl
lemma realify_symm {M : Matrix n n ℂ} (h : M.IsHermitian) : (realify M).IsSymm := by
  unfold Matrix.IsSymm; rw [← realify_star, h.eq]

/-- the count of the doubled graph -/
theorem LPI_realify {M : Matrix n n ℂ} (h : M.IsHermitian) : LPI (realify M) =
    (2 * Fintype.card {i // h.eigenvalues i < 0}, 2 * Fintype.card {i // h.eigenvalues i = 0},
      2 * Fintype.card {i // 0 < h.eigenvalues i}) := by
  set U : Matrix n n ℂ := (h.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.1 h.eigenvectorUnitary.2); rwa [star_eq_conjTranspose] at this
  have h2 : Uᴴ * M * U = diagonal fun i => (h.eigenvalues i : ℂ) := by
    have := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, hU, Function.comp_def] using this
  have h3 : (realify U)ᵀ * realify M * realify U = diagonal (Sum.elim h.eigenvalues h.eigenvalues) := by
    rw [← realify_star, ← realify_mul, ← realify_mul, h2, realify_diagonal]
  have hu : IsUnit (realify U) := isUnit_of_orth (by rw [← realify_star, ← realify_mul, h1, realify_one])
  have dbl : ∀ p : ℝ → Prop, ∀ [DecidablePred p], Fintype.card {i : n ⊕ n // p (Sum.elim h.eigenvalues h.eigenvalues i)}
      = 2 * Fintype.card {i // p (h.eigenvalues i)} := fun p _ => by
    rw [Fintype.card_congr (Equiv.subtypeSum (p := fun i => p (Sum.elim h.eigenvalues h.eigenvalues i))), Fintype.card_sum, two_mul]
    rfl
  rw [← LPI_congr _ _ hu, h3]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal]
  rw [dbl (· < 0), dbl (· = 0), dbl (0 < ·)]

lemma continuous_realify : Continuous (realify : Matrix n n ℂ → _) := by
  unfold realify
  refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_
  · exact continuous_id.matrix_map Complex.continuous_re
  · exact (continuous_id.matrix_map Complex.continuous_im).neg
  · exact continuous_id.matrix_map Complex.continuous_im
  · exact continuous_id.matrix_map Complex.continuous_re

/-- **Metal.** `G k` is the graph `H(k) - E·S(k)` of a crystal. If the count differs at two wave vectors, a
level lies exactly at `E` for some wave vector. -/
theorem metal_of_count {K : Type*} [TopologicalSpace K] [PreconnectedSpace K] {G : K → Matrix n n ℂ}
    (hG : Continuous G) (hh : ∀ k, (G k).IsHermitian) {k k' : K}
    (h : negIdx (realify (G k)) ≠ negIdx (realify (G k'))) : ∃ k, (G k).det = 0 := by
  by_contra hne
  push Not at hne
  have h0 : ∀ k, zeroIdx (realify (G k)) = 0 := fun k => by
    have := LPI_realify (hh k)
    simp only [LPI, Prod.mk.injEq] at this
    rw [this.2.1, mul_eq_zero]; right
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun i => hne k ?_⟩
    rw [(hh k).det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i.1) (by simp [i.2])
  have := one_law_family (continuous_realify.comp hG) (fun k => realify_symm (hh k)) h0 k k'
  simp only [LPI, Prod.mk.injEq, Function.comp] at this
  exact h this.1

/-- **An odd number of electrons per cell makes a metal** (as long as the two spin directions see the same
graph and the electrons do not order). The number of electrons per cell is the average of the count over all
wave vectors. -/
theorem odd_cell_is_metal {K : Type*} [TopologicalSpace K] [PreconnectedSpace K] [MeasurableSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {G : K → Matrix n n ℂ} (hG : Continuous G)
    (hh : ∀ k, (G k).IsHermitian) {N : ℕ} (hN : Odd N)
    (h : ∫ k, (negIdx (realify (G k)) : ℝ) ∂μ = N) : ∃ k, (G k).det = 0 := by
  by_contra hne
  have hK : Nonempty K := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h0, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨k₀⟩ := hK
  have hc : ∀ k, negIdx (realify (G k)) = negIdx (realify (G k₀)) := fun k => by
    by_contra hd; exact hne (metal_of_count hG hh hd)
  simp only [hc] at h
  rw [integral_const, probReal_univ, one_smul] at h
  have h1 : negIdx (realify (G k₀)) = N := by exact_mod_cast h
  have h2 := LPI_realify (hh k₀)
  simp only [LPI, Prod.mk.injEq] at h2
  rw [h2.1] at h1
  rw [← h1] at hN
  exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hN
end VIF
