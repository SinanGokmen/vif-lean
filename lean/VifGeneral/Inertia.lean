import Mathlib
/-! Inertia of real symmetric matrices, defined through subspaces, and Sylvester's law. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Quadratic form (energy expectation) of a VIF graph `M`. -/
def q (M : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

def NegOn (M : Matrix n n ℝ) (W : Submodule ℝ (n → ℝ)) : Prop := ∀ x ∈ W, x ≠ 0 → q M x < 0

/-- Negative index: the largest dimension on which the form is negative definite. -/
noncomputable def negIdx (M : Matrix n n ℝ) : ℕ :=
  sSup {k | ∃ W : Submodule ℝ (n → ℝ), finrank ℝ W = k ∧ NegOn M W}

lemma bdd (M : Matrix n n ℝ) :
    BddAbove {k | ∃ W : Submodule ℝ (n → ℝ), finrank ℝ W = k ∧ NegOn M W} := by
  refine ⟨Fintype.card n, ?_⟩
  rintro k ⟨W, rfl, -⟩
  simpa using Submodule.finrank_le W

lemma exists_negIdx (M : Matrix n n ℝ) :
    ∃ W : Submodule ℝ (n → ℝ), finrank ℝ W = negIdx M ∧ NegOn M W := by
  have h := Nat.sSup_mem (s := {k | ∃ W : Submodule ℝ (n → ℝ), finrank ℝ W = k ∧ NegOn M W})
    ⟨0, ⊥, by simp, by intro x hx h0; exact absurd ((Submodule.mem_bot ℝ).1 hx) h0⟩ (bdd M)
  exact h

section maps
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma le_negIdx (M : Matrix n n ℝ) (f : V →ₗ[ℝ] (n → ℝ))
    (hf : ∀ v, v ≠ 0 → q M (f v) < 0) : finrank ℝ V ≤ negIdx M := by
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have := hf v h
    simp [hv, q] at this
  refine le_csSup (bdd M) ⟨LinearMap.range f, LinearMap.finrank_range_of_inj inj, ?_⟩
  rintro _ ⟨v, rfl⟩ h
  exact hf v (by rintro rfl; simp at h)

lemma negIdx_add_le (M : Matrix n n ℝ) (f : V →ₗ[ℝ] (n → ℝ)) (inj : Function.Injective f)
    (hf : ∀ v, 0 ≤ q M (f v)) : negIdx M + finrank ℝ V ≤ Fintype.card n := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx M
  have hd : Disjoint W (LinearMap.range f) := by
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨v, rfl⟩
    by_contra h
    exact absurd (hneg _ hx h) (not_lt.2 (hf v))
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [hW, LinearMap.finrank_range_of_inj inj] at this
  simpa using this
end maps

lemma q_congr (M : Matrix n n ℝ) (P : Matrix n m ℝ) (x : m → ℝ) :
    q (Pᵀ * M * P) x = q M (P *ᵥ x) := by
  unfold q
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma negIdx_congr_le (M : Matrix n n ℝ) (P : Matrix n n ℝ) (_hP : IsUnit P) :
    negIdx (Pᵀ * M * P) ≤ negIdx M := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx (Pᵀ * M * P)
  rw [← hW]
  refine le_negIdx M (P.mulVecLin.comp W.subtype) ?_
  intro v hv
  have := hneg v v.2 (by simpa using hv)
  rw [q_congr] at this
  simpa using this

/-- **Sylvester's law of inertia** for the negative index. -/
theorem negIdx_congr (M : Matrix n n ℝ) (P : Matrix n n ℝ) (hP : IsUnit P) :
    negIdx (Pᵀ * M * P) = negIdx M := by
  refine le_antisymm (negIdx_congr_le M P hP) ?_
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h := negIdx_congr_le (Pᵀ * M * P) P⁻¹ ((Matrix.isUnit_nonsing_inv_iff).2 hP)
  have e : (P⁻¹)ᵀ * (Pᵀ * M * P) * P⁻¹ = M := by
    have h1 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hd, transpose_one]
    calc (P⁻¹)ᵀ * (Pᵀ * M * P) * P⁻¹ = ((P⁻¹)ᵀ * Pᵀ) * M * (P * P⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, mul_nonsing_inv _ hd]; simp
  rwa [e] at h

/-- Number of antibonding (positive) and nonbonding (zero) levels. -/
noncomputable def posIdx (M : Matrix n n ℝ) : ℕ := negIdx (-M)
noncomputable def zeroIdx (M : Matrix n n ℝ) : ℕ := Fintype.card n - M.rank

theorem posIdx_congr (M P : Matrix n n ℝ) (hP : IsUnit P) :
    posIdx (Pᵀ * M * P) = posIdx M := by
  unfold posIdx
  rw [← negIdx_congr (-M) P hP]; simp

theorem zeroIdx_congr (M P : Matrix n n ℝ) (hP : IsUnit P) :
    zeroIdx (Pᵀ * M * P) = zeroIdx M := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  unfold zeroIdx
  rw [rank_mul_eq_left_of_isUnit_det _ _ hd,
    rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]

lemma q_diagonal (d x : n → ℝ) : q (diagonal d) x = ∑ i, d i * x i ^ 2 := by
  unfold q dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]; ring

/-- extension by zero from a subtype -/
def ext0 (p : n → Prop) [DecidablePred p] : ({i // p i} → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun v i := if h : p i then v ⟨i, h⟩ else 0
  map_add' v w := by ext i; by_cases h : p i <;> simp [h]
  map_smul' c v := by ext i; by_cases h : p i <;> simp [h]

lemma ext0_inj (p : n → Prop) [DecidablePred p] : Function.Injective (ext0 p) := by
  intro v w h; ext ⟨i, hi⟩
  have := congrFun h i
  simpa [ext0, hi] using this

theorem negIdx_diagonal (d : n → ℝ) :
    negIdx (diagonal d) = Fintype.card {i // d i < 0} := by
  apply le_antisymm
  · have h := negIdx_add_le (diagonal d) (ext0 fun i => ¬ d i < 0) (ext0_inj _) (by
      intro v; rw [q_diagonal]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases h : d i < 0
      · simp [ext0, not_le.2 h]
      · exact mul_nonneg (not_lt.1 h) (sq_nonneg _))
    have h2 := Fintype.card_subtype_compl (fun i => d i < 0)
    have h3 := Fintype.card_subtype_le (fun i => d i < 0)
    simp only [finrank_fintype_fun_eq_card] at h
    omega
  · have h := le_negIdx (diagonal d) (ext0 fun i => d i < 0) (by
      intro v hv; rw [q_diagonal]
      obtain ⟨⟨i, hi⟩, hvi⟩ := Function.ne_iff.1 hv
      refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases h : d j < 0
        · exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
        · simp [ext0, h]
      · have : (ext0 (fun i => d i < 0) v) i ≠ 0 := by simpa [ext0, hi] using hvi
        exact mul_neg_of_neg_of_pos hi (by positivity))
    simpa using h

theorem posIdx_diagonal (d : n → ℝ) :
    posIdx (diagonal d) = Fintype.card {i // 0 < d i} := by
  unfold posIdx
  rw [diagonal_neg, negIdx_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

theorem zeroIdx_diagonal (d : n → ℝ) :
    zeroIdx (diagonal d) = Fintype.card {i // d i = 0} := by
  unfold zeroIdx
  rw [rank_diagonal]
  have h2 := Fintype.card_subtype_compl (fun i => d i = 0)
  have h3 := Fintype.card_subtype_le (fun i => d i = 0)
  simp only [ne_eq] at *
  omega
end VIF
