import VifGeneral.Pi
/-! Donor push against acceptor pull on the d shell. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {d h : Type*} [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]

/-- Raising the form can only remove levels from below. -/
theorem negIdx_mono (M M' : Matrix n n ℝ) (hle : ∀ x, q M x ≤ q M' x) : negIdx M' ≤ negIdx M := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx M'
  rw [← hW]
  exact le_negIdx M W.subtype fun v hv =>
    lt_of_le_of_lt (hle _) (hneg v v.2 (by simpa using hv))

/-- Shift of the d shell at energy `E` caused by ligand levels `e` with couplings `C`. -/
noncomputable def dShift (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) : Matrix d d ℝ :=
  of fun i j => ∑ k, C i k * C j k / (E - e k)

/-- Counting for a d shell at `E` with arbitrary ligand levels, donors and acceptors together. -/
theorem competition_count (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (hE : ∀ k, e k ≠ E) :
    LPI (fromBlocks 0 C Cᵀ (diagonal fun k => e k - E))
      = LPI (dShift C e E) + LPI (diagonal fun k => e k - E) := by
  have hne : ∀ k, e k - E ≠ 0 := fun k => sub_ne_zero.2 (hE k)
  have hu : IsUnit (diagonal fun k => e k - E) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ => hne k
  have hi : (diagonal fun k => e k - E)⁻¹ = diagonal fun k => (e k - E)⁻¹ := by
    apply inv_eq_left_inv; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (hne k)
  rw [effective_d C _ (diagonal_transpose _) hu, hi]
  congr 2
  ext i j
  rw [Matrix.neg_apply, mul_apply, ← Finset.sum_neg_distrib]
  simp only [mul_diagonal, transpose_apply, dShift, of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : E - e k = -(e k - E) := by ring
  rw [h1, div_neg, div_eq_mul_inv]; ring

/-- donor push: ligand levels below `E` -/
noncomputable def push (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) : ℝ :=
  ∑ k, if e k < E then (Cᵀ *ᵥ x) k ^ 2 / (E - e k) else 0
/-- acceptor pull: ligand levels above `E` -/
noncomputable def pull (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) : ℝ :=
  ∑ k, if E < e k then (Cᵀ *ᵥ x) k ^ 2 / (e k - E) else 0

lemma q_dShift (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) :
    q (dShift C e E) x = ∑ k, (Cᵀ *ᵥ x) k ^ 2 / (E - e k) := by
  have : dShift C e E = (Cᵀ)ᵀ * diagonal (fun k => (E - e k)⁻¹) * Cᵀ := by
    ext i j
    rw [mul_apply]
    simp only [mul_diagonal, transpose_apply, dShift, of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv]; ring
  rw [this, q_congr, q_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv]; ring

/-- **Push–pull theorem**: the shift is exactly donor push minus acceptor pull. -/
theorem push_pull (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) :
    q (dShift C e E) x = push C e E x - pull C e E x := by
  rw [q_dShift, push, pull, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (e k) E with h1 | h1 | h1
  · simp [h1, not_lt.2 h1.le]
  · simp [h1]
  · have : E - e k = -(e k - E) := by ring
    rw [if_neg (not_lt.2 h1.le), if_pos h1, this, div_neg, zero_sub]

lemma push_nonneg (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) : 0 ≤ push C e E x := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h1
  · exact div_nonneg (sq_nonneg _) (sub_pos.2 h1).le
  · exact le_rfl
lemma pull_nonneg (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ) (x : d → ℝ) : 0 ≤ pull C e E x := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h1
  · exact div_nonneg (sq_nonneg _) (sub_pos.2 h1).le
  · exact le_rfl

/-- If pull beats push in every direction, the whole d shell ends below `E`. -/
theorem all_below (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ)
    (hx : ∀ x, x ≠ 0 → push C e E x < pull C e E x) : negIdx (dShift C e E) = Fintype.card d := by
  apply le_antisymm
  · obtain ⟨W, hW, -⟩ := exists_negIdx (dShift C e E)
    rw [← hW]; simpa using Submodule.finrank_le W
  · have := le_negIdx (dShift C e E) (LinearMap.id : (d → ℝ) →ₗ[ℝ] _) (fun v hv => by
      have := hx v hv
      rw [LinearMap.id_apply, push_pull]; linarith)
    simpa using this

/-- If push is at least pull in every direction, no d orbital ends below `E`. -/
theorem none_below (C : Matrix d h ℝ) (e : h → ℝ) (E : ℝ)
    (hx : ∀ x, pull C e E x ≤ push C e E x) : negIdx (dShift C e E) = 0 :=
  negIdx_eq_zero fun x => by rw [push_pull]; linarith [hx x]

/-- **Symmetric shell** (e.g. t₂g in an octahedron): the shift is one number `δ`, and its sign
decides the fate of all orbitals of the shell together. -/
theorem shell_sign (δ : ℝ) :
    LPI (δ • (1 : Matrix d d ℝ)) = if δ < 0 then (Fintype.card d, 0, 0)
      else if δ = 0 then (0, Fintype.card d, 0) else (0, 0, Fintype.card d) := by
  have : δ • (1 : Matrix d d ℝ) = diagonal fun _ => δ := by
    ext i j; by_cases h1 : i = j <;> simp [h1]
  rw [this]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal]
  rcases lt_trichotomy δ 0 with h1 | h1 | h1
  · simp [h1, h1.ne, not_lt.2 h1.le]
  · simp [h1]
  · simp [h1, h1.ne', not_lt.2 h1.le]

/-- **Secular equation**: `E` is a level of one d orbital (bare energy `a`) coupled to ligands
exactly when `E` equals `a` plus push minus pull at `E` itself. -/
theorem secular (a : ℝ) (c e : h → ℝ) (E : ℝ) (hE : ∀ k, e k ≠ E) :
    (∃ (x : ℝ) (y : h → ℝ), (x ≠ 0 ∨ y ≠ 0) ∧ a * x + ∑ k, c k * y k = E * x ∧
      ∀ k, c k * x + e k * y k = E * y k) ↔ E = a + ∑ k, c k ^ 2 / (E - e k) := by
  have hne : ∀ k, E - e k ≠ 0 := fun k => sub_ne_zero.2 (hE k).symm
  constructor
  · rintro ⟨x, y, h0, h1, h2⟩
    have hy : ∀ k, y k = c k * x / (E - e k) := fun k => by
      rw [eq_div_iff (hne k)]; linarith [h2 k]
    have hx : x ≠ 0 := by
      rintro rfl
      rcases h0 with h0 | h0
      · exact h0 rfl
      · exact h0 (funext fun k => by simp [hy k])
    have : ∑ k, c k * y k = (∑ k, c k ^ 2 / (E - e k)) * x := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy k]; ring
    rw [this, ← add_mul] at h1
    exact (mul_right_cancel₀ hx h1).symm
  · intro h1
    refine ⟨1, fun k => c k / (E - e k), Or.inl one_ne_zero, ?_, fun k => ?_⟩
    · have : ∑ k, c k * (c k / (E - e k)) = ∑ k, c k ^ 2 / (E - e k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this]; linarith
    · have := hne k; field_simp; ring
end VIF
