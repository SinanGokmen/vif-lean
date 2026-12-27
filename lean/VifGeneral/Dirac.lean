import VifGeneral.RingBound
/-! # Relativity: every orbital has a shadow
Atomic units; energies are measured from the rest energy of the electron and `g = 2c²`.
A Dirac problem in a basis is a graph with two kinds of dots: `n`, the orbitals (large component), and
`s`, their shadows (small component). Shadow levels start at `-g`, far below all chemistry. Removing the
shadows first leaves an ordinary VIF graph of the orbitals, in which the electron has become heavier by
the depth of the potential divided by `2c²`. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF

/-- Matrices of a one-electron Dirac problem in a basis. -/
structure Dirac (n s : Type) where
  /-- potential between orbitals -/
  V : Matrix n n ℝ
  /-- overlap of orbitals -/
  S : Matrix n n ℝ
  /-- kinetic line from an orbital to a shadow -/
  P : Matrix n s ℝ
  /-- potential between shadows -/
  Vs : Matrix s s ℝ
  /-- overlap of shadows -/
  M : Matrix s s ℝ
  symV : V.IsSymm
  symS : S.IsSymm
  symVs : Vs.IsSymm
  symM : M.IsSymm

section forms
variable {n s : Type} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]

lemma q_add (A B : Matrix n n ℝ) (x : n → ℝ) : q (A + B) x = q A x + q B x := by
  simp [q, add_mulVec, dotProduct_add]
lemma q_sub (A B : Matrix n n ℝ) (x : n → ℝ) : q (A - B) x = q A x - q B x := by
  simp [q, sub_mulVec, dotProduct_sub]
lemma q_smul (r : ℝ) (A : Matrix n n ℝ) (x : n → ℝ) : q (r • A) x = r * q A x := by
  simp [q, smul_mulVec, dotProduct_smul]
lemma q_vec (A : Matrix n n ℝ) (r : ℝ) (x : n → ℝ) : q A (r • x) = r ^ 2 * q A x := by
  simp [q, mulVec_smul, dotProduct_smul, smul_dotProduct]; ring

/-- Every guess `z` for the shadow gives a lower bound. -/
lemma guess_le {Q : Matrix s s ℝ} (h : Q.PosDef) (y z : s → ℝ) :
    2 * (z ⬝ᵥ y) - q Q z ≤ q Q⁻¹ y := by
  have hd := (Matrix.isUnit_iff_isUnit_det Q).1 h.isUnit
  have hs := symm_of_posDef h
  have h1 := q_nonneg h (Q⁻¹ *ᵥ y - z)
  have e1 : Q *ᵥ (Q⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have e2 : (Q⁻¹ *ᵥ y) ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, e1, dotProduct_comm]
  have e3 : (Q⁻¹ *ᵥ y) ⬝ᵥ y = q Q⁻¹ y := by rw [q, dotProduct_comm]
  have : q Q (Q⁻¹ *ᵥ y - z) = q Q⁻¹ y - 2 * (z ⬝ᵥ y) + q Q z := by
    rw [q, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e2, e3]; simp only [q]; ring
  linarith

/-- The best guess is `Q⁻¹ y`. -/
lemma guess_best {Q : Matrix s s ℝ} (h : Q.PosDef) (y : s → ℝ) :
    q Q⁻¹ y = 2 * ((Q⁻¹ *ᵥ y) ⬝ᵥ y) - q Q (Q⁻¹ *ᵥ y) := by
  have hd := (Matrix.isUnit_iff_isUnit_det Q).1 h.isUnit
  have e1 : Q *ᵥ (Q⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have e3 : (Q⁻¹ *ᵥ y) ⬝ᵥ y = q Q⁻¹ y := by rw [q, dotProduct_comm]
  have : q Q (Q⁻¹ *ᵥ y) = (Q⁻¹ *ᵥ y) ⬝ᵥ y := by rw [q, e1]
  rw [this, e3]; ring
end forms

namespace Dirac
variable {n s : Type} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
  (D : Dirac n s) (g E : ℝ)

/-- the graph with its shadows, at energy `E` -/
def graph : Matrix (n ⊕ s) (n ⊕ s) ℝ :=
  fromBlocks (D.V - E • D.S) D.P D.Pᵀ (D.Vs - (g + E) • D.M)

/-- how far `E` lies above the shadows; positive definite when every shadow level is below `E` -/
def gap : Matrix s s ℝ := (g + E) • D.M - D.Vs

/-- the graph that is left on the orbitals when all shadows have been removed -/
noncomputable def left : Matrix n n ℝ := D.V - E • D.S + D.P * (D.gap g E)⁻¹ * D.Pᵀ

/-- **Shadow count.** Each shadow is one filled level far below; the chemistry is in `left`. -/
theorem shadow_count (h : (D.gap g E).PosDef) :
    LPI (D.graph g E) = (Fintype.card s, 0, 0) + LPI (D.left g E) := by
  have e : D.Vs - (g + E) • D.M = -(D.gap g E) := by simp [gap]
  rw [graph, e, effective_metal _ _ _ (D.symV.sub (D.symS.smul E)) h, add_comm, left]

/-- The graph counts the levels of the Dirac equation in this basis: one list `ε` for all `E`. -/
theorem graph_counts_levels (hS : D.S.PosDef) (hM : D.M.PosDef) :
    ∃ ε : n ⊕ s → ℝ, ∀ E, LPI (D.graph g E) = (Fintype.card {i // ε i < E},
      Fintype.card {i // ε i = E}, Fintype.card {i // E < ε i}) := by
  have hN : (fromBlocks D.S 0 0 D.M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        D.symS.eq, D.symM.eq]; simp
    · have e : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
        ext (i | i) <;> rfl
      have h1 := q_nonneg hS fun i => x (Sum.inl i)
      have h2 := q_nonneg hM fun i => x (Sum.inr i)
      have e2 : star x ⬝ᵥ (fromBlocks D.S 0 0 D.M *ᵥ x)
          = q D.S (fun i => x (Sum.inl i)) + q D.M (fun i => x (Sum.inr i)) := by
        conv_lhs => rw [e]
        simp [q, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def]
      rw [e2]
      by_cases h : (fun i => x (Sum.inl i)) = 0
      · have h' : (fun i => x (Sum.inr i)) ≠ 0 := fun h' => hx (by
          rw [e, h, h']; ext (i | i) <;> rfl)
        have := q_pos hM h'; linarith
      · have := q_pos hS h; linarith
  have hH : (fromBlocks D.V D.P D.Pᵀ (D.Vs - g • D.M)).IsSymm := by
    unfold Matrix.IsSymm
    rw [fromBlocks_transpose, D.symV.eq, transpose_transpose, (D.symVs.sub (D.symM.smul g)).eq]
  obtain ⟨C, ε, h1, h2, h3⟩ := exists_levels _ _ hH hN
  refine ⟨ε, fun E => ?_⟩
  rw [← LPI_counts_levels _ _ C ε E h1 h2 h3, graph]
  congr 1
  ext (i | i) (j | j) <;> simp [add_mul]; ring

lemma q_left (x : n → ℝ) :
    q (D.left g E) x = q (D.V - E • D.S) x + q (D.gap g E)⁻¹ (D.Pᵀ *ᵥ x) := by
  have := q_congr (D.gap g E)⁻¹ D.Pᵀ x
  rw [transpose_transpose] at this
  rw [left, q_add, this]

/-- **Sea and sky.** If `E` is above the shadows and below the potential energy of every orbital, all
shadow levels lie below `E` and all electron levels above it: they never mix. -/
theorem sea_and_sky (h : (D.gap g E).PosDef) (hV : ∀ x, x ≠ 0 → 0 < q (D.V - E • D.S) x) :
    LPI (D.graph g E) = (Fintype.card s, 0, Fintype.card n) := by
  have hsym : (D.left g E).IsSymm := by
    unfold Matrix.IsSymm left
    have hi : ((D.gap g E)⁻¹)ᵀ = (D.gap g E)⁻¹ := by
      rw [transpose_nonsing_inv, (symm_of_posDef h).eq]
    simp only [transpose_add, transpose_mul, transpose_transpose, hi, Matrix.mul_assoc]
    rw [(D.symV.sub (D.symS.smul E)).eq]
  have hp : (D.left g E).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym
    · have h1 := D.q_left g E x
      have h2 := q_nonneg h.inv (D.Pᵀ *ᵥ x)
      have h3 := hV x hx
      have : 0 < q (D.left g E) x := by rw [h1]; linarith
      simpa [q] using this
  have h1 := LPI_neg_posDef hp
  simp only [LPI, Prod.mk.injEq] at h1
  have hz : zeroIdx (D.left g E) = 0 := by unfold zeroIdx; rw [rank_of_isUnit _ hp.isUnit]; simp
  rw [D.shadow_count g E h, LPI, negIdx_eq_zero (q_nonneg hp), hz, posIdx, h1.1]
  simp

/-- Ordinary eigenproblem of the electrons alone, linear in `E`, when the shadow of an orbital is taken
to be `X` times the orbital. -/
def trial (X : Matrix s n ℝ) : Matrix n n ℝ :=
  D.V + D.P * X + Xᵀ * D.Pᵀ + Xᵀ * (D.Vs - g • D.M) * X - E • (D.S + Xᵀ * D.M * X)

lemma q_trial (X : Matrix s n ℝ) (x : n → ℝ) : q (D.trial g E X) x =
    q (D.V - E • D.S) x + (2 * ((X *ᵥ x) ⬝ᵥ (D.Pᵀ *ᵥ x)) - q (D.gap g E) (X *ᵥ x)) := by
  have e : D.trial g E X = (D.V - E • D.S) + (D.P * X + Xᵀ * D.Pᵀ - Xᵀ * D.gap g E * X) := by
    simp only [trial, gap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, add_smul, smul_add]
    abel
  have h1 : q (D.P * X) x = (X *ᵥ x) ⬝ᵥ (D.Pᵀ *ᵥ x) := by
    rw [q, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h2 : q (Xᵀ * D.Pᵀ) x = (X *ᵥ x) ⬝ᵥ (D.Pᵀ *ᵥ x) := by
    rw [q, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  rw [e, q_add (D.V - E • D.S), q_sub (D.P * X + Xᵀ * D.Pᵀ), q_add (D.P * X), h1, h2, q_congr]; ring

/-- **Every guess for the shadow is a floor.** For any `X` the electrons-only problem has at least as
many levels below `E` as the Dirac equation: each of its levels lies at or below the Dirac level. -/
theorem trial_floor (h : (D.gap g E).PosDef) (X : Matrix s n ℝ) :
    negIdx (D.left g E) ≤ negIdx (D.trial g E X) := by
  refine negIdx_mono _ _ fun x => ?_
  rw [q_trial, q_left]
  have := guess_le h (D.Pᵀ *ᵥ x) (X *ᵥ x); linarith

/-- The floor is reached by the true shadow. -/
theorem trial_exact (h : (D.gap g E).PosDef) (x : n → ℝ) :
    q (D.trial g E ((D.gap g E)⁻¹ * D.Pᵀ)) x = q (D.left g E) x := by
  rw [q_trial, q_left, guess_best h, ← mulVec_mulVec]
end Dirac
end VIF
