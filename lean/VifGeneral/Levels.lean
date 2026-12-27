import VifGeneral.Inertia
/-! VIF at an arbitrary energy with overlap: the graph `H - E•S` counts orbitals below `E`. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Level pattern indices: (levels below, at, above the reference energy). -/
noncomputable def LPI (M : Matrix n n ℝ) : ℕ × ℕ × ℕ := (negIdx M, zeroIdx M, posIdx M)

theorem LPI_congr (M P : Matrix n n ℝ) (hP : IsUnit P) : LPI (Pᵀ * M * P) = LPI M := by
  simp only [LPI, negIdx_congr M P hP, zeroIdx_congr M P hP, posIdx_congr M P hP]

/-- VIF rule 1, with overlap, at any energy: multiply vertex `i` by `c ≠ 0`. -/
theorem rule_scale (H S : Matrix n n ℝ) (E : ℝ) (i : n) (c : ℝ) (hc : c ≠ 0) :
    LPI ((diagonal (Function.update 1 i c))ᵀ * (H - E • S) * diagonal (Function.update 1 i c))
      = LPI (H - E • S) := by
  apply LPI_congr
  rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  by_cases h : j = i
  · subst h; simpa using hc
  · simp [Function.update_of_ne h]

/-- VIF rule 2, with overlap, at any energy: add `c` times one vertex onto another. -/
theorem rule_add (H S : Matrix n n ℝ) (E : ℝ) (i j : n) (hij : i ≠ j) (c : ℝ) :
    LPI ((transvection i j c)ᵀ * (H - E • S) * transvection i j c) = LPI (H - E • S) := by
  apply LPI_congr
  rw [Matrix.isUnit_iff_isUnit_det, det_transvection_of_ne i j hij]; exact isUnit_one

theorem exists_orth_diag (M : Matrix n n ℝ) (hM : M.IsSymm) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ Uᵀ * M * U = diagonal d := by
  have hA : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℝ), hA.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa [Function.comp_def] using this

lemma isUnit_of_orth {U : Matrix n n ℝ} (h : Uᵀ * U = 1) : IsUnit U :=
  IsUnit.of_mul_eq_one Uᵀ (mul_eq_one_comm.1 h)

/-- Generalised eigenproblem `H C = S C ε` always has a full set of levels. -/
theorem exists_levels (H S : Matrix n n ℝ) (hH : H.IsSymm) (hS : S.PosDef) :
    ∃ (C : Matrix n n ℝ) (ε : n → ℝ), IsUnit C ∧ Cᵀ * S * C = 1 ∧ Cᵀ * H * C = diagonal ε := by
  have hSs : S.IsSymm := by
    have := hS.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨P, s, hP, hs⟩ := exists_orth_diag S hSs
  have spos : ∀ i, 0 < s i := by
    intro i
    have hne : P *ᵥ Pi.single i 1 ≠ 0 := by
      intro h0
      have : Pᵀ *ᵥ (P *ᵥ Pi.single i (1:ℝ)) = Pi.single i 1 := by
        rw [mulVec_mulVec, hP, one_mulVec]
      rw [h0, mulVec_zero] at this
      have := congrFun this i
      simp at this
    have h1 := hS.dotProduct_mulVec_pos hne
    have h2 := q_congr S P (Pi.single i 1)
    rw [hs, q_diagonal] at h2
    simp only [star_trivial] at h1
    have h3 : ∑ j, s j * (Pi.single i (1:ℝ) : n → ℝ) j ^ 2 = s i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
    rw [h3] at h2; rw [h2]; exact h1
  set R : Matrix n n ℝ := diagonal fun i => (Real.sqrt (s i))⁻¹ with hR
  have hRS : Rᵀ * diagonal s * R = 1 := by
    rw [hR, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    have h := Real.mul_self_sqrt (spos i).le
    have h' := (Real.sqrt_pos.2 (spos i)).ne'
    field_simp; nlinarith
  obtain ⟨U, ε, hU, hε⟩ := exists_orth_diag (((P * R)ᵀ) * H * (P * R)) (by
    unfold Matrix.IsSymm
    simp only [transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc])
  have hSC : (P * R * U)ᵀ * S * (P * R * U) = 1 := by
    calc _ = Uᵀ * (Rᵀ * (Pᵀ * S * P) * R) * U := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hs, hRS, Matrix.mul_one, hU]
  refine ⟨P * R * U, ε, IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hSC), hSC, ?_⟩
  rw [← hε]; simp only [transpose_mul, Matrix.mul_assoc]

/-- **Counting theorem.** The LPI of the graph `H - E•S` are the numbers of molecular
orbitals below, at and above `E`. -/
theorem LPI_counts_levels (H S C : Matrix n n ℝ) (ε : n → ℝ) (E : ℝ) (hC : IsUnit C)
    (hS : Cᵀ * S * C = 1) (hH : Cᵀ * H * C = diagonal ε) :
    LPI (H - E • S) = (Fintype.card {i // ε i < E}, Fintype.card {i // ε i = E},
      Fintype.card {i // E < ε i}) := by
  have key : Cᵀ * (H - E • S) * C = diagonal fun i => ε i - E := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hH, Matrix.mul_smul, Matrix.smul_mul, hS]
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [← LPI_congr _ C hC, key]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, sub_neg, sub_eq_zero, sub_pos]
end VIF
