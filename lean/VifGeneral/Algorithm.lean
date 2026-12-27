import VifGeneral.Metal
/-! The pictorial reduction algorithm: two moves, sound and complete for every graph. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF

/-- `Red n M t`: the graph `M` on the vertices `n` reduces to the level pattern `t`. -/
inductive Red : (n : Type) → [Fintype n] → [DecidableEq n] → Matrix n n ℝ → ℕ × ℕ × ℕ → Prop
  /-- no lines left: every vertex is a nonbonding orbital -/
  | dots (n : Type) [Fintype n] [DecidableEq n] : Red n 0 (0, Fintype.card n, 0)
  /-- remove a vertex carrying a loop -/
  | loop (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (i : n) (t : ℕ × ℕ × ℕ)
      (h : M i i ≠ 0)
      (r : Red {j // j ≠ i} (of fun x y => M x y - M x i * M i y / M i i) t) :
      Red n M (t + if M i i < 0 then (1, 0, 0) else (0, 0, 1))
  /-- remove a line whose two ends carry no loop -/
  | edge (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (i j : n) (t : ℕ × ℕ × ℕ)
      (hij : i ≠ j) (hi : M i i = 0) (hj : M j j = 0) (h : M i j ≠ 0)
      (r : Red {k // k ≠ i ∧ k ≠ j}
        (of fun x y => M x y - (M x i * M j y + M x j * M i y) / M i j) t) :
      Red n M (t + (1, 0, 1))

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma negIdx_reindex_le (M : Matrix n n ℝ) (e : m ≃ n) : negIdx (M.submatrix e e) ≤ negIdx M := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx (M.submatrix e e)
  rw [← hW]
  refine le_negIdx M ((LinearMap.funLeft ℝ ℝ e.symm).comp W.subtype) fun v hv => ?_
  have := hneg v v.2 (by simpa using hv)
  convert this using 1
  unfold q
  rw [submatrix_mulVec_equiv]
  change ((v : m → ℝ) ∘ e.symm) ⬝ᵥ (M *ᵥ ((v : m → ℝ) ∘ e.symm)) = _
  rw [comp_equiv_symm_dotProduct]

lemma negIdx_reindex (M : Matrix n n ℝ) (e : m ≃ n) : negIdx (M.submatrix e e) = negIdx M := by
  refine le_antisymm (negIdx_reindex_le M e) ?_
  have := negIdx_reindex_le (M.submatrix e e) e.symm
  simpa using this

lemma LPI_reindex (M : Matrix n n ℝ) (e : m ≃ n) : LPI (M.submatrix e e) = LPI M := by
  have h := negIdx_reindex (-M) e
  simp only [LPI, posIdx, zeroIdx, negIdx_reindex, rank_submatrix, Fintype.card_congr e]
  rw [← h]; rfl

lemma LPI_zero : LPI (0 : Matrix n n ℝ) = (0, Fintype.card n, 0) := by
  have h : negIdx (0 : Matrix n n ℝ) = 0 := negIdx_eq_zero fun x => by simp [q]
  simp [LPI, posIdx, zeroIdx, h]

lemma LPI_loop (a : ℝ) (ha : a ≠ 0) :
    LPI (diagonal fun _ : Unit => a) = if a < 0 then (1, 0, 0) else (0, 0, 1) := by
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal]
  rcases lt_or_gt_of_ne ha with h | h
  · simp [h, ha, not_lt.2 h.le]
  · simp [h, ha, not_lt.2 h.le]

lemma LPI_edge (b : ℝ) (hb : b ≠ 0) : LPI !![0, b; b, 0] = (1, 0, 1) := by
  have hP : IsUnit !![(1:ℝ), 1; 1, -1] := by
    rw [Matrix.isUnit_iff_isUnit_det, det_fin_two_of]; norm_num
  have key : !![(1:ℝ), 1; 1, -1]ᵀ * !![0, b; b, 0] * !![(1:ℝ), 1; 1, -1]
      = diagonal ![2 * b, -(2 * b)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← LPI_congr _ _ hP, key]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_two]
  rcases lt_or_gt_of_ne hb with h | h
  · have h1 : 2 * b < 0 := by linarith
    have h2 : ¬ 0 < 2 * b := by linarith
    simp [h1, h2, hb, h, not_lt.2 h.le]
  · have h1 : ¬ 2 * b < 0 := by linarith
    have h2 : 0 < 2 * b := by linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, neg_neg_iff_pos, neg_pos,
      neg_eq_zero, h2.ne']
    simp

lemma symm_app {M : Matrix n n ℝ} (h : M.IsSymm) (i j : n) : M i j = M j i := h.apply j i

/-- **Soundness**: whatever order of moves is used, the result is the true level pattern. -/
theorem Red.sound {n : Type} [i1 : Fintype n] [i2 : DecidableEq n] {M : Matrix n n ℝ}
    {t : ℕ × ℕ × ℕ} (r : Red n M t) : M.IsSymm → LPI M = t := by
  induction r with
  | dots n => intro _; exact LPI_zero
  | loop n M i t h r ih =>
    intro hM
    let f : {j // j ≠ i} ⊕ Unit → n := Sum.elim Subtype.val fun _ => i
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) hab
        · simpa [f] using hab
        · exact absurd (by simpa [f] using hab) ha
        · exact absurd (by simpa [f] using hab.symm) hb
        · rfl
      · intro a; by_cases ha : a = i
        · exact ⟨Sum.inr (), ha.symm⟩
        · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
    let e := Equiv.ofBijective f hf
    let A : Matrix {j // j ≠ i} {j // j ≠ i} ℝ := of fun x y => M x y
    let B : Matrix {j // j ≠ i} Unit ℝ := of fun x _ => M x i
    have hs : M.submatrix e e = fromBlocks A B Bᵀ (diagonal fun _ => M i i) := by
      ext (x | x) (y | y)
      · rfl
      · rfl
      · exact symm_app hM _ _
      · simp [e, f, diagonal]
    have hA : A.IsSymm := by ext x y; exact symm_app hM _ _
    have hu : IsUnit (diagonal fun _ : Unit => M i i) := by
      rw [Matrix.isUnit_iff_isUnit_det]; simpa using h
    have hi : (diagonal fun _ : Unit => M i i)⁻¹ = diagonal fun _ => (M i i)⁻¹ := by
      apply inv_eq_left_inv; rw [diagonal_mul_diagonal, ← diagonal_one]; simp [h]
    have hS : A - B * (diagonal fun _ : Unit => M i i)⁻¹ * Bᵀ
        = of fun (x y : {j // j ≠ i}) => M x y - M x i * M i y / M i i := by
      ext x y
      rw [hi, Matrix.sub_apply, mul_apply]
      simp only [mul_diagonal, Finset.univ_unique, Finset.sum_singleton, transpose_apply, A, B,
        of_apply]
      rw [symm_app hM i y]; ring
    rw [← LPI_reindex M e, hs, LPI_eliminate A B _ hA (diagonal_transpose _) hu, hS, LPI_loop _ h,
      ih (by ext x y; simp only [transpose_apply, of_apply]
             rw [symm_app hM y x, symm_app hM y i, symm_app hM i x]; ring)]
  | edge n M i j t hij hi hj h r ih =>
    intro hM
    let f : {k // k ≠ i ∧ k ≠ j} ⊕ Fin 2 → n := Sum.elim Subtype.val ![i, j]
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) hab
        · simpa [f] using hab
        · fin_cases b
          · exact absurd (by simpa [f] using hab) ha.1
          · exact absurd (by simpa [f] using hab) ha.2
        · fin_cases a
          · exact absurd (by simpa [f] using hab.symm) hb.1
          · exact absurd (by simpa [f] using hab.symm) hb.2
        · fin_cases a <;> fin_cases b <;> simp_all [f]
      · intro a; by_cases ha : a = i
        · exact ⟨Sum.inr 0, by simp [f, ha]⟩
        · by_cases hb : a = j
          · exact ⟨Sum.inr 1, by simp [f, hb]⟩
          · exact ⟨Sum.inl ⟨a, ha, hb⟩, rfl⟩
    let e := Equiv.ofBijective f hf
    let A : Matrix {k // k ≠ i ∧ k ≠ j} {k // k ≠ i ∧ k ≠ j} ℝ := of fun x y => M x y
    let B : Matrix {k // k ≠ i ∧ k ≠ j} (Fin 2) ℝ := of fun x k => M x (![i, j] k)
    have hs : M.submatrix e e = fromBlocks A B Bᵀ !![0, M i j; M i j, 0] := by
      ext (x | x) (y | y)
      · rfl
      · rfl
      · exact symm_app hM _ _
      · fin_cases x <;> fin_cases y <;> simp [e, f, hi, hj, symm_app hM j i]
    have hA : A.IsSymm := by ext x y; exact symm_app hM _ _
    have hD : (!![0, M i j; M i j, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    have hu : IsUnit (!![0, M i j; M i j, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_fin_two_of]; simpa using h
    have hinv : (!![0, M i j; M i j, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        = !![0, (M i j)⁻¹; (M i j)⁻¹, 0] := by
      apply inv_eq_left_inv
      ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
    have hS : A - B * (!![0, M i j; M i j, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * Bᵀ
        = of fun (x y : {k // k ≠ i ∧ k ≠ j}) =>
          M x y - (M x i * M j y + M x j * M i y) / M i j := by
      ext x y
      rw [hinv, Matrix.sub_apply]
      simp only [mul_apply, Fin.sum_univ_two, transpose_apply, A, B, of_apply]
      simp
      rw [symm_app hM i y, symm_app hM j y]; ring
    rw [← LPI_reindex M e, hs, LPI_eliminate A B _ hA hD hu, hS, LPI_edge _ h,
      ih (by ext x y; simp only [transpose_apply, of_apply]
             rw [symm_app hM y x, symm_app hM y i, symm_app hM y j, symm_app hM i x,
               symm_app hM j x]; ring)]

/-- **Completeness**: every molecule can be reduced to dots with the two moves. -/
theorem Red.complete (N : ℕ) : ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℝ),
    Fintype.card n = N → M.IsSymm → ∃ t, Red n M t := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro n _ _ M hN hM
    by_cases h1 : ∃ i, M i i ≠ 0
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨t, ht⟩ := IH _ (by rw [← hN]; exact Fintype.card_subtype_lt (x := i) (by simp))
        {j // j ≠ i} (of fun x y => M x y - M x i * M i y / M i i) rfl
        (by ext x y; simp only [transpose_apply, of_apply]
            rw [symm_app hM y x, symm_app hM y i, symm_app hM i x]; ring)
      exact ⟨_, Red.loop n M i t hi ht⟩
    · push Not at h1
      by_cases h2 : ∃ i j, M i j ≠ 0
      · obtain ⟨i, j, hij⟩ := h2
        have hne : i ≠ j := by rintro rfl; exact hij (h1 i)
        obtain ⟨t, ht⟩ := IH _ (by rw [← hN]; exact Fintype.card_subtype_lt (x := i) (by simp))
          {k // k ≠ i ∧ k ≠ j} (of fun x y => M x y - (M x i * M j y + M x j * M i y) / M i j) rfl
          (by ext x y; simp only [transpose_apply, of_apply]
              rw [symm_app hM y x, symm_app hM y i, symm_app hM y j, symm_app hM i x,
                symm_app hM j x]; ring)
        exact ⟨_, Red.edge n M i j t hne (h1 i) (h1 j) hij ht⟩
      · push Not at h2
        have : M = 0 := by ext i j; exact h2 i j
        subst this
        exact ⟨_, Red.dots n⟩

/-- **Algorithm theorem.** The reduction always finishes, its answer does not depend on the
order of moves, and it equals the number of orbitals below / at / above `E`. -/
theorem algorithm_correct (H S : Matrix n n ℝ) (E : ℝ) (hH : H.IsSymm) (hS : S.PosDef) :
    ∃ ε : n → ℝ, (∃ t, Red n (H - E • S) t) ∧ ∀ t, Red n (H - E • S) t →
      t = (Fintype.card {i // ε i < E}, Fintype.card {i // ε i = E}, Fintype.card {i // E < ε i}) := by
  obtain ⟨C, ε, hC, h1, h2⟩ := exists_levels H S hH hS
  have hM : (H - E • S).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_sub, transpose_smul, hH.eq, (symm_of_posDef hS).eq]
  refine ⟨ε, Red.complete _ n _ rfl hM, fun t ht => ?_⟩
  rw [← ht.sound hM, LPI_counts_levels H S C ε E hC h1 h2]
end VIF
