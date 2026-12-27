import VifGeneral.Algorithm
/-! d-electron counting under a realistic hypothesis: only the ligand combinations that the
d shell cannot see have to lie below the d level, after s,p stabilisation. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {d s l : Type*} [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]
  [Fintype l] [DecidableEq l]

/-- bonding + nonbonding + antibonding = number of orbitals -/
theorem LPI_total (M : Matrix n n ℝ) (hM : M.IsSymm) :
    negIdx M + zeroIdx M + posIdx M = Fintype.card n := by
  obtain ⟨U, a, hU, ha⟩ := exists_orth_diag M hM
  have hu := isUnit_of_orth hU
  rw [← negIdx_congr M U hu, ← zeroIdx_congr M U hu, ← posIdx_congr M U hu, ha,
    negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal]
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (a i) 0 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

lemma q_dl (B : Matrix d l ℝ) (N : Matrix l l ℝ) (x : d → ℝ) (y : l → ℝ) :
    q (fromBlocks 0 B Bᵀ N) (Sum.elim x y) = 2 * (x ⬝ᵥ (B *ᵥ y)) + q N y := by
  have : y ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [q, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, zero_add, dotProduct_add, this]
  ring

/-- d shell at the reference energy against ligands `N`, negative only on `ker B`. -/
theorem d_ligand (B : Matrix d l ℝ) (N : Matrix l l ℝ) (hN : N.IsSymm)
    (h : ∀ y, B *ᵥ y = 0 → y ≠ 0 → q N y < 0) :
    let M := fromBlocks (0 : Matrix d d ℝ) B Bᵀ N
    negIdx M = Fintype.card l ∧ zeroIdx M + B.rank = Fintype.card d ∧ posIdx M = B.rank := by
  intro M
  have hM : M.IsSymm := by
    unfold Matrix.IsSymm; rw [fromBlocks_transpose]; simp [hN.eq, M]
  have tot := LPI_total M hM
  have up := negIdx_add_le M (inD (d := d) (s := l)) inD_inj (by
    intro x; change 0 ≤ q _ (Sum.elim x 0); rw [q_dl]; simp [q])
  have hrank := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr0 : B.rank = finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  -- nonpositive subspace: all of d plus the invisible ligand combinations
  let g : (d → ℝ) × LinearMap.ker B.mulVecLin →ₗ[ℝ] (d ⊕ l → ℝ) :=
    { toFun := fun p => Sum.elim p.1 (p.2 : l → ℝ)
      map_add' := by intro p r; ext (i | i) <;> simp
      map_smul' := by intro c p; ext (i | i) <;> simp }
  have ginj : Function.Injective g := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hh
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; exact congrFun hh (Sum.inl i)
    · ext i; exact congrFun hh (Sum.inr i)
  have pos := negIdx_add_le (-M) g ginj (by
    rintro ⟨x, y⟩
    have hy : B *ᵥ (y : l → ℝ) = 0 := LinearMap.mem_ker.1 y.2
    have e : q (-M) (g (x, y)) = - q M (Sum.elim x (y : l → ℝ)) := by
      simp [q, neg_mulVec, g]
    rw [e, q_dl, hy]
    by_cases h0 : (y : l → ℝ) = 0
    · simp [h0, q]
    · have := h y hy h0; simp only [dotProduct_zero]; linarith)
  -- kernel
  have hker : LinearMap.ker M.mulVecLin = (LinearMap.ker Bᵀ.mulVecLin).map inD := by
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hv
      rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec] at hv
      have h1 : B *ᵥ (v ∘ Sum.inr) = 0 := by
        ext i; simpa using congrFun hv (Sum.inl i)
      have h2 : Bᵀ *ᵥ (v ∘ Sum.inl) + N *ᵥ (v ∘ Sum.inr) = 0 := by
        ext i; simpa using congrFun hv (Sum.inr i)
      have hy : v ∘ Sum.inr = 0 := by
        by_contra hne
        have a := h _ h1 hne
        have b := congrArg (fun w => (v ∘ Sum.inr) ⬝ᵥ w) h2
        have c : (v ∘ Sum.inr) ⬝ᵥ (Bᵀ *ᵥ (v ∘ Sum.inl)) = 0 := by
          rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, h1, dotProduct_zero]
        simp only [dotProduct_add, dotProduct_zero, c, zero_add] at b
        unfold q at a; linarith
      refine ⟨v ∘ Sum.inl, by simpa [hy] using h2, ?_⟩
      change Sum.elim (v ∘ Sum.inl) 0 = v
      rw [← hy, Sum.elim_comp_inl_inr]
    · rintro ⟨x, hx, rfl⟩
      change fromBlocks 0 B Bᵀ N *ᵥ Sum.elim x 0 = 0
      rw [fromBlocks_mulVec]; simp [hx]
  have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, (Submodule.equivMapOfInjective inD inD_inj _).finrank_eq.symm] at r
  have hr := finrank_ker_transpose B
  have h1 : M.rank = finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  have h2 : posIdx M = negIdx (-M) := rfl
  have h3 : zeroIdx M = Fintype.card (d ⊕ l) - M.rank := rfl
  simp only [finrank_fintype_fun_eq_card, finrank_prod, Fintype.card_sum] at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Ligand block after the metal s,p shell has been eliminated. -/
noncomputable def ligEff (As : Matrix s s ℝ) (Bs : Matrix s l ℝ) (D : Matrix l l ℝ) :
    Matrix l l ℝ := D - Bsᵀ * As⁻¹ * Bs

/-- Full complex at the bare d energy, ordered (d, ligands, s/p). -/
def complexM (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ) (D : Matrix l l ℝ) :
    Matrix ((d ⊕ l) ⊕ s) ((d ⊕ l) ⊕ s) ℝ :=
  fromBlocks (fromBlocks 0 Bd Bdᵀ D) (fromRows 0 Bsᵀ) (fromRows 0 Bsᵀ)ᵀ As

/-- **Strong nonbonding-d theorem.** Ligand–ligand repulsion may be arbitrarily large; only the
combinations invisible to d must end up below the d level once s,p have acted. -/
theorem nonbonding_d_strong (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (D : Matrix l l ℝ) (hs : As.PosDef) (hD : D.IsSymm)
    (h : ∀ y, Bd *ᵥ y = 0 → y ≠ 0 → q (ligEff As Bs D) y < 0) :
    negIdx (complexM As Bd Bs D) = Fintype.card l ∧
      zeroIdx (complexM As Bd Bs D) + Bd.rank = Fintype.card d ∧
      posIdx (complexM As Bd Bs D) = Bd.rank + Fintype.card s := by
  have hAs := symm_of_posDef hs
  have hAi : (As⁻¹)ᵀ = As⁻¹ := by rw [transpose_nonsing_inv, hAs.eq]
  have hsym : (fromBlocks (0 : Matrix d d ℝ) Bd Bdᵀ D).IsSymm := by
    unfold Matrix.IsSymm; rw [fromBlocks_transpose]; simp [hD.eq]
  have e := LPI_eliminate _ (fromRows (0 : Matrix d s ℝ) Bsᵀ) As hsym hAs hs.isUnit
  have hE : fromBlocks (0 : Matrix d d ℝ) Bd Bdᵀ D
      - fromRows (0 : Matrix d s ℝ) Bsᵀ * As⁻¹ * (fromRows (0 : Matrix d s ℝ) Bsᵀ)ᵀ
      = fromBlocks 0 Bd Bdᵀ (ligEff As Bs D) := by
    rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [ligEff]
  have hA : LPI As = (0, 0, Fintype.card s) := by
    have a := LPI_neg_posDef hs
    simp only [LPI, Prod.mk.injEq] at a ⊢
    refine ⟨negIdx_eq_zero (q_nonneg hs), ?_, a.1⟩
    unfold zeroIdx; rw [rank_of_isUnit _ hs.isUnit]; simp
  have hN : (ligEff As Bs D).IsSymm := by
    unfold Matrix.IsSymm ligEff
    simp only [transpose_sub, transpose_mul, transpose_transpose, hAi, hD.eq, Matrix.mul_assoc]
  obtain ⟨a, b, c⟩ := d_ligand Bd (ligEff As Bs D) hN h
  rw [hE, hA] at e
  simp only [LPI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at e
  unfold complexM
  refine ⟨by rw [e.1]; exact a, by rw [e.2.1]; exact b, by rw [e.2.2, c]⟩

/-- **18-electron criterion, realistic form.** -/
theorem eighteen_iff_strong (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (D : Matrix l l ℝ) (hs : As.PosDef) (hD : D.IsSymm)
    (h : ∀ y, Bd *ᵥ y = 0 → y ≠ 0 → q (ligEff As Bs D) y < 0) (h5 : Fintype.card d = 5) :
    2 * (negIdx (complexM As Bd Bs D) + zeroIdx (complexM As Bd Bs D)) = 18
      ↔ Fintype.card l = Bd.rank + 4 := by
  obtain ⟨a, b, -⟩ := nonbonding_d_strong As Bd Bs D hs hD h
  omega

/-- Raising the filling level never loses orbitals: everything at or below `E₀` is below `E`. -/
theorem count_mono (H S C : Matrix n n ℝ) (ε : n → ℝ) (E₀ E : ℝ) (hE : E₀ < E) (hC : IsUnit C)
    (hS : Cᵀ * S * C = 1) (hH : Cᵀ * H * C = diagonal ε) :
    negIdx (H - E₀ • S) + zeroIdx (H - E₀ • S) ≤ negIdx (H - E • S) := by
  have a := LPI_counts_levels H S C ε E₀ hC hS hH
  have b := LPI_counts_levels H S C ε E hC hS hH
  simp only [LPI, Prod.mk.injEq] at a b
  rw [a.1, a.2.1, b.1]
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_trichotomy (ε i) E₀ with h | h | h
  · simp [h, h.ne, h.trans hE]
  · simp [h, hE]
  · simp [h.ne', not_lt.2 h.le]
end VIF
