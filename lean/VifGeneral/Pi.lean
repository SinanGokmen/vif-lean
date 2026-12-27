import VifGeneral.Strong
/-! π-acceptor ligands: orbitals above the d level that couple to d and pull it down. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {d h l : Type*} [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
  [Fintype l] [DecidableEq l]

/-- **Effective d-shell theorem.** With no assumption on the ligands except that no level of the
rest `Q` sits exactly at the d energy: the whole count is that of `Q` plus the signs of a small
matrix on the d orbitals. -/
theorem effective_d (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (hQ : Q.IsSymm) (hu : IsUnit Q) :
    LPI (fromBlocks 0 C Cᵀ Q) = LPI (-(C * Q⁻¹ * Cᵀ)) + LPI Q := by
  have := LPI_eliminate (0 : Matrix d d ℝ) C Q (by simp [Matrix.IsSymm]) hQ hu
  simpa using this

lemma mulVec_eq_zero_of_transpose {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b ℝ)
    (v : b → ℝ) (hv : Aᵀ *ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hv, zero_dotProduct]
  exact dotProduct_self_eq_zero.1 this

lemma q_dl' (W : Matrix d d ℝ) (B : Matrix d l ℝ) (N : Matrix l l ℝ) (x : d → ℝ) (y : l → ℝ) :
    q (fromBlocks (-W) B Bᵀ N) (Sum.elim x y) = -q W x + 2 * (x ⬝ᵥ (B *ᵥ y)) + q N y := by
  have : y ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp only [q, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, dotProduct_add, this, neg_mulVec, dotProduct_neg]
  ring

/-- However strong the back-donation `W`, at most `rank B` d levels are pushed above. -/
theorem pi_bound (W : Matrix d d ℝ) (B : Matrix d l ℝ) (N : Matrix l l ℝ)
    (hW : ∀ x, 0 ≤ q W x) (hN : ∀ y, B *ᵥ y = 0 → y ≠ 0 → q N y < 0) :
    posIdx (fromBlocks (-W) B Bᵀ N) ≤ B.rank := by
  set M := fromBlocks (-W) B Bᵀ N with hM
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
    rw [e, hM, q_dl', hy]
    have hx := hW x
    by_cases h0 : (y : l → ℝ) = 0
    · simp only [h0, dotProduct_zero]
      have : q N 0 = 0 := by simp [q]
      linarith
    · have := hN y hy h0; simp only [dotProduct_zero]; linarith)
  have hrank := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr0 : B.rank = finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  have h2 : posIdx M = negIdx (-M) := rfl
  simp only [finrank_fintype_fun_eq_card, finrank_prod, Fintype.card_sum] at *
  omega

/-- **σ/π separation.** If σ donation and π back-donation use different d orbitals (`W * B = 0`),
each π-accepting direction turns one nonbonding d orbital into a bonding one. -/
theorem pi_split (W : Matrix d d ℝ) (B : Matrix d l ℝ) (N : Matrix l l ℝ) (hWs : W.IsSymm)
    (hNs : N.IsSymm) (hW : ∀ x, 0 ≤ q W x) (hN : ∀ y, B *ᵥ y = 0 → y ≠ 0 → q N y < 0)
    (hWB : W * B = 0) :
    negIdx (fromBlocks (-W) B Bᵀ N) = Fintype.card l + W.rank ∧
      zeroIdx (fromBlocks (-W) B Bᵀ N) + W.rank + B.rank = Fintype.card d ∧
      posIdx (fromBlocks (-W) B Bᵀ N) = B.rank := by
  have hp := pi_bound W B N hW hN
  set M := fromBlocks (-W) B Bᵀ N with hM
  have hMs : M.IsSymm := by
    unfold Matrix.IsSymm; rw [hM, fromBlocks_transpose]; simp [hNs.eq, hWs.eq]
  have hBW : Bᵀ * W = 0 := by
    have := congrArg transpose hWB
    rwa [transpose_mul, hWs.eq, transpose_zero] at this
  have tot := LPI_total M hMs
  have neg := negIdx_add_le M (inD.comp (LinearMap.ker W.mulVecLin).subtype)
    (inD_inj.comp Subtype.val_injective) (by
      intro x
      have hx : W *ᵥ (x : d → ℝ) = 0 := LinearMap.mem_ker.1 x.2
      change 0 ≤ q M (Sum.elim (x : d → ℝ) 0)
      rw [hM, q_dl']; simp [q, hx])
  set K := LinearMap.ker W.mulVecLin ⊓ LinearMap.ker Bᵀ.mulVecLin with hK
  have hker : LinearMap.ker M.mulVecLin ≤ K.map inD := by
    intro v hv
    have hv : M *ᵥ v = 0 := hv
    rw [hM, ← Sum.elim_comp_inl_inr v, fromBlocks_mulVec] at hv
    set x := v ∘ Sum.inl with hx
    set y := v ∘ Sum.inr with hy
    have h1 : -(W *ᵥ x) + B *ᵥ y = 0 := by
      ext i; simpa [neg_mulVec] using congrFun hv (Sum.inl i)
    have h2 : Bᵀ *ᵥ x + N *ᵥ y = 0 := by
      ext i; simpa using congrFun hv (Sum.inr i)
    have hBy : B *ᵥ y = 0 := by
      apply mulVec_eq_zero_of_transpose
      have := congrArg (fun w => Bᵀ *ᵥ w) h1
      simpa [mulVec_add, mulVec_neg, mulVec_mulVec, hBW] using this
    have hWx : W *ᵥ x = 0 := by simpa [hBy] using h1
    have hy0 : y = 0 := by
      by_contra hne
      have a := hN _ hBy hne
      have b := congrArg (fun w => y ⬝ᵥ w) h2
      have c : y ⬝ᵥ (Bᵀ *ᵥ x) = 0 := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, hBy, dotProduct_zero]
      simp only [dotProduct_add, dotProduct_zero, c, zero_add] at b
      unfold q at a; linarith
    refine ⟨x, ⟨hWx, ?_⟩, ?_⟩
    · change Bᵀ *ᵥ x = 0; simpa [hy0] using h2
    · change Sum.elim x 0 = v
      rw [← hy0, hx, hy, Sum.elim_comp_inl_inr]
  have hk1 : finrank ℝ (LinearMap.ker M.mulVecLin) ≤ finrank ℝ K := by
    rw [(Submodule.equivMapOfInjective (inD (d := d) (s := l)) inD_inj K).finrank_eq]
    exact Submodule.finrank_mono hker
  have sq : ∀ a : d → ℝ, W *ᵥ (W *ᵥ a) = 0 → W *ᵥ a = 0 := fun a ha =>
    mulVec_eq_zero_of_transpose W a (by rwa [hWs.eq])
  have dis1 : Disjoint (LinearMap.range W.mulVecLin) (LinearMap.range B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    change B *ᵥ b = W *ᵥ a at hb
    apply sq; rw [← hb, mulVec_mulVec, hWB, zero_mulVec]
  have dis2 : Disjoint (LinearMap.range W.mulVecLin ⊔ LinearMap.range B.mulVecLin) K := by
    rw [Submodule.disjoint_def]
    intro v hv hvK
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    have k1 : W *ᵥ (W *ᵥ a + B *ᵥ b) = 0 := hvK.1
    have k2 : Bᵀ *ᵥ (W *ᵥ a + B *ᵥ b) = 0 := hvK.2
    have a0 : W *ᵥ a = 0 := by
      apply sq
      rw [mulVec_add, mulVec_mulVec _ W B, hWB, zero_mulVec, add_zero] at k1; exact k1
    have b0 : B *ᵥ b = 0 := by
      apply mulVec_eq_zero_of_transpose
      rw [mulVec_add, mulVec_mulVec _ Bᵀ W, hBW, zero_mulVec, zero_add] at k2; exact k2
    change W *ᵥ a + B *ᵥ b = 0
    rw [a0, b0, add_zero]
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range W.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [dis1.eq_bot, finrank_bot] at d1
  have d2 := Submodule.finrank_add_finrank_le_of_disjoint dis2
  have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have rW := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have e1 : M.rank = finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  have e2 : W.rank = finrank ℝ (LinearMap.range W.mulVecLin) := rfl
  have e3 : B.rank = finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  have e4 : zeroIdx M = Fintype.card (d ⊕ l) - M.rank := rfl
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum] at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma rank_congr_posDef (C : Matrix d h ℝ) (G : Matrix h h ℝ) (hG : G.PosDef) :
    (C * G * Cᵀ).rank = C.rank := by
  have hker : LinearMap.ker (C * G * Cᵀ).mulVecLin = LinearMap.ker Cᵀ.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hx
      by_contra hne
      have a := q_pos hG hne
      have b := q_congr G Cᵀ x
      rw [transpose_transpose] at b
      rw [← b] at a; simp [q, hx] at a
    · intro hx; rw [← mulVec_mulVec, hx, mulVec_zero]
  have a := LinearMap.finrank_range_add_finrank_ker (C * G * Cᵀ).mulVecLin
  rw [hker] at a
  have b := finrank_ker_transpose C
  have c : (C * G * Cᵀ).rank = finrank ℝ (LinearMap.range (C * G * Cᵀ).mulVecLin) := rfl
  simp only [finrank_fintype_fun_eq_card] at a
  omega

/-- **π-acceptor theorem for a full complex.** `Ah`: all orbitals above the d level (metal s,p and
ligand π*), coupled to d by `Cd` and to the donors by `Bh`; `D`: donors. -/
theorem pi_acceptor (Ah : Matrix h h ℝ) (Bd : Matrix d l ℝ) (Cd : Matrix d h ℝ)
    (Bh : Matrix h l ℝ) (D : Matrix l l ℝ) (hA : Ah.PosDef) (hD : D.IsSymm)
    (hN : ∀ y, (Bd - Cd * Ah⁻¹ * Bh) *ᵥ y = 0 → y ≠ 0 → q (ligEff Ah Bh D) y < 0)
    (hsep : (Cd * Ah⁻¹ * Cdᵀ) * (Bd - Cd * Ah⁻¹ * Bh) = 0) :
    let M := fromBlocks (fromBlocks 0 Bd Bdᵀ D) (fromRows Cd Bhᵀ) (fromRows Cd Bhᵀ)ᵀ Ah
    let r := (Bd - Cd * Ah⁻¹ * Bh).rank
    negIdx M = Fintype.card l + Cd.rank ∧ zeroIdx M + Cd.rank + r = Fintype.card d ∧
      posIdx M = r + Fintype.card h := by
  intro M r
  have hAs := symm_of_posDef hA
  have hAi : (Ah⁻¹)ᵀ = Ah⁻¹ := by rw [transpose_nonsing_inv, hAs.eq]
  have hsym : (fromBlocks (0 : Matrix d d ℝ) Bd Bdᵀ D).IsSymm := by
    unfold Matrix.IsSymm; rw [fromBlocks_transpose]; simp [hD.eq]
  have e := LPI_eliminate _ (fromRows Cd Bhᵀ) Ah hsym hAs hA.isUnit
  have hE : fromBlocks (0 : Matrix d d ℝ) Bd Bdᵀ D
      - fromRows Cd Bhᵀ * Ah⁻¹ * (fromRows Cd Bhᵀ)ᵀ
      = fromBlocks (-(Cd * Ah⁻¹ * Cdᵀ)) (Bd - Cd * Ah⁻¹ * Bh) (Bd - Cd * Ah⁻¹ * Bh)ᵀ
          (ligEff Ah Bh D) := by
    have t : (Bd - Cd * Ah⁻¹ * Bh)ᵀ = Bdᵀ - Bhᵀ * Ah⁻¹ * Cdᵀ := by
      simp only [transpose_sub, transpose_mul, hAi, Matrix.mul_assoc]
    rw [t, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [ligEff]
  have hAl : LPI Ah = (0, 0, Fintype.card h) := by
    have a := LPI_neg_posDef hA
    simp only [LPI, Prod.mk.injEq] at a ⊢
    refine ⟨negIdx_eq_zero (q_nonneg hA), ?_, a.1⟩
    unfold zeroIdx; rw [rank_of_isUnit _ hA.isUnit]; simp
  have hNs : (ligEff Ah Bh D).IsSymm := by
    unfold Matrix.IsSymm ligEff
    simp only [transpose_sub, transpose_mul, transpose_transpose, hAi, hD.eq, Matrix.mul_assoc]
  have hWs : (Cd * Ah⁻¹ * Cdᵀ).IsSymm := by
    unfold Matrix.IsSymm
    simp only [transpose_mul, transpose_transpose, hAi, Matrix.mul_assoc]
  have hW : ∀ x, 0 ≤ q (Cd * Ah⁻¹ * Cdᵀ) x := by
    intro x
    have b := q_congr Ah⁻¹ Cdᵀ x
    rw [transpose_transpose] at b; rw [b]; exact q_nonneg hA.inv _
  obtain ⟨a, b, c⟩ := pi_split _ _ _ hWs hNs hW hN hsep
  rw [rank_congr_posDef Cd _ hA.inv] at a b
  rw [hE, hAl] at e
  simp only [LPI, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at e
  refine ⟨by rw [← a]; exact e.1, by rw [← b]; exact congrArg (· + Cd.rank + r) e.2.1, ?_⟩
  exact e.2.2.trans (by rw [c])
end VIF
