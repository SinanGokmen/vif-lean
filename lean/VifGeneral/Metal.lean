import VifGeneral.Levels
/-! Elimination of ligands and the d-electron counting theorems. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {d s l : Type*} [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]
  [Fintype l] [DecidableEq l]

/-- Disconnected graphs: LPI add. -/
theorem LPI_blocks (A : Matrix n n ℝ) (D : Matrix m m ℝ) (hA : A.IsSymm) (hD : D.IsSymm) :
    LPI (fromBlocks A 0 0 D) = LPI A + LPI D := by
  obtain ⟨U, a, hU, ha⟩ := exists_orth_diag A hA
  obtain ⟨V, b, hV, hb⟩ := exists_orth_diag D hD
  have hP : IsUnit (fromBlocks U 0 0 V) := by
    apply isUnit_of_orth
    rw [fromBlocks_transpose, fromBlocks_multiply]; simp [hU, hV]
  rw [← LPI_congr _ _ hP, ← LPI_congr A U (isUnit_of_orth hU), ← LPI_congr D V (isUnit_of_orth hV)]
  have : (fromBlocks U 0 0 V)ᵀ * fromBlocks A 0 0 D * fromBlocks U 0 0 V
      = diagonal (Sum.elim a b) := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, ← fromBlocks_diagonal]
    simp [ha, hb]
  rw [this, ha, hb]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · dsimp only
    rw [← Fintype.card_sum]
    exact Fintype.card_congr Equiv.subtypeSum

/-- **Elimination rule.** Any invertible fragment `D` can be removed; what remains is the
Schur complement. (1×1 `D` = loop removal, 2×2 `D` = edge removal.) -/
theorem LPI_eliminate (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ)
    (hA : A.IsSymm) (hD : D.IsSymm) (hu : IsUnit D) :
    LPI (fromBlocks A B Bᵀ D) = LPI (A - B * D⁻¹ * Bᵀ) + LPI D := by
  have hd := (Matrix.isUnit_iff_isUnit_det D).1 hu
  have hDi : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hD.eq]
  set P : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 (-(D⁻¹ * Bᵀ)) 1 with hPdef
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, hPdef, det_fromBlocks_zero₁₂]; simp
  have key : Pᵀ * fromBlocks A B Bᵀ D * P = fromBlocks (A - B * D⁻¹ * Bᵀ) 0 0 D := by
    have e1 : B * D⁻¹ * D = B := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
    have e2 : D * (D⁻¹ * Bᵀ) = Bᵀ := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
    rw [hPdef, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_one, transpose_zero, transpose_neg, transpose_mul, transpose_transpose,
      hDi, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
      Matrix.mul_neg, e1, e2, zero_add, add_zero]
    congr 1
    · simp [Matrix.mul_assoc, sub_eq_add_neg]
    · simp
    · simp
  rw [← LPI_congr _ P hP, key, LPI_blocks _ _ ?_ hD]
  unfold Matrix.IsSymm
  simp only [transpose_sub, transpose_mul, transpose_transpose, hDi, hA.eq, Matrix.mul_assoc]

lemma q_pos {G : Matrix n n ℝ} (h : G.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < q G x := by
  simpa [q] using h.dotProduct_mulVec_pos hx

lemma q_nonneg {G : Matrix n n ℝ} (h : G.PosDef) (x : n → ℝ) : 0 ≤ q G x := by
  by_cases hx : x = 0
  · simp [hx, q]
  · exact (q_pos h hx).le

lemma symm_of_posDef {G : Matrix n n ℝ} (h : G.PosDef) : G.IsSymm := by
  have := h.isHermitian
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma negIdx_eq_zero {M : Matrix n n ℝ} (h : ∀ x, 0 ≤ q M x) : negIdx M = 0 := by
  have := negIdx_add_le M LinearMap.id Function.injective_id (fun v => h v)
  simp only [finrank_fintype_fun_eq_card] at this; omega

lemma LPI_neg_posDef {G : Matrix n n ℝ} (h : G.PosDef) : LPI (-G) = (Fintype.card n, 0, 0) := by
  have h1 : negIdx (-G) = Fintype.card n := by
    apply le_antisymm
    · obtain ⟨W, hW, -⟩ := exists_negIdx (-G)
      rw [← hW]; simpa using Submodule.finrank_le W
    · have := le_negIdx (-G) (LinearMap.id : (n → ℝ) →ₗ[ℝ] _) (fun v hv => by
        have := q_pos h hv
        simp only [LinearMap.id_apply, q, neg_mulVec, dotProduct_neg] at *; linarith)
      simpa using this
  have h2 : posIdx (-G) = 0 := by
    unfold posIdx; rw [neg_neg]; exact negIdx_eq_zero (q_nonneg h)
  have h3 : zeroIdx (-G) = 0 := by
    unfold zeroIdx; rw [rank_of_isUnit _ h.isUnit.neg]; simp
  simp [LPI, h1, h2, h3]

/-- **Effective metal theorem.** If all ligand levels lie below the reference energy
(`D = -G`, `G` positive definite), each ligand orbital gives exactly one level below, and
the rest is decided by the metal block alone, pushed UP by `B G⁻¹ Bᵀ`. -/
theorem effective_metal (A : Matrix n n ℝ) (B : Matrix n l ℝ) (G : Matrix l l ℝ)
    (hA : A.IsSymm) (hG : G.PosDef) :
    LPI (fromBlocks A B Bᵀ (-G)) = LPI (A + B * G⁻¹ * Bᵀ) + (Fintype.card l, 0, 0) := by
  have hi : (-G)⁻¹ = -G⁻¹ := by
    apply inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit)]
  rw [LPI_eliminate A B (-G) hA (by simpa [Matrix.IsSymm] using symm_of_posDef hG) hG.isUnit.neg,
    LPI_neg_posDef hG, hi]
  simp [sub_eq_add_neg]

/-- metal block: `Ad` for d orbitals, `As` for s,p; couplings `Bd`, `Bs` to the ligands. -/
noncomputable def metalEff (Ad : Matrix d d ℝ) (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (G : Matrix l l ℝ) : Matrix (d ⊕ s) (d ⊕ s) ℝ :=
  fromBlocks Ad 0 0 As + fromRows Bd Bs * G⁻¹ * (fromRows Bd Bs)ᵀ

lemma q_metalEff (Ad : Matrix d d ℝ) (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (G : Matrix l l ℝ) (x : d → ℝ) (y : s → ℝ) :
    q (metalEff Ad As Bd Bs G) (Sum.elim x y)
      = q Ad x + q As y + q G⁻¹ (Bdᵀ *ᵥ x + Bsᵀ *ᵥ y) := by
  have h1 : q (fromBlocks Ad 0 0 As) (Sum.elim x y) = q Ad x + q As y := by
    simp [q, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have h2 := q_congr G⁻¹ (fromRows Bd Bs)ᵀ (Sum.elim x y)
  rw [transpose_transpose] at h2
  have h3 : (fromRows Bd Bs)ᵀ *ᵥ Sum.elim x y = Bdᵀ *ᵥ x + Bsᵀ *ᵥ y := by
    rw [transpose_fromRows, fromCols_mulVec]; simp
  rw [h3] at h2
  rw [← h1, ← h2]
  simp [metalEff, q, add_mulVec, dotProduct_add]

def inD : (d → ℝ) →ₗ[ℝ] (d ⊕ s → ℝ) where
  toFun x := Sum.elim x 0
  map_add' x y := by ext (i | i) <;> simp
  map_smul' c x := by ext (i | i) <;> simp
def inS : (s → ℝ) →ₗ[ℝ] (d ⊕ s → ℝ) where
  toFun y := Sum.elim 0 y
  map_add' x y := by ext (i | i) <;> simp
  map_smul' c x := by ext (i | i) <;> simp
lemma inD_inj : Function.Injective (inD : (d → ℝ) →ₗ[ℝ] (d ⊕ s → ℝ)) := fun x y h => by
  ext i; simpa [inD] using congrFun h (Sum.inl i)
lemma inS_inj : Function.Injective (inS : (s → ℝ) →ₗ[ℝ] (d ⊕ s → ℝ)) := fun x y h => by
  ext i; simpa [inS] using congrFun h (Sum.inr i)

lemma finrank_ker_transpose (Bd : Matrix d l ℝ) :
    finrank ℝ (LinearMap.ker Bdᵀ.mulVecLin) + Bd.rank = Fintype.card d := by
  have := LinearMap.finrank_range_add_finrank_ker Bdᵀ.mulVecLin
  rw [← rank_transpose Bd, Matrix.rank]
  simp only [finrank_fintype_fun_eq_card] at this; omega

/-- **Window theorem.** For any energy above the ligand and bare d levels and not above the
metal s,p levels, the number of orbitals below lies between `L + (n_d - rank Bd)` and `L + n_d`. -/
theorem window (Gd : Matrix d d ℝ) (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (G : Matrix l l ℝ) (hd : Gd.PosDef) (hsym : As.IsSymm) (hs : ∀ y, 0 ≤ q As y) (hG : G.PosDef) :
    Fintype.card l + Fintype.card d ≤
        negIdx (fromBlocks (fromBlocks (-Gd) 0 0 As) (fromRows Bd Bs) (fromRows Bd Bs)ᵀ (-G))
          + Bd.rank ∧
      negIdx (fromBlocks (fromBlocks (-Gd) 0 0 As) (fromRows Bd Bs) (fromRows Bd Bs)ᵀ (-G))
        ≤ Fintype.card l + Fintype.card d := by
  have hsymA : (fromBlocks (-Gd) 0 0 As).IsSymm := by
    unfold Matrix.IsSymm
    rw [fromBlocks_transpose]; simp [(symm_of_posDef hd).eq, hsym.eq]
  have e := congrArg Prod.fst (effective_metal _ (fromRows Bd Bs) G hsymA hG)
  simp only [LPI, Prod.fst_add] at e
  rw [e]; change _ ≤ negIdx (metalEff (-Gd) As Bd Bs G) + _ + _ ∧
    negIdx (metalEff (-Gd) As Bd Bs G) + _ ≤ _
  have lo := le_negIdx (metalEff (-Gd) As Bd Bs G)
    (inD.comp (LinearMap.ker Bdᵀ.mulVecLin).subtype) (by
      intro v hv
      have hk : Bdᵀ *ᵥ (v : d → ℝ) = 0 := LinearMap.mem_ker.1 v.2
      have hp := q_pos hd (x := (v : d → ℝ)) (by simpa using hv)
      change q _ (Sum.elim (v : d → ℝ) 0) < 0
      rw [q_metalEff, hk]
      simp only [q, neg_mulVec, dotProduct_neg, mulVec_zero, dotProduct_zero, add_zero] at *
      linarith)
  have hi := negIdx_add_le (metalEff (-Gd) As Bd Bs G) inS inS_inj (by
      intro y; change 0 ≤ q _ (Sum.elim 0 y)
      rw [q_metalEff]
      have := q_nonneg hG.inv (Bdᵀ *ᵥ 0 + Bsᵀ *ᵥ y)
      have h0 : q (-Gd) 0 = 0 := by simp [q]
      linarith [hs y])
  have hr := finrank_ker_transpose Bd
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum] at hi
  constructor <;> omega

/-- **Nonbonding d theorem.** At the bare d energy, with ligand levels below and s,p above:
exactly `L` orbitals lie below and exactly `n_d - rank Bd` are nonbonding, whatever the size
of the couplings, ligand–ligand interactions and s,p participation. -/
theorem nonbonding_d (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (G : Matrix l l ℝ) (hs : As.PosDef) (hG : G.PosDef) :
    let M := fromBlocks (fromBlocks (0 : Matrix d d ℝ) 0 0 As) (fromRows Bd Bs)
      (fromRows Bd Bs)ᵀ (-G)
    negIdx M = Fintype.card l ∧ zeroIdx M + Bd.rank = Fintype.card d := by
  intro M
  have hsymA : (fromBlocks (0 : Matrix d d ℝ) 0 0 As).IsSymm := by
    unfold Matrix.IsSymm
    rw [fromBlocks_transpose]; simp [(symm_of_posDef hs).eq]
  have e := effective_metal _ (fromRows Bd Bs) G hsymA hG
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun t => t.2.1) e
  simp only [LPI, Prod.fst_add, Prod.snd_add, add_zero] at e1 e2
  set N := metalEff (0 : Matrix d d ℝ) As Bd Bs G with hN
  have q0 : ∀ x : d → ℝ, q (0 : Matrix d d ℝ) x = 0 := by intro x; simp [q]
  have nn : ∀ x, 0 ≤ q N x := by
    intro x
    rw [← Sum.elim_comp_inl_inr x, hN, q_metalEff, q0]
    linarith [q_nonneg hs (x ∘ Sum.inr), q_nonneg hG.inv (Bdᵀ *ᵥ (x ∘ Sum.inl) + Bsᵀ *ᵥ (x ∘ Sum.inr))]
  have hker : LinearMap.ker N.mulVecLin = (LinearMap.ker Bdᵀ.mulVecLin).map inD := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hx
      have hq : q N x = 0 := by simp [q, hx]
      rw [← Sum.elim_comp_inl_inr x, hN, q_metalEff, q0] at hq
      have a := q_nonneg hs (x ∘ Sum.inr)
      have b := q_nonneg hG.inv (Bdᵀ *ᵥ (x ∘ Sum.inl) + Bsᵀ *ᵥ (x ∘ Sum.inr))
      have hy : x ∘ Sum.inr = 0 := by
        by_contra h; have := q_pos hs h; linarith
      have hz : Bdᵀ *ᵥ (x ∘ Sum.inl) + Bsᵀ *ᵥ (x ∘ Sum.inr) = 0 := by
        by_contra h; have := q_pos hG.inv h; linarith
      refine ⟨x ∘ Sum.inl, by simpa [hy] using hz, ?_⟩
      change Sum.elim (x ∘ Sum.inl) 0 = x
      rw [← hy, Sum.elim_comp_inl_inr]
    · rintro ⟨v, hv, rfl⟩
      change (fromBlocks 0 0 0 As + fromRows Bd Bs * G⁻¹ * (fromRows Bd Bs)ᵀ) *ᵥ Sum.elim v 0 = 0
      rw [add_mulVec, ← mulVec_mulVec, transpose_fromRows, fromCols_mulVec, fromBlocks_mulVec]
      simp [hv]
  have hz : zeroIdx N + Bd.rank = Fintype.card d := by
    have r := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [hker, (Submodule.equivMapOfInjective inD inD_inj _).finrank_eq.symm] at r
    have hr := finrank_ker_transpose Bd
    have h1 : N.rank = finrank ℝ (LinearMap.range N.mulVecLin) := rfl
    unfold zeroIdx
    simp only [finrank_fintype_fun_eq_card] at r
    omega
  refine ⟨?_, ?_⟩
  · rw [e1]; change negIdx N + _ = _; rw [negIdx_eq_zero nn, zero_add]
  · rw [e2]; exact hz

/-- **18-electron criterion.** With five d orbitals, filling every bonding and nonbonding
orbital takes exactly 18 electrons iff exactly four ligand combinations are invisible to d. -/
theorem eighteen_iff (As : Matrix s s ℝ) (Bd : Matrix d l ℝ) (Bs : Matrix s l ℝ)
    (G : Matrix l l ℝ) (hs : As.PosDef) (hG : G.PosDef) (h5 : Fintype.card d = 5) :
    let M := fromBlocks (fromBlocks (0 : Matrix d d ℝ) 0 0 As) (fromRows Bd Bs)
      (fromRows Bd Bs)ᵀ (-G)
    2 * (negIdx M + zeroIdx M) = 18 ↔ Fintype.card l = Bd.rank + 4 := by
  intro M
  obtain ⟨a, b⟩ := nonbonding_d As Bd Bs G hs hG
  change negIdx M = _ at a; change zeroIdx M + _ = _ at b
  omega
end VIF
