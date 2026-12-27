import VifGeneral.Pi
/-! Alternant molecules and Hückel rings. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Alternant theorem** (Coulson–Rushbrooke / Longuet-Higgins): with starred and unstarred
atoms coupled by `B`, bonding = antibonding = `rank B`, and the rest are nonbonding. -/
theorem alternant (B : Matrix a b ℝ) :
    let M := fromBlocks (0 : Matrix a a ℝ) B Bᵀ (0 : Matrix b b ℝ)
    negIdx M = B.rank ∧ posIdx M = B.rank ∧
      zeroIdx M + 2 * B.rank = Fintype.card a + Fintype.card b := by
  intro M
  have hM : M.IsSymm := by unfold Matrix.IsSymm; rw [fromBlocks_transpose]; simp [M]
  have flip : posIdx M = negIdx M := by
    have hP : IsUnit (fromBlocks (1 : Matrix a a ℝ) 0 0 (-1 : Matrix b b ℝ)) := by
      apply isUnit_of_orth; rw [fromBlocks_transpose, fromBlocks_multiply]; simp
    have e : (fromBlocks (1 : Matrix a a ℝ) 0 0 (-1 : Matrix b b ℝ))ᵀ * M *
        fromBlocks (1 : Matrix a a ℝ) 0 0 (-1 : Matrix b b ℝ) = -M := by
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]; simp
    unfold posIdx; rw [← e, negIdx_congr _ _ hP]
  have tot := LPI_total M hM
  -- kernel of M = ker Bᵀ × ker B
  have hker : finrank ℝ (LinearMap.ker M.mulVecLin)
      = finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) + finrank ℝ (LinearMap.ker B.mulVecLin) := by
    rw [← finrank_prod]
    refine LinearEquiv.finrank_eq
      { toFun := fun v => (⟨(v : a ⊕ b → ℝ) ∘ Sum.inl, ?_⟩, ⟨(v : a ⊕ b → ℝ) ∘ Sum.inr, ?_⟩)
        invFun := fun p => ⟨Sum.elim p.1 p.2, ?_⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => Subtype.ext (Sum.elim_comp_inl_inr _)
        right_inv := fun p => rfl }
    · have hv : M *ᵥ (v : a ⊕ b → ℝ) = 0 := v.2
      rw [← Sum.elim_comp_inl_inr (v : a ⊕ b → ℝ), fromBlocks_mulVec] at hv
      change Bᵀ *ᵥ _ = 0
      ext i; simpa using congrFun hv (Sum.inr i)
    · have hv : M *ᵥ (v : a ⊕ b → ℝ) = 0 := v.2
      rw [← Sum.elim_comp_inl_inr (v : a ⊕ b → ℝ), fromBlocks_mulVec] at hv
      change B *ᵥ _ = 0
      ext i; simpa using congrFun hv (Sum.inl i)
    · have h1 : Bᵀ *ᵥ (p.1 : a → ℝ) = 0 := p.1.2
      have h2 : B *ᵥ (p.2 : b → ℝ) = 0 := p.2.2
      change M *ᵥ Sum.elim (p.1 : a → ℝ) (p.2 : b → ℝ) = 0
      rw [fromBlocks_mulVec]; simp [h1, h2]
  have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r1 := finrank_ker_transpose B
  have r2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have e1 : M.rank = finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  have e2 : B.rank = finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  have e3 : zeroIdx M = Fintype.card (a ⊕ b) - M.rank := rfl
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum] at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- At least `|starred − unstarred|` nonbonding orbitals (radical count). -/
theorem alternant_radicals (B : Matrix a b ℝ) :
    Fintype.card a - Fintype.card b
      ≤ zeroIdx (fromBlocks (0 : Matrix a a ℝ) B Bᵀ (0 : Matrix b b ℝ)) := by
  have h := (alternant B).2.2
  have := B.rank_le_card_width
  omega

/-- **Hückel ring theorem**: a ring of `N` equal atoms has a nonbonding π orbital iff `4 ∣ N`. -/
theorem ring_nonbonding (N : ℕ) [NeZero N] :
    (∃ x : ZMod N → ℝ, x ≠ 0 ∧ ∀ k, x (k + 1) + x (k - 1) = 0) ↔ 4 ∣ N := by
  constructor
  · rintro ⟨x, hx, h⟩
    have two : ∀ k, x (k + 2) = -x k := fun k => by
      have := h (k + 1)
      rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at this; linarith
    have many : ∀ (m : ℕ) k, x (k + 2 * m) = (-1) ^ m * x k := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        have : k + 2 * ((m + 1 : ℕ) : ZMod N) = (k + 2 * m) + 2 := by push_cast; ring
        rw [this, two, ih, pow_succ]; ring
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    have key : ∀ m : ℕ, N ∣ 2 * m → Even m := by
      intro m hm
      by_contra ho
      rw [Nat.not_even_iff_odd] at ho
      have z : (2 * (m : ZMod N)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (2 * m) N).2 hm
        push_cast at this; exact this
      have := many m k
      rw [z, add_zero, ho.neg_one_pow] at this
      exact hk (by simp only [Pi.zero_apply]; linarith)
    obtain ⟨m, hm⟩ := key N (Dvd.intro_left 2 rfl)
    obtain ⟨j, hj⟩ := key m ⟨1, by omega⟩
    exact ⟨j, by omega⟩
  · intro h4
    let g : ZMod 4 → ℤ := ![1, 0, -1, 0]
    have hg : ∀ j : ZMod 4, g (j + 1) + g (j - 1) = 0 := by decide
    let φ := ZMod.castHom h4 (ZMod 4)
    refine ⟨fun k => (g (φ k) : ℝ), fun h0 => ?_, fun k => ?_⟩
    · have h1 := congrFun h0 0
      have h2 : g 0 = 1 := rfl
      simp [h2] at h1
    · simp only [map_add, map_sub, map_one]
      exact_mod_cast hg (φ k)
end VIF
