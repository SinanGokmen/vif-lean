import VifGeneral.Rooms
import VifGeneral.Hydrocarbon
import VifGeneral.DiracLaws
/-! # Where the radicals sit
The same law along a road through space. Every starred atom gets a loop `φ` and every unstarred atom a loop
`-φ`, where `φ` is any function of the place, for instance the height above a line, or the distance from a
point minus a radius. Moving the line or the circle across the molecule changes the count only when an
orbital near `E` is met. The count therefore tells how many unpaired electrons there are and where. -/
set_option linter.unusedSectionVars false
open Matrix Module Set Topology
namespace VIF
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Graph of an alternant molecule with bonds `T` and a probe `φ`. -/
def probe (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) : Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  fromBlocks (diagonal fun i => φ (.inl i)) T Tᵀ (-diagonal fun j => φ (.inr j))

lemma probe_symm (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) : (probe T φ).IsSymm := by
  unfold Matrix.IsSymm probe
  rw [fromBlocks_transpose]; simp

lemma q_probe (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) (x : a → ℝ) (y : b → ℝ) :
    q (probe T φ) (Sum.elim x y) =
      ∑ i, φ (.inl i) * x i ^ 2 - ∑ j, φ (.inr j) * y j ^ 2 + 2 * (x ⬝ᵥ (T *ᵥ y)) := by
  have h : y ⬝ᵥ (Tᵀ *ᵥ x) = x ⬝ᵥ (T *ᵥ y) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have h1 := q_diagonal (fun i => φ (.inl i)) x
  have h2 := q_diagonal (fun j => φ (.inr j)) y
  unfold q at h1 h2 ⊢
  unfold probe
  simp only [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dotProduct_add, h, h1, neg_mulVec, dotProduct_neg, h2]
  ring

/-! ## Counting atoms -/

/-- atoms that lie below `E` when only their loops count: starred atoms inside (`φ < 0`), unstarred ones outside -/
noncomputable def below (φ : a ⊕ b → ℝ) : ℕ := Fintype.card {i : a // φ (.inl i) < 0} + Fintype.card {j : b // 0 < φ (.inr j)}

/-- If no bond crosses the border of the region, the count is a count of atoms. -/
theorem count_uncut (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ i j, T i j ≠ 0 → 0 < φ (.inl i) * φ (.inr j)) :
    negIdx (probe T φ) = below φ ∧ zeroIdx (probe T φ) = 0 := by
  -- subspace on which the graph is negative / positive
  have dim : ∀ (P : a → Prop) (Q : b → Prop) [DecidablePred P] [DecidablePred Q],
      finrank ℝ (({i // P i} → ℝ) × ({j // Q j} → ℝ)) =
        Fintype.card {i // P i} + Fintype.card {j // Q j} := by intros; simp
  have cross : ∀ (P : a → Prop) (Q : b → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i j, P i → Q j → T i j = 0) → ∀ (u : {i // P i} → ℝ) (v : {j // Q j} → ℝ),
      ext0 P u ⬝ᵥ (T *ᵥ ext0 Q v) = 0 := by
    intro P Q _ _ hPQ u v
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : P i
    · have : (T *ᵥ ext0 Q v) i = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : Q j
        · simp [hPQ i j hi hj]
        · simp [ext0, hj]
      rw [this, mul_zero]
    · simp [ext0, hi]
  have inj : ∀ (P : a → Prop) (Q : b → Prop) [DecidablePred P] [DecidablePred Q]
      (w : ({i // P i} → ℝ) × ({j // Q j} → ℝ)), w ≠ 0 → ext0 P w.1 ≠ 0 ∨ ext0 Q w.2 ≠ 0 := by
    intro P Q _ _ w hw
    by_contra hne
    push Not at hne
    exact hw (Prod.ext (ext0_inj P (hne.1.trans (map_zero _).symm)) (ext0_inj Q (hne.2.trans (map_zero _).symm)))
  let f : ∀ (P : a → Prop) (Q : b → Prop) [DecidablePred P] [DecidablePred Q],
      ({i // P i} → ℝ) × ({j // Q j} → ℝ) →ₗ[ℝ] (a ⊕ b → ℝ) := fun P Q _ _ =>
    { toFun := fun w => Sum.elim (ext0 P w.1) (ext0 Q w.2)
      map_add' := by intro u v; ext (i | i) <;> simp
      map_smul' := by intro c u; ext (i | i) <;> simp }
  have sumP : ∀ (P : a → Prop) [DecidablePred P] (s : ℝ), (∀ i, P i → 0 < s * φ (.inl i)) →
      ∀ u : {i // P i} → ℝ, 0 ≤ s * ∑ i, φ (.inl i) * ext0 P u i ^ 2 ∧
        (ext0 P u ≠ 0 → 0 < s * ∑ i, φ (.inl i) * ext0 P u i ^ 2) := by
    intro P _ s hs u
    have hn : ∀ i, 0 ≤ s * (φ (.inl i) * ext0 P u i ^ 2) := fun i => by
      by_cases hi : P i
      · rw [← mul_assoc]; exact mul_nonneg (hs i hi).le (sq_nonneg _)
      · simp [ext0, hi]
    rw [Finset.mul_sum]
    refine ⟨Finset.sum_nonneg fun i _ => hn i, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    refine Finset.sum_pos' (fun i _ => hn i) ⟨i, Finset.mem_univ _, ?_⟩
    have hPi : P i := by by_contra h'; exact hi (by simp [ext0, h'])
    have hi' : ext0 P u i ≠ 0 := hi
    rw [← mul_assoc]; exact mul_pos (hs i hPi) (by positivity)
  have sumQ : ∀ (Q : b → Prop) [DecidablePred Q] (s : ℝ), (∀ j, Q j → 0 < s * φ (.inr j)) →
      ∀ u : {j // Q j} → ℝ, 0 ≤ s * ∑ j, φ (.inr j) * ext0 Q u j ^ 2 ∧
        (ext0 Q u ≠ 0 → 0 < s * ∑ j, φ (.inr j) * ext0 Q u j ^ 2) := by
    intro P _ s hs u
    have hn : ∀ i, 0 ≤ s * (φ (.inr i) * ext0 P u i ^ 2) := fun i => by
      by_cases hi : P i
      · rw [← mul_assoc]; exact mul_nonneg (hs i hi).le (sq_nonneg _)
      · simp [ext0, hi]
    rw [Finset.mul_sum]
    refine ⟨Finset.sum_nonneg fun i _ => hn i, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    refine Finset.sum_pos' (fun i _ => hn i) ⟨i, Finset.mem_univ _, ?_⟩
    have hPi : P i := by by_contra h'; exact hi (by simp [ext0, h'])
    have hi' : ext0 P u i ≠ 0 := hi
    rw [← mul_assoc]; exact mul_pos (hs i hPi) (by positivity)
  have low : below φ ≤ negIdx (probe T φ) := by
    rw [below, ← dim (fun i : a => φ (.inl i) < 0) (fun j : b => 0 < φ (.inr j))]
    refine le_negIdx _ (f _ _) fun w hw => ?_
    change q (probe T φ) (Sum.elim _ _) < 0
    rw [q_probe, cross _ _ (fun i j hi hj => by
      by_contra hT; have := h i j hT; nlinarith [mul_neg_of_neg_of_pos hi hj])]
    have s1 := sumP (fun i : a => φ (.inl i) < 0) (-1) (fun i hi => by linarith) w.1
    have s2 := sumQ (fun j : b => 0 < φ (.inr j)) 1 (fun j hj => by linarith) w.2
    rcases inj _ _ w hw with hw | hw
    · have := s1.2 hw; have := s2.1; linarith
    · have := s2.2 hw; have := s1.1; linarith
  have high : Fintype.card {i : a // 0 < φ (.inl i)} + Fintype.card {j : b // φ (.inr j) < 0} ≤
      posIdx (probe T φ) := by
    rw [← dim (fun i : a => 0 < φ (.inl i)) (fun j : b => φ (.inr j) < 0)]
    refine le_negIdx _ (f _ _) fun w hw => ?_
    have hq : q (-probe T φ) (f _ _ w) = -q (probe T φ) (f _ _ w) := by
      simp [q, neg_mulVec]
    rw [hq]
    change -q (probe T φ) (Sum.elim _ _) < 0
    rw [q_probe, cross _ _ (fun i j hi hj => by
      by_contra hT; have := h i j hT; nlinarith [mul_neg_of_pos_of_neg hi hj])]
    have s1 := sumP (fun i : a => 0 < φ (.inl i)) 1 (fun i hi => by linarith) w.1
    have s2 := sumQ (fun j : b => φ (.inr j) < 0) (-1) (fun j hj => by linarith) w.2
    rcases inj _ _ w hw with hw | hw
    · have := s1.2 hw; have := s2.1; linarith
    · have := s2.2 hw; have := s1.1; linarith
  have c1 : Fintype.card {i : a // φ (.inl i) < 0} + Fintype.card {i : a // 0 < φ (.inl i)} = Fintype.card a := by
    rw [← Fintype.card_subtype_or_disjoint]
    · exact Fintype.card_of_subtype _ fun i => by simp [lt_or_lt_iff_ne, h0]
    · rw [Pi.disjoint_iff]; intro i; simp [Prop.disjoint_iff]; exact fun h => h.le
  have c2 : Fintype.card {j : b // 0 < φ (.inr j)} + Fintype.card {j : b // φ (.inr j) < 0} = Fintype.card b := by
    rw [← Fintype.card_subtype_or_disjoint]
    · exact Fintype.card_of_subtype _ fun i => by simp [lt_or_lt_iff_ne, Ne.symm (h0 _)]
    · rw [Pi.disjoint_iff]; intro i; simp [Prop.disjoint_iff]; exact fun h => h.le
  have tot := counts_sum (probe_symm T φ)
  rw [Fintype.card_sum] at tot
  unfold below at low ⊢
  omega

/-- **Outside the molecule the count is exact.** If all atoms lie on one side, there are exactly as many
levels below `E` as there are atoms of the right colour, whatever the bonds. -/
theorem count_outside (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) :
    ((∀ x, 0 < φ x) → LPI (probe T φ) = (Fintype.card b, 0, Fintype.card a)) ∧
      ((∀ x, φ x < 0) → LPI (probe T φ) = (Fintype.card a, 0, Fintype.card b)) := by
  have tot := counts_sum (probe_symm T φ)
  rw [Fintype.card_sum] at tot
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := count_uncut T φ (fun x => (h x).ne') fun i j _ => mul_pos (h _) (h _)
    have e : below φ = Fintype.card b := by
      unfold below
      have : IsEmpty {i : a // φ (.inl i) < 0} := ⟨fun i => absurd i.2 (not_lt.2 (h _).le)⟩
      rw [Fintype.card_eq_zero, zero_add]
      exact Fintype.card_of_subtype _ fun j => by simp [h]
    simp only [LPI, Prod.mk.injEq]; omega
  · intro h
    obtain ⟨h1, h2⟩ := count_uncut T φ (fun x => (h x).ne) fun i j _ => mul_pos_of_neg_of_neg (h _) (h _)
    have e : below φ = Fintype.card a := by
      unfold below
      have : IsEmpty {j : b // 0 < φ (.inr j)} := ⟨fun i => absurd i.2 (not_lt.2 (h _).le)⟩
      rw [Fintype.card_eq_zero (α := {j : b // 0 < φ (.inr j)}), add_zero]
      exact Fintype.card_of_subtype _ fun j => by simp [h]
    simp only [LPI, Prod.mk.injEq]; omega

/-- **Counting by cutting.** Let `cover` be atoms that touch every bond crossing the border of the region.
Then the count is the count of atoms, up to the number of these atoms. -/
theorem count_by_cutting {r : Type} [Fintype r] (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) (h0 : ∀ x, φ x ≠ 0)
    (cover : r → a ⊕ b)
    (hc : ∀ i j, T i j ≠ 0 → φ (.inl i) * φ (.inr j) < 0 → ∃ k, cover k = .inl i ∨ cover k = .inr j) :
    negIdx (probe T φ) ≤ below φ + Fintype.card r ∧ below φ ≤ negIdx (probe T φ) + Fintype.card r := by
  classical
  set T₀ : Matrix a b ℝ := of fun i j => if 0 < φ (.inl i) * φ (.inr j) then T i j else 0 with hT₀
  have h1 := count_uncut T₀ φ h0 fun i j h => by
    by_contra hn; exact h (by simp [hT₀, hn])
  let L : (a ⊕ b → ℝ) →ₗ[ℝ] (r → ℝ) := LinearMap.funLeft ℝ ℝ cover
  have key : ∀ x, L x = 0 → q (probe T φ) x = q (probe T₀ φ) x := by
    intro x hx
    rw [← Sum.elim_comp_inl_inr x, q_probe, q_probe]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : 0 < φ (.inl i) * φ (.inr j)
    · simp [hT₀, hp]
    · by_cases ht : T i j = 0
      · simp [hT₀, hp, ht]
      · have hneg : φ (.inl i) * φ (.inr j) < 0 :=
          lt_of_le_of_ne (not_lt.1 hp) (mul_ne_zero (h0 _) (h0 _))
        obtain ⟨k, hk⟩ := hc i j ht hneg
        have hz : x (cover k) = 0 := congrFun hx k
        rcases hk with hk | hk <;> rw [hk] at hz <;> simp [hT₀, hp, hz]
  rw [← h1.1]
  exact ⟨Dirac.negIdx_codim _ _ L key, Dirac.negIdx_codim _ _ L fun x hx => (key x hx).symm⟩

/-! ## Every step is an orbital -/

/-- **Every radical is met.** Move the probe from outside the molecule on one side to outside on the other
side in any continuous way. Then every one of the `N* - N°` extra levels passes through `E`. -/
theorem every_radical_is_met (T : Matrix a b ℝ) {φ : ℝ → a ⊕ b → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (h0 : ∀ x, 0 < φ 0 x) (h1 : ∀ x, φ 1 x < 0) {j : ℕ} (hj : Fintype.card b ≤ j)
    (hj' : j < Fintype.card a) : ∃ t ∈ Icc (0 : ℝ) 1,
      negIdx (probe T (φ t)) ≤ j ∧ j < negIdx (probe T (φ t)) + zeroIdx (probe T (φ t)) := by
  have c0 := (count_outside T (φ 0)).1 h0
  have c1 := (count_outside T (φ 1)).2 h1
  simp only [LPI, Prod.mk.injEq] at c0 c1
  have hc : ContinuousOn (fun t => probe T (φ t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have : Continuous fun f : a ⊕ b → ℝ => probe T f := by
      refine continuous_matrix fun x y => ?_
      rcases x with x | x <;> rcases y with y | y <;> simp only [probe, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply] <;>
        (try split_ifs) <;> fun_prop
    exact this.comp_continuousOn hφ
  have := path_touches hc (fun t _ => probe_symm T _) (j := j) (by omega) (by omega)
  rwa [uIcc_of_le zero_le_one] at this

/-- **Hidden radicals.** If the molecule has as many starred as unstarred atoms, the usual count shows
nothing. But if the count inside differs from the count outside at some place, there is an unpaired
orbital on the way in and another one on the way out. -/
theorem hidden_radicals (T : Matrix a b ℝ) (hab : Fintype.card a = Fintype.card b) {φ : ℝ → a ⊕ b → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (h0 : ∀ x, 0 < φ 0 x) (h1 : ∀ x, φ 1 x < 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : negIdx (probe T (φ t)) ≠ Fintype.card a) :
    (∃ s ∈ Icc 0 t, zeroIdx (probe T (φ s)) ≠ 0) ∧ ∃ s ∈ Icc t 1, zeroIdx (probe T (φ s)) ≠ 0 := by
  have c0 := (count_outside T (φ 0)).1 h0
  have c1 := (count_outside T (φ 1)).2 h1
  simp only [LPI, Prod.mk.injEq] at c0 c1
  have hc : Continuous fun f : a ⊕ b → ℝ => probe T f := by
    refine continuous_matrix fun x y => ?_
    rcases x with x | x <;> rcases y with y | y <;> simp only [probe, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply] <;>
      (try split_ifs) <;> fun_prop
  have key : ∀ u v : ℝ, Icc u v ⊆ Icc 0 1 → u ≤ v →
      negIdx (probe T (φ u)) ≠ negIdx (probe T (φ v)) → ∃ s ∈ Icc u v, zeroIdx (probe T (φ s)) ≠ 0 := by
    intro u v huv hle hd
    by_contra hno
    push Not at hno
    have := one_law ((isPreconnected_Icc (a := u) (b := v)).image _ (hc.comp_continuousOn (hφ.mono huv)))
      (by rintro _ ⟨s, _, rfl⟩; exact probe_symm T _) (by rintro _ ⟨s, hs, rfl⟩; exact hno s hs)
      ⟨u, left_mem_Icc.2 hle, rfl⟩ ⟨v, right_mem_Icc.2 hle, rfl⟩
    exact hd (congrArg Prod.fst this)
  exact ⟨key 0 t (Icc_subset_Icc le_rfl ht.2) ht.1 (by omega),
    key t 1 (Icc_subset_Icc ht.1 le_rfl) ht.2 (by omega)⟩

/-- **What a step is.** If the count changes at a probe `φ`, there is an orbital `(x, y)` whose distance from
`E` and whose distance from the border of the region are equal, atom by atom (`T y = -φ x`, `Tᵀ x = φ y`),
and both are small: `2 ‖H ψ‖² ≤ ℓ Δ ‖ψ‖²`, where `Δ` bounds the sum of the bonds at an atom and `ℓ` the change of
`φ` along a bond. With `φ = κ (place - z)` the product of the error in energy and the width in space is at most
`Δ × (bond length) / 2` for every zoom `κ`: an uncertainty relation read backwards. -/
theorem step_orbital (T : Matrix a b ℝ) (φ : a ⊕ b → ℝ) (h : zeroIdx (probe T φ) ≠ 0) {ℓ Δ : ℝ}
    (hℓ : ∀ i j, T i j ≠ 0 → |φ (.inr j) - φ (.inl i)| ≤ ℓ) (hℓ0 : 0 ≤ ℓ)
    (h1 : ∀ i, ∑ j, |T i j| ≤ Δ) (h2 : ∀ j, ∑ i, |T i j| ≤ Δ) :
    ∃ (x : a → ℝ) (y : b → ℝ), (x ≠ 0 ∨ y ≠ 0) ∧ (∀ i, (T *ᵥ y) i = -φ (.inl i) * x i) ∧
      (∀ j, (Tᵀ *ᵥ x) j = φ (.inr j) * y j) ∧
      2 * (∑ i, (T *ᵥ y) i ^ 2 + ∑ j, (Tᵀ *ᵥ x) j ^ 2) ≤ ℓ * Δ * (∑ i, x i ^ 2 + ∑ j, y j ^ 2) := by
  have hr : (probe T φ).rank < Fintype.card (a ⊕ b) := by
    have := (probe T φ).rank_le_card_width
    unfold zeroIdx at h; omega
  have hk : LinearMap.ker (probe T φ).mulVecLin ≠ ⊥ := by
    intro hb
    have r := LinearMap.finrank_range_add_finrank_ker (probe T φ).mulVecLin
    rw [hb, finrank_bot, finrank_fintype_fun_eq_card] at r
    have e : (probe T φ).rank = finrank ℝ (LinearMap.range (probe T φ).mulVecLin) := rfl
    omega
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hψ' : probe T φ *ᵥ ψ = 0 := hψ
  set x : a → ℝ := ψ ∘ Sum.inl with hx
  set y : b → ℝ := ψ ∘ Sum.inr with hy
  rw [← Sum.elim_comp_inl_inr ψ, probe, fromBlocks_mulVec] at hψ'
  have e1 : ∀ i, (T *ᵥ y) i = -φ (.inl i) * x i := fun i => by
    have := congrFun hψ' (.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, mulVec_diagonal, Pi.zero_apply, Sum.elim_comp_inl,
      Sum.elim_comp_inr] at this
    linarith
  have e2 : ∀ j, (Tᵀ *ᵥ x) j = φ (.inr j) * y j := fun j => by
    have := congrFun hψ' (.inr j)
    simp only [Sum.elim_inr, Pi.add_apply, neg_mulVec, Pi.neg_apply, mulVec_diagonal, Pi.zero_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr] at this
    linarith
  refine ⟨x, y, ?_, e1, e2, ?_⟩
  · by_contra hne
    push Not at hne
    exact hψ0 (by rw [← Sum.elim_comp_inl_inr ψ, ← hx, ← hy, hne.1, hne.2]; ext (i | i) <;> rfl)
  · have s1 : ∑ i, (T *ᵥ y) i ^ 2 = ∑ i, ∑ j, -φ (.inl i) * (T i j * x i * y j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]; nth_rw 1 [e1 i]
      rw [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j, (Tᵀ *ᵥ x) j ^ 2 = ∑ i, ∑ j, φ (.inr j) * (T i j * x i * y j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]; nth_rw 1 [e2 j]
      rw [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply]; ring
    have bound : ∀ i j, 2 * ((φ (.inr j) - φ (.inl i)) * (T i j * x i * y j)) ≤
        ℓ * (|T i j| * x i ^ 2 + |T i j| * y j ^ 2) := by
      intro i j
      by_cases ht : T i j = 0
      · simp [ht]
      have k1 := hℓ i j ht
      have k2 : 2 * |x i * y j| ≤ x i ^ 2 + y j ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |y j|), sq_abs (x i), sq_abs (y j)]
      calc 2 * ((φ (.inr j) - φ (.inl i)) * (T i j * x i * y j))
          ≤ 2 * |(φ (.inr j) - φ (.inl i)) * (T i j * x i * y j)| := by
            have := le_abs_self ((φ (.inr j) - φ (.inl i)) * (T i j * x i * y j)); linarith
        _ = |φ (.inr j) - φ (.inl i)| * (|T i j| * (2 * |x i * y j|)) := by
            rw [abs_mul, show T i j * x i * y j = T i j * (x i * y j) by ring, abs_mul]; ring
        _ ≤ ℓ * (|T i j| * (x i ^ 2 + y j ^ 2)) := by gcongr
        _ = _ := by ring
    have t1 : ∑ i, ∑ j, |T i j| * x i ^ 2 ≤ Δ * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
    have t2 : ∑ i, ∑ j, |T i j| * y j ^ 2 ≤ Δ * ∑ j, y j ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h2 j) (sq_nonneg _)
    calc 2 * (∑ i, (T *ᵥ y) i ^ 2 + ∑ j, (Tᵀ *ᵥ x) j ^ 2)
        = ∑ i, ∑ j, 2 * ((φ (.inr j) - φ (.inl i)) * (T i j * x i * y j)) := by
          rw [s1, s2, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, ℓ * (|T i j| * x i ^ 2 + |T i j| * y j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j
      _ = ℓ * (∑ i, ∑ j, |T i j| * x i ^ 2 + ∑ i, ∑ j, |T i j| * y j ^ 2) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ ℓ * (Δ * ∑ i, x i ^ 2 + Δ * ∑ j, y j ^ 2) := by gcongr
      _ = _ := by ring
end VIF
