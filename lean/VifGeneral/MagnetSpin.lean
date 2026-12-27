import VifGeneral.Magnet
/-! # The magnet, part 3: the lowest energy is reached; turning one spin commutes with the Hamiltonian -/
set_option linter.unusedSectionVars false
open Matrix Module ComplexConjugate
namespace VIF.Magnet
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

section reached
open scoped ComplexOrder MatrixOrder
namespace Molecule
variable (m : Molecule L ℓ)

lemma continuous_nrm : Continuous (nrm : Mat L → ℝ) := by
  unfold nrm; fun_prop
lemma continuous_en : Continuous (m.en : Mat L → ℝ) := by
  unfold en ham ip; fun_prop

/-- **The lowest energy with `a` spin-up electrons is reached.** -/
theorem exists_lowest {a : ℕ} (ha : a ≤ L) :
    ∃ (e : ℝ) (Ψ : Mat L), m.Floor a e ∧ Supp a Ψ ∧ Ψ ≠ 0 ∧ m.ham Ψ = (e : ℂ) • Ψ := by
  have hK : IsCompact {Ψ : Mat L | ∀ s t, Ψ s t ∈ Metric.closedBall (0 : ℂ) 1} := by
    have := isCompact_univ_pi (fun _ : Occ L => isCompact_univ_pi
      (fun _ : Occ L => isCompact_closedBall (0 : ℂ) 1))
    have e : {Ψ : Mat L | ∀ s t, Ψ s t ∈ Metric.closedBall (0 : ℂ) 1} =
        Set.univ.pi fun _ : Occ L => Set.univ.pi fun _ : Occ L => Metric.closedBall (0 : ℂ) 1 := by
      ext Ψ
      exact ⟨fun h s _ t _ => h s t, fun h s t => h s trivial t trivial⟩
    rw [e]; exact this
  have hC : IsClosed {Ψ : Mat L | Supp a Ψ ∧ nrm Ψ = 1} := by
    refine IsClosed.inter ?_ (isClosed_eq continuous_nrm continuous_const)
    have : {Ψ : Mat L | Supp a Ψ} = ⋂ s : Occ L, ⋂ t : Occ L, {Ψ : Mat L | ¬(s.card = a ∧ t.card = a) → Ψ s t = 0} := by
      ext Ψ; simp only [Supp, Set.mem_iInter, Set.mem_ofPred_eq]
      exact forall₂_congr fun s t => not_imp_comm
    change IsClosed {Ψ : Mat L | Supp a Ψ}
    rw [this]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    by_cases h : s.card = a ∧ t.card = a
    · simp [h]
    · simp only [h, not_false_eq_true, true_imp_iff]
      exact isClosed_eq (by fun_prop) continuous_const
  have hS : IsCompact {Ψ : Mat L | Supp a Ψ ∧ nrm Ψ = 1} := by
    refine hK.of_isClosed_subset hC fun Ψ hΨ s t => ?_
    have h1 := hΨ.2
    rw [nrm_eq] at h1
    have h2 : ‖Ψ s t‖ ^ 2 ≤ 1 := by
      rw [← h1]
      exact (Finset.single_le_sum (f := fun t => ‖Ψ s t‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)).trans
        (Finset.single_le_sum (f := fun s => ∑ t, ‖Ψ s t‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s))
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (Ψ s t)]
  obtain ⟨s, hs⟩ : ∃ s : Occ L, s.card = a := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L))) (n := a) (by simpa using ha)
    exact ⟨s, hs⟩
  have hne : {Ψ : Mat L | Supp a Ψ ∧ nrm Ψ = 1}.Nonempty := by
    refine ⟨Matrix.single s s 1, fun t u h => ?_, ?_⟩
    · rw [Matrix.single_apply] at h
      have : s = t ∧ s = u := by by_contra h'; exact h (ite_eq_right h')
      rw [← this.1, ← this.2]; exact ⟨hs, hs⟩
    · unfold nrm; rw [conjTranspose_single]; simp
  obtain ⟨Ψ, hΨ, hmin⟩ := hS.exists_isMinOn hne m.continuous_en.continuousOn
  have hf : m.Floor a (m.en Ψ) := fun Φ hΦ => by
    by_cases h0 : nrm Φ = 0
    · have := nrm_zero h0
      subst this
      rw [h0, mul_zero, en, ham_symm]; unfold ip; simp [ham]
    · have hp : 0 < nrm Φ := lt_of_le_of_ne (nrm_nonneg Φ) (Ne.symm h0)
      set t := (Real.sqrt (nrm Φ))⁻¹
      have ht : t ^ 2 = (nrm Φ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hp.le]
      have z1 : m.en 0 = 0 := by unfold en ip; simp
      have z2 : nrm (0 : Mat L) = 0 := by unfold nrm; simp
      have e1 : m.en ((t : ℂ) • Φ) = (nrm Φ)⁻¹ * m.en Φ := by
        have := m.en_add_smul Φ 0 t
        rw [zero_add, z1, show m.ham 0 = 0 by simp [ham]] at this
        rw [this, ht]; unfold ip; simp
      have e2 : nrm ((t : ℂ) • Φ) = 1 := by
        have := nrm_add_smul Φ 0 t
        rw [zero_add, z2] at this
        rw [this, ht]; unfold ip; simp [h0]
      have := hmin (a := (t : ℂ) • Φ) ⟨supp_smul _ hΦ, e2⟩
      simp only [Set.mem_ofPred_eq, e1] at this
      calc m.en Ψ * nrm Φ ≤ (nrm Φ)⁻¹ * m.en Φ * nrm Φ := mul_le_mul_of_nonneg_right this hp.le
        _ = m.en Φ := by field_simp
  refine ⟨m.en Ψ, Ψ, hf, hΨ.1, ?_, m.lowest_solves hf hΨ.1 (by rw [hΨ.2, mul_one])⟩
  rintro rfl
  have := hΨ.2
  unfold nrm at this; simp at this
end Molecule
end reached

/-! ## Turning one spin -/

/-- one more spin-up electron, one more spin-down hole: the total spin is turned up by one step -/
noncomputable def raise (col : Fin L → ℝ) (Ψ : Mat L) : Mat L :=
  ∑ k, (col k : ℂ) • (toC (ann k)ᵀ * Ψ * toC (ann k))
/-- the total spin is turned down by one step -/
noncomputable def lower (col : Fin L → ℝ) (Ψ : Mat L) : Mat L :=
  ∑ k, (col k : ℂ) • (toC (ann k) * Ψ * toC (ann k)ᵀ)

lemma raise_term (k : Fin L) (Ψ : Mat L) (s t : Occ L) : (toC (ann k)ᵀ * Ψ * toC (ann k)) s t =
    if k ∈ s ∧ k ∈ t then (sg s k * sg t k : ℝ) * Ψ (s.erase k) (t.erase k) else 0 := by
  rw [mul_apply]
  by_cases ht : k ∈ t
  · rw [Finset.sum_eq_single (t.erase k) (fun q _ hq => by simp [toC_apply, ann, hq]) (by simp), mul_apply]
    by_cases hs : k ∈ s
    · rw [Finset.sum_eq_single (s.erase k) (fun q _ hq => by simp [toC_apply, ann, hq]) (by simp)]
      simp [toC_apply, ann, hs, ht]; ring
    · rw [Finset.sum_eq_zero fun q _ => by simp [toC_apply, ann, hs]]; simp [hs]
  · rw [Finset.sum_eq_zero fun q _ => by simp [toC_apply, ann, ht]]; simp [ht]

lemma ann_row (k : Fin L) (s q : Occ L) : ann k s q = if k ∉ s ∧ q = insert k s then sg s k else 0 := by
  unfold ann; rw [of_apply]
  by_cases h : k ∈ q ∧ s = q.erase k
  · have h1 : k ∉ s := by rw [h.2]; simp
    have h2 : q = insert k s := by rw [h.2, Finset.insert_erase h.1]
    rw [ite_eq_left h, ite_eq_left ⟨h1, h2⟩, h2, sg_insert_self]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h ⟨by rw [h2]; simp, by rw [h2, Finset.erase_insert h1]⟩

lemma lower_term (k : Fin L) (Ψ : Mat L) (s t : Occ L) : (toC (ann k) * Ψ * toC (ann k)ᵀ) s t =
    if k ∉ s ∧ k ∉ t then (sg s k * sg t k : ℝ) * Ψ (insert k s) (insert k t) else 0 := by
  rw [mul_apply]
  by_cases ht : k ∈ t
  · rw [Finset.sum_eq_zero fun q _ => by simp [toC_apply, ann_row, ht]]; simp [ht]
  · rw [Finset.sum_eq_single (insert k t) (fun q _ hq => by simp [toC_apply, ann_row, hq]) (by simp), mul_apply]
    by_cases hs : k ∈ s
    · rw [Finset.sum_eq_zero fun q _ => by simp [toC_apply, ann_row, hs]]; simp [hs]
    · rw [Finset.sum_eq_single (insert k s) (fun q _ hq => by simp [toC_apply, ann_row, hq]) (by simp)]
      simp [toC_apply, ann_row, hs, ht]; ring

lemma raise_diag (col : Fin L → ℝ) (Ψ : Mat L) (s : Occ L) :
    raise col Ψ s s = ∑ k ∈ s, (col k : ℂ) * Ψ (s.erase k) (s.erase k) := by
  unfold raise
  rw [Matrix.sum_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s),
    Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∈ s)) fun k hk => by
      rw [Matrix.smul_apply, raise_term]; simp [(Finset.mem_filter.1 hk).2], add_zero]
  refine Finset.sum_congr (by ext; simp) fun k hk => ?_
  rw [Matrix.smul_apply, raise_term]
  simp [hk, sg_sq]
lemma lower_diag (col : Fin L → ℝ) (Ψ : Mat L) (s : Occ L) :
    lower col Ψ s s = ∑ k ∈ sᶜ, (col k : ℂ) * Ψ (insert k s) (insert k s) := by
  unfold lower
  rw [Matrix.sum_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ s),
    Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∉ s)) fun k hk => by
      rw [Matrix.smul_apply, lower_term]; simp [not_not.1 (Finset.mem_filter.1 hk).2], add_zero]
  refine Finset.sum_congr (by ext; simp) fun k hk => ?_
  rw [Matrix.smul_apply, lower_term]
  simp [Finset.mem_compl.1 hk, sg_sq]

lemma supp_raise {a : ℕ} (col : Fin L → ℝ) {Ψ : Mat L} (h : Supp a Ψ) : Supp (a + 1) (raise col Ψ) := by
  intro s t hst
  unfold raise at hst
  rw [Matrix.sum_apply] at hst
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hst
  rw [Matrix.smul_apply, raise_term] at hk
  by_cases h1 : k ∈ s ∧ k ∈ t
  · rw [ite_eq_left h1] at hk
    have h2 := h _ _ (right_ne_zero_of_mul (right_ne_zero_of_smul hk))
    rw [Finset.card_erase_of_mem h1.1, Finset.card_erase_of_mem h1.2] at h2
    have := Finset.card_pos.2 ⟨k, h1.1⟩
    have := Finset.card_pos.2 ⟨k, h1.2⟩
    omega
  · rw [ite_eq_right h1, smul_zero] at hk; exact absurd rfl hk
lemma supp_lower {a : ℕ} (col : Fin L → ℝ) {Ψ : Mat L} (h : Supp (a + 1) Ψ) : Supp a (lower col Ψ) := by
  intro s t hst
  unfold lower at hst
  rw [Matrix.sum_apply] at hst
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hst
  rw [Matrix.smul_apply, lower_term] at hk
  by_cases h1 : k ∉ s ∧ k ∉ t
  · rw [ite_eq_left h1] at hk
    have h2 := h _ _ (right_ne_zero_of_mul (right_ne_zero_of_smul hk))
    rw [Finset.card_insert_of_notMem h1.1, Finset.card_insert_of_notMem h1.2] at h2
    omega
  · rw [ite_eq_right h1, smul_zero] at hk; exact absurd rfl hk

/-! ### The energy does not depend on the direction of the spin -/

lemma hop_cre (x y k : Fin L) : hop x y * (ann k)ᵀ = (ann k)ᵀ * hop x y + if y = k then (ann x)ᵀ else 0 := by
  have h1 := car y k
  have h2 : (ann k)ᵀ * (ann x)ᵀ + (ann x)ᵀ * (ann k)ᵀ = (0 : Matrix (Occ L) (Occ L) ℝ) := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_add, car', transpose_zero]
  unfold hop
  have h3 : ann y * (ann k)ᵀ = (if y = k then 1 else 0) - (ann k)ᵀ * ann y := eq_sub_of_add_eq h1
  have h4 : (ann x)ᵀ * (ann k)ᵀ = -((ann k)ᵀ * (ann x)ᵀ) := by
    rw [add_comm] at h2; exact eq_neg_of_add_eq_zero_left h2
  rw [Matrix.mul_assoc, h3, Matrix.mul_sub, ← Matrix.mul_assoc, h4, Matrix.neg_mul, sub_neg_eq_add,
    Matrix.mul_assoc, add_comm]
  congr 1
  split_ifs <;> simp
lemma ann_hop (x y k : Fin L) : ann k * hop x y = hop x y * ann k + if x = k then ann y else 0 := by
  have := congrArg transpose (hop_cre y x k)
  rw [transpose_mul, transpose_add, transpose_mul, transpose_transpose, hop_transpose] at this
  rw [this]; congr 1
  split_ifs <;> simp

lemma toC_ite (p : Prop) [Decidable p] (A : Matrix (Occ L) (Occ L) ℝ) :
    toC (if p then A else 0) = if p then toC A else 0 := by
  split_ifs
  · rfl
  · ext; simp [toC_apply]

/-- hopping along a line between the two colours does not notice the direction of the spin -/
lemma hop_raise (col : Fin L → ℝ) {x y : Fin L} (hxy : col x + col y = 0) (Ψ : Mat L) :
    toC (hop x y) * raise col Ψ + raise col Ψ * toC (hop x y) =
      raise col (toC (hop x y) * Ψ + Ψ * toC (hop x y)) := by
  have e1 : ∀ k, toC (hop x y) * (toC (ann k)ᵀ * Ψ * toC (ann k)) =
      toC (ann k)ᵀ * (toC (hop x y) * Ψ) * toC (ann k)
        + if y = k then toC (ann x)ᵀ * Ψ * toC (ann k) else 0 := fun k => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← toC_mul, hop_cre, toC_add, toC_mul, toC_ite]
    split_ifs <;> simp only [Matrix.add_mul, Matrix.mul_assoc, add_zero]
  have e2 : ∀ k, toC (ann k)ᵀ * Ψ * toC (ann k) * toC (hop x y) =
      toC (ann k)ᵀ * (Ψ * toC (hop x y)) * toC (ann k)
        + if x = k then toC (ann k)ᵀ * Ψ * toC (ann y) else 0 := fun k => by
    rw [Matrix.mul_assoc, ← toC_mul, ann_hop, toC_add, toC_mul, toC_ite]
    split_ifs <;> simp only [Matrix.mul_add, Matrix.mul_assoc, add_zero]
  unfold raise
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_smul, Matrix.smul_mul, e1, e2, Matrix.mul_add, Matrix.add_mul, smul_add]
  simp only [Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : (col y : ℂ) • (toC (ann x)ᵀ * Ψ * toC (ann y)) + (col x : ℂ) • (toC (ann x)ᵀ * Ψ * toC (ann y)) = 0 := by
    rw [← add_smul]; norm_cast; rw [add_comm, hxy]; simp
  rw [add_add_add_comm, this, add_zero]

lemma dn_raise (i k : Fin L) (Ψ : Mat L) : dn i * (toC (ann k)ᵀ * Ψ * toC (ann k)) * dn i =
    toC (ann k)ᵀ * (dn i * Ψ * dn i) * toC (ann k) := by
  ext s t
  rw [raise_term]
  unfold dn
  rw [mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul, raise_term]
  by_cases h : k ∈ s ∧ k ∈ t
  · rw [ite_eq_left h, ite_eq_left h]
    have : (occ i s : ℂ) * occ i t = occ i (s.erase k) * occ i (t.erase k) := by
      norm_cast; unfold occ
      by_cases hik : i = k
      · subst hik; simp [h.1, h.2]
      · simp [hik]
    linear_combination ((sg s k * sg t k : ℝ) : ℂ) * Ψ (s.erase k) (t.erase k) * this
  · rw [ite_eq_right h, ite_eq_right h]; simp

lemma raise_add (col : Fin L → ℝ) (Φ Ψ : Mat L) : raise col (Φ + Ψ) = raise col Φ + raise col Ψ := by
  unfold raise; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
lemma raise_smul (col : Fin L → ℝ) (z : ℂ) (Ψ : Mat L) : raise col (z • Ψ) = z • raise col Ψ := by
  unfold raise; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
lemma raise_neg (col : Fin L → ℝ) (Ψ : Mat L) : raise col (-Ψ) = -raise col Ψ := by
  rw [← neg_one_smul ℂ, raise_smul, neg_one_smul]
lemma raise_sub (col : Fin L → ℝ) (Φ Ψ : Mat L) : raise col (Φ - Ψ) = raise col Φ - raise col Ψ := by
  rw [sub_eq_add_neg, raise_add, raise_neg, sub_eq_add_neg]
lemma raise_sum (col : Fin L → ℝ) {ι : Type} (s : Finset ι) (Ψ : ι → Mat L) :
    raise col (∑ i ∈ s, Ψ i) = ∑ i ∈ s, raise col (Ψ i) := by
  unfold raise; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]

namespace Molecule
variable (m : Molecule L ℓ)
lemma col_add (l : ℓ) : m.col (m.hd l) + m.col (m.tl l) = 0 := by
  have h1 := m.hc (m.hd l); have h2 := m.ho l
  have : m.col (m.hd l) * (m.col (m.hd l) + m.col (m.tl l)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rw [h] at h1; norm_num at h1
  · exact h

/-- **Turning the spin commutes with the Hamiltonian.** -/
theorem ham_raise (Ψ : Mat L) : m.ham (raise m.col Ψ) = raise m.col (m.ham Ψ) := by
  have kl : ∀ Φ : Mat L, m.K * Φ + Φ * m.K = ∑ l, (m.b l : ℂ) •
      ((toC (hop (m.hd l) (m.tl l)) * Φ + Φ * toC (hop (m.hd l) (m.tl l)))
        + (toC (hop (m.tl l) (m.hd l)) * Φ + Φ * toC (hop (m.tl l) (m.hd l)))) := fun Φ => by
    rw [K_eq, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.add_mul, Matrix.mul_add]
    congr 1; abel
  have h1 : m.K * raise m.col Ψ + raise m.col Ψ * m.K = raise m.col (m.K * Ψ + Ψ * m.K) := by
    rw [kl, kl, raise_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hop_raise _ (m.col_add l), hop_raise _ (by rw [add_comm]; exact m.col_add l), raise_smul, ← raise_add]
  have h2 : ∀ i, dn i * raise m.col Ψ * dn i = raise m.col (dn i * Ψ * dn i) := fun i => by
    unfold raise
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, dn_raise]
  unfold ham
  rw [h1, raise_sub, raise_neg, raise_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h2, raise_smul]

lemma ip_raise (Φ Ψ : Mat L) (col : Fin L → ℝ) : ip (raise col Φ) Ψ = ip Φ (lower col Ψ) := by
  rw [ip_star]
  unfold raise lower
  rw [ip_sum, ip_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ip_smul, ip_smul, map_mul, Complex.conj_ofReal, ← ip_star, ip_right, ip_left, toC_star, toC_star,
    transpose_transpose, Matrix.mul_assoc]

theorem ham_lower (Ψ : Mat L) : m.ham (lower m.col Ψ) = lower m.col (m.ham Ψ) := by
  have h : ∀ Φ, ip Φ (m.ham (lower m.col Ψ)) = ip Φ (lower m.col (m.ham Ψ)) := fun Φ => by
    rw [ham_symm, ← ip_raise, ← ham_raise, ← ham_symm, ip_raise]
  refine sub_eq_zero.1 (nrm_zero ?_)
  rw [← ip_self, ip_sub, h, sub_self]; rfl
end Molecule
end VIF.Magnet
