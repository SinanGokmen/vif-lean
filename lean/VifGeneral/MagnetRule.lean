import VifGeneral.MagnetLowest
import VifGeneral.MagnetSpin
/-! # The magnet, part 4: the spin of a molecule is the difference of its two colours -/
set_option linter.unusedSectionVars false
open Matrix Module ComplexConjugate
open scoped ComplexOrder
namespace VIF.Magnet
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

/-! ## The weights of the reference magnet -/

/-- number of atoms of colour `c` among the atoms `s` -/
noncomputable def cnt (col : Fin L → ℝ) (c : ℝ) (s : Occ L) : ℕ := (s.filter fun k => col k = c).card
/-- weight of an arrangement in the state in which each colour forms one large spin -/
noncomputable def wgt (col : Fin L → ℝ) (s : Occ L) : ℝ :=
  (cnt col 1 s).factorial * (cnt col (-1) s).factorial

section weights
variable {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1)
include hc

lemma col_or (k : Fin L) : col k = 1 ∨ col k = -1 := mul_self_eq_one_iff.1 (hc k)
lemma cnt_add (s : Occ L) : cnt col 1 s + cnt col (-1) s = s.card := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun k => col k = 1)]
  congr 2
  refine Finset.filter_congr fun k _ => ⟨fun h => by rw [h]; norm_num, fun h => (col_or hc k).resolve_left h⟩
omit hc in
lemma cnt_compl (c : ℝ) (s : Occ L) : cnt col c s + cnt col c sᶜ = cnt col c Finset.univ := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
  exact Finset.disjoint_filter_filter (disjoint_compl_right)
omit hc in
lemma cnt_le (c : ℝ) (s : Occ L) : cnt col c s ≤ cnt col c Finset.univ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
omit hc in
lemma cnt_erase_same {c : ℝ} {s : Occ L} {k : Fin L} (hk : k ∈ s) (h : col k = c) :
    cnt col c (s.erase k) = cnt col c s - 1 := by
  unfold cnt; rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hk, h⟩)]
omit hc in
lemma cnt_erase_other {c : ℝ} {s : Occ L} {k : Fin L} (h : col k ≠ c) :
    cnt col c (s.erase k) = cnt col c s := by
  unfold cnt
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro h'; exact h (Finset.mem_filter.1 h').2
omit hc in
lemma wgt_pos (s : Occ L) : 0 < wgt col s := by unfold wgt; positivity

/-- the two colours balance each other in the reference magnet -/
lemma wgt_sum {s : Occ L} (h1 : 0 < cnt col 1 s) (h2 : 0 < cnt col (-1) s) :
    ∑ k ∈ s, col k * wgt col (s.erase k) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => col k = 1)]
  have e1 : ∑ k ∈ s.filter (fun k => col k = 1), col k * wgt col (s.erase k) = wgt col s := by
    rw [Finset.sum_congr rfl fun k hk => by
      have hk := Finset.mem_filter.1 hk
      rw [wgt, cnt_erase_same hk.1 hk.2, cnt_erase_other (by rw [hk.2]; norm_num), hk.2, one_mul],
      Finset.sum_const, nsmul_eq_mul]
    change ((cnt col 1 s : ℕ) : ℝ) * _ = _
    rw [← mul_assoc]; unfold wgt; congr 1
    exact_mod_cast Nat.mul_factorial_pred h1.ne'
  have e2 : ∑ k ∈ s.filter (fun k => ¬ col k = 1), col k * wgt col (s.erase k) = -wgt col s := by
    have : s.filter (fun k => ¬ col k = 1) = s.filter fun k => col k = -1 :=
      Finset.filter_congr fun k _ => ⟨fun h => (col_or hc k).resolve_left h, fun h => by rw [h]; norm_num⟩
    rw [this, Finset.sum_congr rfl fun k hk => by
      have hk := Finset.mem_filter.1 hk
      rw [wgt, cnt_erase_same hk.1 hk.2, cnt_erase_other (by rw [hk.2]; norm_num), hk.2, neg_one_mul],
      Finset.sum_const, nsmul_eq_mul]
    change ((cnt col (-1) s : ℕ) : ℝ) * _ = _
    rw [mul_neg, mul_left_comm]; unfold wgt; congr 2
    exact_mod_cast Nat.mul_factorial_pred h2.ne'
  rw [e1, e2, add_neg_cancel]
end weights

/-- adding an electron to all arrangements without it, or looking at all arrangements with it -/
lemma swap_sum (G : Fin L → Occ L → Occ L → ℂ) :
    ∑ s, ∑ k ∈ sᶜ, G k s (insert k s) = ∑ s, ∑ k ∈ s, G k (s.erase k) s := by
  have e1 : ∑ s : Occ L, ∑ k ∈ sᶜ, G k s (insert k s)
      = ∑ k : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Occ L => k ∉ s), G k s (insert k s) :=
    Finset.sum_comm' (by simp)
  have e2 : ∑ s : Occ L, ∑ k ∈ s, G k (s.erase k) s
      = ∑ k : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Occ L => k ∈ s), G k (s.erase k) s :=
    Finset.sum_comm' (by simp)
  rw [e1, e2]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_nbij' (insert k) (·.erase k) (by simp) (by simp) ?_ ?_ ?_
  · intro s hs; exact Finset.erase_insert (Finset.mem_filter.1 hs).2
  · intro s hs; exact Finset.insert_erase (Finset.mem_filter.1 hs).2
  · intro s hs; rw [Finset.erase_insert (Finset.mem_filter.1 hs).2]

lemma lower_weight {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) {a : ℕ} {Q : Mat L} (hs : Supp (a + 1) Q)
    (h1 : cnt col 1 Finset.univ ≤ a) (h2 : cnt col (-1) Finset.univ ≤ a) :
    ∑ s, (wgt col s : ℂ) * lower col Q s s = 0 := by
  have := swap_sum fun k s s' => (wgt col s : ℂ) * ((col k : ℂ) * Q s' s')
  simp only [lower_diag, Finset.mul_sum]
  rw [this]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : Q s s = 0
  · simp [h]
  · have hcard := (hs s s h).1
    have h3 := cnt_add hc s
    have h4 := cnt_le (col := col) 1 s
    have h5 := cnt_le (col := col) (-1) s
    have := wgt_sum hc (s := s) (by omega) (by omega)
    rw [Finset.sum_congr rfl fun k _ => (show (wgt col (s.erase k) : ℂ) * ((col k : ℂ) * Q s s)
      = ((col k * wgt col (s.erase k) : ℝ) : ℂ) * Q s s by push_cast; ring), ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, this]; simp

lemma raise_weight {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) {a : ℕ} {P : Mat L} (hs : Supp a P)
    (h1 : a + 1 ≤ cnt col 1 Finset.univ) (h2 : a + 1 ≤ cnt col (-1) Finset.univ) :
    ∑ s, (wgt col sᶜ : ℂ) * raise col P s s = 0 := by
  have := swap_sum fun k s s' => (wgt col s'ᶜ : ℂ) * ((col k : ℂ) * P s s)
  simp only [raise_diag, Finset.mul_sum]
  rw [← this]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : P s s = 0
  · simp [h]
  · have hcard := (hs s s h).1
    have h3 := cnt_add hc s
    have h4 := cnt_compl (col := col) 1 s
    have h5 := cnt_compl (col := col) (-1) s
    have := wgt_sum hc (s := sᶜ) (by omega) (by omega)
    rw [Finset.sum_congr rfl fun k _ => (show (wgt col (insert k s)ᶜ : ℂ) * ((col k : ℂ) * P s s)
      = ((col k * wgt col (sᶜ.erase k) : ℝ) : ℂ) * P s s by
        rw [Finset.compl_insert]; push_cast; ring), ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, this]; simp

namespace Molecule
variable (m : Molecule L ℓ)

/-- the lowest energy with `a` spin-up electrons at half filling -/
noncomputable def E (a : ℕ) : ℝ := if h : a ≤ L then (m.exists_lowest h).choose else 0

lemma E_spec {a : ℕ} (ha : a ≤ L) :
    ∃ Ψ : Mat L, m.Floor a (m.E a) ∧ Supp a Ψ ∧ Ψ ≠ 0 ∧ m.ham Ψ = (m.E a : ℂ) • Ψ := by
  unfold E; rw [dite_eq_left ha]; exact (m.exists_lowest ha).choose_spec

lemma floor_E {a : ℕ} (ha : a ≤ L) : m.Floor a (m.E a) := by obtain ⟨_, h, _⟩ := m.E_spec ha; exact h

/-- the lowest state can be chosen positive -/
theorem ground {a : ℕ} (ha : a ≤ L) :
    ∃ P : Mat L, P.PosSemidef ∧ Supp a P ∧ P ≠ 0 ∧ m.ham P = (m.E a : ℂ) • P := by
  obtain ⟨Ψ, hf, hs, h0, he⟩ := m.E_spec ha
  have herm : ∀ Φ : Mat L, Supp a Φ → Φᴴ = Φ → m.ham Φ = (m.E a : ℂ) • Φ → Φ ≠ 0 →
      ∃ P : Mat L, P.PosSemidef ∧ Supp a P ∧ P ≠ 0 ∧ m.ham P = (m.E a : ℂ) • P := fun Φ hs hh he h0 => by
    rcases m.one_sign hf hs hh he with p | p
    · exact ⟨Φ, p, hs, h0, he⟩
    · exact ⟨-Φ, p, by have := supp_smul (-1) hs; rwa [neg_one_smul] at this, neg_ne_zero.2 h0,
        by rw [← neg_one_smul ℂ, ham_smul, he, smul_comm]⟩
  have he' : m.ham Ψᴴ = (m.E a : ℂ) • Ψᴴ := by
    rw [← ham_star, he, conjTranspose_smul]; simp
  by_cases h1 : Ψ + Ψᴴ = 0
  · refine herm (Complex.I • Ψ) (supp_smul _ hs) ?_ (by rw [ham_smul, he, smul_comm])
      (smul_ne_zero Complex.I_ne_zero h0)
    rw [conjTranspose_smul, ← neg_eq_of_add_eq_zero_right h1]; simp
  · exact herm (Ψ + Ψᴴ) (supp_add hs (supp_star hs))
      (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm])
      (by rw [ham_add, he, he', smul_add]) h1

lemma E_le {a : ℕ} (ha : a ≤ L) {Φ : Mat L} (hs : Supp a Φ) (h0 : Φ ≠ 0) {e : ℝ}
    (h : m.ham Φ = (e : ℂ) • Φ) : m.E a ≤ e := by
  have := m.floor_E ha Φ hs
  rw [m.en_of_solves h] at this
  exact le_of_mul_le_mul_right this (nrm_pos h0)

/-- one more spin can be turned up as long as one colour has room for all spin-up electrons -/
lemma raise_ne {a : ℕ} {P : Mat L} (pP : P.PosSemidef) (hs : Supp a P) (h0 : P ≠ 0) {e : ℝ}
    (he : m.ham P = (e : ℂ) • P) {c : ℝ} (hc : c ≠ 0) (h : a + 1 ≤ cnt m.col c Finset.univ) :
    raise m.col P ≠ 0 := by
  obtain ⟨s, hs1, hs2⟩ := Finset.exists_subset_card_eq h
  intro hz
  have h1 : raise m.col P s s = 0 := by rw [hz]; rfl
  have h2 : ∀ k ∈ s, m.col k = c := fun k hk => (Finset.mem_filter.1 (hs1 hk)).2
  rw [raise_diag, Finset.sum_congr rfl fun k hk => by rw [h2 k hk], ← Finset.mul_sum] at h1
  have h3 : 0 < ∑ k ∈ s, P (s.erase k) (s.erase k) :=
    Finset.sum_pos (fun k hk => m.diag_pos pP hs he h0 (by rw [Finset.card_erase_of_mem hk, hs2]; rfl))
      (Finset.card_pos.1 (by omega))
  rcases mul_eq_zero.1 h1 with h4 | h4
  · exact hc (by exact_mod_cast h4)
  · exact h3.ne' h4

/-- one more spin can be turned down as long as the spin-up electrons fill one colour -/
lemma lower_ne {a : ℕ} {Q : Mat L} (pQ : Q.PosSemidef) (hs : Supp (a + 1) Q) (h0 : Q ≠ 0) {e : ℝ}
    (he : m.ham Q = (e : ℂ) • Q) {c : ℝ} (hc : c = 1 ∨ c = -1) (h : cnt m.col c Finset.univ ≤ a) (ha : a + 1 ≤ L) :
    lower m.col Q ≠ 0 := by
  obtain ⟨s, hs1, _, hs2⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.filter fun k => m.col k = c)) h (by simp; omega)
  intro hz
  have h1 : lower m.col Q s s = 0 := by rw [hz]; rfl
  have h2 : ∀ k ∈ sᶜ, m.col k = -c := fun k hk => by
    have h3 : m.col k ≠ c := fun h' => Finset.mem_compl.1 hk (hs1 (Finset.mem_filter.2 ⟨Finset.mem_univ k, h'⟩))
    rcases col_or m.hc k with h4 | h4 <;> rcases hc with h5 | h5 <;> rw [h5] at h3 ⊢ <;>
      first | exact absurd h4 h3 | linarith
  rw [lower_diag, Finset.sum_congr rfl fun k hk => by rw [h2 k hk], ← Finset.mul_sum] at h1
  have h3 : 0 < ∑ k ∈ sᶜ, Q (insert k s) (insert k s) := by
    refine Finset.sum_pos (fun k hk => m.diag_pos pQ hs he h0 ?_) (Finset.card_pos.1 ?_)
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hk), hs2]
    · rw [Finset.card_compl, hs2, Fintype.card_fin]; omega
  rcases mul_eq_zero.1 h1 with h4 | h4
  · have : -c = 0 := by exact_mod_cast h4
    rcases hc with h5 | h5 <;> rw [h5] at this <;> norm_num at this
  · exact h3.ne' h4

lemma E_up {a : ℕ} {c : ℝ} (hc : c ≠ 0) (h : a + 1 ≤ cnt m.col c Finset.univ) : m.E (a + 1) ≤ m.E a := by
  have hL : cnt m.col c Finset.univ ≤ L := by
    unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨P, pP, hs, h0, he⟩ := m.ground (a := a) (by omega)
  exact m.E_le (by omega) (supp_raise _ hs) (m.raise_ne pP hs h0 he hc h) (by rw [ham_raise, he, raise_smul])

lemma lower_smul (col : Fin L → ℝ) (z : ℂ) (Ψ : Mat L) : lower col (z • Ψ) = z • lower col Ψ := by
  unfold lower; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

lemma E_down {a : ℕ} {c : ℝ} (hc : c = 1 ∨ c = -1) (h : cnt m.col c Finset.univ ≤ a) (ha : a + 1 ≤ L) :
    m.E a ≤ m.E (a + 1) := by
  obtain ⟨Q, pQ, hs, h0, he⟩ := m.ground ha
  exact m.E_le (by omega) (supp_lower _ hs) (m.lower_ne pQ hs h0 he hc h ha) (by rw [ham_lower, he, lower_smul])

/-- a state whose weighted diagonal sum is zero is not a multiple of the positive lowest state -/
lemma no_multiple {a : ℕ} {P : Mat L} (pP : P.PosSemidef) (hs : Supp a P) (h0 : P ≠ 0) {e : ℝ}
    (he : m.ham P = (e : ℂ) • P) (w : Occ L → ℝ) (hw : ∀ s, 0 < w s) {z : ℂ}
    (h : ∑ s, (w s : ℂ) * (z • P) s s = 0) : z = 0 := by
  have h1 : ∑ s, (w s : ℂ) * (z • P) s s = z * ∑ s, (w s : ℂ) * P s s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1] at h
  refine (mul_eq_zero.1 h).resolve_right (ne_of_gt ?_)
  obtain ⟨s, t, hst⟩ : ∃ s t, P s t ≠ 0 := by
    by_contra h; push Not at h; exact h0 (by ext s t; exact h s t)
  refine Finset.sum_pos' (fun s _ => mul_nonneg (by exact_mod_cast (hw s).le) ?_) ⟨s, Finset.mem_univ s, ?_⟩
  · by_cases hs' : s.card = a
    · exact (m.diag_pos pP hs he h0 hs').le
    · rw [show P s s = 0 by by_contra h2; exact hs' (hs s s h2).1]
  · exact mul_pos (by exact_mod_cast hw s) (m.diag_pos pP hs he h0 (hs s t hst).1)

/-- **Above the window every further spin costs energy.** -/
theorem E_strict_up {a : ℕ} (h1 : cnt m.col 1 Finset.univ ≤ a) (h2 : cnt m.col (-1) Finset.univ ≤ a)
    (ha : a + 1 ≤ L) : m.E a < m.E (a + 1) := by
  refine lt_of_le_of_ne (m.E_down (Or.inl rfl) h1 ha) fun heq => ?_
  obtain ⟨Q, pQ, hsQ, h0Q, heQ⟩ := m.ground ha
  obtain ⟨P, pP, hsP, h0P, heP⟩ := m.ground (a := a) (by omega)
  have ne := m.lower_ne pQ hsQ h0Q heQ (Or.inl rfl) h1 ha
  obtain ⟨z, hz⟩ := m.unique_lowest (m.floor_E (by omega)) (supp_lower m.col hsQ) hsP
    (by rw [ham_lower, heQ, lower_smul, heq]) heP h0P
  have h0 : z = 0 := m.no_multiple pP hsP h0P heP (wgt m.col) (fun s => wgt_pos s)
    (by rw [← hz]; exact lower_weight m.hc hsQ h1 h2)
  exact ne (by rw [hz, h0, zero_smul])

/-- **Below the window as well.** -/
theorem E_strict_down {a : ℕ} (h1 : a + 1 ≤ cnt m.col 1 Finset.univ) (h2 : a + 1 ≤ cnt m.col (-1) Finset.univ) :
    m.E (a + 1) < m.E a := by
  have hL : cnt m.col 1 Finset.univ ≤ L := by
    unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)
  refine lt_of_le_of_ne (m.E_up one_ne_zero h1) fun heq => ?_
  obtain ⟨Q, pQ, hsQ, h0Q, heQ⟩ := m.ground (a := a + 1) (by omega)
  obtain ⟨P, pP, hsP, h0P, heP⟩ := m.ground (a := a) (by omega)
  have ne := m.raise_ne pP hsP h0P heP one_ne_zero h1
  obtain ⟨z, hz⟩ := m.unique_lowest (m.floor_E (by omega)) (supp_raise m.col hsP) hsQ
    (by rw [ham_raise, heP, raise_smul, heq]) heQ h0Q
  have h0 : z = 0 := m.no_multiple pQ hsQ h0Q heQ (fun s => wgt m.col sᶜ) (fun s => wgt_pos _)
    (by rw [← hz]; exact raise_weight m.hc hsP h1 h2)
  exact ne (by rw [hz, h0, zero_smul])
end Molecule
end VIF.Magnet
