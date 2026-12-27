import VifGeneral.MagnetRule
import VifGeneral.Radicals
import VifGeneral.Algorithm
/-! # The magnet, part 5: the theorem for electrons -/
set_option linter.unusedSectionVars false
open Matrix Module ComplexConjugate
open scoped ComplexOrder
namespace VIF.Magnet
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

/-- a state of the electrons read as a matrix -/
noncomputable def mat (col : Fin L → ℝ) (ψ : Conf L → ℂ) : Mat L := of fun s t => (chi col tᶜ : ℂ) * ψ (s, tᶜ)

lemma hole_mat {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (ψ : Conf L → ℂ) : hole col (mat col ψ) = ψ := by
  ext ⟨s, t⟩
  have : (chi col t : ℂ) * chi col t = 1 := by exact_mod_cast chi_sq hc t
  simp only [hole, mat, of_apply, compl_compl]; linear_combination ψ (s, t) * this

lemma chi_ne {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (s : Occ L) : chi col s ≠ 0 := fun h => by
  have := chi_sq hc s; rw [h] at this; norm_num at this

lemma hole_smul (col : Fin L → ℝ) (z : ℂ) (Ψ : Mat L) : hole col (z • Ψ) = z • hole col Ψ := by
  ext x; simp only [hole, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma hole_ne {col : Fin L → ℝ} {Ψ : Mat L} (hc : ∀ k, col k * col k = 1) (h : Ψ ≠ 0) : hole col Ψ ≠ 0 := fun h0 => by
  apply h; ext s t
  have := congrFun h0 (s, tᶜ)
  simp only [hole, compl_compl, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left (by exact_mod_cast chi_ne hc _)

lemma sec_iff {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) {a : ℕ} (ha : a ≤ L) (Ψ : Mat L) :
    Supp a Ψ ↔ Sec a (L - a) (hole col Ψ) := by
  have card : ∀ t : Occ L, tᶜ.card = L - t.card ∧ t.card ≤ L := fun t => by
    have h1 := Finset.card_compl t; have h2 := Finset.card_le_univ t
    simp only [Fintype.card_fin] at h1 h2; exact ⟨h1, h2⟩
  constructor
  · intro h x hx
    have h1 := h x.1 x.2ᶜ (right_ne_zero_of_mul hx)
    have h2 := card x.2
    exact ⟨h1.1, by omega⟩
  · intro h s t hst
    have h1 := h (s, tᶜ) (by
      simp only [hole, compl_compl]; exact mul_ne_zero (by exact_mod_cast chi_ne hc _) hst)
    have h2 := card t
    simp only at h1
    exact ⟨h1.1, by omega⟩

/-- turning one spin up, `S⁺ = ∑ c†_{k↑} c_{k↓}` (up to the sign fixed by the order of the electrons) -/
noncomputable def spinUp (ψ : Conf L → ℂ) : Conf L → ℂ := fun x =>
  ∑ k, if k ∈ x.1 ∧ k ∉ x.2 then (sg x.1 k * sg x.2 k : ℝ) * ψ (x.1.erase k, insert k x.2) else 0

/-- in the matrix picture this is `raise` -/
lemma hole_raise (col : Fin L → ℝ) (Ψ : Mat L) :
    hole col (raise col Ψ) = spinUp (hole col Ψ) := by
  ext ⟨s, t⟩
  unfold hole raise spinUp
  simp only [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, raise_term]
  by_cases h : k ∈ s ∧ k ∉ t
  · have h' : k ∈ s ∧ k ∈ tᶜ := ⟨h.1, Finset.mem_compl.2 h.2⟩
    rw [ite_eq_left h, ite_eq_left h', Finset.compl_insert]
    have e1 : chi col (insert k t) = siteSign col k * chi col t := by
      unfold chi; rw [Finset.prod_insert h.2]
    have e2 := sg_compl t k
    have e3 : ((-1 : ℝ) ^ k.val) * (-1) ^ k.val = 1 := by rw [← mul_pow]; simp
    have key : chi col t * (col k * (sg s k * sg tᶜ k)) = sg s k * sg t k * chi col (insert k t) := by
      rw [e1, e2]; unfold siteSign; ring
    have key' : (chi col t : ℂ) * ((col k : ℂ) * ((sg s k * sg tᶜ k : ℝ) : ℂ))
        = ((sg s k * sg t k : ℝ) : ℂ) * chi col (insert k t) := by exact_mod_cast key
    rw [smul_eq_mul]
    linear_combination Ψ (s.erase k) (tᶜ.erase k) * key'
  · have h' : ¬ (k ∈ s ∧ k ∈ tᶜ) := fun h'' => h ⟨h''.1, Finset.mem_compl.1 h''.2⟩
    rw [ite_eq_right h, ite_eq_right h']; simp

namespace Molecule
variable (m : Molecule L ℓ)

/-- number of atoms of the two colours -/
noncomputable def starred : ℕ := cnt m.col 1 Finset.univ
noncomputable def unstarred : ℕ := cnt m.col (-1) Finset.univ
lemma starred_add : m.starred + m.unstarred = L := by
  unfold starred unstarred; rw [cnt_add m.hc]; exact (Finset.card_univ).trans (Fintype.card_fin L)

/-- the Hamiltonian of the electrons: hopping along the lines, repulsion on the atoms -/
noncomputable def H : Matrix (Conf L) (Conf L) ℂ :=
  molH m.hd m.tl m.b (fun _ => 1) (fun _ => 1) (hubW m.U)

lemma energy_mat (ψ : Conf L → ℂ) : energy m.H ψ = m.en (mat m.col ψ) := by
  conv_lhs => rw [← hole_mat m.hc ψ]
  exact m.energy_hole _
lemma wt_mat (ψ : Conf L → ℂ) : wt ψ = nrm (mat m.col ψ) := by
  conv_lhs => rw [← hole_mat m.hc ψ]
  rw [wt_hole m.hc, nrm_eq]

/-- `E a` is the lowest energy of `a` spin-up and `L - a` spin-down electrons -/
theorem E_floor {a : ℕ} (ha : a ≤ L) {ψ : Conf L → ℂ} (h : Sec a (L - a) ψ) : m.E a * wt ψ ≤ energy m.H ψ := by
  rw [m.energy_mat, m.wt_mat]
  exact m.floor_E ha _ ((sec_iff m.hc ha _).2 (by rwa [hole_mat m.hc]))
theorem E_reached {a : ℕ} (ha : a ≤ L) : ∃ ψ, ψ ≠ 0 ∧ Sec a (L - a) ψ ∧ energy m.H ψ = m.E a * wt ψ := by
  obtain ⟨P, _, hs, h0, he⟩ := m.ground ha
  refine ⟨hole m.col P, hole_ne m.hc h0, (sec_iff m.hc ha _).1 hs, ?_⟩
  have h1 := m.energy_hole P
  rw [wt_hole m.hc, ← nrm_eq, ← m.en_of_solves he]; exact h1

/-- between the two colour numbers the energy does not depend on the direction of the spin -/
theorem E_window {a : ℕ} (h1 : min m.starred m.unstarred ≤ a) (h2 : a ≤ max m.starred m.unstarred) :
    m.E a = m.E (max m.starred m.unstarred) := by
  have tot := m.starred_add
  induction' hn : max m.starred m.unstarred - a with n ih generalizing a
  · congr 1; omega
  · have h3 : m.E (a + 1) = m.E (max m.starred m.unstarred) := ih (by omega) (by omega) (by omega)
    rw [← h3]
    unfold starred unstarred at *
    refine le_antisymm ?_ ?_
    · rcases le_total (cnt m.col 1 Finset.univ) (cnt m.col (-1) Finset.univ) with h | h
      · exact m.E_down (Or.inl rfl) (by omega) (by omega)
      · exact m.E_down (Or.inr rfl) (by omega) (by omega)
    · rcases le_total (cnt m.col 1 Finset.univ) (cnt m.col (-1) Finset.univ) with h | h
      · exact m.E_up (c := -1) (by norm_num) (by omega)
      · exact m.E_up one_ne_zero (by omega)

theorem E_above {a : ℕ} (h : max m.starred m.unstarred < a) (ha : a ≤ L) :
    m.E (max m.starred m.unstarred) < m.E a := by
  induction' hn : a - max m.starred m.unstarred with n ih generalizing a
  · omega
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have h3 : m.E c < m.E (c + 1) := by
      unfold starred unstarred at *
      exact m.E_strict_up (by omega) (by omega) ha
    by_cases hc : c = max m.starred m.unstarred
    · rwa [← hc]
    · exact (ih (by omega) (by omega) (by omega)).trans h3

theorem E_below {a : ℕ} (h : a < min m.starred m.unstarred) :
    m.E (max m.starred m.unstarred) < m.E a := by
  induction' hn : min m.starred m.unstarred - a with n ih generalizing a
  · omega
  · have h3 : m.E (a + 1) < m.E a := by
      unfold starred unstarred at *
      exact m.E_strict_down (by omega) (by omega)
    by_cases hc : a + 1 = min m.starred m.unstarred
    · rw [← m.E_window (a := a + 1) (by omega) (by omega)]; exact h3
    · exact (ih (by omega) (by omega)).trans h3

/-- **The spin of a molecule** (theorem of E. H. Lieb). Take any connected molecule with atoms of two colours,
lines only between different colours, any strengths of the lines and any repulsion `U_i > 0` on the atoms, and
one electron per atom. Then the lowest energy is reached exactly for those numbers `a` of spin-up electrons
that lie between the two colour numbers, and for each of them by one state only. These
`|N* - N°| + 1 = 2S + 1` states are the directions of one spin `S = |N* - N°| / 2`. -/
theorem spin_of_a_molecule : ∃ E₀ : ℝ,
    (∀ a ≤ L, ∀ ψ, Sec a (L - a) ψ → E₀ * wt ψ ≤ energy m.H ψ) ∧
    (∀ a ≤ L, (∃ ψ, ψ ≠ 0 ∧ Sec a (L - a) ψ ∧ energy m.H ψ = E₀ * wt ψ) ↔
      min m.starred m.unstarred ≤ a ∧ a ≤ max m.starred m.unstarred) ∧
    (∀ a ≤ L, ∀ φ ψ, Sec a (L - a) φ → Sec a (L - a) ψ → energy m.H φ = E₀ * wt φ →
      energy m.H ψ = E₀ * wt ψ → ψ ≠ 0 → ∃ z : ℂ, φ = z • ψ) := by
  have tot := m.starred_add
  have wpos : ∀ ψ : Conf L → ℂ, ψ ≠ 0 → 0 < wt ψ := fun ψ h => by
    rw [m.wt_mat]; exact nrm_pos fun h0 => h (by
      rw [← hole_mat m.hc ψ, h0]; ext x; simp [hole])
  have low : ∀ a ≤ L, m.E (max m.starred m.unstarred) ≤ m.E a := fun a ha => by
    by_cases h1 : a < min m.starred m.unstarred
    · exact (m.E_below h1).le
    by_cases h2 : max m.starred m.unstarred < a
    · exact (m.E_above h2 ha).le
    · exact (m.E_window (by omega) (by omega)).ge
  have wn : ∀ ψ : Conf L → ℂ, 0 ≤ wt ψ := fun ψ => by unfold wt; positivity
  have fl : ∀ a ≤ L, ∀ ψ, Sec a (L - a) ψ → m.E (max m.starred m.unstarred) * wt ψ ≤ energy m.H ψ :=
    fun a ha ψ h => (mul_le_mul_of_nonneg_right (low a ha) (wn ψ)).trans (m.E_floor ha h)
  refine ⟨m.E (max m.starred m.unstarred), fl, fun a ha => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ψ, h0, hs, he⟩
    have h1 := m.E_floor ha hs
    rw [he] at h1
    have h2 := le_of_mul_le_mul_right h1 (wpos ψ h0)
    constructor
    · by_contra h; exact absurd (m.E_below (by omega : a < _)) (not_lt.2 h2)
    · by_contra h; exact absurd (m.E_above (by omega : _ < a) ha) (not_lt.2 h2)
  · rintro ⟨h1, h2⟩
    obtain ⟨ψ, h0, hs, he⟩ := m.E_reached ha
    exact ⟨ψ, h0, hs, by rw [he, m.E_window h1 h2]⟩
  · intro a ha φ ψ hφ hψ eφ eψ h0
    have hfl : m.Floor a (m.E (max m.starred m.unstarred)) := fun Φ hΦ => by
      have := fl a ha _ ((sec_iff m.hc ha Φ).1 hΦ)
      have h1 := m.energy_hole Φ
      rw [wt_hole m.hc, ← nrm_eq] at this
      exact this.trans h1.le
    have sol : ∀ χ, Sec a (L - a) χ → energy m.H χ = m.E (max m.starred m.unstarred) * wt χ →
        Supp a (mat m.col χ) ∧ m.ham (mat m.col χ) = (m.E (max m.starred m.unstarred) : ℂ) • mat m.col χ :=
      fun χ hχ he => by
        have hs := (sec_iff m.hc ha (mat m.col χ)).2 (by rwa [hole_mat m.hc])
        exact ⟨hs, m.lowest_solves hfl hs (by rw [← m.energy_mat, ← m.wt_mat, he])⟩
    obtain ⟨s1, h1⟩ := sol φ hφ eφ
    obtain ⟨s2, h2⟩ := sol ψ hψ eψ
    obtain ⟨z, hz⟩ := m.unique_lowest hfl s1 s2 h1 h2 fun h => h0 (by
      rw [← hole_mat m.hc ψ, h]; ext x; simp [hole])
    exact ⟨z, by rw [← hole_mat m.hc φ, hz, hole_smul, hole_mat m.hc]⟩

/-- **The levels are ordered by their spin.** From `S = |N* - N°| / 2` on, every further pair of parallel
spins costs energy. -/
theorem order_of_spins : StrictMonoOn m.E (Set.Icc (max m.starred m.unstarred) L) := by
  refine strictMonoOn_of_lt_succ Set.ordConnected_Icc fun a _ h1 h2 => ?_
  rw [Order.succ_eq_add_one] at h2 ⊢
  unfold starred unstarred at h1 h2
  exact m.E_strict_up (by have := h1.1; omega) (by have := h1.1; omega) h2.2

/-- **The spin of the lowest state is its projection.** With `a ≥ max(N*, N°)` spin-up electrons no further
spin of the lowest state can be turned up: its total spin is `a - L/2`. -/
theorem no_more_spin {a : ℕ} (h : max m.starred m.unstarred ≤ a) (ha : a + 1 ≤ L) {ψ : Conf L → ℂ}
    (hs : Sec a (L - a) ψ) (he : energy m.H ψ = m.E a * wt ψ) : spinUp ψ = 0 := by
  have hs' := (sec_iff m.hc (a := a) (by omega) (mat m.col ψ)).2 (by rwa [hole_mat m.hc])
  have sol := m.lowest_solves (m.floor_E (a := a) (by omega)) hs' (by rw [← m.energy_mat, ← m.wt_mat, he])
  rw [← hole_mat m.hc ψ, ← hole_raise]
  have : raise m.col (mat m.col ψ) = 0 := by
    by_contra h0
    have h1 := m.E_le ha (supp_raise m.col hs') h0 (e := m.E a) (by rw [ham_raise, sol, raise_smul])
    unfold starred unstarred at h
    exact absurd (m.E_strict_up (by omega) (by omega) ha) (not_lt.2 h1)
  rw [this]; ext x; simp [hole]
end Molecule

/-! ## Which spins are parallel -/

/-- `⟨ψ, S⁺_i S⁻_j ψ⟩`: the spin on atom `i` is turned up and the spin on atom `j` down. As an operator
`S⁺_i S⁻_j = -(c†_{i↑} c_{j↑}) (c†_{j↓} c_{i↓})` for `i ≠ j`. -/
noncomputable def turned (i j : Fin L) (ψ : Conf L → ℂ) : ℝ :=
  -(∑ x : Conf L, ∑ y : Conf L, conj (ψ x) * ((hop i j x.1 y.1 * hop j i x.2 y.2 : ℝ) : ℂ) * ψ y).re

/-- the signs of the hole picture for any two atoms -/
lemma hop_hole' {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (i j : Fin L) (hij : i ≠ j) (R S : Finset (Fin L)) :
    chi col Rᶜ * hop i j Rᶜ Sᶜ * chi col Sᶜ = -(col i * col j) * hop i j S R := by
  by_cases h0 : hop i j Rᶜ Sᶜ = 0
  · have := hop_compl i j hij R S
    rw [h0] at this
    have p : ((-1 : ℝ) ^ i.val * (-1) ^ j.val) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    have h : hop i j S R = 0 := by
      rcases mul_eq_zero.1 this.symm with a | a
      · exact absurd (neg_eq_zero.1 a) p
      · exact a
    rw [h0, h]; simp
  · have h1 := h0
    rw [hop_apply i j hij] at h1
    have h2 : j ∈ Sᶜ ∧ i ∉ Sᶜ ∧ Rᶜ = insert i (Sᶜ.erase j) := by
      by_contra h; exact h1 (ite_eq_right h)
    have h3 := chi_move hc i j Sᶜ h2.1 h2.2.1
    rw [← h2.2.2] at h3
    have h4 := hop_compl i j hij R S
    have a1 : ((-1 : ℝ) ^ i.val) * (-1) ^ i.val = 1 := by rw [← mul_pow]; simp
    have a2 : ((-1 : ℝ) ^ j.val) * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
    calc chi col Rᶜ * hop i j Rᶜ Sᶜ * chi col Sᶜ
        = (chi col Rᶜ * chi col Sᶜ) * hop i j Rᶜ Sᶜ := by ring
      _ = -(col i * col j) * hop i j S R := by
        rw [h3, h4]; unfold siteSign
        linear_combination (-(hop i j S R) * (col i * col j)) * ((-1 : ℝ) ^ j.val * (-1) ^ j.val * a1 + a2)

lemma turned_hole {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (i j : Fin L) (hij : i ≠ j) (Ψ : Mat L) :
    turned i j (hole col Ψ) = col i * col j * (trace (Ψᴴ * toC (hop i j) * Ψ * (toC (hop i j))ᴴ)).re := by
  have key : ∀ (s s' t t' : Occ L), conj (hole col Ψ (s, tᶜ)) * ((hop i j s s' * hop j i tᶜ t'ᶜ : ℝ) : ℂ)
      * hole col Ψ (s', t'ᶜ) = ((-(col i * col j) : ℝ) : ℂ) *
        (conj (Ψ s t) * (hop i j s s' : ℂ) * Ψ s' t' * (hop i j t t' : ℂ)) := fun s s' t t' => by
    have h := hop_hole' hc j i hij.symm t t'
    have h1 : hop j i t' t = hop i j t t' := by rw [← hop_transpose j i, transpose_apply]
    rw [h1] at h
    have h' : (chi col tᶜ : ℂ) * hop j i tᶜ t'ᶜ * chi col t'ᶜ = ((-(col i * col j) : ℝ) : ℂ) * hop i j t t' := by
      rw [mul_comm (col i)]; exact_mod_cast h
    simp only [hole, compl_compl, map_mul, Complex.conj_ofReal]
    push_cast at h' ⊢
    linear_combination (conj (Ψ s t) * hop i j s s' * Ψ s' t') * h'
  have e : ∑ x : Conf L, ∑ y : Conf L, conj (hole col Ψ x) * ((hop i j x.1 y.1 * hop j i x.2 y.2 : ℝ) : ℂ) * hole col Ψ y
      = ((-(col i * col j) : ℝ) : ℂ) * trace (Ψᴴ * toC (hop i j) * Ψ * (toC (hop i j))ᴴ) := by
    simp only [Fintype.sum_prod_type]
    have r1 : ∀ s : Occ L, ∑ t : Occ L, ∑ s' : Occ L, ∑ t' : Occ L, conj (hole col Ψ (s, t)) *
        ((hop i j s s' * hop j i t t' : ℝ) : ℂ) * hole col Ψ (s', t') =
        ∑ t : Occ L, ∑ s' : Occ L, ∑ t' : Occ L, ((-(col i * col j) : ℝ) : ℂ) *
          (conj (Ψ s t) * (hop i j s s' : ℂ) * Ψ s' t' * (hop i j t t' : ℂ)) := fun s => by
      rw [← sum_holes]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s' _ => ?_
      rw [← sum_holes]
      exact Finset.sum_congr rfl fun t' _ => key s s' t t'
    simp only [r1, ← Finset.mul_sum]
    congr 1
    simp only [trace, diag, mul_apply, conjTranspose_apply, toC_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have r2 : ∀ F : Occ L → Occ L → Occ L → ℂ, ∑ s, ∑ s', ∑ t', F s s' t' = ∑ t', ∑ s', ∑ s, F s s' t' := fun F => by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Occ L))) (f := fun s t' => F s _ t')]
      rw [Finset.sum_comm]
    rw [r2]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [turned, e, Complex.re_ofReal_mul]; ring

namespace Molecule
variable (m : Molecule L ℓ)

/-- the turned amplitude of a positive lowest state is positive -/
lemma turned_pos {a : ℕ} {P : Mat L} (pP : P.PosSemidef) (hs : Supp a P) (h0 : P ≠ 0) {e : ℝ}
    (he : m.ham P = (e : ℂ) • P) (h1 : 1 ≤ a) (h2 : a + 1 ≤ L) {i j : Fin L} (hij : i ≠ j) :
    0 < (trace (Pᴴ * toC (hop i j) * P * (toC (hop i j))ᴴ)).re := by
  set A := toC (hop i j) with hA
  obtain ⟨C, hC⟩ := psd_factor pP
  have hPh := pP.isHermitian.eq
  have e1 : trace (Pᴴ * A * P * Aᴴ) = trace ((C * Aᴴ * Cᴴ)ᴴ * (C * Aᴴ * Cᴴ)) := by
    rw [hPh]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc trace (P * A * P * Aᴴ) = trace (Cᴴ * (C * A * (Cᴴ * C) * Aᴴ)) := by
          rw [hC]; simp only [Matrix.mul_assoc]
      _ = trace (C * A * (Cᴴ * C) * Aᴴ * Cᴴ) := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1]
  change 0 < nrm (C * Aᴴ * Cᴴ)
  refine nrm_pos fun hz => ?_
  -- then `P A P = 0`, although `P` sees every arrangement
  have hz' : C * A * Cᴴ = 0 := by
    have := congrArg conjTranspose hz
    simpa [conjTranspose_mul, Matrix.mul_assoc] using this
  have hPAP : P * A * P = 0 := by
    calc P * A * P = Cᴴ * (C * A * Cᴴ) * C := by rw [hC]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz']; simp
  obtain ⟨s, hsj, hsi, hsa⟩ : ∃ s : Occ L, j ∈ s ∧ i ∉ s ∧ s.card = a := by
    obtain ⟨s, h3, h4, h5⟩ := Finset.exists_subsuperset_card_eq (s := {j}) (t := Finset.univ.erase i)
      (by simp [hij.symm]) (n := a) (by simpa using h1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨s, h3 (Finset.mem_singleton_self j), fun h => by simpa using h4 h, h5⟩
  have hv : P *ᵥ (A *ᵥ (P *ᵥ Pi.single s 1)) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, hPAP, zero_mulVec]
  have hne : (A *ᵥ (P *ᵥ Pi.single s 1)) (insert i (s.erase j)) ≠ 0 := by
    rw [mulVec_single_one, mulVec, dotProduct, Finset.sum_eq_single s]
    · change A (insert i (s.erase j)) s * P s s ≠ 0
      refine mul_ne_zero ?_ (m.diag_pos pP hs he h0 hsa).ne'
      rw [hA, toC_apply, hop_apply i j hij]
      simp only [hsj, hsi, not_false_eq_true, and_self, ite_true]
      have := sg_sq (s.erase j) i; have := sg_sq s j
      norm_cast
      refine mul_ne_zero (fun h => ?_) fun h => ?_ <;> simp_all
    · intro t _ hts
      change A (insert i (s.erase j)) t * P t s = 0
      rw [hA, toC_apply, hop_apply i j hij, ite_eq_right]
      · simp
      · rintro ⟨h3, h4, h5⟩
        apply hts
        have h6 : (insert i (s.erase j)).erase i = (insert i (t.erase j)).erase i := by rw [h5]
        rw [Finset.erase_insert fun h => hsi (Finset.mem_of_mem_erase h),
          Finset.erase_insert fun h => h4 (Finset.mem_of_mem_erase h)] at h6
        rw [← Finset.insert_erase h3, ← h6, Finset.insert_erase hsj]
    · simp
  refine m.full pP hs he h0 (s := insert i (s.erase j)) ?_ (m.ker_basis pP he hv hne)
  rw [Finset.card_insert_of_notMem fun h => hsi (Finset.mem_of_mem_erase h), Finset.card_erase_of_mem hsj]
  have := Finset.card_pos.2 ⟨j, hsj⟩; omega

lemma turned_smul (i j : Fin L) (z : ℂ) (ψ : Conf L → ℂ) : turned i j (z • ψ) = ‖z‖ ^ 2 * turned i j ψ := by
  unfold turned
  have : ∑ x : Conf L, ∑ y : Conf L, conj ((z • ψ) x) * ((hop i j x.1 y.1 * hop j i x.2 y.2 : ℝ) : ℂ) * (z • ψ) y
      = ((‖z‖ ^ 2 : ℝ) : ℂ) *
        ∑ x : Conf L, ∑ y : Conf L, conj (ψ x) * ((hop i j x.1 y.1 * hop j i x.2 y.2 : ℝ) : ℂ) * ψ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := Complex.conj_mul' z
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    push_cast
    rw [← this]; ring
  rw [this, Complex.re_ofReal_mul]; ring

/-- **Same colour parallel, different colours opposite.** In the lowest state with any number `1 ≤ a < L` of
spin-up electrons the spins on two atoms of the same colour are turned parallel and those on two atoms of
different colours opposite, however far apart the atoms are. -/
theorem parallel_or_opposite {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ L) {ψ : Conf L → ℂ} (hs : Sec a (L - a) ψ)
    (h0 : ψ ≠ 0) (he : energy m.H ψ = m.E a * wt ψ) {i j : Fin L} (hij : i ≠ j) :
    0 < m.col i * m.col j * turned i j ψ := by
  obtain ⟨P, pP, sP, hP0, heP⟩ := m.ground (a := a) (by omega)
  have hs' := (sec_iff m.hc (a := a) (by omega) (mat m.col ψ)).2 (by rwa [hole_mat m.hc])
  have sol := m.lowest_solves (m.floor_E (a := a) (by omega)) hs' (by rw [← m.energy_mat, ← m.wt_mat, he])
  obtain ⟨z, hz⟩ := m.unique_lowest (m.floor_E (a := a) (by omega)) hs' sP sol heP hP0
  have hψ : ψ = z • hole m.col P := by rw [← hole_smul, ← hz, hole_mat m.hc]
  have hz0 : z ≠ 0 := fun h => h0 (by rw [hψ, h, zero_smul])
  have h3 := m.turned_pos pP sP hP0 heP h1 h2 hij
  rw [hψ, turned_smul, turned_hole m.hc i j hij]
  have h4 : m.col i * m.col j * (m.col i * m.col j) = 1 := by
    linear_combination (m.col j * m.col j) * m.hc i + m.hc j
  have h5 : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
  calc 0 < ‖z‖ ^ 2 * (trace (Pᴴ * toC (hop i j) * P * (toC (hop i j))ᴴ)).re := mul_pos h5 h3
    _ = _ := by linear_combination -(‖z‖ ^ 2 * (trace (Pᴴ * toC (hop i j) * P * (toC (hop i j))ᴴ)).re) * h4

/-! ## The spin is read off from the count -/

/-- the one-electron graph of the molecule with a loop `+φ` on the starred and `-φ` on the unstarred atoms -/
noncomputable def seen (φ : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ := of fun i j =>
  -(∑ l, if (m.hd l = i ∧ m.tl l = j) ∨ (m.hd l = j ∧ m.tl l = i) then m.b l else 0)
    + if i = j then m.col i * φ i else 0

/-- seen from outside the count of the graph is the pair of colour numbers -/
theorem LPI_seen {φ : Fin L → ℝ} (hφ : ∀ k, 0 < φ k) : LPI (m.seen φ) = (m.unstarred, 0, m.starred) := by
  let e : {k // m.col k = 1} ⊕ {k // ¬ m.col k = 1} ≃ Fin L := Equiv.sumCompl fun k => m.col k = 1
  let T : Matrix {k // m.col k = 1} {k // ¬ m.col k = 1} ℝ := of fun i j => m.seen φ i j
  have no : ∀ i j, m.col i = m.col j → ∀ l, ¬ ((m.hd l = i ∧ m.tl l = j) ∨ (m.hd l = j ∧ m.tl l = i)) := by
    rintro i j hij l (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      · have h1 := m.ho l; have h2 := m.hc (m.hd l); have h3 := m.hc (m.tl l)
        rw [hij] at h1; linarith
  have neg : ∀ k : {k // ¬ m.col k = 1}, m.col k = -1 := fun k => (col_or m.hc k).resolve_left k.2
  have h : (m.seen φ).submatrix e e = probe T (φ ∘ e) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [submatrix_apply, probe, fromBlocks_apply₁₁, seen, of_apply, e, Equiv.sumCompl_apply_inl]
      rw [Finset.sum_eq_zero fun l _ => ite_eq_right (no i j (i.2.trans j.2.symm) l), diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [i.2]
      · simp [hij, Subtype.coe_injective.eq_iff]
    · simp only [submatrix_apply, probe, fromBlocks_apply₁₂, e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, T, of_apply]
    · simp only [submatrix_apply, probe, fromBlocks_apply₂₁, e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, T, of_apply,
        transpose_apply, seen]
      have hij : (i : Fin L) ≠ j := fun h => i.2 (h ▸ j.2)
      rw [ite_eq_right hij, ite_eq_right hij.symm]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by simp only [or_comm]
    · simp only [submatrix_apply, probe, fromBlocks_apply₂₂, seen, of_apply, e, Equiv.sumCompl_apply_inr, Matrix.neg_apply]
      rw [Finset.sum_eq_zero fun l _ => ite_eq_right (no i j ((neg i).trans (neg j).symm) l), diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [neg i]
      · simp [hij, Subtype.coe_injective.eq_iff]
  rw [← LPI_reindex _ e, h, (count_outside T (φ ∘ e)).1 fun x => hφ _]
  have c1 : Fintype.card {k // m.col k = 1} = m.starred := Fintype.card_subtype _
  have c2 : Fintype.card {k // ¬ m.col k = 1} = m.unstarred := by
    rw [Fintype.card_subtype]
    unfold unstarred cnt
    congr 1
    exact Finset.filter_congr fun k _ => ⟨fun h => (col_or m.hc k).resolve_left h, fun h => by rw [h]; norm_num⟩
  rw [c1, c2]

/-- **The spin is a count.** Draw the one-electron graph of the molecule as it looks from outside. Its LPI
`(below, 0, above)` tells the spin of the molecule with any repulsion on the atoms: the lowest energy is reached
exactly for the numbers `a` of spin-up electrons between `below` and `above`, so `2S = |above - below|`. -/
theorem spin_is_a_count {φ : Fin L → ℝ} (hφ : ∀ k, 0 < φ k) : ∃ E₀ : ℝ,
    (∀ a ≤ L, ∀ ψ, Sec a (L - a) ψ → E₀ * wt ψ ≤ energy m.H ψ) ∧
    ∀ a ≤ L, (∃ ψ, ψ ≠ 0 ∧ Sec a (L - a) ψ ∧ energy m.H ψ = E₀ * wt ψ) ↔
      min (negIdx (m.seen φ)) (posIdx (m.seen φ)) ≤ a ∧ a ≤ max (negIdx (m.seen φ)) (posIdx (m.seen φ)) := by
  have h := m.LPI_seen hφ
  simp only [LPI, Prod.mk.injEq] at h
  obtain ⟨E₀, h1, h2, _⟩ := m.spin_of_a_molecule
  refine ⟨E₀, h1, fun a ha => ?_⟩
  rw [h.1, h.2.2, min_comm, max_comm]; exact h2 a ha
end Molecule
end VIF.Magnet
