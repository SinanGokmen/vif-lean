import VifGeneral.Magnet
/-! # The magnet, part 2: the lowest state

On a connected molecule of two colours with repulsion on every atom the lowest state with a given number of
spin-up electrons is unique, and every covalent structure (one electron on each atom) occurs in it. -/
set_option linter.unusedSectionVars false
open Matrix Module ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.Magnet
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

/-- a move of one electron determines its start and its end -/
lemma move_unique {s : Occ L} {i j i' j' : Fin L} (hj : j ∈ s) (hi : i ∉ s)
    (h : insert i (s.erase j) = insert i' (s.erase j')) : i' = i ∧ j' = j := by
  have e1 : i = i' := by
    have : i ∈ insert i' (s.erase j') := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h1 | h1
    · exact h1
    · exact absurd (Finset.mem_of_mem_erase h1) hi
  have e2 : j' = j := by
    by_contra hne
    have : j ∈ insert i (s.erase j) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, hj⟩)
    rcases Finset.mem_insert.1 this with h1 | h1
    · exact hi (h1 ▸ hj)
    · exact (Finset.mem_erase.1 h1).1 rfl
  exact ⟨e1.symm, e2⟩

lemma hop_move {s : Occ L} {i j i' j' : Fin L} (hne : i' ≠ j') (hj : j ∈ s) (hi : i ∉ s) :
    sg (s.erase j) i * sg s j * hop i' j' (insert i (s.erase j)) s = if i' = i ∧ j' = j then 1 else 0 := by
  rw [hop_apply i' j' hne]
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    have a := sg_sq (s.erase j') i'
    have b := sg_sq s j'
    simp only [hj, hi, not_false_eq_true, and_self, ite_true]
    linear_combination (sg s j' * sg s j') * a + b
  · have : ¬ (j' ∈ s ∧ i' ∉ s ∧ insert i (s.erase j) = insert i' (s.erase j')) := fun h' =>
      h (move_unique hj hi h'.2.2)
    rw [ite_eq_right this, ite_eq_right h, mul_zero]

namespace Molecule
variable (m : Molecule L ℓ)

/-- two atoms joined by a line -/
def Joined (j i : Fin L) : Prop := ∃ l, (m.hd l = j ∧ m.tl l = i) ∨ (m.hd l = i ∧ m.tl l = j)

/-- the hopping matrix does connect two arrangements that differ by one move along a line -/
lemma K_move {s : Occ L} {i j : Fin L} (hr : m.Joined j i) (hj : j ∈ s) (hi : i ∉ s) :
    m.K (insert i (s.erase j)) s ≠ 0 := by
  rw [K, toC_apply]
  norm_cast
  intro h0
  have h1 : sg (s.erase j) i * sg s j * m.kin (insert i (s.erase j)) s = 0 := by rw [h0, mul_zero]
  have h2 : sg (s.erase j) i * sg s j * m.kin (insert i (s.erase j)) s
      = ∑ l, m.b l * ((if m.hd l = i ∧ m.tl l = j then 1 else 0) + if m.tl l = i ∧ m.hd l = j then 1 else 0) := by
    rw [kin, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← hop_move (m.hne l) hj hi,
      ← hop_move (m.hne l).symm hj hi]
    ring
  rw [h2] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by
    have := (m.hb l).le
    split_ifs <;> simp [this]).1 h1
  obtain ⟨l, hl⟩ := hr
  have h4 := h3 l (Finset.mem_univ l)
  have hb := (m.hb l).ne'
  rcases hl with ⟨a, b⟩ | ⟨a, b⟩
  · have hij : ¬ (j = i) := fun h => hi (h ▸ hj)
    simp [a, b, hij, hb] at h4
  · have hij : ¬ (j = i) := fun h => hi (h ▸ hj)
    simp [a, b, hij, hb] at h4

/-! ## Positive solutions have no holes -/

lemma ham_mulVec (R : Mat L) (v : Occ L → ℂ) : m.ham R *ᵥ v = -(m.K *ᵥ (R *ᵥ v) + R *ᵥ (m.K *ᵥ v))
    - ∑ i, (m.U i : ℂ) • (dn i *ᵥ (R *ᵥ (dn i *ᵥ v))) := by
  unfold ham
  rw [sub_mulVec, neg_mulVec, add_mulVec, sum_mulVec]
  simp only [smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Electrons that a positive solution does not see stay unseen after counting and after hopping. -/
lemma ker_closed {R : Mat L} (hR : R.PosSemidef) {e : ℝ} (h : m.ham R = (e : ℂ) • R) {v : Occ L → ℂ}
    (hv : R *ᵥ v = 0) : (∀ i, R *ᵥ (dn i *ᵥ v) = 0) ∧ R *ᵥ (m.K *ᵥ v) = 0 := by
  have hRh := hR.isHermitian.eq
  have move : ∀ (A : Mat L) (u w : Occ L → ℂ), star u ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ u) ⬝ᵥ w := fun A u w => by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have h0 : m.ham R *ᵥ v = 0 := by rw [h, smul_mulVec, hv, smul_zero]
  rw [ham_mulVec, hv, mulVec_zero, zero_add] at h0
  have h1 : ∑ i, (m.U i : ℂ) * (star (dn i *ᵥ v) ⬝ᵥ (R *ᵥ (dn i *ᵥ v))) = 0 := by
    have := congrArg (star v ⬝ᵥ ·) h0
    simp only [dotProduct_sub, dotProduct_neg, dotProduct_zero, dotProduct_sum, dotProduct_smul,
      smul_eq_mul] at this
    rw [move R, hRh, hv, star_zero, zero_dotProduct, neg_zero, zero_sub, neg_eq_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [move (dn i), dn_herm]
  have h2 : ∀ i, R *ᵥ (dn i *ᵥ v) = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast (m.hU i).le) (hR.dotProduct_mulVec_nonneg (dn i *ᵥ v))).1 h1 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd (by exact_mod_cast h3) (m.hU i).ne'
    · exact hR.dotProduct_mulVec_zero_iff.1 h3
  refine ⟨h2, ?_⟩
  simp only [h2, mulVec_zero, smul_zero, Finset.sum_const_zero, sub_zero] at h0
  exact neg_eq_zero.1 h0

lemma dn_mulVec (i : Fin L) (v : Occ L → ℂ) : dn i *ᵥ v = fun s => (occ i s : ℂ) * v s := by
  ext s; unfold dn; rw [mulVec_diagonal]

/-- what a positive solution does not see contains with a vector all its configurations -/
lemma ker_basis {R : Mat L} (hR : R.PosSemidef) {e : ℝ} (h : m.ham R = (e : ℂ) • R) {v : Occ L → ℂ}
    (hv : R *ᵥ v = 0) {s : Occ L} (hs : v s ≠ 0) : R *ᵥ Pi.single s 1 = 0 :=
  basis_in (P := fun v => R *ᵥ v = 0) (fun u v hu hv => by rw [mulVec_add, hu, hv, add_zero])
    (fun z v hv => by rw [mulVec_smul, hv, smul_zero])
    (fun i v hv => by rw [← dn_mulVec]; exact (m.ker_closed hR h hv).1 i) hv hs

/-- **A positive solution sees every arrangement.** -/
theorem full {a : ℕ} {R : Mat L} (hR : R.PosSemidef) (hs : Supp a R) {e : ℝ} (h : m.ham R = (e : ℂ) • R)
    (h0 : R ≠ 0) {s : Occ L} (hc : s.card = a) : R *ᵥ Pi.single s 1 ≠ 0 := by
  intro hZ
  apply h0
  have all : ∀ t : Occ L, t.card = a → R *ᵥ Pi.single t 1 = 0 := fun t ht => by
    refine reach_all (r := m.Joined) (Z := fun t => R *ᵥ Pi.single t 1 = 0) ?_ m.conn (hc.trans ht.symm) hZ
    intro s i j hr hj hi h1
    refine m.ker_basis hR h (m.ker_closed hR h h1).2 ?_
    rw [mulVec_single_one]
    exact m.K_move hr hj hi
  ext t u
  rw [Matrix.zero_apply]
  by_cases hu : u.card = a
  · have := congrFun (all u hu) t
    rwa [mulVec_single_one] at this
  · by_contra h2; exact hu (hs t u h2).2

lemma diag_pos {a : ℕ} {R : Mat L} (hR : R.PosSemidef) (hs : Supp a R) {e : ℝ} (h : m.ham R = (e : ℂ) • R)
    (h0 : R ≠ 0) {s : Occ L} (hc : s.card = a) : 0 < R s s := by
  have h1 : star (Pi.single s (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single s 1) = R s s := by
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct]; rfl
  refine lt_of_le_of_ne (h1 ▸ hR.dotProduct_mulVec_nonneg _) fun h2 => m.full hR hs h h0 hc ?_
  rw [← hR.dotProduct_mulVec_zero_iff, h1, ← h2]
end Molecule

/-! ## One sign, one state -/

/-- a Hermitian state is a difference of two positive ones that do not meet -/
lemma split_sign {Ψ : Mat L} (h : Ψᴴ = Ψ) :
    ∃ A B : Mat L, A.PosSemidef ∧ B.PosSemidef ∧ A * B = 0 ∧ Ψ = A - B := by
  have sa : IsSelfAdjoint Ψ := h
  exact ⟨Ψ⁺, Ψ⁻, Matrix.nonneg_iff_posSemidef.1 (CFC.posPart_nonneg Ψ),
    Matrix.nonneg_iff_posSemidef.1 (CFC.negPart_nonneg Ψ), CFC.posPart_mul_negPart Ψ,
    (CFC.posPart_sub_negPart Ψ sa).symm⟩

lemma trace_pair {A B : Mat L} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (trace (A * B)).re := by
  obtain ⟨C, rfl⟩ := psd_factor hA
  have : trace (Cᴴ * C * B) = trace (C * B * Cᴴ) := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  rw [this]
  exact (Complex.le_def.1 (hB.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- each of the two parts lives in the same sector -/
lemma supp_part {a : ℕ} {Ψ A B : Mat L} (hs : Supp a Ψ) (hA : A.PosSemidef) (hAB : A * B = 0)
    (h : Ψ = A - B) : Supp a A := by
  have e : A * A = A * Ψ := by rw [h, Matrix.mul_sub, hAB, sub_zero]
  have z : ∀ s : Occ L, s.card ≠ a → (A * A) s s = 0 := fun s hc => by
    rw [e, mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have : Ψ t s = 0 := by by_contra h1; exact hc (hs t s h1).2
    rw [this, mul_zero]
  intro s t hst
  constructor
  · by_contra hc; exact hst (row_zero hA.isHermitian.eq s (z s hc) t).1
  · by_contra hc; exact hst (row_zero hA.isHermitian.eq t (z t hc) s).2

namespace Molecule
variable (m : Molecule L ℓ)

/-- **A lowest Hermitian state has one sign.** -/
theorem one_sign {a : ℕ} {e : ℝ} (hf : m.Floor a e) {Ψ : Mat L} (hs : Supp a Ψ) (hh : Ψᴴ = Ψ)
    (he : m.ham Ψ = (e : ℂ) • Ψ) : Ψ.PosSemidef ∨ (-Ψ).PosSemidef := by
  obtain ⟨A, B, pA, pB, hAB, hΨ⟩ := split_sign hh
  have hAh := pA.isHermitian.eq
  have hBh := pB.isHermitian.eq
  have hBA : B * A = 0 := by
    have := congrArg conjTranspose hAB
    rwa [conjTranspose_mul, hAh, hBh, conjTranspose_zero] at this
  have sA : Supp a A := supp_part hs pA hAB hΨ
  have sB : Supp a B := supp_part (Ψ := -Ψ) (by
    have := supp_smul (-1) hs; rwa [neg_one_smul] at this) pB hBA (by rw [hΨ, neg_sub])
  have cross : (ip B (m.ham A)).re ≤ 0 := by
    have k1 : ip B (m.K * A) = 0 := by
      unfold ip; rw [hBh, trace_mul_comm, Matrix.mul_assoc, hAB, Matrix.mul_zero, trace_zero]
    have k2 : ip B (A * m.K) = 0 := by
      unfold ip; rw [hBh, ← Matrix.mul_assoc, hBA, Matrix.zero_mul, trace_zero]
    unfold ham
    rw [ip_sub, ip_neg, ip_add, k1, k2, ip_sum]
    simp only [add_zero, neg_zero, zero_sub, Complex.neg_re, Complex.re_sum, neg_nonpos]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [ip_smul, Complex.re_ofReal_mul]
    refine mul_nonneg (m.hU i).le ?_
    unfold ip; rw [hBh]
    refine trace_pair pB ?_
    have := pA.mul_mul_conjTranspose_same (dn i)
    rwa [dn_herm] at this
  have ov : (ip B A).re = 0 := by unfold ip; rw [hBh, hBA, trace_zero]; rfl
  have e1 : Ψ = A + ((-1 : ℝ) : ℂ) • B := by rw [hΨ]; push_cast; rw [neg_one_smul, sub_eq_add_neg]
  have e2 : A + B = A + ((1 : ℝ) : ℂ) • B := by push_cast; rw [one_smul]
  have n1 : nrm (A + B) = nrm Ψ := by rw [e1, e2, nrm_add_smul, nrm_add_smul, ov]; ring
  have en1 : m.en (A + B) ≤ m.en Ψ := by rw [e1, e2, en_add_smul, en_add_smul]; linarith
  have h1 : m.ham (A + B) = (e : ℂ) • (A + B) := by
    refine m.lowest_solves hf (supp_add sA sB) (le_antisymm ?_ (hf _ (supp_add sA sB)))
    rw [n1, ← m.en_of_solves he]; exact en1
  have half : ∀ X Y : Mat L, m.ham (X + Y) = (e : ℂ) • (X + Y) → m.ham (X - Y) = (e : ℂ) • (X - Y) →
      m.ham X = (e : ℂ) • X := fun X Y h h' => by
    have : X = (1 / 2 : ℂ) • ((X + Y) + (X - Y)) := by
      rw [show X + Y + (X - Y) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]; norm_num
    rw [this, ham_smul, ham_add, h, h', ← smul_add, smul_comm]
  have solA := half A B h1 (by rw [← hΨ]; exact he)
  have solB : m.ham B = (e : ℂ) • B := half B A (by rw [add_comm B A]; exact h1) (by
    rw [show B - A = (-1 : ℂ) • Ψ by rw [hΨ, neg_one_smul, neg_sub], ham_smul, he, smul_comm])
  by_cases hA0 : A = 0
  · right; rw [hΨ, hA0, zero_sub, neg_neg]; exact pB
  by_cases hB0 : B = 0
  · left; rw [hΨ, hB0, sub_zero]; exact pA
  exfalso
  obtain ⟨s, hsa⟩ : ∃ s : Occ L, s.card = a := by
    by_contra hn
    push Not at hn
    exact hA0 (by ext s t; by_contra h; exact hn s (sA s t h).1)
  have hw := m.full pB sB solB hB0 hsa
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hw
  have hBt : B t s ≠ 0 := by rwa [mulVec_single_one] at ht
  refine m.full pA sA solA hA0 (sB t s hBt).1 (m.ker_basis pA solA (v := B *ᵥ Pi.single s 1) ?_ ht)
  rw [mulVec_mulVec, hAB, zero_mulVec]

/-- **Every covalent structure occurs in the lowest state.** `Ψ s s` is the amplitude of the structure with
spin up on the atoms `s` and spin down on all other atoms. -/
theorem covalent {a : ℕ} {e : ℝ} (hf : m.Floor a e) {Ψ : Mat L} (hs : Supp a Ψ)
    (he : m.ham Ψ = (e : ℂ) • Ψ) (h0 : Ψ ≠ 0) {s : Occ L} (hc : s.card = a) : Ψ s s ≠ 0 := by
  have herm : ∀ Φ : Mat L, Supp a Φ → Φᴴ = Φ → m.ham Φ = (e : ℂ) • Φ → Φ s s = 0 → Φ = 0 :=
    fun Φ hs hh he hz => by
      by_contra h0
      rcases m.one_sign hf hs hh he with p | p
      · exact (m.diag_pos p hs he h0 hc).ne' hz
      · have h1 := m.diag_pos (R := -Φ) p (by have := supp_smul (-1) hs; rwa [neg_one_smul] at this)
          (e := e) (by rw [← neg_one_smul ℂ, ham_smul, he, smul_comm]) (neg_ne_zero.2 h0) hc
        rw [Matrix.neg_apply, hz, neg_zero] at h1
        exact lt_irrefl _ h1
  intro hz
  have he' : m.ham Ψᴴ = (e : ℂ) • Ψᴴ := by
    rw [← ham_star, he, conjTranspose_smul]; simp
  have a1 := herm (Ψ + Ψᴴ) (supp_add hs (supp_star hs))
    (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]) (by rw [ham_add, he, he', smul_add])
    (by rw [Matrix.add_apply, conjTranspose_apply, hz, star_zero, add_zero])
  have a2 := herm (Complex.I • (Ψ + (-1 : ℂ) • Ψᴴ)) (supp_smul _ (supp_add hs (supp_smul _ (supp_star hs))))
    (by
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose]
      simp only [RCLike.star_def, Complex.conj_I, map_neg, map_one, neg_smul, one_smul, smul_add, smul_neg,
        neg_neg]
      abel)
    (by rw [ham_smul, ham_add, ham_smul, he, he']; module)
    (by simp [conjTranspose_apply, hz])
  have a3 : Ψ + (-1 : ℂ) • Ψᴴ = 0 := (smul_eq_zero.1 a2).resolve_left Complex.I_ne_zero
  apply h0
  have : (2 : ℂ) • Ψ = (Ψ + Ψᴴ) + (Ψ + (-1 : ℂ) • Ψᴴ) := by module
  rw [a1, a3, add_zero] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- **The lowest state is unique** (up to a factor). -/
theorem unique_lowest {a : ℕ} {e : ℝ} (hf : m.Floor a e) {Φ Ψ : Mat L} (hs : Supp a Φ) (hs' : Supp a Ψ)
    (he : m.ham Φ = (e : ℂ) • Φ) (he' : m.ham Ψ = (e : ℂ) • Ψ) (h0 : Ψ ≠ 0) : ∃ z : ℂ, Φ = z • Ψ := by
  obtain ⟨s, t, hst⟩ : ∃ s t, Ψ s t ≠ 0 := by
    by_contra h; push Not at h; exact h0 (by ext s t; exact h s t)
  have hc := (hs' s t hst).1
  have h1 := m.covalent hf hs' he' h0 hc
  refine ⟨Φ s s / Ψ s s, ?_⟩
  by_contra hne
  refine m.covalent hf (Ψ := Φ + (-(Φ s s / Ψ s s)) • Ψ) (supp_add hs (supp_smul _ hs')) ?_ ?_ hc ?_
  · rw [ham_add, ham_smul, he, he', smul_add, smul_comm]
  · intro h2; apply hne; rw [neg_smul, ← sub_eq_add_neg] at h2; exact sub_eq_zero.1 h2
  · rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp; ring
end Molecule
end VIF.Magnet
