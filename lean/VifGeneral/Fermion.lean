import Mathlib
/-! Electrons as signed operators on occupation sets, with the canonical anticommutation relations. -/
set_option linter.unusedSectionVars false
open Matrix
namespace VIF
variable {L : ℕ}

/-- sign of removing an electron from site `j`: one factor `-1` for every electron before it -/
def sg (S : Finset (Fin L)) (j : Fin L) : ℝ := (-1) ^ (S.filter (· < j)).card

/-- annihilation operator on occupation sets -/
def ann (j : Fin L) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ :=
  of fun R S => if j ∈ S ∧ R = S.erase j then sg S j else 0

lemma sg_sq (S : Finset (Fin L)) (j : Fin L) : sg S j * sg S j = 1 := by
  unfold sg; rw [← mul_pow]; simp
lemma abs_sg (S : Finset (Fin L)) (j : Fin L) : |sg S j| = 1 := by simp [sg, abs_pow]
lemma sg_erase_self (S : Finset (Fin L)) (j : Fin L) : sg (S.erase j) j = sg S j := by
  unfold sg; congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
lemma sg_insert_self (S : Finset (Fin L)) (j : Fin L) : sg (insert j S) j = sg S j := by
  unfold sg; congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun h => ⟨h.1.resolve_left h.2.ne, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
lemma sg_insert (S : Finset (Fin L)) (i j : Fin L) (hj : j ∉ S) :
    sg (insert j S) i = (if j < i then -1 else 1) * sg S i := by
  unfold sg; rw [Finset.filter_insert]
  by_cases h : j < i
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · rw [if_neg h, if_neg h, one_mul]
lemma sg_erase (S : Finset (Fin L)) (i j : Fin L) (hj : j ∈ S) :
    sg (S.erase j) i = (if j < i then -1 else 1) * sg S i := by
  have := sg_insert (S.erase j) i j (by simp)
  rw [Finset.insert_erase hj] at this
  rw [this]; split_ifs <;> ring

lemma mul_ann (M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ) (j : Fin L) (R S : Finset (Fin L)) :
    (M * ann j) R S = if j ∈ S then M R (S.erase j) * sg S j else 0 := by
  rw [mul_apply]
  by_cases h : j ∈ S
  · rw [Finset.sum_eq_single (S.erase j)]
    · simp [ann, h]
    · intro Q _ hQ; simp [ann, hQ]
    · simp
  · simp [ann, h]
lemma mul_cre (M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ) (j : Fin L) (R S : Finset (Fin L)) :
    (M * (ann j)ᵀ) R S = if j ∉ S then M R (insert j S) * sg S j else 0 := by
  rw [mul_apply]
  by_cases h : j ∈ S
  · rw [if_neg (by simpa using h)]
    refine Finset.sum_eq_zero fun Q _ => ?_
    have : ¬ (j ∈ Q ∧ S = Q.erase j) := by rintro ⟨_, rfl⟩; simp at h
    simp [ann, this]
  · rw [if_pos h, Finset.sum_eq_single (insert j S)]
    · simp [ann, Finset.erase_insert h, sg_insert_self]
    · intro Q _ hQ
      have : ¬ (j ∈ Q ∧ S = Q.erase j) := by
        rintro ⟨hj, rfl⟩; exact hQ (Finset.insert_erase hj).symm
      simp [ann, this]
    · simp

/-- **Canonical anticommutation relations.** -/
theorem car (i j : Fin L) :
    ann i * (ann j)ᵀ + (ann j)ᵀ * ann i = if i = j then 1 else 0 := by
  ext R S
  rw [Matrix.add_apply, mul_cre, mul_ann]
  by_cases hij : i = j
  · subst hij
    by_cases h : i ∈ S
    · have : (i ∈ R ∧ S.erase i = R.erase i) ↔ R = S := by
        constructor
        · rintro ⟨a, b⟩; rw [← Finset.insert_erase a, ← b, Finset.insert_erase h]
        · rintro rfl; exact ⟨h, rfl⟩
      by_cases e : R = S
      · subst e; simp [ann, h, sg_sq]
      · simp [ann, h, this, e]
    · by_cases e : R = S
      · subst e; simp [ann, h, sg_insert_self, sg_sq, Finset.erase_insert h]
      · simp [ann, h, e, Finset.erase_insert h]
  · simp only [ann, of_apply, transpose_apply, if_neg hij, Matrix.zero_apply, Finset.mem_insert, hij,
      false_or]
    by_cases h : i ∈ S
    swap
    · simp [h]
    by_cases h' : j ∈ S
    · have : ¬ (j ∈ R ∧ S.erase i = R.erase j) := by
        rintro ⟨_, b⟩
        have : j ∈ S.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, h'⟩
        rw [b] at this; simp at this
      simp [h, h', this]
    · have he : (insert j S).erase i = insert j (S.erase i) :=
        Finset.erase_insert_of_ne (Ne.symm hij)
      have hn : j ∉ S.erase i := fun a => h' (Finset.mem_of_mem_erase a)
      have : (j ∈ R ∧ S.erase i = R.erase j) ↔ R = insert j (S.erase i) := by
        constructor
        · rintro ⟨a, b⟩; rw [b, Finset.insert_erase a]
        · rintro rfl; exact ⟨by simp, (Finset.erase_insert hn).symm⟩
      by_cases e : R = insert j (S.erase i)
      · subst e
        simp only [h, h', he, this, not_false_eq_true, ite_true, true_and]
        rw [sg_insert S i j h', sg_insert_self, sg_erase S j i h]
        rcases lt_or_gt_of_ne hij with g | g
        · simp [g, not_lt.2 g.le]; ring
        · simp [g, not_lt.2 g.le]; ring
      · simp [h, h', he, this, e]

theorem car' (i j : Fin L) : ann i * ann j + ann j * ann i = 0 := by
  ext R S
  rw [Matrix.add_apply, mul_ann, mul_ann, Matrix.zero_apply]
  simp only [ann, of_apply, Finset.mem_erase]
  by_cases hij : i = j
  · subst hij; simp
  by_cases h : i ∈ S
  swap
  · simp [h]
  by_cases h' : j ∈ S
  swap
  · simp [h']
  have he : (S.erase j).erase i = (S.erase i).erase j := Finset.erase_right_comm
  simp only [h, h', hij, Ne.symm hij, he, ne_eq, not_false_eq_true, true_and, and_true, ite_true]
  by_cases e : R = (S.erase i).erase j
  · simp only [e, ite_true]
    rw [sg_erase S i j h', sg_erase S j i h]
    rcases lt_or_gt_of_ne hij with g | g
    · simp [g, not_lt.2 g.le]; ring
    · simp [g, not_lt.2 g.le]; ring
  · simp [e]

/-- one electron moves from site `j` to site `i` -/
def hop (i j : Fin L) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ := (ann i)ᵀ * ann j

lemma hop_apply (i j : Fin L) (hij : i ≠ j) (R S : Finset (Fin L)) :
    hop i j R S = if j ∈ S ∧ i ∉ S ∧ R = insert i (S.erase j) then sg (S.erase j) i * sg S j else 0 := by
  rw [hop, mul_ann]
  by_cases h : j ∈ S
  swap
  · simp [h]
  simp only [h, ite_true, true_and, transpose_apply, ann, of_apply]
  by_cases h' : i ∈ S
  · have : ¬ (i ∈ R ∧ S.erase j = R.erase i) := by
      rintro ⟨_, b⟩
      have : i ∈ S.erase j := Finset.mem_erase.2 ⟨hij, h'⟩
      rw [b] at this; simp at this
    simp [h', this]
  · have hn : i ∉ S.erase j := fun a => h' (Finset.mem_of_mem_erase a)
    have : (i ∈ R ∧ S.erase j = R.erase i) ↔ R = insert i (S.erase j) := by
      constructor
      · rintro ⟨a, b⟩; rw [b, Finset.insert_erase a]
      · rintro rfl; exact ⟨by simp, (Finset.erase_insert hn).symm⟩
    by_cases e : R = insert i (S.erase j)
    · simp [h', this, e, sg_insert_self]
    · simp [this, e]
end VIF
