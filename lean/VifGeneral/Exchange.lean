import VifGeneral.Competition
/-! Spin inside the graph: one copy of the graph per spin, split by exchange on the d shell. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
variable {d h : Type*} [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]

/-- Graph of one spin channel: the d block is shifted by `x` (`-x` for majority spin). -/
def spinGraph (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (x : ℝ) :
    Matrix (d ⊕ h) (d ⊕ h) ℝ := fromBlocks (A + x • 1) C Cᵀ Q

/-- Effective d matrix, the same for both spins. -/
noncomputable def effD (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) : Matrix d d ℝ :=
  A - C * Q⁻¹ * Cᵀ

/-- The two-spin graph is two disconnected graphs, so its counts add. -/
theorem two_spin_graph (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (x : ℝ)
    (hA : A.IsSymm) (hQ : Q.IsSymm) :
    LPI (fromBlocks (spinGraph A C Q (-x)) 0 0 (spinGraph A C Q x))
      = LPI (spinGraph A C Q (-x)) + LPI (spinGraph A C Q x) := by
  have hs : ∀ y : ℝ, (spinGraph A C Q y).IsSymm := fun y => by
    unfold Matrix.IsSymm spinGraph
    rw [fromBlocks_transpose]; simp [hA.eq, hQ.eq]
  exact LPI_blocks _ _ (hs _) (hs _)

/-- Exchange passes unchanged through the elimination of the ligands. -/
theorem spin_channel (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (x : ℝ)
    (hA : A.IsSymm) (hQ : Q.IsSymm) (hu : IsUnit Q) :
    LPI (spinGraph A C Q x) = LPI (effD A C Q + x • 1) + LPI Q := by
  unfold spinGraph effD
  rw [LPI_eliminate _ C Q (by unfold Matrix.IsSymm; simp [hA.eq]) hQ hu]
  congr 2; abel

/-- **Unpaired-electron theorem.** Fill both spin channels to the same energy. The number of
unpaired electrons is the number of effective d levels `δ` lying within `x` of that energy. -/
theorem unpaired_window (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hA : A.IsSymm) (hQ : Q.IsSymm) (hu : IsUnit Q) :
    ∃ (U : Matrix d d ℝ) (δ : d → ℝ), Uᵀ * U = 1 ∧ Uᵀ * effD A C Q * U = diagonal δ ∧
      negIdx (spinGraph A C Q (-x))
        = negIdx (spinGraph A C Q x) + Fintype.card {i // -x ≤ δ i ∧ δ i < x} := by
  have hQi : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hs : (effD A C Q).IsSymm := by
    unfold Matrix.IsSymm effD
    simp only [transpose_sub, transpose_mul, transpose_transpose, hQi, hA.eq, Matrix.mul_assoc]
  obtain ⟨U, δ, hU, hδ⟩ := exists_orth_diag _ hs
  refine ⟨U, δ, hU, hδ, ?_⟩
  have cnt : ∀ y : ℝ, negIdx (effD A C Q + y • 1) = Fintype.card {i // δ i < -y} := fun y => by
    have := congrArg Prod.fst (LPI_counts_levels (effD A C Q) 1 U δ (-y) (isUnit_of_orth hU)
      (by rw [Matrix.mul_one, hU]) hδ)
    simpa [LPI, neg_smul, sub_neg_eq_add] using this
  have a := congrArg Prod.fst (spin_channel A C Q (-x) hA hQ hu)
  have b := congrArg Prod.fst (spin_channel A C Q x hA hQ hu)
  simp only [LPI, Prod.fst_add] at a b
  rw [a, b, cnt, cnt, neg_neg]
  have : Fintype.card {i // δ i < x}
      = Fintype.card {i // δ i < -x} + Fintype.card {i // -x ≤ δ i ∧ δ i < x} := by
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : δ i < -x
    · have h2 : δ i < x := by linarith
      simp [h1, h2, not_le.2 h1]
    · simp [h1, not_lt.1 h1]
  omega

/-- The metal can never carry more unpaired electrons than it has d orbitals. -/
theorem unpaired_le (A : Matrix d d ℝ) (C : Matrix d h ℝ) (Q : Matrix h h ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hA : A.IsSymm) (hQ : Q.IsSymm) (hu : IsUnit Q) :
    negIdx (spinGraph A C Q x) ≤ negIdx (spinGraph A C Q (-x)) ∧
      negIdx (spinGraph A C Q (-x)) ≤ negIdx (spinGraph A C Q x) + Fintype.card d := by
  obtain ⟨U, δ, -, -, h1⟩ := unpaired_window A C Q x hx hA hQ hu
  have := Fintype.card_subtype_le fun i => -x ≤ δ i ∧ δ i < x
  omega

/-- Energy with `a` majority and `b` minority electrons on levels `ε`, exchange constant `J`:
orbital energies minus `J m² / 4`, where `m = a - b`. -/
noncomputable def spinEnergy (J : ℝ) (ε : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range a, ε i + ∑ i ∈ Finset.range b, ε i - J * ((a : ℝ) - b) ^ 2 / 4

/-- **Spin-flip rule.** Going from `m` to `m + 2` unpaired electrons pays off exactly when the
orbital gap is smaller than `J (m + 1)`; here `m + 1 = a - b`. -/
theorem spin_flip (J : ℝ) (ε : ℕ → ℝ) (a b : ℕ) :
    spinEnergy J ε (a + 1) b < spinEnergy J ε a (b + 1) ↔ ε a - ε b < J * ((a : ℝ) - b) := by
  unfold spinEnergy
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  push_cast
  constructor <;> intro h1 <;> nlinarith

/-- d-shell moment when levels `b, …, a-1` are singly occupied and level `i` has d weight `w i` -/
noncomputable def dMoment (w : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ i ∈ Finset.Ico b a, w i

/-- Spin energy with exchange acting only on the d part of each orbital. -/
noncomputable def spinEnergyD (J : ℝ) (ε w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range a, ε i + ∑ i ∈ Finset.range b, ε i - J * dMoment w a b ^ 2 / 4

/-- **Weighted spin-flip rule.** Ligand-centred orbitals (small `w`) gain little from exchange. -/
theorem spin_flip_weighted (J : ℝ) (ε w : ℕ → ℝ) (a b : ℕ) (hab : b + 1 ≤ a) :
    spinEnergyD J ε w (a + 1) b < spinEnergyD J ε w a (b + 1) ↔
      ε a - ε b < J * (w a + w b) * (2 * dMoment w a (b + 1) + w a + w b) / 4 := by
  have h1 : dMoment w (a + 1) b = dMoment w a (b + 1) + w a + w b := by
    unfold dMoment
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]; ring
  unfold spinEnergyD
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  constructor <;> intro h2 <;> nlinarith

/-- With pure d orbitals the weighted energy is the simple one. -/
theorem spinEnergyD_pure (J : ℝ) (ε : ℕ → ℝ) (a b : ℕ) (hab : b ≤ a) :
    spinEnergyD J ε (fun _ => 1) a b = spinEnergy J ε a b := by
  unfold spinEnergyD spinEnergy dMoment
  simp [Nat.cast_sub hab]

/-- octahedral d levels: three at 0, then two at `Δ` -/
noncomputable def octLevels (Δ : ℝ) (i : ℕ) : ℝ := if i < 3 then 0 else Δ

/-- **Octahedral thresholds** from exchange: high spin beats low spin below `3J` for d⁴ and d⁵,
and below `2J` for d⁶ and d⁷. -/
theorem octahedral_thresholds (J Δ : ℝ) :
    (spinEnergy J (octLevels Δ) 4 0 < spinEnergy J (octLevels Δ) 3 1 ↔ Δ < 3 * J) ∧
    (spinEnergy J (octLevels Δ) 5 0 < spinEnergy J (octLevels Δ) 3 2 ↔ Δ < 3 * J) ∧
    (spinEnergy J (octLevels Δ) 5 1 < spinEnergy J (octLevels Δ) 3 3 ↔ Δ < 2 * J) ∧
    (spinEnergy J (octLevels Δ) 5 2 < spinEnergy J (octLevels Δ) 4 3 ↔ Δ < 2 * J) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [spinEnergy, octLevels, Finset.sum_range_succ] <;>
    constructor <;> intro h1 <;> linarith
end VIF
