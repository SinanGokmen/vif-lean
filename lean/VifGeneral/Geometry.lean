import VifGeneral.Pi
/-! d-σ rank of concrete coordination geometries, and the resulting electron counts. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF
/-- σ couplings of (z², x²−y², xy, xz, yz) to a ligand in direction `v` (scaled by rule 1). -/
def dRow (v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![2 * v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2, v 0 ^ 2 - v 1 ^ 2, v 0 * v 1, v 0 * v 2, v 1 * v 2]
def dMat {l : ℕ} (dirs : Fin l → Fin 3 → ℝ) : Matrix (Fin 5) (Fin l) ℝ :=
  of fun i k => dRow (dirs k) i

/-- If the d orbitals stay orthogonal under the ligand set, the rank is the number seen. -/
lemma rank_of_gram {l : ℕ} (B : Matrix (Fin 5) (Fin l) ℝ) (g : Fin 5 → ℝ)
    (h : B * Bᵀ = diagonal g) : B.rank = Fintype.card {i // g i ≠ 0} := by
  rw [← rank_self_mul_transpose, h, rank_diagonal]

def linear : Fin 2 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, -1]]
def tetrahedral : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
def squarePlanar : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]
def squarePyramid : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1]]
noncomputable def trigBipyramid : Fin 5 → Fin 3 → ℝ :=
  ![![2, 0, 0], ![-1, √3, 0], ![-1, -√3, 0], ![0, 0, 2], ![0, 0, -2]]
def octahedral : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
noncomputable def tricappedPrism : Fin 9 → Fin 3 → ℝ :=
  ![![2, 0, 2], ![2, 0, -2], ![-1, √3, 2], ![-1, √3, -2], ![-1, -√3, 2], ![-1, -√3, -2],
    ![-2, 0, 0], ![1, √3, 0], ![1, -√3, 0]]

lemma s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

macro "gram" : tactic => `(tactic| (
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, dRow, linear, tetrahedral, squarePlanar, squarePyramid, trigBipyramid, octahedral,
      tricappedPrism, Matrix.mul_apply, Fin.sum_univ_succ, diagonal] <;>
    ring_nf <;> (try simp only [s3]) <;> norm_num))
macro "cnt" : tactic => `(tactic| (
  simp only [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_five]; norm_num))

theorem rank_linear : (dMat linear).rank = 1 := by
  rw [rank_of_gram _ ![8, 0, 0, 0, 0] (by gram)]; cnt
theorem rank_tetrahedral : (dMat tetrahedral).rank = 3 := by
  rw [rank_of_gram _ ![0, 0, 4, 4, 4] (by gram)]; cnt
theorem rank_squarePlanar : (dMat squarePlanar).rank = 2 := by
  rw [rank_of_gram _ ![4, 4, 0, 0, 0] (by gram)]; cnt
theorem rank_squarePyramid : (dMat squarePyramid).rank = 2 := by
  rw [rank_of_gram _ ![8, 4, 0, 0, 0] (by gram)]; cnt
theorem rank_trigBipyramid : (dMat trigBipyramid).rank = 3 := by
  rw [rank_of_gram _ ![176, 24, 6, 0, 0] (by gram)]; cnt
theorem rank_octahedral : (dMat octahedral).rank = 2 := by
  rw [rank_of_gram _ ![12, 4, 0, 0, 0] (by gram)]; cnt
theorem rank_tricappedPrism : (dMat tricappedPrism).rank = 5 := by
  rw [rank_of_gram _ ![144, 72, 18, 48, 48] (by gram)]; cnt

variable {s : Type*} [Fintype s] [DecidableEq s]
/-- Strict capacity (bonding + nonbonding, in electrons) of a σ complex of given geometry. -/
theorem capacity {l : ℕ} (dirs : Fin l → Fin 3 → ℝ) (As : Matrix s s ℝ) (Bs : Matrix s (Fin l) ℝ)
    (D : Matrix (Fin l) (Fin l) ℝ) (hs : As.PosDef) (hD : D.IsSymm)
    (h : ∀ y, dMat dirs *ᵥ y = 0 → y ≠ 0 → q (ligEff As Bs D) y < 0) :
    2 * (negIdx (complexM As (dMat dirs) Bs D) + zeroIdx (complexM As (dMat dirs) Bs D))
      + 2 * (dMat dirs).rank = 2 * l + 10 := by
  obtain ⟨a, b, -⟩ := nonbonding_d_strong As (dMat dirs) Bs D hs hD h
  simp only [Fintype.card_fin] at a b; omega

/-- **Octahedral σ complexes hold exactly 18 electrons.** -/
theorem octahedral_18 (As : Matrix s s ℝ) (Bs : Matrix s (Fin 6) ℝ) (D : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : As.PosDef) (hD : D.IsSymm)
    (h : ∀ y, dMat octahedral *ᵥ y = 0 → y ≠ 0 → q (ligEff As Bs D) y < 0) :
    2 * (negIdx (complexM As (dMat octahedral) Bs D)
      + zeroIdx (complexM As (dMat octahedral) Bs D)) = 18 := by
  have := capacity octahedral As Bs D hs hD h; rw [rank_octahedral] at this; omega

/-- **Nine-coordinate tricapped prisms (ReH₉²⁻) hold exactly 18 electrons.** -/
theorem tricapped_18 (As : Matrix s s ℝ) (Bs : Matrix s (Fin 9) ℝ) (D : Matrix (Fin 9) (Fin 9) ℝ)
    (hs : As.PosDef) (hD : D.IsSymm)
    (h : ∀ y, dMat tricappedPrism *ᵥ y = 0 → y ≠ 0 → q (ligEff As Bs D) y < 0) :
    2 * (negIdx (complexM As (dMat tricappedPrism) Bs D)
      + zeroIdx (complexM As (dMat tricappedPrism) Bs D)) = 18 := by
  have := capacity tricappedPrism As Bs D hs hD h; rw [rank_tricappedPrism] at this; omega
end VIF
