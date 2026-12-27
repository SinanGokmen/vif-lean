import Mathlib
/-! High spin / low spin in an octahedral field: `Δ` = splitting, `P` = pairing energy. -/
namespace VIF
/-- energy of `t` electrons in t₂g and `e` in e_g -/
noncomputable def spinE (Δ P : ℝ) (t e : ℕ) : ℝ := Δ * e + P * ((t - 3 : ℕ) + (e - 2 : ℕ))

/-- low-spin and high-spin t₂g occupations of dᴺ -/
def tLow (N : ℕ) : ℕ := min N 6
def tHigh (N : ℕ) : ℕ := if N ≤ 3 then N else if N ≤ 5 then 3 else if N ≤ 8 then N - 2 else 6

/-- **Strong field**: if `P ≤ Δ`, low spin has the lowest energy of all configurations. -/
theorem low_spin_ground (Δ P : ℝ) (hP : 0 ≤ P) (h : P ≤ Δ) (t e : ℕ) (ht : t ≤ 6) (he : e ≤ 4) :
    spinE Δ P (tLow (t + e)) (t + e - tLow (t + e)) ≤ spinE Δ P t e := by
  interval_cases t <;> interval_cases e <;> norm_num [spinE, tLow] <;> linarith

/-- **Weak field**: if `Δ ≤ P`, high spin has the lowest energy of all configurations. -/
theorem high_spin_ground (Δ P : ℝ) (hΔ : 0 ≤ Δ) (h : Δ ≤ P) (t e : ℕ) (ht : t ≤ 6) (he : e ≤ 4) :
    spinE Δ P (tHigh (t + e)) (t + e - tHigh (t + e)) ≤ spinE Δ P t e := by
  interval_cases t <;> interval_cases e <;> norm_num [spinE, tHigh] <;> linarith

/-- The two differ exactly for d⁴–d⁷. -/
theorem spin_choice (N : ℕ) (hN : N ≤ 10) : tLow N ≠ tHigh N ↔ 4 ≤ N ∧ N ≤ 7 := by
  interval_cases N <;> simp [tLow, tHigh]

/-- **Crossover**: for d⁴–d⁷ low spin wins strictly iff `P < Δ`. -/
theorem spin_crossover (Δ P : ℝ) (N : ℕ) (h4 : 4 ≤ N) (h7 : N ≤ 7) :
    spinE Δ P (tLow N) (N - tLow N) < spinE Δ P (tHigh N) (N - tHigh N) ↔ P < Δ := by
  interval_cases N <;> norm_num [spinE, tLow, tHigh] <;> constructor <;> intro h <;> linarith

/-- unpaired electrons -/
def unpaired (t e : ℕ) : ℕ := min t (6 - t) + min e (4 - e)
theorem unpaired_d6 : unpaired (tHigh 6) (6 - tHigh 6) = 4 ∧ unpaired (tLow 6) (6 - tLow 6) = 0 := by
  decide
end VIF
