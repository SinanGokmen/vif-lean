import VifGeneral.HandFloor
import VifGeneral.TrialLevels
/-! # An energy floor read from the drawing

A molecule is a drawing: dots with loops `α i`, lines `h i j`, and a repulsion `V` between the electrons on the dots. Every dot
contributes one number, which depends only on its own loop, its own lines and its own repulsion `W i`. With any level `μ`
the sum of these numbers and `μ N` lies below the energy of every state with `N` electrons. This covers heteroatoms, ions and
excited states.

A line may be divided between its two ends as one likes (`split_lines`). The best division makes the floor higher. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- **Dividing lines.** Only `K + Kᴴ` matters: the two ends of a line may carry different parts of it. -/
theorem split_lines {K h : Matrix (Fin L) (Fin L) ℂ} (hK : K + Kᴴ = h + hᴴ) (V : Matrix (Fin L) (Fin L) ℝ) (ψ : Conf L → ℂ) :
    energy (pppH K K V) ψ = energy (pppH h h V) ψ := by
  have t : ∀ γ : Matrix (Fin L) (Fin L) ℂ, γᴴ = γ → (trace (K * γ)).re = (trace (h * γ)).re := fun γ hγ => by
    have a : ∀ M : Matrix (Fin L) (Fin L) ℂ, (trace (Mᴴ * γ)).re = (trace (M * γ)).re := fun M => by
      have : trace (Mᴴ * γ) = star (trace (M * γ)) := by
        rw [← trace_conjTranspose, conjTranspose_mul, hγ, trace_mul_comm]
      rw [this]; simp
    have b := congrArg (fun M => (trace (M * γ)).re) hK
    simp only [Matrix.add_mul, trace_add, Complex.add_re, a] at b
    linarith
  rw [energy_ppp, energy_ppp, energy_hub, energy_hub, t _ (bondU_psd ψ).isHermitian.eq, t _ (bondD_psd ψ).isHermitian.eq]

/-- charges add up to the number of electrons -/
lemma charges_sum {a b : ℕ} {ψ : Conf L → ℂ} (hs : Sec a b ψ) (h1 : wt ψ = 1) :
    ∑ i, ((bondU ψ i i).re + (bondD ψ i i).re) = a + b := by
  have u := congrArg Complex.re (tr_bondU hs h1)
  have d := congrArg Complex.re (tr_bondD hs h1)
  simp only [trace, diag, Complex.re_sum, Complex.natCast_re] at u d
  rw [Finset.sum_add_distrib, u, d]

/-- the charge of an atom cannot differ from one electron by more than its ionic weight -/
lemma charge_ionic {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    |(bondU ψ i i).re + (bondD ψ i i).re - 1| ≤ ionic ψ i := by
  have m := meet_ionic h1 i
  have m0 : 0 ≤ meet ψ i := Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have m1 : meet ψ i ≤ ionic ψ i := Finset.sum_le_sum fun x _ => by
    by_cases p : i ∈ x.1 <;> by_cases q : i ∈ x.2 <;> simp [p, q]
  rw [abs_le]; constructor <;> linarith

/-- what the drawing of one dot says: its loop measured from `μ`, its repulsion and the squares of its lines -/
noncomputable def dotFloor (α W d2 μ : ℝ) : ℝ := (α - μ) + (W / 2 - |α - μ|) / 2 - √((W / 2 - |α - μ|) ^ 2 / 4 + d2)

/-- **The energy floor read from the drawing.** `K` holds the lines and, on the diagonal, the loops `α`. `V` is the repulsion
between all dots and never falls below the repulsion `W` on the dots alone. `μ` is any level. -/
theorem drawing_floor {K : Matrix (Fin L) (Fin L) ℂ} {α : Fin L → ℝ} (hα : ∀ i, K i i = α i) {V : Matrix (Fin L) (Fin L) ℝ}
    {W : Fin L → ℝ} (hV : (V - diagonal W).PosSemidef) (μ : ℝ) {a b : ℕ} {ψ : Conf L → ℂ} (hs : Sec a b ψ) (h1 : wt ψ = 1) :
    μ * (a + b) + ∑ i, dotFloor (α i) (W i) (∑ j ∈ Finset.univ.erase i, ‖K i j‖ ^ 2) μ ≤ energy (pppH K K V) ψ := by
  refine le_trans ?_ (ppp_ge_hub K K hV h1)
  rw [energy_hub, ← charges_sum hs h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  have t : ∀ γ : Matrix (Fin L) (Fin L) ℂ, (trace (K * γ)).re = ∑ i, ∑ j, (K i j * γ j i).re := fun γ => by
    simp only [trace, diag, mul_apply, Complex.re_sum]
  rw [t, t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have r := row_floor h1 K K i
  have m := meet_ionic h1 i
  have q := charge_ionic h1 i
  have e : bondSq K K i = ∑ j ∈ Finset.univ.erase i, ‖K i j‖ ^ 2 := by
    unfold bondSq; rw [Finset.sum_add_distrib]; ring
  rw [e] at r
  set d2 := ∑ j ∈ Finset.univ.erase i, ‖K i j‖ ^ 2
  have o := one_atom (2 * (W i / 2 - |α i - μ|)) (d2 := d2) (by positivity) (ionic_nonneg ψ i) (ionic_le_one h1 i)
  have o' : atomFloor (2 * (W i / 2 - |α i - μ|)) d2 = (W i / 2 - |α i - μ|) / 2 - √((W i / 2 - |α i - μ|) ^ 2 / 4 + d2) := by
    unfold atomFloor; congr 1
    · ring
    · congr 1; ring
  rw [o'] at o
  have k : ∀ γ : Matrix (Fin L) (Fin L) ℂ, (K i i * γ i i).re = α i * (γ i i).re := fun γ => by
    rw [hα, Complex.re_ofReal_mul]
  rw [k, k]
  unfold dotFloor
  have me : meet ψ i = (ionic ψ i + ((bondU ψ i i).re + (bondD ψ i i).re) - 1) / 2 := by linarith
  rw [me]
  set x := (bondU ψ i i).re + (bondD ψ i i).re - 1 with hx
  have c : -(|α i - μ| * ionic ψ i) ≤ (α i - μ) * x := by
    have h2 : |(α i - μ) * x| ≤ |α i - μ| * ionic ψ i := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left q (abs_nonneg _)
    exact (abs_le.1 h2).1
  have f1 : (bondU ψ i i).re + (bondD ψ i i).re = x + 1 := by rw [hx]; ring
  have f2 : α i * (bondU ψ i i).re + α i * (bondD ψ i i).re = α i * (x + 1) := by rw [← f1]; ring
  rw [f1] 
  have f3 : W i * ((ionic ψ i + (x + 1) - 1) / 2) - W i * x / 2 = W i * ionic ψ i / 2 := by ring
  nlinarith

/-- Without loops and with `μ = 0` this is the line of `hand_floor_ppp`. -/
lemma dotFloor_plain (W d2 : ℝ) : dotFloor 0 W d2 0 = W / 4 - √(W ^ 2 / 16 + d2) := by
  unfold dotFloor; simp only [sub_self, abs_zero, sub_zero, zero_add]; congr 1
  · ring
  · congr 1; ring
end VIF
