import VifGeneral.SpinReflection
/-! # Three spin states are too many

Three electrons with three different spin states on two atoms, hopping `t = 1`, repulsion `U = 1` between any two
electrons on one atom. A state of energy `-51/31 = -1.645…` exists, while Müller's expression is at least `-8/5` for
every one-electron matrix. So Müller's expression is a floor for the energy of electrons because an atom holds at
most two of them. The bound `-8/5` is proved for any number of spin states. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.ThreeSpins

/-- where the three electrons are: `p σ` is the atom of the electron with spin state `σ` -/
abbrev Pos := Fin 3 → Fin 2

/-- number of pairs of electrons on the same atom -/
def pairs (p : Pos) : ℚ := (if p 0 = p 1 then 1 else 0) + (if p 0 = p 2 then 1 else 0) + (if p 1 = p 2 then 1 else 0)

/-- one electron changes its atom -/
def oneMove (p q : Pos) : Bool := (Finset.univ.filter fun σ => p σ ≠ q σ).card = 1

/-- Hamiltonian of the three electrons -/
def H (p q : Pos) : ℚ := (if p = q then pairs p else 0) - (if oneMove p q then 1 else 0)

/-- the trial state: amplitude 2 when all electrons share one atom, 3 otherwise -/
def ψ (p : Pos) : ℚ := if p 0 = p 1 ∧ p 1 = p 2 then 2 else 3

theorem trial_energy : (∑ p, ∑ q, ψ p * H p q * ψ q) = -(51 / 31) * ∑ p, ψ p ^ 2 := by decide +kernel

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- hopping between the two atoms; the spin state `κ` does not change -/
def T (κ : Type) [DecidableEq κ] : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ := of fun a b => if a.1 ≠ b.1 ∧ a.2 = b.2 then -1 else 0

/-- charge of an atom for the one-electron matrix `s²` -/
noncomputable def charge (s : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (A : Fin 2) : ℝ := ∑ σ, ((s * s) (A, σ) (A, σ)).re

/-- Müller's expression with `U = 1`, written with the root `s` of the one-electron matrix `γ = s²` -/
noncomputable def mueller (s : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : ℝ :=
  (trace (T κ * (s * s))).re + ∑ A, (charge s A ^ 2 - ∑ σ, ∑ τ, ‖s (A, σ) (A, τ)‖ ^ 2) / 2

/-- **For three spin states, or more, Müller's expression of three electrons lies above the energy of a true state.** -/
theorem mueller_too_high {s : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ} (hs : sᴴ = s) (h3 : (trace (s * s)).re = 3) :
    -(8 / 5) ≤ mueller s := by
  have sym : ∀ a b, s b a = conj (s a b) := fun a b => by
    have := congrFun (congrFun hs b) a; rw [conjTranspose_apply] at this; exact this.symm
  have nn : ∀ a b, (s a b * s b a).re = ‖s a b‖ ^ 2 := fun a b => by
    rw [sym a b, Complex.mul_conj']; norm_cast
  have kin : (trace (T κ * (s * s))).re = - 2 * ∑ σ : κ, ((s * s) (0, σ) (1, σ)).re := by
    have hr : ∀ σ : κ, ((s * s) (1, σ) (0, σ)).re = ((s * s) (0, σ) (1, σ)).re := fun σ => by
      have : (s * s)ᴴ = s * s := by rw [conjTranspose_mul, hs]
      have := congrFun (congrFun this (1, σ)) (0, σ)
      rw [conjTranspose_apply] at this; rw [← this]; simp
    have tr : ∀ A : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ, trace (T κ * A) = -∑ σ : κ, (A (1, σ) (0, σ) + A (0, σ) (1, σ)) := fun A => by
      simp only [trace, diag, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [T, Finset.sum_add_distrib]; ring
    rw [tr, Complex.neg_re, Complex.re_sum]
    simp only [Complex.add_re, hr, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have ch : charge s 0 + charge s 1 = 3 := by
    rw [← h3]; simp [charge, trace, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.re_sum]
  set m : ℝ := ∑ A : Fin 2, ∑ σ : κ, ∑ τ : κ, ‖s (A, σ) (A, τ)‖ ^ 2 with hm
  set b : ℝ := ∑ σ : κ, ∑ τ : κ, ‖s (0, σ) (1, τ)‖ ^ 2 with hb
  have norm3 : m + 2 * b = 3 := by
    rw [← h3]
    have : (trace (s * s)).re = ∑ a : Fin 2 × κ, ∑ c : Fin 2 × κ, ‖s a c‖ ^ 2 := by
      simp only [trace, diag, mul_apply, Complex.re_sum, nn]
    rw [this]
    have e : ∑ σ : κ, ∑ τ : κ, ‖s (1, σ) (0, τ)‖ ^ 2 = b := by
      rw [hb, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [sym (0, σ) (1, τ)]; simp
    simp only [Fintype.sum_prod_type, hm, Fin.sum_univ_two, Finset.sum_add_distrib]
    rw [e, hb]; ring
  have two : ∀ x y : ℂ, ∀ θ : ℝ, 0 < θ → 2 * (x * y).re ≤ θ * ‖x‖ ^ 2 + ‖y‖ ^ 2 / θ := by
    intro x y θ hθ
    have h1 : (x * y).re ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_mul_le _ _)
    have h2 : 0 ≤ (θ * ‖x‖ - ‖y‖) ^ 2 / θ := by positivity
    have h3 : (θ * ‖x‖ - ‖y‖) ^ 2 / θ = θ * ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 / θ := by field_simp; ring
    linarith
  have gain : 2 * ∑ σ : κ, ((s * s) (0, σ) (1, σ)).re ≤ (39 / 50) * m + (100 / 39) * b := by
    have e : ∑ σ : κ, ((s * s) (0, σ) (1, σ)).re
        = ∑ σ : κ, ∑ τ : κ, ((s (0, σ) (0, τ) * s (0, τ) (1, σ)).re + (s (1, τ) (1, σ) * s (0, σ) (1, τ)).re) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_apply, Complex.re_sum, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [mul_comm (s (1, τ) (1, σ))]
    have t0 : ∀ σ τ : κ, 2 * ((s (0, σ) (0, τ) * s (0, τ) (1, σ)).re + (s (1, τ) (1, σ) * s (0, σ) (1, τ)).re) ≤
        (39 / 50) * (‖s (0, σ) (0, τ)‖ ^ 2 + ‖s (1, τ) (1, σ)‖ ^ 2)
          + (50 / 39) * (‖s (0, τ) (1, σ)‖ ^ 2 + ‖s (0, σ) (1, τ)‖ ^ 2) := fun σ τ => by
      have h1 := two (s (0, σ) (0, τ)) (s (0, τ) (1, σ)) (39 / 50) (by norm_num)
      have h2 := two (s (1, τ) (1, σ)) (s (0, σ) (1, τ)) (39 / 50) (by norm_num)
      have : ∀ z : ℝ, z / (39 / 50) = (50 / 39) * z := fun z => by ring
      rw [this] at h1 h2; linarith
    rw [e, Finset.mul_sum]
    calc ∑ σ : κ, 2 * ∑ τ : κ, ((s (0, σ) (0, τ) * s (0, τ) (1, σ)).re + (s (1, τ) (1, σ) * s (0, σ) (1, τ)).re)
        ≤ ∑ σ : κ, ∑ τ : κ, ((39 / 50) * (‖s (0, σ) (0, τ)‖ ^ 2 + ‖s (1, τ) (1, σ)‖ ^ 2)
          + (50 / 39) * (‖s (0, τ) (1, σ)‖ ^ 2 + ‖s (0, σ) (1, τ)‖ ^ 2)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ => t0 σ τ
      _ = (39 / 50) * m + (100 / 39) * b := by
          have c1 : ∑ σ : κ, ∑ τ : κ, ‖s (1, τ) (1, σ)‖ ^ 2 = ∑ σ : κ, ∑ τ : κ, ‖s (1, σ) (1, τ)‖ ^ 2 := Finset.sum_comm
          have c2 : ∑ σ : κ, ∑ τ : κ, ‖s (0, τ) (1, σ)‖ ^ 2 = b := Finset.sum_comm
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c1, c2, hm, Fin.sum_univ_two, ← hb]
          ring
  have mu : mueller s = (trace (T κ * (s * s))).re + (charge s 0 ^ 2 + charge s 1 ^ 2 - m) / 2 := by
    unfold mueller; rw [hm, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have mle : 0 ≤ m := by positivity
  rw [mu, kin]
  nlinarith [sq_nonneg (charge s 0 - charge s 1)]
end VIF.ThreeSpins
