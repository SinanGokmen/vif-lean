import VifGeneral.ThreeSpins
import VifGeneral.Partner
/-! # Three electrons in two rows

Electrons have only two spin states. Three of them can nevertheless behave like three spin states (`ThreeSpins`). Put two
rows of two atoms side by side. An electron moves along its row, with hopping 1, but not from one row to the other. Two
electrons repel each other with the strength 1 on the same atom and with `u` on the two atoms of a column. If `u` is close
to 1, the row does the work of a second spin. For `49/50 ≤ u ≤ 1` three electrons have a state whose energy lies below
Müller's expression for every one-electron matrix (`three_electrons`).

This is the smallest picture of the two charged rings in `notes/mueller.md`: two electrons in one ring, one in the other. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.TwoRows

/-- orbitals: the column, and the row and spin -/
abbrev Orb := Fin 2 × (Fin 2 × Fin 2)

/-- repulsion: 1 on the same atom, `u` on the two atoms of a column, 0 between different columns -/
def W (u : ℝ) : Matrix Orb Orb ℝ := of fun a b => if a.1 = b.1 then (if a.2.1 = b.2.1 then 1 else u) else 0

/-- row and spin of the three electrons: two in the first row, one in the second -/
def who : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]

/-- Hamiltonian of the three electrons; `p i` is the column of electron `i` -/
noncomputable def H (u : ℝ) (p q : ThreeSpins.Pos) : ℝ :=
  (if p = q then W u (p 0, who 0) (p 1, who 1) + W u (p 0, who 0) (p 2, who 2) + W u (p 1, who 1) (p 2, who 2) else 0)
    - (if ThreeSpins.oneMove p q then 1 else 0)

/-- energy of the trial state of `ThreeSpins`: the weaker repulsion between the rows can only lower it -/
theorem trial_energy {u : ℝ} (h1 : u ≤ 1) : (∑ p, ∑ q, (ThreeSpins.ψ p : ℝ) * H u p q * ThreeSpins.ψ q)
    ≤ -(51 / 31) * ∑ p, (ThreeSpins.ψ p : ℝ) ^ 2 := by
  have e : ∀ p q, H u p q = (ThreeSpins.H p q : ℝ)
      - (if p = q then (1 - u) * ((if p 0 = p 2 then 1 else 0) + (if p 1 = p 2 then 1 else 0)) else 0) := fun p q => by
    unfold H ThreeSpins.H ThreeSpins.pairs W who
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
    push_cast
    split_ifs <;> simp_all <;> ring
  have h := congrArg (fun z : ℚ => (z : ℝ)) ThreeSpins.trial_energy
  push_cast at h
  have split : (∑ p, ∑ q, (ThreeSpins.ψ p : ℝ) * H u p q * ThreeSpins.ψ q)
      = (∑ p, ∑ q, (ThreeSpins.ψ p : ℝ) * (ThreeSpins.H p q : ℝ) * ThreeSpins.ψ q)
        - ∑ p, (1 - u) * ((if p 0 = p 2 then (1 : ℝ) else 0) + (if p 1 = p 2 then 1 else 0)) * (ThreeSpins.ψ p : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [ite_eq_right (Ne.symm hq)]; ring) (by simp), ite_eq_left rfl]; ring
  have pos : 0 ≤ ∑ p : ThreeSpins.Pos, (1 - u) * ((if p 0 = p 2 then (1 : ℝ) else 0) + (if p 1 = p 2 then 1 else 0)) * (ThreeSpins.ψ p : ℝ) ^ 2 :=
    Finset.sum_nonneg fun p _ => by
      have : (0 : ℝ) ≤ 1 - u := by linarith
      have : (0 : ℝ) ≤ (if p 0 = p 2 then (1 : ℝ) else 0) + (if p 1 = p 2 then 1 else 0) := by split_ifs <;> norm_num
      positivity
  rw [split]; linarith

/-- a weaker repulsion between the rows lowers Müller's expression by at most `9/4 (1 - u)` -/
theorem rows_floor {u : ℝ} (h1 : u ≤ 1) {s : Matrix Orb Orb ℂ} (hs : sᴴ = s) (h3 : (trace (s * s)).re = 3) :
    -(8 / 5) - 9 / 4 * (1 - u) ≤ Partner.mueller (ThreeSpins.T _) (W u) s := by
  have k := ThreeSpins.mueller_too_high hs h3
  have sym : ∀ a b, s b a = conj (s a b) := fun a b => by
    have := congrFun (congrFun hs b) a; rw [conjTranspose_apply] at this; exact this.symm
  have r0 : ∀ a, 0 ≤ Partner.dens s a := fun a => by
    unfold Partner.dens; rw [mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun b _ => ?_
    rw [sym a b, Complex.mul_conj']; norm_cast; positivity
  have ch : ThreeSpins.charge s 0 + ThreeSpins.charge s 1 = 3 := by
    rw [← h3]; simp [ThreeSpins.charge, trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  have cc : ∀ A, ThreeSpins.charge s A = (Partner.dens s (A, 0, 0) + Partner.dens s (A, 0, 1)) + (Partner.dens s (A, 1, 0) + Partner.dens s (A, 1, 1)) := fun A => by
    simp [ThreeSpins.charge, Partner.dens, Fintype.sum_prod_type, Fin.sum_univ_two]
  have coul : Partner.coulomb (W u) (Partner.dens s) (Partner.dens s) = ∑ A, (ThreeSpins.charge s A ^ 2
      - 2 * (1 - u) * ((Partner.dens s (A, 0, 0) + Partner.dens s (A, 0, 1)) * (Partner.dens s (A, 1, 0) + Partner.dens s (A, 1, 1)))) := by
    simp only [Partner.coulomb, W, of_apply, cc, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp; ring
  have exch : (∑ x, ∑ y, W u x y * ‖s x y‖ ^ 2) ≤ ∑ A : Fin 2, ∑ σ : Fin 2 × Fin 2, ∑ τ : Fin 2 × Fin 2, ‖s (A, σ) (A, τ)‖ ^ 2 := by
    have e : ∑ A : Fin 2, ∑ σ : Fin 2 × Fin 2, ∑ τ : Fin 2 × Fin 2, ‖s (A, σ) (A, τ)‖ ^ 2
        = ∑ x : Orb, ∑ y : Orb, (if x.1 = y.1 then 1 else 0) * ‖s x y‖ ^ 2 := by
      simp only [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin 2 × Fin 2)]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single A (fun B _ hB => by simp [Ne.symm hB]) (by simp)]; simp
    rw [e]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [W, of_apply]; split_ifs <;> linarith
  have sq4 : ∀ A, (Partner.dens s (A, 0, 0) + Partner.dens s (A, 0, 1)) * (Partner.dens s (A, 1, 0) + Partner.dens s (A, 1, 1)) ≤ ThreeSpins.charge s A ^ 2 / 4 := fun A => by
    rw [cc]; nlinarith [sq_nonneg ((Partner.dens s (A, 0, 0) + Partner.dens s (A, 0, 1)) - (Partner.dens s (A, 1, 0) + Partner.dens s (A, 1, 1)))]
  have c0 : ∀ A, 0 ≤ ThreeSpins.charge s A := fun A => by rw [cc]; linarith [r0 (A, 0, 0), r0 (A, 0, 1), r0 (A, 1, 0), r0 (A, 1, 1)]
  have nine : ThreeSpins.charge s 0 ^ 2 + ThreeSpins.charge s 1 ^ 2 ≤ 9 := by nlinarith [mul_nonneg (c0 0) (c0 1)]
  unfold Partner.mueller
  unfold ThreeSpins.mueller at k
  rw [coul]
  rw [Fin.sum_univ_two] at k ⊢
  rw [Fin.sum_univ_two] at exch
  have hu : 0 ≤ 1 - u := by linarith
  have a0 := mul_le_mul_of_nonneg_left (sq4 0) hu
  have a1 := mul_le_mul_of_nonneg_left (sq4 1) hu
  have a2 := mul_le_mul_of_nonneg_left nine hu
  linarith

/-- **Three electrons with two spin states: Müller's expression is not a floor.** For every one-electron matrix `s²` of three
electrons its value lies above the energy of one and the same true state. -/
theorem three_electrons {u : ℝ} (h0 : 49 / 50 ≤ u) (h1 : u ≤ 1) {s : Matrix Orb Orb ℂ} (hs : sᴴ = s) (h3 : (trace (s * s)).re = 3) :
    (∑ p, ∑ q, (ThreeSpins.ψ p : ℝ) * H u p q * ThreeSpins.ψ q)
      < Partner.mueller (ThreeSpins.T _) (W u) s * ∑ p, (ThreeSpins.ψ p : ℝ) ^ 2 := by
  have a := trial_energy h1
  have b := rows_floor h1 hs h3
  have pos : 0 < ∑ p, (ThreeSpins.ψ p : ℝ) ^ 2 := by
    refine Finset.sum_pos (fun p _ => ?_) Finset.univ_nonempty
    unfold ThreeSpins.ψ; split_ifs <;> norm_num
  refine a.trans_lt (mul_lt_mul_of_pos_right ?_ pos)
  linarith
end VIF.TwoRows
