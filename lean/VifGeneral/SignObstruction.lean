import VifGeneral.SpinReflection
/-! Why the one-ring argument stops at a branching atom.
The rule for one ring is proved in a basis in which every hop has the favourable sign. At an atom with three neighbours no
such basis exists, for no choice of bond signs and bond strengths: the squared product of the three hops has a
negative trace, and a trace does not depend on the basis. -/
open Matrix
open scoped Kronecker
namespace VIF

/-- `hop` with integer values, for exact computation -/
def hopZ {L : ℕ} (i j : Fin L) (R S : Finset (Fin L)) : ℤ :=
  if j ∈ S ∧ i ∉ S ∧ R = insert i (S.erase j) then
    (-1) ^ ((S.erase j).filter (· < i)).card * (-1) ^ (S.filter (· < j)).card else 0
lemma hopZ_cast {L : ℕ} (i j : Fin L) (h : i ≠ j) (R S : Finset (Fin L)) : (hopZ i j R S : ℝ) = hop i j R S := by
  rw [hop_apply i j h]; unfold hopZ sg; split_ifs <;> push_cast <;> rfl

namespace Star
/-- the six ways to place two electrons of one spin on the star with centre 0 and arms 1, 2, 3 -/
def place : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}]
/-- hopping of these electrons along arm `k`, both ways -/
def arm (k : Fin 4) : Matrix (Fin 6) (Fin 6) ℤ :=
  of fun i j => hopZ 0 k (place i) (place j) + hopZ 0 k (place j) (place i)
/-- hopping along arm `k` for the half-filled star: two spin-up and two spin-down electrons -/
def bondT (k : Fin 4) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℤ := arm k ⊗ₖ 1 + 1 ⊗ₖ arm k

def s1 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0]
def s2 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0]
def s3 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0]
def s12 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0]
def s13 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
def s23 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
def s123 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]

lemma arms : arm 1 = s1 ∧ arm 2 = s2 ∧ arm 3 = s3 ∧ s1 * s2 = s12 ∧ s1 * s3 = s13 ∧ s2 * s3 = s23 ∧ s12 * s3 = s123 := by
  decide +kernel

lemma product : bondT 1 * bondT 2 * bondT 3 = s123 ⊗ₖ 1 + s12 ⊗ₖ s3 + s13 ⊗ₖ s2 + s1 ⊗ₖ s23
    + s23 ⊗ₖ s1 + s2 ⊗ₖ s13 + s3 ⊗ₖ s12 + 1 ⊗ₖ s123 := by
  obtain ⟨h1, h2, h3, h12, h13, h23, h123⟩ := arms
  unfold bondT
  rw [h1, h2, h3]
  simp only [add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, h12, h13, h23, h123]
  abel

lemma trace_neg : trace (bondT 1 * bondT 2 * bondT 3 * (bondT 1 * bondT 2 * bondT 3)) = -24 := by
  rw [product]
  simp only [add_mul, mul_add, ← mul_kronecker_mul, trace_add, trace_kronecker, one_mul, mul_one]
  decide +kernel

/-- a matrix with no negative entry -/
def SignFree {X : Type} (A : Matrix X X ℝ) : Prop := ∀ i j, 0 ≤ A i j
lemma SignFree.mul {X : Type} [Fintype X] {A B : Matrix X X ℝ} (hA : SignFree A) (hB : SignFree B) :
    SignFree (A * B) := fun i j => by rw [mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- **No sign-free basis at a branching atom.** Take the half-filled star with three arms and any bonds `c 1`, `c 2`,
`c 3`, none of them zero, of any signs. There is no basis (columns of `P`, inverse `Q`) in which all three hops have only
nonnegative entries. -/
theorem no_sign_free_basis (c : Fin 4 → ℝ) (hc : ∀ k, c k ≠ 0) (P Q : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ)
    (hPQ : P * Q = 1) : ¬ ∀ k, k ≠ 0 → SignFree (Q * (c k • (bondT k).map (Int.cast : ℤ → ℝ)) * P) := by
  intro h
  set T : Fin 4 → Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := fun k => (bondT k).map (Int.cast : ℤ → ℝ) with hT
  have w := ((h 1 (by decide)).mul (h 2 (by decide))).mul (h 3 (by decide))
  have t : 0 ≤ trace (Q * (c 1 • T 1) * P * (Q * (c 2 • T 2) * P) * (Q * (c 3 • T 3) * P) *
      (Q * (c 1 • T 1) * P * (Q * (c 2 • T 2) * P) * (Q * (c 3 • T 3) * P))) :=
    Finset.sum_nonneg fun i _ => (w.mul w) i i
  have cancel : ∀ A B : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ, Q * A * P * (Q * B * P) = Q * (A * B) * P := fun A B => by
    calc Q * A * P * (Q * B * P) = Q * A * (P * Q) * B * P := by simp only [Matrix.mul_assoc]
      _ = Q * (A * B) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [cancel, cancel, cancel, trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul] at t
  have e : c 1 • T 1 * c 2 • T 2 * c 3 • T 3 * (c 1 • T 1 * c 2 • T 2 * c 3 • T 3)
      = (c 1 * c 2 * c 3) ^ 2 • (T 1 * T 2 * T 3 * (T 1 * T 2 * T 3)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have f : trace (T 1 * T 2 * T 3 * (T 1 * T 2 * T 3)) = -24 := by
    have := congrArg (Int.cast : ℤ → ℝ) trace_neg
    simp only [hT]
    rw [← Matrix.map_mul_intCast, ← Matrix.map_mul_intCast, ← Matrix.map_mul_intCast]
    simpa [trace] using this
  rw [e, trace_smul, f, smul_eq_mul] at t
  have : 0 < (c 1 * c 2 * c 3) ^ 2 := by have := hc 1; have := hc 2; have := hc 3; positivity
  linarith
end Star
end VIF
