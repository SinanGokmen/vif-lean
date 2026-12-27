import VifGeneral.Levels
/-! Electron pairs. The exact energy of independent pairs adds up; a truncated configuration graph
(reference plus one excited pair at a time) misses this, and one dressing of its loops repairs it. -/
set_option linter.unusedSectionVars false
open Matrix Module Kronecker
namespace VIF
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Hamiltonian of two groups of electrons that do not interact with each other. -/
def together (A : Matrix n n ℝ) (B : Matrix m m ℝ) : Matrix (n × m) (n × m) ℝ :=
  A ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ B

lemma together_mulVec (A : Matrix n n ℝ) (B : Matrix m m ℝ) (z : n × m → ℝ) (i : n) (j : m) :
    (together A B *ᵥ z) (i, j) = (A *ᵥ fun k => z (k, j)) i + (B *ᵥ fun k => z (i, k)) j := by
  have h1 : ((A ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ z) (i, j) = (A *ᵥ fun k => z (k, j)) i := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
  have h2 : (((1 : Matrix n n ℝ) ⊗ₖ B) *ᵥ z) (i, j) = (B *ᵥ fun k => z (i, k)) j := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]; simp
  rw [together, add_mulVec, Pi.add_apply, h1, h2]

/-- Energies of independent groups add, state by state. -/
theorem together_level (A : Matrix n n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) (y : m → ℝ) (a b : ℝ)
    (hx : A *ᵥ x = a • x) (hy : B *ᵥ y = b • y) :
    (together A B *ᵥ fun p => x p.1 * y p.2) = (a + b) • fun p => x p.1 * y p.2 := by
  ext ⟨i, j⟩
  rw [together_mulVec]
  have h1 : (A *ᵥ fun k => x k * y j) i = (A *ᵥ x) i * y j := by
    simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have h2 : (B *ᵥ fun k => x i * y k) j = x i * (B *ᵥ y) j := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only at h1 h2 ⊢
  rw [h1, h2, hx, hy]; simp; ring

/-- Lower bounds add as well, so the ground energy of independent groups is exactly the sum. -/
theorem together_bound (A : Matrix n n ℝ) (B : Matrix m m ℝ) (a b : ℝ)
    (hA : ∀ x, a * (x ⬝ᵥ x) ≤ q A x) (hB : ∀ y, b * (y ⬝ᵥ y) ≤ q B y) (z : n × m → ℝ) :
    (a + b) * (z ⬝ᵥ z) ≤ q (together A B) z := by
  have e1 : q (together A B) z = ∑ j, q A (fun k => z (k, j)) + ∑ i, q B (fun k => z (i, k)) := by
    simp only [q, dotProduct, Fintype.sum_prod_type, together_mulVec, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have e2 : z ⬝ᵥ z = ∑ j, (fun k => z (k, j)) ⬝ᵥ (fun k => z (k, j)) := by
    simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have e3 : z ⬝ᵥ z = ∑ i, (fun k => z (i, k)) ⬝ᵥ (fun k => z (i, k)) := by
    simp only [dotProduct, Fintype.sum_prod_type]
  rw [e1, add_mul]
  conv_lhs => enter [1]; rw [e2, Finset.mul_sum]
  conv_lhs => enter [2]; rw [e3, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun j _ => hA _) (Finset.sum_le_sum fun i _ => hB _)

/-- Star graph: a reference configuration joined by lines `v` to `N` configurations, each with one
pair excited, whose loops are `L`. -/
def pairStar (N : ℕ) (v L : ℝ) : Matrix (Unit ⊕ Fin N) (Unit ⊕ Fin N) ℝ :=
  fromBlocks 0 (of fun _ _ => v) (of fun _ _ => v) (diagonal fun _ => L)

lemma q_star (N : ℕ) (v L : ℝ) (x : Unit ⊕ Fin N → ℝ) : q (pairStar N v L) x
    = ∑ i, (2 * v * x (Sum.inl ()) * x (Sum.inr i) + L * x (Sum.inr i) ^ 2) := by
  have h1 : ∀ i, (pairStar N v L *ᵥ x) (Sum.inr i) = v * x (Sum.inl ()) + L * x (Sum.inr i) := fun i => by
    simp [pairStar, mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply]
  have h0 : (pairStar N v L *ᵥ x) (Sum.inl ()) = ∑ i, v * x (Sum.inr i) := by
    simp [pairStar, mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [q, dotProduct, Fintype.sum_sum_type, h1, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : Unit) = () from rfl, h0, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A truncated graph loses correlation.** Let `e < 0` be the exact correlation energy of one pair
(`e² - Δ e - v² = 0`). For `N ≥ 2` independent pairs the exact energy is `N e`, but every state of
the star graph lies strictly above it. -/
theorem truncated_misses (N : ℕ) (hN : 2 ≤ N) (v L e : ℝ) (he : e < 0)
    (hp : e ^ 2 - L * e - v ^ 2 = 0) (x : Unit ⊕ Fin N → ℝ) (hx : x ≠ 0) :
    N * e * (x ⬝ᵥ x) < q (pairStar N v L) x := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L - e := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg v, mul_pos_of_neg_of_neg he h]
  have hD : 0 < L - N * e := by nlinarith
  set D := L - N * e with hDd
  set a := x (Sum.inl ()) with ha
  have e1 : q (pairStar N v L) x - N * e * (x ⬝ᵥ x)
      = ∑ i, D * (x (Sum.inr i) + v * a / D) ^ 2 + a ^ 2 * (-(N * e) - N * v ^ 2 / D) := by
    have : x ⬝ᵥ x = a ^ 2 + ∑ i, x (Sum.inr i) ^ 2 := by
      simp [dotProduct, Fintype.sum_sum_type, ha, sq]
    rw [q_star, this]
    have h2 : ∀ i, D * (x (Sum.inr i) + v * a / D) ^ 2
        = (2 * v * a * x (Sum.inr i) + L * x (Sum.inr i) ^ 2) - N * e * x (Sum.inr i) ^ 2
          + v ^ 2 * a ^ 2 / D := fun i => by
      have : L = D + N * e := by rw [hDd]; ring
      rw [this]; field_simp; ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  have hc : 0 < -(N * e) - N * v ^ 2 / D := by
    have : v ^ 2 = -e * (L - e) := by linarith
    rw [this, sub_pos, div_lt_iff₀ hD, hDd]
    nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < N) (neg_pos.2 he))
      (mul_pos (by linarith : (0:ℝ) < N - 1) (neg_pos.2 he))]
  have s : 0 ≤ ∑ i, D * (x (Sum.inr i) + v * a / D) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg hD.le (sq_nonneg _)
  rw [← sub_pos, e1]
  by_cases h0 : a = 0
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    rcases k with ⟨⟩ | k
    · exact absurd h0 hk
    · have : 0 < ∑ i, D * (x (Sum.inr i) + v * a / D) ^ 2 := by
        refine Finset.sum_pos' (fun i _ => mul_nonneg hD.le (sq_nonneg _)) ⟨k, Finset.mem_univ _, ?_⟩
        have : x (Sum.inr k) ≠ 0 := hk
        rw [h0]; simp only [mul_zero, zero_div, add_zero]; positivity
      rw [h0]; simpa [h0] using this
  · have : 0 < a ^ 2 * (-(N * e) - N * v ^ 2 / D) := mul_pos (by positivity) hc
    linarith

/-- **One dressing repairs it.** Give each excited configuration the correlation energy of the other
`N - 1` pairs. The small star graph then has a level at exactly `N e`. -/
theorem dressed_exact (N : ℕ) (v L e : ℝ) (hp : e ^ 2 - L * e - v ^ 2 = 0) (hL : L - e ≠ 0) :
    ∃ x : Unit ⊕ Fin N → ℝ, x (Sum.inl ()) = 1 ∧
      pairStar N v (L + (N - 1) * e) *ᵥ x = (N * e) • x := by
  refine ⟨Sum.elim 1 fun _ => -v / (L - e), rfl, ?_⟩
  ext (i | i)
  · simp [pairStar, fromBlocks_mulVec, mulVec, dotProduct]
    have : v * (-v / (L - e)) = e := by field_simp; linarith
    left; exact this
  · simp [pairStar, fromBlocks_mulVec, mulVec, dotProduct, diagonal_apply]
    field_simp; ring
end VIF
