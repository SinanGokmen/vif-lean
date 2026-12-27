import VifGeneral.HandFloor
import VifGeneral.SignObstruction
/-! # The one-line floor is exact for ethylene, at every strength of the repulsion -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.Ethylene

/-- one bond of strength 1 -/
def h : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; -1, 0]

lemma h00 : h 0 0 = 0 := rfl
lemma h01 : h 0 1 = -1 := rfl
lemma h10 : h 1 0 = -1 := rfl
lemma h11 : h 1 1 = 0 := rfl

/-- amplitude `x` when both electrons share an atom and `y` when they do not -/
noncomputable def ψ (x y : ℝ) (c : Conf 2) : ℂ :=
  if c.1.card = 1 ∧ c.2.card = 1 then (if c.1 = c.2 then (x : ℂ) else (y : ℂ)) else 0

/-- the four structures with one electron of each spin -/
lemma four (F : Conf 2 → ℂ) (hF : ∀ c : Conf 2, ¬(c.1.card = 1 ∧ c.2.card = 1) → F c = 0) :
    ∑ c, F c = F ({0}, {0}) + F ({0}, {1}) + F ({1}, {0}) + F ({1}, {1}) := by
  have e : (Finset.univ.filter fun c : Conf 2 => c.1.card = 1 ∧ c.2.card = 1)
      = {({0}, {0}), ({0}, {1}), ({1}, {0}), ({1}, {1})} := by decide
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun c : Conf 2 => c.1.card = 1 ∧ c.2.card = 1, e,
    Finset.sum_eq_zero (s := Finset.univ.filter fun c : Conf 2 => ¬(c.1.card = 1 ∧ c.2.card = 1))
      fun c hc => hF c (Finset.mem_filter.1 hc).2, add_zero]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma hopZ_vals : (∀ i j : Fin 2, i ≠ j → ∀ k l : Fin 2, hopZ i j {k} {l} = if k = i ∧ l = j then 1 else 0) := by decide

lemma hop_vals {i j : Fin 2} (h : i ≠ j) (k l : Fin 2) : hop i j ({k} : Finset (Fin 2)) {l} = if k = i ∧ l = j then 1 else 0 := by
  rw [← hopZ_cast i j h, hopZ_vals i j h]; split_ifs <;> simp

lemma energy_ψ (U x y : ℝ) : energy (hubH h h fun _ => U) (ψ x y) = 2 * U * x ^ 2 - 8 * x * y := by
  rw [energy_hub]
  have off : ∀ c : Conf 2, ¬(c.1.card = 1 ∧ c.2.card = 1) → ψ x y c = 0 := fun c hc => by unfold ψ; rw [ite_eq_right hc]
  have v : ψ x y ({0}, {0}) = x ∧ ψ x y ({0}, {1}) = y ∧ ψ x y ({1}, {0}) = y ∧ ψ x y ({1}, {1}) = x := by
    simp [ψ]
  obtain ⟨v1, v2, v3, v4⟩ := v
  have m : ∑ i, U * meet (ψ x y) i = 2 * U * x ^ 2 := by
    have : ∀ i : Fin 2, meet (ψ x y) i = x ^ 2 := fun i => by
      have k := four (fun c => ((if i ∈ c.1 ∧ i ∈ c.2 then ‖ψ x y c‖ ^ 2 else 0 : ℝ) : ℂ)) fun c hc => by
        rw [off c hc]; simp
      unfold meet
      have k2 := congrArg Complex.re k
      rw [← Complex.ofReal_sum, Complex.ofReal_re] at k2
      rw [k2, v1, v2, v3, v4]
      have e : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      fin_cases i <;> simp [e]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have bu : ∀ j k : Fin 2, j ≠ k → bondU (ψ x y) j k = 2 * x * y := fun j k hjk => by
    unfold bondU; rw [of_apply]
    rw [four _ fun c hc => by simp [off c hc]]
    have r : ∀ c : Conf 2, ∑ d, conj (ψ x y c) * (hopU k j c d : ℂ) * ψ x y d
        = conj (ψ x y c) * (hopU k j c ({0}, {0}) : ℂ) * ψ x y ({0}, {0}) + conj (ψ x y c) * (hopU k j c ({0}, {1}) : ℂ) * ψ x y ({0}, {1})
        + conj (ψ x y c) * (hopU k j c ({1}, {0}) : ℂ) * ψ x y ({1}, {0}) + conj (ψ x y c) * (hopU k j c ({1}, {1}) : ℂ) * ψ x y ({1}, {1}) :=
      fun c => four _ fun d hd => by simp [off d hd]
    simp only [r]
    simp only [v1, v2, v3, v4, hopU, hop_vals (Ne.symm hjk), Complex.conj_ofReal]
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | (simp; ring)
  have bd : ∀ j k : Fin 2, j ≠ k → bondD (ψ x y) j k = 2 * x * y := fun j k hjk => by
    unfold bondD; rw [of_apply]
    rw [four _ fun c hc => by simp [off c hc]]
    have r : ∀ c : Conf 2, ∑ d, conj (ψ x y c) * (hopD k j c d : ℂ) * ψ x y d
        = conj (ψ x y c) * (hopD k j c ({0}, {0}) : ℂ) * ψ x y ({0}, {0}) + conj (ψ x y c) * (hopD k j c ({0}, {1}) : ℂ) * ψ x y ({0}, {1})
        + conj (ψ x y c) * (hopD k j c ({1}, {0}) : ℂ) * ψ x y ({1}, {0}) + conj (ψ x y c) * (hopD k j c ({1}, {1}) : ℂ) * ψ x y ({1}, {1}) :=
      fun c => four _ fun d hd => by simp [off d hd]
    simp only [r]
    simp only [v1, v2, v3, v4, hopD, hop_vals (Ne.symm hjk), Complex.conj_ofReal]
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | (simp; ring)
  have t : ∀ γ : Matrix (Fin 2) (Fin 2) ℂ, γ 0 1 = 2 * x * y → γ 1 0 = 2 * x * y → (trace (h * γ)).re = -(4 * x * y) := by
    intro γ a b
    have : trace (h * γ) = ((-(4 * x * y) : ℝ) : ℂ) := by
      simp only [trace, diag, Fin.sum_univ_two, mul_apply, h00, h01, h10, h11, a, b]; push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [m, t _ (bu 0 1 (by decide)) (bu 1 0 (by decide)), t _ (bd 0 1 (by decide)) (bd 1 0 (by decide))]; ring

lemma wt_ψ (x y : ℝ) : wt (ψ x y) = 2 * x ^ 2 + 2 * y ^ 2 := by
  have k := four (fun c => ((‖ψ x y c‖ ^ 2 : ℝ) : ℂ)) fun c hc => by unfold ψ; rw [ite_eq_right hc]; simp
  have k2 := congrArg Complex.re k
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at k2
  have e : ∀ z : ℝ, ((z : ℂ) ^ 2).re = z ^ 2 := fun z => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  unfold wt; rw [k2]; simp [ψ, e]; ring

/-- the value of the one-line floor for ethylene -/
lemma line (U : ℝ) : ∑ i, atomFloor U (bondSq h h i) = U / 2 - √(U ^ 2 / 4 + 4) := by
  have p : ∀ i, bondSq h h i = 1 := Fin.forall_fin_two.2 ⟨by
    unfold bondSq; rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton, h01]; norm_num, by
    unfold bondSq; rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton, h10]; norm_num⟩
  have r : √(U ^ 2 / 4 + 4) = 2 * √(U ^ 2 / 16 + 1) := by
    rw [show U ^ 2 / 4 + 4 = 2 ^ 2 * (U ^ 2 / 16 + 1) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  simp only [p, atomFloor, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]; push_cast; ring

/-- **The one-line floor is reached.** At every repulsion `U` ethylene has a state whose energy is the value of the line,
`U/2 - √(U²/4 + 4)`. The line cannot be improved without looking at more than one atom and its bonds. -/
theorem line_is_sharp (U : ℝ) : ∃ φ : Conf 2 → ℂ, Sec 1 1 φ ∧ wt φ = 1 ∧
    energy (hubH h h fun _ => U) φ = ∑ i, atomFloor U (bondSq h h i) := by
  rw [line]
  set r := √(U ^ 2 / 4 + 4) with hr
  have r2 : r ^ 2 = U ^ 2 / 4 + 4 := Real.sq_sqrt (by positivity)
  have rp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have ru : U / 2 < r := by
    refine lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq ?_ rp.le); rw [r2]; nlinarith
  have lu : -r < U / 2 := by
    have : |U / 2| < r := abs_lt_of_sq_lt_sq (by rw [r2]; nlinarith) rp.le
    exact (abs_lt.1 this).1
  -- weights of the two kinds of structures
  set x := √((r - U / 2) / (4 * r)) with hx
  set y := √((r + U / 2) / (4 * r)) with hy
  have x2 : x ^ 2 = (r - U / 2) / (4 * r) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have y2 : y ^ 2 = (r + U / 2) / (4 * r) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have xy : x * y = 1 / (2 * r) := by
    rw [hx, hy, ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
    have : (r - U / 2) / (4 * r) * ((r + U / 2) / (4 * r)) = (1 / (2 * r)) ^ 2 := by
      field_simp; nlinarith
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨ψ x y, fun c hc => by by_contra n; exact hc (by unfold ψ; rw [ite_eq_right n]), ?_, ?_⟩
  · rw [wt_ψ, x2, y2]; field_simp; ring
  · rw [energy_ψ, x2, show 8 * x * y = 8 * (x * y) by ring, xy]
    field_simp; nlinarith
end VIF.Ethylene
