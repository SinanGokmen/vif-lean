import VifGeneral.SpinReflection
/-! Weak repulsion cannot change which twist is the best one. -/
open Matrix ComplexConjugate
namespace VIF
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

lemma occ_sq (i : Fin L) (S T : Finset (Fin L)) : |occ i S * occ i T| ≤ 1 / 4 := by
  unfold occ; split_ifs <;> norm_num [abs_mul]

lemma hubW_abs (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (x : Conf L) : |hubW U x| ≤ (∑ i, U i) / 4 := by
  unfold hubW
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hU i)]
  nlinarith [occ_sq i x.1 x.2, hU i]

/-- Repulsion lowers the energy of a state by at most a quarter of its sum over the atoms. -/
lemma repulsion_floor (hd tl : ℓ → Fin L) (b : ℓ → ℝ) (u v : ℓ → ℂ) (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i)
    (ψ : Conf L → ℂ) : energy (molH hd tl b u v (fun _ => 0)) ψ - (∑ i, U i) / 4 * wt ψ
      ≤ energy (molH hd tl b u v (hubW U)) ψ := by
  rw [energy_molH, energy_molH]
  have : -((∑ i, U i) / 4 * wt ψ) ≤ ∑ x, hubW U x * ‖ψ x‖ ^ 2 := by
    unfold wt; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    nlinarith [(abs_le.1 (hubW_abs U hU x)).1, sq_nonneg ‖ψ x‖]
  simp only [zero_mul, Finset.sum_const_zero]; linarith

/-- the state with the spin-down electrons and holes exchanged -/
noncomputable def flip (col : Fin L → ℝ) (φ : Conf L → ℂ) : Conf L → ℂ := hole col (of fun s t => φ (s, t))

/-- **Mirror pair.** On an alternant molecule with real signs on its lines, a state and its spin-down mirror
image have the same hopping energy and opposite repulsion energies. -/
theorem mirror_pair (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (u v : ℓ → ℂ)
    (hv : ∀ l, conj (v l) = v l) (U : Fin L → ℝ) (φ : Conf L → ℂ) :
    energy (molH hd tl b u v (hubW U)) φ + energy (molH hd tl b u v (hubW U)) (flip col φ)
      = 2 * energy (molH hd tl b u v (fun _ => 0)) φ := by
  rw [energy_molH, energy_molH, energy_molH]
  have g : gain hd tl b u v (flip col φ) = gain hd tl b u v φ := by
    unfold gain flip
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hole_up hc, hole_down hc _ _ _ (hne l) (ho l), hv l]; rfl
  have w : ∑ x, hubW U x * ‖flip col φ x‖ ^ 2 = -∑ x, hubW U x * ‖φ x‖ ^ 2 := by
    unfold flip; rw [hubW_hole hc]; congr 1
    simp only [dens, hubW, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  rw [g, w]; simp only [zero_mul, Finset.sum_const_zero]; ring

lemma wt_flip {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (φ : Conf L → ℂ) : wt (flip col φ) = wt φ := by
  unfold flip; rw [wt_hole hc]; unfold wt; rw [Fintype.sum_prod_type]; rfl

lemma sec_flip {col : Fin L → ℝ} {a : ℕ} (hL : L = a + a) {φ : Conf L → ℂ} (h : Sec a a φ) :
    Sec a a (flip col φ) := fun x hx => by
  have : φ (x.1, x.2ᶜ) ≠ 0 := fun h0 => hx (by simp [flip, hole, h0])
  have h1 := h _ this
  have k := Finset.card_compl x.2
  have h2 := Finset.card_le_univ x.2
  simp only [Fintype.card_fin] at *
  exact ⟨h1.1, by omega⟩

/-- **Weak-repulsion window.** Take an alternant molecule with any number of rings and `2a` atoms and
electrons. Suppose that without repulsion the signs `f` give an energy `e`, and that every state with the twists `u`, `v`
has at least the energy `e'`. If the repulsions satisfy `∑ U_i / 4 ≤ e' - e`, the signs `f` are still at least as good
with the repulsion switched on: some half-filled state with signs `f` lies at or below every state with twists `u`, `v`. -/
theorem weak_repulsion_window (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (f u v : ℓ → ℂ)
    (hf : ∀ l, conj (f l) = f l) (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (a : ℕ) (hL : L = a + a) (e e' : ℝ)
    (φ : Conf L → ℂ) (hs : Sec a a φ) (hw : wt φ = 1)
    (he : energy (molH hd tl b f f (fun _ => 0)) φ ≤ e)
    (he' : Below (molH hd tl b u v (fun _ => 0)) a a e') (hgap : (∑ i, U i) / 4 ≤ e' - e) :
    ∃ φ', Sec a a φ' ∧ wt φ' = 1 ∧ energy (molH hd tl b f f (hubW U)) φ' ≤ e ∧
      Below (molH hd tl b u v (hubW U)) a a (energy (molH hd tl b f f (hubW U)) φ') := by
  have m := mirror_pair hd tl hne col hc ho b f f hf U φ
  have key : ∀ φ', energy (molH hd tl b f f (hubW U)) φ' ≤ e →
      Below (molH hd tl b u v (hubW U)) a a (energy (molH hd tl b f f (hubW U)) φ') := fun φ' h ψ s w => by
    have h1 := repulsion_floor hd tl b u v U hU ψ
    have h2 := he' ψ s w
    rw [w] at h1; linarith
  rcases le_total (energy (molH hd tl b f f (hubW U)) φ) (energy (molH hd tl b f f (hubW U)) (flip col φ)) with h | h
  · exact ⟨φ, hs, hw, by linarith, key _ (by linarith)⟩
  · exact ⟨flip col φ, sec_flip hL hs, (wt_flip hc φ).trans hw, by linarith, key _ (by linarith)⟩
end VIF
