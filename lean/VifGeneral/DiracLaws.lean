import VifGeneral.DiracMass
/-! # The Z² law, the nonrelativistic limit, few heavy orbitals, contraction, the dive -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF.Dirac

section balanced
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Kinetic balance: the shadow of an orbital `χ` is `(σ·p) χ / 2c`. `T` is the kinetic energy and
`W = (σ·p) V (σ·p)`. One shadow per orbital, and nothing but `V, S, T, W` is needed. -/
noncomputable def balanced (V S T W : Matrix n n ℝ) (hV : V.IsSymm) (hS : S.IsSymm) (hT : T.IsSymm)
    (hW : W.IsSymm) (g : ℝ) : Dirac n n where
  V := V
  S := S
  P := T
  Vs := (2 * g)⁻¹ • W
  M := g⁻¹ • T
  symV := hV
  symS := hS
  symVs := hW.smul _
  symM := hT.smul _

variable (V S T W : Matrix n n ℝ) (hV : V.IsSymm) (hS : S.IsSymm) (hT : T.IsSymm) (hW : W.IsSymm)
  (g E : ℝ)

/-- With kinetic balance `heavy m` is the Schrödinger graph with kinetic energy `T / m`. -/
theorem kinetic_balanced (hT' : T.PosDef) (hg : g ≠ 0) (m : ℝ) :
    (balanced V S T W hV hS hT hW g).heavy g E m = V - E • S + m⁻¹ • T := by
  have hd := (Matrix.isUnit_iff_isUnit_det T).1 hT'.isUnit
  simp only [heavy, balanced, smul_smul, mul_inv_cancel₀ hg, one_smul, hT.eq]
  rw [mul_nonsing_inv _ hd, Matrix.one_mul]

/-- **Z² law.** Multiply every nuclear charge by `Z` and shrink the molecule by `Z`: then `V, T` grow
by `Z²`, `W` by `Z⁴`, and the count at energy `Z² E` is that of the original molecule at `E` with `2c²`
replaced by `2c²/Z²`. Relativity depends on `Z/c` alone. -/
theorem z_squared_law (Z : ℝ) (hZ : Z ≠ 0) (hg : g ≠ 0) :
    LPI ((balanced (Z ^ 2 • V) S (Z ^ 2 • T) (Z ^ 4 • W) (hV.smul _) hS (hT.smul _) (hW.smul _) g).graph
        g (Z ^ 2 * E))
      = LPI ((balanced V S T W hV hS hT hW (g / Z ^ 2)).graph (g / Z ^ 2) E) := by
  have hP : IsUnit (Z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 hZ).pow _
  rw [← LPI_congr ((balanced V S T W hV hS hT hW (g / Z ^ 2)).graph (g / Z ^ 2) E) _ hP]
  congr 1
  ext (i | i) (j | j) <;> simp [graph, balanced] <;> field_simp

/-- **Correspondence.** If no nonrelativistic level lies exactly at `E`, then for every large enough
`2c²` the graph with shadows counts the levels of the ordinary VIF graph, plus one per shadow. -/
theorem nonrelativistic_limit (hT' : T.PosDef) (hE : zeroIdx (V - E • S + T) = 0) :
    ∃ g₀ : ℝ, ∀ g > g₀, LPI ((balanced V S T W hV hS hT hW g).graph g E)
      = (Fintype.card n, 0, 0) + LPI (V - E • S + T) := by
  have hH : (V - E • S + T).IsSymm := (hV.sub (hS.smul E)).add hT
  obtain ⟨C, h, hC, hCT, hCH⟩ := exists_levels _ T hH hT'
  obtain ⟨F, w, hF, hFT, hFW⟩ := exists_levels W T hW hT'
  have cnt : ∀ t : ℝ, LPI (V - E • S + T - t • T) = _ := fun t => LPI_counts_levels _ T C h t hC hCT hCH
  have h0 : ∀ i, h i ≠ 0 := by
    have := cnt 0
    rw [zero_smul, sub_zero] at this
    simp only [LPI, Prod.mk.injEq] at this
    rw [hE] at this
    intro i hi
    exact (Fintype.card_eq_zero_iff.1 this.2.1.symm).false ⟨i, hi⟩
  -- the potential seen by the shadows is bounded by `w₀`, the levels keep a distance `δ` from `0`
  set w₀ := ∑ i, |w i| with hw₀
  set δ := (∑ i, |h i|⁻¹ + 1)⁻¹ with hδ
  have hw0 : 0 ≤ w₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs0 : 0 ≤ ∑ i, |h i|⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.2 (abs_nonneg _)
  have hδ0 : 0 < δ := inv_pos.2 (by linarith)
  have hδi : ∀ i, δ < |h i| := fun i => by
    have h1 : |h i|⁻¹ ≤ ∑ j, |h j|⁻¹ :=
      Finset.single_le_sum (f := fun j => |h j|⁻¹) (fun j _ => inv_nonneg.2 (abs_nonneg _))
        (Finset.mem_univ i)
    have h2 := abs_pos.2 (h0 i)
    rw [hδ, inv_lt_comm₀ (by linarith) h2]; linarith
  have hWT : ∀ y, |q W y| ≤ w₀ * q T y := by
    intro y
    have hd := (Matrix.isUnit_iff_isUnit_det F).1 hF
    obtain ⟨u, rfl⟩ : ∃ u, y = F *ᵥ u :=
      ⟨F⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]⟩
    rw [← q_congr W F u, ← q_congr T F u, hFT, hFW, ← diagonal_one, q_diagonal, q_diagonal,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u i)), one_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      (sq_nonneg _)
  set κ := |E| + w₀ with hκ
  have hκ0 : 0 ≤ κ := by have := abs_nonneg E; linarith
  refine ⟨κ + κ / δ + 1, fun g hg => ?_⟩
  have hκδ : 0 ≤ κ / δ := div_nonneg hκ0 hδ0.le
  have hg0 : 0 < g := by linarith
  set D := balanced V S T W hV hS hT hW g with hD
  have hM : D.M.PosDef := hT'.smul (inv_pos.2 hg0)
  have qVs : ∀ y, q D.Vs y = (2 * g)⁻¹ * q W y := fun y => q_smul _ _ _
  have qM : ∀ y, q D.M y = g⁻¹ * q T y := fun y => q_smul _ _ _
  have hmax : ∀ y, q D.Vs y ≤ w₀ / 2 * q D.M y := fun y => by
    rw [qVs, qM]
    have := (abs_le.1 (hWT y)).2
    calc (2 * g)⁻¹ * q W y ≤ (2 * g)⁻¹ * (w₀ * q T y) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = w₀ / 2 * (g⁻¹ * q T y) := by field_simp
  have hmin : ∀ y, -(w₀ / 2) * q D.M y ≤ q D.Vs y := fun y => by
    rw [qVs, qM]
    have := (abs_le.1 (hWT y)).1
    calc -(w₀ / 2) * (g⁻¹ * q T y) = (2 * g)⁻¹ * -(w₀ * q T y) := by field_simp
      _ ≤ (2 * g)⁻¹ * q W y := mul_le_mul_of_nonneg_left this (by positivity)
  have hb : w₀ / 2 < g + E := by have := neg_abs_le E; linarith
  have hgap := D.gap_posDef g E hM hmax hb
  -- both bounding masses are so close to 1 that no level crosses `E`
  have near : ∀ e : ℝ, |e| ≤ κ → ∀ i, (h i < 1 - (1 + e / g)⁻¹ ↔ h i < 0) ∧
      (1 - (1 + e / g)⁻¹ < h i ↔ 0 < h i) := by
    intro e he i
    have h1 := abs_le.1 he
    have hpos : 0 < g + e := by linarith
    have e1 : 1 - (1 + e / g)⁻¹ = e / (g + e) := by
      have : (1 + e / g) = (g + e) / g := by field_simp
      rw [this, inv_div]; field_simp; ring
    have h2 : |e / (g + e)| < δ := by
      rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
      have : κ = κ / δ * δ := by field_simp
      have h3 : κ / δ * δ < δ * (g + e) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) hδ0
      linarith
    have h4 := abs_lt.1 h2
    have h5 := hδi i
    rw [e1]
    rcases lt_or_gt_of_ne (h0 i) with hi | hi
    · rw [abs_of_neg hi] at h5
      exact ⟨⟨fun _ => hi, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · rw [abs_of_pos hi] at h5
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => hi, fun _ => by linarith⟩⟩
  have heavyE : ∀ m : ℝ, D.heavy g E m = V - E • S + T - (1 - m⁻¹) • T := fun m => by
    rw [hD, kinetic_balanced _ _ _ _ _ _ _ _ _ _ hT' hg0.ne', sub_smul, one_smul]; abel
  have cnt0 := cnt 0
  rw [zero_smul, sub_zero] at cnt0
  have same : ∀ e : ℝ, |e| ≤ κ → LPI (D.heavy g E (1 + e / g)) = LPI (V - E • S + T) ∨
      (negIdx (D.heavy g E (1 + e / g)) = negIdx (V - E • S + T) ∧
        posIdx (D.heavy g E (1 + e / g)) = posIdx (V - E • S + T)) := by
    intro e he
    right
    have h1 := cnt (1 - (1 + e / g)⁻¹)
    rw [← heavyE] at h1
    simp only [LPI, Prod.mk.injEq] at h1 cnt0
    rw [h1.1, h1.2.2, cnt0.1, cnt0.2.2]
    exact ⟨Fintype.card_congr (Equiv.subtypeEquivRight fun i => (near e he i).1),
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => (near e he i).2)⟩
  have same' : ∀ e : ℝ, |e| ≤ κ → negIdx (D.heavy g E (1 + e / g)) = negIdx (V - E • S + T) ∧
        posIdx (D.heavy g E (1 + e / g)) = posIdx (V - E • S + T) := by
    intro e he
    rcases same e he with h | h
    · simp only [LPI, Prod.mk.injEq] at h; exact ⟨h.1, h.2.2⟩
    · exact h
  have hb1 : |E - w₀ / 2| ≤ κ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ w₀ / 2)]; linarith
  have ha1 : |E - -(w₀ / 2)| ≤ κ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ w₀ / 2)]; linarith
  have n1 := negIdx_mono _ _ (D.left_le_heavy g E hM hg0 hmax hb)
  have n2 := negIdx_mono _ _ (D.heavy_le_left g E hM hg0 hgap hmin)
  have p2 : posIdx (D.heavy g E (1 + (E - -(w₀ / 2)) / g)) ≤ posIdx (D.left g E) := by
    unfold posIdx
    refine negIdx_mono _ _ fun x => ?_
    have := D.heavy_le_left g E hM hg0 hgap hmin x
    simp only [q, neg_mulVec, dotProduct_neg] at this ⊢; linarith
  rw [(same' _ hb1).1] at n1
  rw [(same' _ ha1).1] at n2
  rw [(same' _ ha1).2] at p2
  have hls : (D.left g E).IsSymm := by
    have hi : ((D.gap g E)⁻¹)ᵀ = (D.gap g E)⁻¹ := by rw [transpose_nonsing_inv, (D.gap_symm g E).eq]
    unfold Matrix.IsSymm left
    simp only [transpose_add, transpose_mul, transpose_transpose, hi, Matrix.mul_assoc]
    rw [(D.symV.sub (D.symS.smul E)).eq]
  have t1 := LPI_total _ hls
  have t2 := LPI_total _ hH
  rw [D.shadow_count g E hgap]
  congr 1
  simp only [LPI, Prod.mk.injEq] at t1 t2 ⊢
  omega
end balanced

section rank
variable {n s : Type} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
  (D : Dirac n s) (g E : ℝ)

/-- Two forms that agree wherever `r` numbers vanish have counts that differ by at most `r`. -/
lemma negIdx_codim {r : Type} [Fintype r] (A B : Matrix n n ℝ) (L : (n → ℝ) →ₗ[ℝ] (r → ℝ))
    (h : ∀ x, L x = 0 → q A x = q B x) : negIdx A ≤ negIdx B + Fintype.card r := by
  obtain ⟨X, hX, hneg⟩ := exists_negIdx A
  let π : X →ₗ[ℝ] (r → ℝ) := L.comp X.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  have h2 : finrank ℝ (LinearMap.range π) ≤ Fintype.card r := by
    simpa using Submodule.finrank_le (LinearMap.range π)
  have h3 : finrank ℝ (LinearMap.ker π) ≤ negIdx B := by
    rw [← Submodule.finrank_map_subtype_eq X (LinearMap.ker π)]
    refine le_negIdx B ((LinearMap.ker π).map X.subtype).subtype ?_
    rintro ⟨_, v, hv, rfl⟩ h0
    have hz : L v.1 = 0 := hv
    have hne : (v.1 : n → ℝ) ≠ 0 := fun h' => h0 (Subtype.ext h')
    have := hneg v.1 v.2 hne
    rw [h _ hz] at this; exact this
  rw [← hX]; omega

/-- **Few heavy orbitals.** If only `r` combinations of shadows feel relativity (one heavy atom among
light ones), relativity moves at most `r` levels across any energy, however strong it is. -/
theorem few_heavy_orbitals {r : Type} [Fintype r] [DecidableEq r] (C : Matrix r s ℝ) (K : Matrix r r ℝ)
    (h : (D.gap g E).PosDef) (hM : (g • D.M).PosDef) (hC : D.gap g E = g • D.M + Cᵀ * K * C) :
    negIdx (D.left g E) ≤ negIdx (D.heavy g E 1) + Fintype.card r ∧
      negIdx (D.heavy g E 1) ≤ negIdx (D.left g E) + Fintype.card r := by
  have key : ∀ x, (C * (g • D.M)⁻¹ * D.Pᵀ).mulVecLin x = 0 →
      q (D.left g E) x = q (D.heavy g E 1) x := by
    intro x hx
    rw [q_left, q_heavy, inv_one, one_mul]
    congr 1
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
    have hd' := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
    generalize hy : D.Pᵀ *ᵥ x = y
    have hx' : C *ᵥ ((g • D.M)⁻¹ *ᵥ y) = 0 := by
      rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, hy] at hx; exact hx
    have e1 : (D.gap g E) *ᵥ ((g • D.M)⁻¹ *ᵥ y) = y := by
      rw [hC, add_mulVec, ← mulVec_mulVec, hx', mulVec_zero, add_zero, mulVec_mulVec,
        mul_nonsing_inv _ hd, one_mulVec]
    have e2 : (D.gap g E)⁻¹ *ᵥ y = (g • D.M)⁻¹ *ᵥ y := by
      conv_lhs => rw [← e1]
      rw [mulVec_mulVec, nonsing_inv_mul _ hd', one_mulVec]
    rw [q, q, e2]
  exact ⟨negIdx_codim _ _ _ key, negIdx_codim _ _ _ fun x hx => (key x hx).symm⟩

/-- **The dive.** At the edge `E = -2c²` of the sea the gap is the shadow potential itself. In an
attractive potential there is one level per shadow below the edge, plus the electron levels that have
sunk into the sea; those are counted by an ordinary graph. -/
theorem dive (h : (-D.Vs).PosDef) : LPI (D.graph g (-g)) =
    (Fintype.card s, 0, 0) + LPI (D.V + g • D.S + D.P * (-D.Vs)⁻¹ * D.Pᵀ) := by
  have e : D.gap g (-g) = -D.Vs := by simp [gap]
  rw [D.shadow_count g (-g) (by rw [e]; exact h), left, e]; simp
end rank

/-! ## Hydrogen-like ions with two dots -/

/-- **The exact 1s level from two dots.** Orbital and shadow with the same radial function
`r^(γ-1) e^(-Z r)`, `γ² = 1 - Z²/c²`: `⟨V⟩ = -Z²/γ`, line `c Z/γ`. The two levels are the exact Dirac
energy `c² (γ - 1)` and a shadow level. -/
theorem hydrogen_two_dots (Z c γ E : ℝ) (hγ : γ ≠ 0) (h : Z ^ 2 = c ^ 2 * (1 - γ ^ 2)) :
    (!![-(Z ^ 2 / γ) - E, c * Z / γ; c * Z / γ, -(Z ^ 2 / γ) - 2 * c ^ 2 - E] :
      Matrix (Fin 2) (Fin 2) ℝ).det = (E - c ^ 2 * (γ - 1)) * (E - (c ^ 2 * (γ - 1) - 2 * c ^ 2 / γ)) := by
  have h2 : (c * Z / γ) * (c * Z / γ) = c ^ 2 * (c ^ 2 * (1 - γ ^ 2)) / γ ^ 2 := by
    rw [← h]; field_simp
  rw [det_fin_two_of, h2, h]; field_simp; ring

/-- The mass of the 1s electron is `2/(1+γ)`: its energy is the Schrödinger value times this factor. -/
theorem hydrogen_mass (Z c γ : ℝ) (hγ : 0 < γ) (h : Z ^ 2 = c ^ 2 * (1 - γ ^ 2)) :
    c ^ 2 * (γ - 1) = -(Z ^ 2 / 2) * (2 / (1 + γ)) := by
  rw [h]; field_simp; ring

/-- The exact 1s energy is the geometric mean of the Schrödinger and the ZORA energy
(`E_ZORA = E / (1 + E/2c²)`). -/
theorem hydrogen_geometric_mean (Z c γ : ℝ) (hc : c ≠ 0) (hγ : 0 < γ) (h : Z ^ 2 = c ^ 2 * (1 - γ ^ 2)) :
    (c ^ 2 * (γ - 1)) ^ 2 =
      -(Z ^ 2 / 2) * (c ^ 2 * (γ - 1) / (1 + c ^ 2 * (γ - 1) / (2 * c ^ 2))) := by
  have h1 : 1 + c ^ 2 * (γ - 1) / (2 * c ^ 2) = (1 + γ) / 2 := by field_simp; ring
  rw [h1, h]; field_simp; ring

/-! ## The indirect effect -/
section indirect
variable {k p n s : Type} [Fintype k] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
  [Fintype s] [DecidableEq s]

/-- repulsion at distance `r` from the nucleus by spherical shells of charge `w i` and radius `R i` -/
noncomputable def shells (w R : k → ℝ) (r : ℝ) : ℝ := ∑ i, w i / max r (R i)

/-- If shells shrink, the repulsion grows at every distance: the nucleus is screened better. -/
theorem shells_shrink (w R R' : k → ℝ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i, R' i ≤ R i) (r : ℝ) (hr : 0 < r) :
    shells w R r ≤ shells w R' r :=
  Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hw i) (lt_max_of_lt_left hr)
    (max_le_max_left r (hR i))

/-- matrix of a potential `U` between functions that take the values `B x i` at points `x` of weight `w x` -/
def onGrid (B : Matrix p n ℝ) (w U : p → ℝ) : Matrix n n ℝ := Bᵀ * diagonal (fun x => w x * U x) * B

lemma onGrid_mono (B : Matrix p n ℝ) (w U U' : p → ℝ) (hw : ∀ x, 0 ≤ w x) (hU : ∀ x, U x ≤ U' x)
    (v : n → ℝ) : q (onGrid B w U) v ≤ q (onGrid B w U') v := by
  rw [onGrid, onGrid, q_congr, q_congr, q_diagonal, q_diagonal]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hU x) (hw x)) (sq_nonneg _)

/-- **Indirect effect.** Take a Dirac problem in the field `U₀` (nuclei, anything fixed) plus the
repulsion of inner shells. If the shells shrink, no level goes down: the outer electrons are pushed up.
Relativity shrinks s and p shells, so d and f electrons rise. -/
theorem indirect_effect (D D' : Dirac n s) (g E : ℝ) (hS : D'.S = D.S) (hP : D'.P = D.P)
    (hM : D'.M = D.M) (B : Matrix p n ℝ) (Bs : Matrix p s ℝ) (w U₀ r : p → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hr : ∀ x, 0 < r x) (e R R' : k → ℝ) (he : ∀ i, 0 ≤ e i) (hR : ∀ i, R' i ≤ R i)
    (hV : D.V = onGrid B w fun x => U₀ x + shells e R (r x))
    (hV' : D'.V = onGrid B w fun x => U₀ x + shells e R' (r x))
    (hW : D.Vs = onGrid Bs w fun x => U₀ x + shells e R (r x))
    (hW' : D'.Vs = onGrid Bs w fun x => U₀ x + shells e R' (r x)) :
    negIdx (D'.graph g E) ≤ negIdx (D.graph g E) := by
  have h : ∀ x, U₀ x + shells e R (r x) ≤ U₀ x + shells e R' (r x) := fun x => by
    have := shells_shrink e R R' he hR (r x) (hr x); linarith
  exact potential_monotone D g E D' hS hP hM
    (fun x => by rw [hV, hV']; exact onGrid_mono B w _ _ hw h x)
    (fun y => by rw [hW, hW']; exact onGrid_mono Bs w _ _ hw h y)
end indirect
end VIF.Dirac
