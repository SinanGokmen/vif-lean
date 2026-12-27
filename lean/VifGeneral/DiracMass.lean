import VifGeneral.Dirac
/-! # What relativity does to the levels
The relativistic electron is an ordinary electron with a larger mass, and this is an inequality for the
level counts in any basis, not a picture. ZORA and IORA are floors. Everything depends on `Z/c` only. -/
set_option linter.unusedSectionVars false
open Matrix Module
namespace VIF.Dirac
variable {n s : Type} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
  (D : Dirac n s) (g E : ℝ)

/-! ## The mass theorem -/

/-- Schrödinger graph of an electron of mass `m` in the same basis; `P (g M)⁻¹ Pᵀ` is its kinetic
energy for `m = 1` (`kinetic_balanced` below). -/
noncomputable def heavy (m : ℝ) : Matrix n n ℝ :=
  D.V - E • D.S + m⁻¹ • (D.P * (g • D.M)⁻¹ * D.Pᵀ)

lemma q_heavy (m : ℝ) (x : n → ℝ) : q (D.heavy g E m) x =
    q (D.V - E • D.S) x + m⁻¹ * q (g • D.M)⁻¹ (D.Pᵀ *ᵥ x) := by
  have := q_congr (g • D.M)⁻¹ D.Pᵀ x
  rw [transpose_transpose] at this
  rw [heavy, q_add, q_smul, this]

lemma q_gap (y : s → ℝ) : q (D.gap g E) y = (g + E) * q D.M y - q D.Vs y := by
  rw [gap, q_sub, q_smul]

lemma gap_symm : (D.gap g E).IsSymm := (D.symM.smul (g + E)).sub D.symVs

/-- If the potential seen by the shadows stays below `b < 2c² + E`, all shadows lie below `E`. -/
lemma gap_posDef (hM : D.M.PosDef) {b : ℝ} (hmax : ∀ y, q D.Vs y ≤ b * q D.M y) (hb : b < g + E) :
    (D.gap g E).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact D.gap_symm g E
  · have h1 := q_pos hM hy
    have h2 := hmax y
    have : 0 < q (D.gap g E) y := by rw [q_gap]; nlinarith
    simpa [q] using this

/-- The mass is at least `1 + (E - b)/2c²`, where `b` is the highest potential seen by the shadows. -/
theorem left_le_heavy (hM : D.M.PosDef) (hg : 0 < g) {b : ℝ}
    (hmax : ∀ y, q D.Vs y ≤ b * q D.M y) (hb : b < g + E) (x : n → ℝ) :
    q (D.left g E) x ≤ q (D.heavy g E (1 + (E - b) / g)) x := by
  have hgap := D.gap_posDef g E hM hmax hb
  have hgM : (g • D.M).PosDef := hM.smul hg
  set m := 1 + (E - b) / g with hm
  have hm0 : 0 < m := by
    have : m = (g + E - b) / g := by rw [hm]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hg
  rw [q_left, q_heavy]
  set y := D.Pᵀ *ᵥ x
  set z := (D.gap g E)⁻¹ *ᵥ y with hz
  have h1 := guess_best hgap y
  have h2 := guess_le hgM y (m • z)
  have h3 : m * (g * q D.M z) ≤ q (D.gap g E) z := by
    have : m * (g * q D.M z) = (g + E - b) * q D.M z := by rw [hm]; field_simp; ring
    rw [this, q_gap]; have := hmax z; linarith
  rw [q_vec, q_smul, smul_dotProduct, smul_eq_mul] at h2
  rw [← hz] at h1
  have h4 : m * q (D.gap g E)⁻¹ y ≤ q (g • D.M)⁻¹ y := by nlinarith
  have h5 : q (D.gap g E)⁻¹ y ≤ m⁻¹ * q (g • D.M)⁻¹ y := by
    rw [inv_mul_eq_div, le_div_iff₀ hm0]; linarith
  linarith

theorem mass_at_least (hM : D.M.PosDef) (hg : 0 < g) {b : ℝ}
    (hmax : ∀ y, q D.Vs y ≤ b * q D.M y) (hb : b < g + E) :
    negIdx (D.heavy g E (1 + (E - b) / g)) ≤ negIdx (D.left g E) :=
  negIdx_mono _ _ (D.left_le_heavy g E hM hg hmax hb)

/-- The mass is at most `1 + (E - a)/2c²`, where `a` is the lowest potential seen by the shadows. -/
theorem heavy_le_left (hM : D.M.PosDef) (hg : 0 < g) (hgap : (D.gap g E).PosDef) {a : ℝ}
    (hmin : ∀ y, a * q D.M y ≤ q D.Vs y) (x : n → ℝ) :
    q (D.heavy g E (1 + (E - a) / g)) x ≤ q (D.left g E) x := by
  have hgM : (g • D.M).PosDef := hM.smul hg
  set m := 1 + (E - a) / g with hm
  rw [q_left, q_heavy]
  set y := D.Pᵀ *ᵥ x
  set z := (g • D.M)⁻¹ *ᵥ y with hz
  have h1 := guess_best hgM y
  have h2 := guess_le hgap y (m⁻¹ • z)
  rw [← hz] at h1
  have h0 : q (g • D.M) z = z ⬝ᵥ y := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 hgM.isUnit
    rw [q, hz, mulVec_mulVec y, mul_nonsing_inv _ hd, one_mulVec]
  have h3 : q (D.gap g E) z ≤ m * q (g • D.M) z := by
    have : m * q (g • D.M) z = (g + E - a) * q D.M z := by rw [q_smul, hm]; field_simp; ring
    rw [this, q_gap]; have := hmin z; linarith
  rw [q_vec, smul_dotProduct, smul_eq_mul] at h2
  have h4 : (m⁻¹) ^ 2 * q (D.gap g E) z ≤ (m⁻¹) ^ 2 * (m * q (g • D.M) z) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h5 : (m⁻¹) ^ 2 * (m * q (g • D.M) z) = m⁻¹ * q (g • D.M) z := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · field_simp
  have h6 : q (g • D.M)⁻¹ y = q (g • D.M) z := by rw [h1, h0]; ring
  rw [h6, h0]; rw [h5, h0] at h4; linarith

theorem mass_at_most (hM : D.M.PosDef) (hg : 0 < g) (hgap : (D.gap g E).PosDef) {a : ℝ}
    (hmin : ∀ y, a * q D.M y ≤ q D.Vs y) :
    negIdx (D.left g E) ≤ negIdx (D.heavy g E (1 + (E - a) / g)) :=
  negIdx_mono _ _ (D.heavy_le_left g E hM hg hgap hmin)

/-- **Mass theorem.** Let the potential seen by the shadows lie between `a` and `b`, `b < 2c² + E`.
Then the Dirac graph has one level below `E` for every shadow, plus a number of electron levels that
lies between those of two Schrödinger electrons, of mass `1 + (E - b)/2c²` and `1 + (E - a)/2c²`. -/
theorem mass_theorem (hM : D.M.PosDef) (hg : 0 < g) {a b : ℝ} (hmin : ∀ y, a * q D.M y ≤ q D.Vs y)
    (hmax : ∀ y, q D.Vs y ≤ b * q D.M y) (hb : b < g + E) :
    ∃ N, negIdx (D.graph g E) = Fintype.card s + N ∧
      negIdx (D.heavy g E (1 + (E - b) / g)) ≤ N ∧ N ≤ negIdx (D.heavy g E (1 + (E - a) / g)) := by
  have hgap := D.gap_posDef g E hM hmax hb
  refine ⟨negIdx (D.left g E), ?_, D.mass_at_least g E hM hg hmax hb,
    D.mass_at_most g E hM hg hgap hmin⟩
  have := congrArg Prod.fst (D.shadow_count g E hgap)
  simpa [LPI] using this

/-- **Relativity never loses a level** at an energy `E` that is not below the potential seen by the
shadows. In an attractive potential (`Vs ≤ 0`) this holds at the ionisation limit `E = 0`: the
relativistic electron has at least as many bound levels as the nonrelativistic one. -/
theorem never_unbinds (hM : D.M.PosDef) (hg : 0 < g) (h : ∀ y, q D.Vs y ≤ E * q D.M y) :
    negIdx (D.heavy g E 1) ≤ negIdx (D.left g E) := by
  have := D.mass_at_least g E hM hg h (by linarith)
  simpa using this

/-- **The direct effect is downward.** If the potential is nowhere positive, the electron at a level `E`
weighs at least `1 + E/2c²`. For valence levels that is 1 up to a few parts per million. In a given field
relativity can therefore not raise a valence level by more than a few parts per million of its kinetic
energy, not even through spin-orbit coupling (`DiracSpin`). -/
theorem direct_effect (hM : D.M.PosDef) (hg : 0 < g) (hV : ∀ y, q D.Vs y ≤ 0) (hE : -g < E) :
    negIdx (D.heavy g E (1 + E / g)) ≤ negIdx (D.left g E) := by
  have := D.mass_at_least g E hM hg (b := 0) (fun y => by simpa using hV y) (by linarith)
  simpa using this

/-- **Every relativistic level is the level of a heavier electron.** If `E` is a level of the Dirac
problem, there is a mass `m` between `1 + (E - b)/2c²` and `1 + (E - a)/2c²` for which the Schrödinger
electron has a level exactly at `E`; `a` and `b` are the lowest and highest potential seen by the
shadows. -/
theorem mass_of_a_level (hM : D.M.PosDef) (hg : 0 < g) {a b : ℝ} (hab : a ≤ b)
    (hmin : ∀ y, a * q D.M y ≤ q D.Vs y) (hmax : ∀ y, q D.Vs y ≤ b * q D.M y) (hb : b < g + E)
    (hT : (D.P * (g • D.M)⁻¹ * D.Pᵀ).PosDef) (hE : zeroIdx (D.left g E) ≠ 0) :
    ∃ m, 1 + (E - b) / g ≤ m ∧ m ≤ 1 + (E - a) / g ∧ zeroIdx (D.heavy g E m) ≠ 0 := by
  have hgap := D.gap_posDef g E hM hmax hb
  set K := D.P * (g • D.M)⁻¹ * D.Pᵀ with hK
  have hH : (D.V - E • D.S).IsSymm := D.symV.sub (D.symS.smul E)
  obtain ⟨C, h, hC, hCK, hCH⟩ := exists_levels _ K hH hT
  have cnt : ∀ m, LPI (D.heavy g E m) = (Fintype.card {i // h i < -m⁻¹},
      Fintype.card {i // h i = -m⁻¹}, Fintype.card {i // -m⁻¹ < h i}) := fun m => by
    rw [← LPI_counts_levels _ K C h (-m⁻¹) hC hCK hCH, heavy, neg_smul, sub_neg_eq_add]
  set m₁ := 1 + (E - b) / g with hm₁
  set m₂ := 1 + (E - a) / g with hm₂
  have hm1 : 0 < m₁ := by
    have : m₁ = (g + E - b) / g := by rw [hm₁]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hg
  have h12 : m₁ ≤ m₂ := by
    have : (E - b) / g ≤ (E - a) / g := div_le_div_of_nonneg_right (by linarith) hg.le
    linarith
  have hm2 : 0 < m₂ := lt_of_lt_of_le hm1 h12
  have hls : (D.left g E).IsSymm := by
    have hi : ((D.gap g E)⁻¹)ᵀ = (D.gap g E)⁻¹ := by rw [transpose_nonsing_inv, (D.gap_symm g E).eq]
    unfold Matrix.IsSymm left
    simp only [transpose_add, transpose_mul, transpose_transpose, hi, Matrix.mul_assoc]
    rw [hH.eq]
  have n1 := D.mass_at_least g E hM hg hmax hb
  have p2 : posIdx (D.heavy g E m₂) ≤ posIdx (D.left g E) := by
    unfold posIdx
    refine negIdx_mono _ _ fun x => ?_
    have := D.heavy_le_left g E hM hg hgap hmin x
    simp only [q, neg_mulVec, dotProduct_neg] at this ⊢; linarith
  have tot := LPI_total _ hls
  have c1 := congrArg Prod.fst (cnt m₁)
  have c2 := congrArg (fun p => p.2.2) (cnt m₂)
  simp only [LPI] at c1 c2 tot
  -- some mass between the bounds puts a level at `E`
  have ex : ∃ i, -m₁⁻¹ ≤ h i ∧ h i ≤ -m₂⁻¹ := by
    by_contra hne
    push Not at hne
    have cover : Fintype.card n ≤ Fintype.card {i // h i < -m₁⁻¹} + Fintype.card {i // -m₂⁻¹ < h i} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_le_of_injective (fun i => if hi : h i < -m₁⁻¹ then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, hne i (not_lt.1 hi)⟩) fun i j hij => ?_
      by_cases h1 : h i < -m₁⁻¹ <;> by_cases h2 : h j < -m₁⁻¹ <;> simp [h1, h2] at hij <;> exact hij
    have n1' : negIdx (D.heavy g E m₁) ≤ negIdx (D.left g E) := n1
    omega
  obtain ⟨i, hi1, hi2⟩ := ex
  have hneg : h i < 0 := lt_of_le_of_lt hi2 (neg_lt_zero.2 (inv_pos.2 hm2))
  have hpos : 0 < -h i := by linarith
  refine ⟨(-h i)⁻¹, ?_, ?_, ?_⟩
  · rw [le_inv_comm₀ hm1 hpos]; linarith
  · rw [inv_le_comm₀ hpos hm2]; linarith
  · have c3 := congrArg (fun p => p.2.1) (cnt (-h i)⁻¹)
    simp only [LPI, inv_inv, neg_neg] at c3
    rw [c3]
    have : Nonempty {j // h j = h i} := ⟨⟨i, rfl⟩⟩
    exact Fintype.card_ne_zero

/-! ## ZORA and IORA are floors -/

/-- ZORA: the shadows are removed at `E = 0` instead of at the level itself. -/
noncomputable def zora : Matrix n n ℝ := D.V - E • D.S + D.P * (D.gap g 0)⁻¹ * D.Pᵀ
/-- IORA: the same shadow, with its overlap kept. -/
noncomputable def iora : Matrix n n ℝ := D.trial g E ((D.gap g 0)⁻¹ * D.Pᵀ)

lemma q_zora (x : n → ℝ) :
    q (D.zora g E) x = q (D.V - E • D.S) x + q (D.gap g 0)⁻¹ (D.Pᵀ *ᵥ x) := by
  have := q_congr (D.gap g 0)⁻¹ D.Pᵀ x
  rw [transpose_transpose] at this
  rw [zora, q_add, this]

lemma q_iora (h0 : (D.gap g 0).PosDef) (x : n → ℝ) : q (D.iora g E) x =
    q (D.zora g E) x - E * q D.M ((D.gap g 0)⁻¹ *ᵥ (D.Pᵀ *ᵥ x)) := by
  rw [iora, q_trial, q_zora, guess_best h0, ← mulVec_mulVec, q_gap, q_gap]; ring

/-- **ZORA ≤ IORA ≤ Dirac** for every level at negative energy, in any basis. -/
theorem regular_order (h0 : (D.gap g 0).PosDef) (h : (D.gap g E).PosDef) (hM : D.M.PosDef)
    (hE : E ≤ 0) : negIdx (D.left g E) ≤ negIdx (D.iora g E) ∧
      negIdx (D.iora g E) ≤ negIdx (D.zora g E) := by
  refine ⟨D.trial_floor g E h _, negIdx_mono _ _ fun x => ?_⟩
  rw [q_iora _ _ _ h0]
  have := q_nonneg hM ((D.gap g 0)⁻¹ *ᵥ (D.Pᵀ *ᵥ x)); nlinarith

/-- For levels at positive energy ZORA errs to the other side. -/
theorem zora_above (h0 : (D.gap g 0).PosDef) (h : (D.gap g E).PosDef) (hM : D.M.PosDef)
    (hE : 0 ≤ E) : negIdx (D.zora g E) ≤ negIdx (D.left g E) := by
  refine negIdx_mono _ _ fun x => ?_
  rw [q_zora, q_left, guess_best h]
  have h1 := guess_le h0 (D.Pᵀ *ᵥ x) ((D.gap g E)⁻¹ *ᵥ (D.Pᵀ *ᵥ x))
  have h2 := q_nonneg hM ((D.gap g E)⁻¹ *ᵥ (D.Pᵀ *ᵥ x))
  rw [q_gap] at h1 ⊢
  nlinarith

/-! ## Changing the potential, the basis, the sign of the charge -/

/-- Raising the potential raises every Dirac level. No condition on the shadows is needed. -/
theorem potential_monotone (D' : Dirac n s) (hS : D'.S = D.S) (hP : D'.P = D.P) (hM : D'.M = D.M)
    (hV : ∀ x, q D.V x ≤ q D'.V x) (hVs : ∀ y, q D.Vs y ≤ q D'.Vs y) :
    negIdx (D'.graph g E) ≤ negIdx (D.graph g E) := by
  have key : ∀ (F : Dirac n s) (x : n ⊕ s → ℝ), q (F.graph g E) x =
      q F.V (x ∘ Sum.inl) - E * q F.S (x ∘ Sum.inl) + 2 * ((x ∘ Sum.inl) ⬝ᵥ (F.P *ᵥ (x ∘ Sum.inr)))
        + (q F.Vs (x ∘ Sum.inr) - (g + E) * q F.M (x ∘ Sum.inr)) := by
    intro F x
    have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
    have h1 : (x ∘ Sum.inr) ⬝ᵥ (F.Pᵀ *ᵥ (x ∘ Sum.inl)) = (x ∘ Sum.inl) ⬝ᵥ (F.P *ᵥ (x ∘ Sum.inr)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [← q_smul, ← q_smul, ← q_sub, ← q_sub]
    conv_lhs => rw [e]
    rw [q, graph, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, h1]
    simp only [q]; ring
  refine negIdx_mono _ _ fun x => ?_
  rw [key, key, hS, hP, hM]
  have := hV (x ∘ Sum.inl); have := hVs (x ∘ Sum.inr); linarith

/-- **Variational collapse, exactly.** Without its shadow an orbital loses its kinetic energy. Every
shadow that is added can only raise electron levels: the count of electron levels below `E` never
exceeds that of the bare potential. -/
theorem collapse : negIdx (D.graph g E) ≤ negIdx (D.V - E • D.S) + Fintype.card s :=
  negIdx_delete _ _ _

/-- **More shadows raise the electron levels.** Of the levels below `E`, at most one per new shadow is
new; since each shadow brings one level of its own, no electron level goes down. -/
theorem more_shadows {t : Type} [Fintype t] [DecidableEq t] (F : Dirac n (s ⊕ t)) :
    negIdx (F.graph g E) ≤ negIdx (Dirac.graph ⟨F.V, F.S, F.P.submatrix id Sum.inl,
      F.Vs.submatrix Sum.inl Sum.inl, F.M.submatrix Sum.inl Sum.inl, F.symV, F.symS,
      F.symVs.submatrix _, F.symM.submatrix _⟩ g E) + Fintype.card t := by
  have h := negIdx_delete (Dirac.graph ⟨F.V, F.S, F.P.submatrix id Sum.inl,
      F.Vs.submatrix Sum.inl Sum.inl, F.M.submatrix Sum.inl Sum.inl, F.symV, F.symS,
      F.symVs.submatrix _, F.symM.submatrix _⟩ g E)
    ((F.graph g E).submatrix (Equiv.sumAssoc n s t ∘ Sum.inl) (Equiv.sumAssoc n s t ∘ Sum.inr))
    ((F.graph g E).submatrix (Equiv.sumAssoc n s t ∘ Sum.inr) (Equiv.sumAssoc n s t ∘ Sum.inr))
  rw [← negIdx_reindex (F.graph g E) (Equiv.sumAssoc n s t)]
  convert h using 2
  ext ((i | i) | i) ((j | j) | j) <;> simp [graph]
  rw [F.symVs.apply, F.symM.apply]

/-- **More orbitals lower the electron levels.** Together with `more_shadows` this is the minimax
principle of the Dirac equation in a finite basis, as a statement on counting. -/
theorem more_orbitals {t : Type} [Fintype t] [DecidableEq t] (F : Dirac (n ⊕ t) s) :
    negIdx (Dirac.graph ⟨F.V.submatrix Sum.inl Sum.inl, F.S.submatrix Sum.inl Sum.inl,
      F.P.submatrix Sum.inl id, F.Vs, F.M, F.symV.submatrix _, F.symS.submatrix _, F.symVs,
      F.symM⟩ g E) ≤ negIdx (F.graph g E) := by
  let e : (n ⊕ s) ⊕ t ≃ (n ⊕ t) ⊕ s :=
    (Equiv.sumAssoc n s t).trans ((Equiv.sumCongr (Equiv.refl n) (Equiv.sumComm s t)).trans
      (Equiv.sumAssoc n t s).symm)
  have h := delete_ge (Dirac.graph ⟨F.V.submatrix Sum.inl Sum.inl, F.S.submatrix Sum.inl Sum.inl,
      F.P.submatrix Sum.inl id, F.Vs, F.M, F.symV.submatrix _, F.symS.submatrix _, F.symVs,
      F.symM⟩ g E)
    ((F.graph g E).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))
    ((F.graph g E).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
  rw [← negIdx_reindex (F.graph g E) e]
  convert h using 2
  ext ((i | i) | i) ((j | j) | j) <;> simp [graph, e]
  rw [F.symV.apply, F.symS.apply]

/-- The same problem for the antiparticle: orbitals and shadows change places, the potential its sign. -/
def conj : Dirac s n where
  V := -D.Vs
  S := D.M
  P := -D.Pᵀ
  Vs := -D.V
  M := D.S
  symV := by simpa [Matrix.IsSymm] using D.symVs
  symS := D.symM
  symVs := by simpa [Matrix.IsSymm] using D.symV
  symM := D.symS

/-- **Charge conjugation.** A level at `E` in one picture is a level at `-(2c² + E)` in the other, and
below and above are exchanged. The sea is the set of positron levels seen from the other side. -/
theorem charge_conjugation :
    LPI (D.conj.graph g (-(g + E))) = ((LPI (D.graph g E)).2.2, (LPI (D.graph g E)).2.1,
      (LPI (D.graph g E)).1) := by
  have e : D.conj.graph g (-(g + E)) = (-(D.graph g E)).submatrix (Equiv.sumComm s n)
      (Equiv.sumComm s n) := by
    ext (i | i) (j | j) <;> simp [graph, conj] <;> ring
  rw [e, LPI_reindex]
  have hz : zeroIdx (-(D.graph g E)) = zeroIdx (D.graph g E) := by
    have h2 : (-(D.graph g E)).rank = (D.graph g E).rank := by
      have := rank_mul_eq_left_of_isUnit_det (-1 : Matrix (n ⊕ s) (n ⊕ s) ℝ) (D.graph g E)
        ((Matrix.isUnit_iff_isUnit_det _).1 isUnit_one.neg)
      simpa using this
    simp [zeroIdx, h2]
  simp only [LPI, hz, posIdx, neg_neg]
end VIF.Dirac
