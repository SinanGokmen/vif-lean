import VifGeneral.Strong
/-! # One law
Take any family of graphs that depends continuously on something: an energy, a bond, a place, a wave
vector, the speed of light. **A count changes only when a level touches `E`.** The graphs with a level at
`E` are the walls of a house, and the LPI is the name of a room: within a room every graph can be deformed
into every other one without touching a wall, so nothing except the LPI is conserved. -/
set_option linter.unusedSectionVars false
open Matrix Module Set Topology
namespace VIF
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ## A count cannot jump -/

lemma continuous_q : Continuous fun p : Matrix n n ℝ × (n → ℝ) => q p.1 p.2 := by
  unfold q; fun_prop

/-- A level that lies below `E` stays below `E` under every small change of the graph. -/
theorem negIdx_open (k : ℕ) : IsOpen {M : Matrix n n ℝ | k ≤ negIdx M} := by
  rw [isOpen_iff_eventually]
  intro M hM
  obtain ⟨W, hW, hneg⟩ := exists_negIdx M
  have hK : IsCompact (Metric.sphere (0 : n → ℝ) 1 ∩ (W : Set (n → ℝ))) :=
    (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional
  have key : ∀ᶠ N in 𝓝 M, ∀ x ∈ Metric.sphere (0 : n → ℝ) 1 ∩ (W : Set (n → ℝ)), q N x < 0 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (isOpen_lt continuous_q continuous_const).mem_nhds ?_
    refine hneg x hx.2 fun h => ?_
    have := hx.1; simp [h] at this
  filter_upwards [key] with N hN
  refine le_trans hM (hW ▸ le_negIdx N W.subtype fun v hv => ?_)
  have hv' : (v : n → ℝ) ≠ 0 := by simpa using hv
  have hp : 0 < ‖(v : n → ℝ)‖ := norm_pos_iff.2 hv'
  have h1 := hN (‖(v : n → ℝ)‖⁻¹ • (v : n → ℝ))
    ⟨by simp [norm_smul, hp.ne'], W.smul_mem _ v.2⟩
  have h2 : q N (‖(v : n → ℝ)‖⁻¹ • (v : n → ℝ)) = ‖(v : n → ℝ)‖⁻¹ ^ 2 * q N v := by
    simp only [q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  rw [h2] at h1
  exact (mul_neg_iff.1 h1).elim (fun h => h.2) fun h => absurd h.1 (not_lt.2 (sq_nonneg _))

theorem posIdx_open (k : ℕ) : IsOpen {M : Matrix n n ℝ | k ≤ posIdx M} :=
  (negIdx_open k).preimage continuous_neg

lemma counts_sum {M : Matrix n n ℝ} (h : M.IsSymm) :
    negIdx M + zeroIdx M + posIdx M = Fintype.card n := by
  have := LPI_total M h; simpa [LPI, add_assoc] using this

/-- **The law, level by level.** Let `T` be any connected set of graphs. If level number `j` (counted from
below, starting with 0) is above `E` in one graph of the set and below `E` in another one, then there is
a graph in the set in which this level lies exactly at `E`. -/
theorem level_touches {T : Set (Matrix n n ℝ)} (hT : IsPreconnected T) (hs : ∀ M ∈ T, M.IsSymm)
    {A B : Matrix n n ℝ} (hA : A ∈ T) (hB : B ∈ T) {j : ℕ} (h1 : negIdx A + zeroIdx A ≤ j)
    (h2 : j < negIdx B) : ∃ C ∈ T, negIdx C ≤ j ∧ j < negIdx C + zeroIdx C := by
  by_contra hne
  push Not at hne
  have cA := counts_sum (hs A hA)
  have cB := counts_sum (hs B hB)
  have cover : T ⊆ {M | j + 1 ≤ negIdx M} ∪ {M | Fintype.card n - j ≤ posIdx M} := by
    intro M hM
    have c := counts_sum (hs M hM)
    by_cases h : j + 1 ≤ negIdx M
    · exact Or.inl h
    · right
      have := hne M hM (by omega)
      simp only [mem_ofPred_eq]; omega
  obtain ⟨M, hM, h3, h4⟩ := hT _ _ (negIdx_open (j + 1)) (posIdx_open _) cover ⟨B, hB, h2⟩
    ⟨A, hA, by simp only [mem_ofPred_eq]; omega⟩
  have c := counts_sum (hs M hM)
  simp only [mem_ofPred_eq] at h3 h4; omega

/-- **One law: a count changes only when a level touches `E`.** In a connected set of graphs without a
level at `E` all graphs have the same LPI. -/
theorem one_law {T : Set (Matrix n n ℝ)} (hT : IsPreconnected T) (hs : ∀ M ∈ T, M.IsSymm)
    (h0 : ∀ M ∈ T, zeroIdx M = 0) {A B : Matrix n n ℝ} (hA : A ∈ T) (hB : B ∈ T) : LPI A = LPI B := by
  have key : ∀ A ∈ T, ∀ B ∈ T, negIdx B ≤ negIdx A := by
    intro A hA B hB
    by_contra h
    obtain ⟨C, hC, h1, h2⟩ := level_touches hT hs hA hB (j := negIdx A) (by simp [h0 A hA])
      (not_le.1 h)
    rw [h0 C hC] at h2; omega
  have e := le_antisymm (key B hB A hA) (key A hA B hB)
  have cA := counts_sum (hs A hA)
  have cB := counts_sum (hs B hB)
  have zA := h0 A hA
  have zB := h0 B hB
  simp only [LPI, Prod.mk.injEq]
  omega

/-- The same for a family `M k` in which `k` runs over any connected space: energies, bond strengths,
places, wave vectors, speeds of light. -/
theorem one_law_family {K : Type*} [TopologicalSpace K] [PreconnectedSpace K] {M : K → Matrix n n ℝ}
    (hM : Continuous M) (hs : ∀ k, (M k).IsSymm) (h0 : ∀ k, zeroIdx (M k) = 0) (k k' : K) :
    LPI (M k) = LPI (M k') :=
  one_law (isPreconnected_range hM) (by rintro _ ⟨k, rfl⟩; exact hs k)
    (by rintro _ ⟨k, rfl⟩; exact h0 k) ⟨k, rfl⟩ ⟨k', rfl⟩

/-- **Reactions, step by step.** Along a path from `A` to `B` every level that has to change sides passes
through `E` somewhere on the way. -/
theorem path_touches {M : ℝ → Matrix n n ℝ} {a b : ℝ} (hM : ContinuousOn M (uIcc a b))
    (hs : ∀ t ∈ uIcc a b, (M t).IsSymm) {j : ℕ} (h1 : negIdx (M a) + zeroIdx (M a) ≤ j)
    (h2 : j < negIdx (M b)) :
    ∃ t ∈ uIcc a b, negIdx (M t) ≤ j ∧ j < negIdx (M t) + zeroIdx (M t) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := level_touches (isPreconnected_uIcc.image M hM)
    (by rintro _ ⟨t, ht, rfl⟩; exact hs t ht) ⟨a, left_mem_uIcc, rfl⟩ ⟨b, right_mem_uIcc, rfl⟩ h1 h2
  exact ⟨t, ht, h⟩

/-! ## What else is conserved in an alternant molecule -/

section gl
variable {𝕜 : Type} [RCLike 𝕜]

/-- bond matrices without a level at `E` -/
def Clear (n 𝕜 : Type) [Fintype n] [DecidableEq n] [RCLike 𝕜] : Set (Matrix n n 𝕜) := {B | B.det ≠ 0}

lemma clear_mul {A B C D : Matrix n n 𝕜} (h : JoinedIn (Clear n 𝕜) A B) (h' : JoinedIn (Clear n 𝕜) C D) :
    JoinedIn (Clear n 𝕜) (A * C) (B * D) := by
  refine (h.mul h').mono ?_
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  change (X * Y).det ≠ 0
  rw [det_mul]; exact mul_ne_zero hX hY

lemma clear_transvection {i j : n} (h : i ≠ j) (c : 𝕜) :
    JoinedIn (Clear n 𝕜) (transvection i j c) 1 := by
  refine (JoinedIn.ofLine (f := fun t : ℝ => transvection i j ((t : 𝕜) * c)) ?_ ?_ ?_ ?_).symm
  · unfold transvection
    refine Continuous.continuousOn (continuous_const.add ?_)
    refine continuous_matrix fun a b => ?_
    simp only [single_apply]
    split_ifs <;> fun_prop
  · simp
  · simp
  · rintro _ ⟨t, -, rfl⟩
    simp [Clear, det_transvection_of_ne _ _ h]

lemma diag2_factor {i j : n} (h : i ≠ j) {c : 𝕜} (hc : c ≠ 0) :
    diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) =
      transvection i j c * transvection j i (-c⁻¹) * transvection i j c *
        (transvection i j (-1) * transvection j i 1 * transvection i j (-1)) := by
  have p1 (a b : 𝕜) : single i j a * single i j b = 0 := by simp [h.symm]
  have p2 (a b : 𝕜) : single j i a * single j i b = 0 := by simp [h]
  have p3 (a b : 𝕜) : single i j a * single j i b = single i i (a * b) := by simp
  have p4 (a b : 𝕜) : single j i a * single i j b = single j j (a * b) := by simp
  have p5 (a b : 𝕜) : single i i a * single i j b = single i j (a * b) := by simp
  have p6 (a b : 𝕜) : single i i a * single j i b = 0 := by simp [h]
  have p7 (a b : 𝕜) : single j j a * single i j b = 0 := by simp [h.symm]
  have p8 (a b : 𝕜) : single j j a * single j i b = single j i (a * b) := by simp
  have p9 (a b : 𝕜) : single i j a * single i i b = 0 := by simp [h.symm]
  have q1 (a b : 𝕜) : single i j a * single j j b = single i j (a * b) := by simp
  have q2 (a b : 𝕜) : single j i a * single i i b = single j i (a * b) := by simp
  have q3 (a b : 𝕜) : single j i a * single j j b = 0 := by simp [h]
  have q4 (a b : 𝕜) : single i i a * single i i b = single i i (a * b) := by simp
  have q5 (a b : 𝕜) : single j j a * single j j b = single j j (a * b) := by simp
  have q6 (a b : 𝕜) : single i i a * single j j b = 0 := by simp [h]
  have q7 (a b : 𝕜) : single j j a * single i i b = 0 := by simp [h.symm]
  have w (a : 𝕜) (ha : a ≠ 0) : transvection i j a * transvection j i (-a⁻¹) * transvection i j a =
      1 + single i j a + single j i (-a⁻¹) + single i i (-1) + single j j (-1) := by
    simp only [transvection, add_mul, mul_add, one_mul, mul_one, p1, p3, p4, p5]
    have e1 : a * -a⁻¹ = -1 := by field_simp
    have e2 : -a⁻¹ * a = -1 := by field_simp
    have e3 : single i j (-1 * a) = -single i j a := by rw [neg_one_mul, single_neg]
    rw [e1, e2, e3]; abel
  have w1 := w (-1) (by simp)
  rw [show -(-1 : 𝕜)⁻¹ = 1 by norm_num] at w1
  rw [w c hc, w1]
  simp only [add_mul, mul_add, one_mul, mul_one, p1, p2, p3, p4, p5, p6, p7, p8, p9, q1, q2, q3, q4,
    q5, q6, q7]
  ext k l
  simp only [diagonal_apply, Matrix.add_apply, single_apply, one_apply, Matrix.zero_apply]
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne l k with rfl | hl
    · simp [h.symm]
    · rcases eq_or_ne l j with rfl | hlj
      · simp [h, h.symm]
      · simp [h.symm, hl.symm, hlj.symm]
  · rcases eq_or_ne k j with rfl | hkj
    · rcases eq_or_ne l k with rfl | hl
      · simp [h, h.symm]
      · rcases eq_or_ne l i with rfl | hli
        · simp [h, h.symm]
        · simp [h, hl.symm, hli.symm]
    · simp [hki, hkj, hki.symm, hkj.symm]

lemma clear_diag2 {i j : n} (h : i ≠ j) {c : 𝕜} (hc : c ≠ 0) : JoinedIn (Clear n 𝕜)
    (diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1)) 1 := by
  rw [diag2_factor h hc]
  have t := fun a : 𝕜 => clear_transvection h a
  have t' := fun a : 𝕜 => clear_transvection h.symm a
  have := clear_mul (clear_mul (clear_mul (t c) (t' (-c⁻¹))) (t c))
    (clear_mul (clear_mul (t (-1)) (t' 1)) (t (-1)))
  simpa using this

/-- Every bond matrix with determinant 1 can be built from additions of one orbital to another, and each
of them can be undone little by little. -/
lemma clear_sl (M : Matrix n n 𝕜) (h : M.det = 1) : JoinedIn (Clear n 𝕜) M 1 := by
  rcases subsingleton_or_nontrivial n with hn | hn
  · have : M = 1 := by
      rcases isEmpty_or_nonempty n with he | ⟨⟨i⟩⟩
      · exact Subsingleton.elim _ _
      · ext a b
        rw [Subsingleton.elim a i, Subsingleton.elim b i, one_apply_eq]
        rw [← det_eq_elem_of_subsingleton M i, h]
    rw [this]; exact JoinedIn.refl (by simp [Clear])
  · exact SpecialLinearGroup.diagonal_transvection_induction'
      (fun M => JoinedIn (Clear n 𝕜) M.1 1) ⟨M, h⟩
      (fun i j hij c hc => clear_diag2 hij hc) (fun i j hij a => clear_transvection hij a)
      (fun A B hA hB => by simpa using clear_mul hA hB)
end gl

/-- **The two rooms of alternant molecules.** In an alternant molecule (`n` starred and `n` unstarred
atoms, real bonds) without nonbonding orbitals the LPI is always `(n, 0, n)`. One more thing is conserved,
a sign: two such molecules can be deformed into each other without touching `E` if and only if the
determinants of their bond matrices have the same sign. -/
theorem alternant_rooms {A B : Matrix n n ℝ} :
    JoinedIn (Clear n ℝ) A B ↔ 0 < A.det * B.det := by
  constructor
  · rintro ⟨γ, hγ⟩
    by_contra hne
    have hc : Continuous fun t => (γ t).det := γ.continuous.matrix_det
    have h0 := hγ 0; have h1 := hγ 1
    simp only [Path.source, Path.target] at h0 h1
    have h0' : A.det ≠ 0 := h0
    have h1' : B.det ≠ 0 := h1
    have hneg : A.det * B.det < 0 := lt_of_le_of_ne (not_lt.1 hne) (mul_ne_zero h0' h1')
    have hr := (isPreconnected_range hc).ordConnected
    have : (0 : ℝ) ∈ range fun t => (γ t).det := by
      have a : A.det ∈ range fun t => (γ t).det := ⟨0, by simp⟩
      have b : B.det ∈ range fun t => (γ t).det := ⟨1, by simp⟩
      rcases mul_neg_iff.1 hneg with ⟨x, y⟩ | ⟨x, y⟩
      · exact hr.out b a ⟨y.le, x.le⟩
      · exact hr.out a b ⟨x.le, y.le⟩
    obtain ⟨t, ht⟩ := this
    exact hγ t ht
  · intro h
    have hA : A.det ≠ 0 := left_ne_zero_of_mul h.ne'
    have hB : B.det ≠ 0 := right_ne_zero_of_mul h.ne'
    rcases isEmpty_or_nonempty n with he | ⟨⟨i⟩⟩
    · rw [Subsingleton.elim A B]; exact JoinedIn.refl hB
    set δ := A.det / B.det with hδ
    have hpos : 0 < δ := by
      rw [hδ]; exact div_pos_iff.2 ((mul_pos_iff.1 h).imp id id)
    set D : ℝ → Matrix n n ℝ := fun t => diagonal (Function.update 1 i t) with hD
    have hDd : ∀ t, (D t).det = t := fun t => by
      rw [hD, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
    have hDj : JoinedIn (Clear n ℝ) (D δ) 1 := by
      refine (JoinedIn.ofLine (f := fun t : ℝ => D (1 + t * (δ - 1))) ?_ ?_ ?_ ?_).symm
      · refine Continuous.continuousOn ?_
        refine continuous_matrix fun a b => ?_
        simp only [hD, diagonal_apply, Function.update_apply]
        split_ifs <;> fun_prop
      · simp [hD]
      · simp [hD]
      · rintro _ ⟨t, ht, rfl⟩
        change (D _).det ≠ 0
        rw [hDd]
        have h1 : 0 ≤ t := ht.1
        have h2 : t ≤ 1 := ht.2
        have : 0 < (1 - t) + t * δ := by
          rcases h1.eq_or_lt with h | h
          · simp [← h]
          · have := mul_pos h hpos; linarith
        intro h; linarith
    set S := (D δ)⁻¹ * A * B⁻¹ with hS
    have hDu : IsUnit (D δ).det := by rw [hDd]; exact hpos.ne'.isUnit
    have hSd : S.det = 1 := by
      rw [hS, det_mul, det_mul, det_nonsing_inv, det_nonsing_inv, hDd, hδ]
      simp only [Ring.inverse_eq_inv']
      field_simp
    have e : A = D δ * S * B := by
      rw [hS, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hB.isUnit,
        Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hDu, Matrix.one_mul]
    have := clear_mul (clear_mul hDj (clear_sl S hSd)) (JoinedIn.refl (F := Clear n ℝ) hB)
    rw [← e] at this
    simpa using this

/-- **A magnetic field or spin-orbit coupling opens the door.** As soon as lines may carry phases there is
only one room: any two alternant molecules without nonbonding orbitals can be deformed into each other
without touching `E`. -/
theorem one_room_with_phases {A B : Matrix n n ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    JoinedIn (Clear n ℂ) A B := by
  have key : ∀ A : Matrix n n ℂ, A.det ≠ 0 → JoinedIn (Clear n ℂ) A 1 := by
    intro A hA
    refine diagonal_transvection_induction_of_det_ne_zero (fun M => JoinedIn (Clear n ℂ) M 1) A hA
      (fun D hD => ?_)
      (fun t => clear_transvection t.hij t.c) (fun X Y _ _ hX hY => by simpa using clear_mul hX hY)
    have hi : ∀ i, D i ≠ 0 := by
      rw [det_diagonal] at hD
      exact fun i => (Finset.prod_ne_zero_iff.1 hD) i (Finset.mem_univ i)
    have hp := isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ)
    have hj : JoinedIn (univ.pi fun _ : n => ({0}ᶜ : Set ℂ)) D 1 :=
      JoinedIn.pi fun i => hp.joinedIn _ (hi i) _ one_ne_zero
    have := hj.map (f := diagonal) (Continuous.continuousOn (by fun_prop))
    rw [show diagonal (1 : n → ℂ) = 1 from diagonal_one] at this
    refine this.mono ?_
    rintro _ ⟨d, hd, rfl⟩
    change (diagonal d).det ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd i (mem_univ i)
  exact (key A hA).trans (key B hB).symm

/-! ## The LPI is the name of the room -/

/-- graphs without a level at `E` -/
def House (n : Type) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ) := {M | M.IsSymm ∧ zeroIdx M = 0}

lemma house_congr {M : Matrix n n ℝ} (hM : M ∈ House n) {C : Matrix n n ℝ} (h : C.det ≠ 0) :
    Cᵀ * M * C ∈ House n := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hM.1.eq, Matrix.mul_assoc]
  · rw [zeroIdx_congr M C ((isUnit_iff_isUnit_det C).2 h.isUnit), hM.2]

/-- **Drawing is deforming.** Whatever is done to a graph with the two moves (or with any other change of
orbitals) can be done little by little, without a level ever touching `E`. -/
theorem drawing_is_deforming {M : Matrix n n ℝ} (hM : M ∈ House n) {C : Matrix n n ℝ}
    (h : C.det ≠ 0) : JoinedIn (House n) (Cᵀ * M * C) M := by
  have pos : ∀ C : Matrix n n ℝ, 0 < C.det → JoinedIn (House n) (Cᵀ * M * C) M := by
    intro C hC
    have hj : JoinedIn (Clear n ℝ) C 1 := alternant_rooms.2 (by simpa using hC)
    have := hj.map (f := fun C : Matrix n n ℝ => Cᵀ * M * C) (Continuous.continuousOn (by fun_prop))
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at this
    refine this.mono ?_
    rintro _ ⟨X, hX, rfl⟩
    exact house_congr hM hX
  rcases h.lt_or_gt with hneg | hp
  · -- a mirror that leaves the graph as it is
    obtain ⟨U, d, hU, hd⟩ := exists_orth_diag M hM.1
    have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
    rcases isEmpty_or_nonempty n with he | ⟨⟨i⟩⟩
    · simp at hneg; linarith
    set R : Matrix n n ℝ := diagonal (Function.update 1 i (-1)) with hR
    have hRR : R * diagonal d * R = diagonal d := by
      rw [hR, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext k
      by_cases hk : k = i <;> simp [hk]
    have hRd : R.det = -1 := by
      rw [hR, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
    have hRt : Rᵀ = R := by rw [hR, diagonal_transpose]
    have hM' : M = U * diagonal d * Uᵀ := by
      rw [← hd]
      calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    set Q := U * R * Uᵀ with hQ
    have hQM : Qᵀ * M * Q = M := by
      calc Qᵀ * M * Q = U * (R * (Uᵀ * M * U) * R) * Uᵀ := by
            rw [hQ]; simp only [transpose_mul, transpose_transpose, hRt, Matrix.mul_assoc]
        _ = M := by rw [hd, hRR, ← hM']
    have hQd : Q.det = -1 := by
      have : (U * Uᵀ).det = 1 := by rw [hU', det_one]
      rw [det_mul] at this
      rw [hQ, det_mul, det_mul, hRd]; linear_combination -this
    have e : Cᵀ * M * C = (Q * C)ᵀ * M * (Q * C) := by
      calc Cᵀ * M * C = Cᵀ * (Qᵀ * M * Q) * C := by rw [hQM]
        _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]
    rw [e]
    exact pos _ (by rw [det_mul, hQd]; linarith)
  · exact pos C hp

lemma house_diag {d d' : n → ℝ} (h : ∀ i, 0 < d i * d' i) :
    JoinedIn (House n) (diagonal d) (diagonal d') := by
  refine JoinedIn.ofLine (f := fun t : ℝ => diagonal fun i => (1 - t) * d i + t * d' i) ?_ ?_ ?_ ?_
  · exact Continuous.continuousOn (by fun_prop)
  · simp
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨by unfold Matrix.IsSymm; rw [diagonal_transpose], ?_⟩
    rw [zeroIdx_diagonal, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨i, hi⟩ => ?_⟩
    have h1 : 0 ≤ t := ht.1
    have h2 : t ≤ 1 := ht.2
    rcases mul_pos_iff.1 (h i) with ⟨a, b⟩ | ⟨a, b⟩
    · rcases h1.eq_or_lt with h0 | h0
      · subst h0; simp at hi; linarith
      · have := mul_pos h0 b; have := mul_nonneg (sub_nonneg.2 h2) a.le; linarith
    · rcases h1.eq_or_lt with h0 | h0
      · subst h0; simp at hi; linarith
      · have := mul_neg_of_pos_of_neg h0 b
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h2) a.le; linarith

/-- **The LPI is the name of the room.** Two graphs without a level at `E` can be deformed into each other
without a level touching `E` if and only if they have the same LPI. Nothing else is conserved: there can
be no further rule of this kind. -/
theorem same_room {A B : Matrix n n ℝ} (hA : A ∈ House n) (hB : B ∈ House n) :
    JoinedIn (House n) A B ↔ LPI A = LPI B := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact one_law (isPreconnected_range γ.continuous) (by rintro _ ⟨t, rfl⟩; exact (hγ t).1)
      (by rintro _ ⟨t, rfl⟩; exact (hγ t).2) ⟨0, γ.source⟩ ⟨1, γ.target⟩
  · intro h
    obtain ⟨U, a, hU, ha⟩ := exists_orth_diag A hA.1
    obtain ⟨V, b, hV, hb⟩ := exists_orth_diag B hB.1
    have uU := isUnit_of_orth hU
    have uV := isUnit_of_orth hV
    have jA := drawing_is_deforming hA ((isUnit_iff_isUnit_det U).1 uU).ne_zero
    have jB := drawing_is_deforming hB ((isUnit_iff_isUnit_det V).1 uV).ne_zero
    rw [ha] at jA; rw [hb] at jB
    have na : ∀ i, a i ≠ 0 := by
      have := jA.source_mem.2
      rw [zeroIdx_diagonal, Fintype.card_eq_zero_iff] at this
      exact fun i hi => this.false ⟨i, hi⟩
    have nb : ∀ i, b i ≠ 0 := by
      have := jB.source_mem.2
      rw [zeroIdx_diagonal, Fintype.card_eq_zero_iff] at this
      exact fun i hi => this.false ⟨i, hi⟩
    have hc : Fintype.card {i // a i < 0} = Fintype.card {i // b i < 0} := by
      rw [← negIdx_diagonal, ← negIdx_diagonal, ← ha, ← hb, negIdx_congr A U uU, negIdx_congr B V uV]
      exact congrArg Prod.fst h
    set σ : Equiv.Perm n := (Fintype.equivOfCardEq hc).extendSubtype with hσ
    have hs : ∀ i, 0 < a i * b (σ i) := by
      intro i
      by_cases hi : a i < 0
      · have : b (σ i) < 0 := (Fintype.equivOfCardEq hc).extendSubtype_mem i hi
        exact mul_pos_of_neg_of_neg hi this
      · have h1 : ¬ b (σ i) < 0 := (Fintype.equivOfCardEq hc).extendSubtype_not_mem i hi
        exact mul_pos (lt_of_le_of_ne (not_lt.1 hi) (na i).symm)
          (lt_of_le_of_ne (not_lt.1 h1) (nb _).symm)
    set P : Matrix n n ℝ := (1 : Matrix n n ℝ).submatrix id σ with hP
    have hPb : Pᵀ * diagonal b * P = diagonal fun i => b (σ i) := by
      ext i j
      simp only [hP, Matrix.mul_apply, transpose_apply, submatrix_apply, id, one_apply, diagonal_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, σ.injective.eq_iff]
    have hPd : P.det ≠ 0 := by
      have : Pᵀ * P = 1 := by
        ext i j
        simp only [hP, Matrix.mul_apply, transpose_apply, submatrix_apply, id, one_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij, σ.injective.eq_iff]
      intro h0
      have := congrArg det this
      rw [det_mul, h0] at this; simp at this
    have jP := drawing_is_deforming jB.source_mem hPd
    rw [hPb] at jP
    exact jA.symm.trans ((house_diag hs).trans (jP.trans jB))

/-- **Symmetry gives more rooms.** If the molecule keeps a symmetry, its graph falls apart into one graph
per symmetry species, and the name of the room is the list of the LPIs. A reaction that keeps the symmetry
is possible without touching `E` if and only if every species keeps its own count. -/
theorem same_room_species {ι : Type} {m : ι → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A B : ∀ i, Matrix (m i) (m i) ℝ} (hA : ∀ i, A i ∈ House (m i)) (hB : ∀ i, B i ∈ House (m i)) :
    JoinedIn (univ.pi fun i => House (m i)) A B ↔ ∀ i, LPI (A i) = LPI (B i) := by
  constructor
  · intro h i
    refine (same_room (hA i) (hB i)).1 ?_
    refine (h.map (f := fun M => M i) (continuous_apply i).continuousOn).mono ?_
    rintro _ ⟨M, hM, rfl⟩
    exact hM i (mem_univ i)
  · exact fun h => JoinedIn.pi fun i => (same_room (hA i) (hB i)).2 (h i)
end VIF
