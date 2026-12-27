import VifGeneral.Rooms
/-! # Graphs whose loops and lines depend on the energy
Hidden orbitals, a surface under a molecule, the shadows of the Dirac equation and the atoms of a crystal
all lead to a graph `M E` whose loops and lines change with the energy `E`. Such a graph is no longer
`H - E * S`. What remains is that every loop falls when the energy rises: `q (M E') x < q (M E) x` for
`E < E'` (the lost amount is the norm of the wave). This alone is enough: **the count at `E` is still the
number of levels below `E`**, and each level is counted as often as it is degenerate.

The counting rule itself is the algorithm of Wittrick and Williams (1971); what is new is the proof, which
uses nothing but the one law of `Rooms`. -/
set_option linter.unusedSectionVars false
open Matrix Module Set Topology Filter
namespace VIF
variable {n : Type} [Fintype n] [DecidableEq n]

/-- If one graph lies strictly below another one, then everything at or below `E` in the upper graph is
below `E` in the lower graph. -/
theorem falls_past {M M' : Matrix n n ℝ} (hs : M.IsSymm) (h : ∀ x, x ≠ 0 → q M' x < q M x) :
    negIdx M + zeroIdx M ≤ negIdx M' := by
  obtain ⟨U, d, hU, hd⟩ := exists_orth_diag M hs
  have hu := isUnit_of_orth hU
  have e1 : negIdx M = Fintype.card {i // d i < 0} := by
    rw [← negIdx_congr M U hu, hd, negIdx_diagonal]
  have e2 : zeroIdx M = Fintype.card {i // d i = 0} := by
    rw [← zeroIdx_congr M U hu, hd, zeroIdx_diagonal]
  have e3 : Fintype.card {i // d i ≤ 0} = negIdx M + zeroIdx M := by
    rw [e1, e2]
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (d i) 0 with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.ne', not_le.2 h, not_lt.2 h.le]
  have key := le_negIdx M' (U.mulVecLin.comp (ext0 fun i => d i ≤ 0)) (by
    intro v hv
    have hx : U *ᵥ ext0 (fun i => d i ≤ 0) v ≠ 0 := by
      intro h0
      have h1 : Uᵀ *ᵥ (U *ᵥ ext0 (fun i => d i ≤ 0) v) = ext0 (fun i => d i ≤ 0) v := by
        rw [mulVec_mulVec, hU, one_mulVec]
      rw [h0, mulVec_zero] at h1
      exact hv (ext0_inj _ (by rw [← h1, map_zero]))
    refine lt_of_lt_of_le (h _ hx) ?_
    change q M (U *ᵥ ext0 (fun i => d i ≤ 0) v) ≤ 0
    rw [← q_congr, hd, q_diagonal]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : d i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
    · simp [ext0, hi])
  rw [finrank_fintype_fun_eq_card, e3] at key
  exact key

/-- just below a level: the level is not yet counted -/
lemma count_before {M : ℝ → Matrix n n ℝ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hc : ContinuousOn M s)
    (hs : ∀ E ∈ s, (M E).IsSymm)
    (hf : ∀ E ∈ s, ∀ E' ∈ s, E < E' → ∀ x, x ≠ 0 → q (M E') x < q (M E) x) :
    ∀ᶠ E in 𝓝[s] t, E < t → negIdx (M E) = negIdx (M t) ∧ zeroIdx (M E) = 0 := by
  have h1 : ∀ᶠ E in 𝓝[s] t, negIdx (M t) ≤ negIdx (M E) :=
    (hc t ht).eventually ((negIdx_open (negIdx (M t))).mem_nhds (le_refl (negIdx (M t))))
  filter_upwards [h1, self_mem_nhdsWithin] with E h2 hE hlt
  have h3 := falls_past (hs E hE) (hf E hE t ht hlt)
  omega

/-- just above a level: the level is counted, as often as it is degenerate -/
lemma count_after {M : ℝ → Matrix n n ℝ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hc : ContinuousOn M s)
    (hs : ∀ E ∈ s, (M E).IsSymm)
    (hf : ∀ E ∈ s, ∀ E' ∈ s, E < E' → ∀ x, x ≠ 0 → q (M E') x < q (M E) x) :
    ∀ᶠ E in 𝓝[s] t, t < E → negIdx (M E) = negIdx (M t) + zeroIdx (M t) ∧ zeroIdx (M E) = 0 := by
  have h1 : ∀ᶠ E in 𝓝[s] t, posIdx (M t) ≤ posIdx (M E) :=
    (hc t ht).eventually ((posIdx_open (posIdx (M t))).mem_nhds (le_refl (posIdx (M t))))
  filter_upwards [h1, self_mem_nhdsWithin] with E h2 hE hlt
  have h3 := falls_past (hs t ht) (hf t ht E hE hlt)
  have c1 := counts_sum (hs t ht)
  have c2 := counts_sum (hs E hE)
  omega

lemma near {P : ℝ → Prop} {s : Set ℝ} {t : ℝ} (h : ∀ᶠ E in 𝓝[s] t, P E) :
    ∃ r > 0, ∀ E ∈ s, |E - t| < r → P E := by
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 h
  exact ⟨r, hr, fun E hE hd => h1 ⟨by rwa [Metric.mem_ball, Real.dist_eq], hE⟩⟩

/-- Levels never pile up: between `a` and `b` there are finitely many. -/
theorem levels_finite {M : ℝ → Matrix n n ℝ} {a b : ℝ} (hc : ContinuousOn M (Icc a b))
    (hs : ∀ E ∈ Icc a b, (M E).IsSymm)
    (hf : ∀ E ∈ Icc a b, ∀ E' ∈ Icc a b, E < E' → ∀ x, x ≠ 0 → q (M E') x < q (M E) x) :
    {E ∈ Icc a b | zeroIdx (M E) ≠ 0}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (sep_subset _ _)
  rw [accPt_iff_frequently] at hacc
  have h1 := eventually_nhdsWithin_iff.1 (count_before ht hc hs hf)
  have h2 := eventually_nhdsWithin_iff.1 (count_after ht hc hs hf)
  obtain ⟨E, ⟨hne, hE, hz⟩, h3, h4⟩ := (hacc.and_eventually (h1.and h2)).exists
  rcases lt_or_gt_of_ne hne with h | h
  · exact hz (h3 hE h).2
  · exact hz (h4 hE h).2

/-- **The count of a graph that depends on the energy counts its levels.** From `a` to `b` the count
rises by the number of levels with `a ≤ E < b`, each taken as often as it is degenerate. -/
theorem count_is_levels {M : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn M (Icc a b)) (hs : ∀ E ∈ Icc a b, (M E).IsSymm)
    (hf : ∀ E ∈ Icc a b, ∀ E' ∈ Icc a b, E < E' → ∀ x, x ≠ 0 → q (M E') x < q (M E) x) :
    negIdx (M b) = negIdx (M a) + ∑ᶠ E ∈ Ico a b, zeroIdx (M E) := by
  have hfin := levels_finite hc hs hf
  have fin : ∀ u v, a ≤ u → v ≤ b →
      (Ico u v ∩ Function.support fun E => zeroIdx (M E)).Finite := fun u v hu hv =>
    hfin.subset fun E hE => ⟨⟨hu.trans hE.1.1, hE.1.2.le.trans hv⟩, hE.2⟩
  have split : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∑ᶠ E ∈ Ico a v, zeroIdx (M E) =
      ∑ᶠ E ∈ Ico a u, zeroIdx (M E) + ∑ᶠ E ∈ Ico u v, zeroIdx (M E) := by
    intro u v hu huv hv
    rw [← Ico_union_Ico_eq_Ico hu huv]
    exact finsum_mem_union' (Ico_disjoint_Ico_same) (fin a u le_rfl (huv.trans hv)) (fin u v hu hv)
  set D : ℝ → ℤ := fun t => (negIdx (M t) : ℤ) - (∑ᶠ E ∈ Ico a t, zeroIdx (M E) : ℕ) with hD
  have loc : ContinuousOn D (Icc a b) := by
    intro t ht
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun _ => D t) continuousWithinAt_const ?_ rfl
    -- all graphs between `t` and `u` are free of levels when `u` is close enough to `t`
    obtain ⟨r, hr, h1⟩ := near (count_before ht hc hs hf)
    obtain ⟨r', hr', h2⟩ := near (count_after ht hc hs hf)
    refine Metric.mem_nhdsWithin_iff.2 ⟨min r r', lt_min hr hr', fun u ⟨hu, huI⟩ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hu
    change D u = D t
    rcases lt_trichotomy u t with h | rfl | h
    · have h3 := (h1 u huI (hu.trans_le (min_le_left _ _)) h).1
      have h4 : ∑ᶠ E ∈ Ico u t, zeroIdx (M E) = 0 := by
        refine finsum_mem_eq_zero_of_forall_eq_zero fun E hE => ?_
        refine (h1 E ⟨huI.1.trans hE.1, hE.2.le.trans ht.2⟩ ?_ hE.2).2
        refine lt_of_le_of_lt ?_ (hu.trans_le (min_le_left r r'))
        rw [abs_of_neg (sub_neg.2 hE.2), abs_of_neg (sub_neg.2 h)]
        linarith [hE.1]
      have h5 := split u t huI.1 h.le ht.2
      simp only [hD]
      rw [h5, h4, h3]; simp
    · rfl
    · have h3 := (h2 u huI (hu.trans_le (min_le_right _ _)) h).1
      have h4 : ∑ᶠ E ∈ Ico t u, zeroIdx (M E) = zeroIdx (M t) := by
        rw [← finsum_mem_singleton (f := fun E => zeroIdx (M E)) (a := t)]
        refine finsum_mem_inter_support_eq _ _ _ ?_
        ext E
        simp only [mem_inter_iff, mem_Ico, mem_singleton_iff, Function.mem_support]
        refine ⟨fun ⟨hE, hz⟩ => ⟨?_, hz⟩, fun ⟨hE, hz⟩ => ⟨by rw [hE]; exact ⟨le_rfl, h⟩, hz⟩⟩
        by_contra hne
        have hlt : t < E := lt_of_le_of_ne hE.1 (Ne.symm hne)
        refine hz (h2 E ⟨ht.1.trans hE.1, hE.2.le.trans huI.2⟩ ?_ hlt).2
        refine lt_of_le_of_lt ?_ (hu.trans_le (min_le_right r r'))
        rw [abs_of_pos (sub_pos.2 hlt), abs_of_pos (sub_pos.2 h)]
        linarith [hE.2]
      have h5 := split t u ht.1 h.le huI.2
      simp only [hD]
      rw [h5, h4, h3]; push_cast; ring
  have key := isPreconnected_Icc.constant loc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  simp only [hD, Ico_self, finsum_mem_empty] at key
  omega

/-- **Two descriptions of one system.** If two graphs, however different their dots and lines, have the
same levels between `a` and `b` and the same count at `a`, they have the same count at `b`. -/
theorem same_levels_same_count {m : Type} [Fintype m] [DecidableEq m] {M : ℝ → Matrix n n ℝ}
    {N : ℝ → Matrix m m ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn M (Icc a b)) (hs : ∀ E ∈ Icc a b, (M E).IsSymm)
    (hf : ∀ E ∈ Icc a b, ∀ E' ∈ Icc a b, E < E' → ∀ x, x ≠ 0 → q (M E') x < q (M E) x)
    (hc' : ContinuousOn N (Icc a b)) (hs' : ∀ E ∈ Icc a b, (N E).IsSymm)
    (hf' : ∀ E ∈ Icc a b, ∀ E' ∈ Icc a b, E < E' → ∀ x, x ≠ 0 → q (N E') x < q (N E) x)
    (h0 : negIdx (M a) = negIdx (N a)) (h : ∀ E ∈ Ico a b, zeroIdx (M E) = zeroIdx (N E)) :
    negIdx (M b) = negIdx (N b) := by
  rw [count_is_levels hab hc hs hf, count_is_levels hab hc' hs' hf', h0]
  congr 1
  exact finsum_mem_congr rfl h

/-- The graph `H - E * S` of the earlier chapters is the special case in which nothing is hidden. -/
theorem plain_graph_falls (H S : Matrix n n ℝ) (hS : ∀ x, x ≠ 0 → 0 < q S x) {E E' : ℝ} (h : E < E')
    (x : n → ℝ) (hx : x ≠ 0) : q (H - E' • S) x < q (H - E • S) x := by
  have e : ∀ e : ℝ, q (H - e • S) x = q H x - e * q S x := by
    intro e; simp only [q, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e, e]
  nlinarith [hS x hx]
end VIF
