import VifGeneral.SpinOrbit
import VifGeneral.Competition
import VifGeneral.Strong
/-! Theory of twisted rings. A twist changes the direction (sign, phase, quaternion) of lines but not
their lengths: spin-orbit coupling, a magnetic field, a Möbius turn. If deleting `f` vertices leaves
no ring, a twist of any strength moves at most `f` electron pairs across any energy. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF

section delete
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Deleting the vertices `m` loses at most `card m` levels from below. -/
theorem negIdx_delete (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    negIdx (fromBlocks A B Bᵀ D) ≤ negIdx A + Fintype.card m := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx (fromBlocks A B Bᵀ D)
  let π : W →ₗ[ℝ] (m → ℝ) := (LinearMap.funLeft ℝ ℝ Sum.inr).comp W.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  have h2 : finrank ℝ (LinearMap.range π) ≤ Fintype.card m := by
    simpa using Submodule.finrank_le (LinearMap.range π)
  have h3 : finrank ℝ (LinearMap.ker π) ≤ negIdx A := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker π)]
    refine le_negIdx A ((LinearMap.funLeft ℝ ℝ Sum.inl).comp
      ((LinearMap.ker π).map W.subtype).subtype) ?_
    rintro ⟨_, w, hw, rfl⟩ hv
    have hz : ∀ k, (w.1 : n ⊕ m → ℝ) (Sum.inr k) = 0 := fun k => congrFun hw k
    have := hneg w.1 w.2 (by intro h; apply hv; apply Subtype.ext; exact h)
    have e : (w.1 : n ⊕ m → ℝ) = Sum.elim (fun i => w.1 (Sum.inl i)) 0 := by
      ext (i | k)
      · rfl
      · exact hz k
    rw [e] at this
    change q A (fun i => w.1 (Sum.inl i)) < 0
    have hB : (B *ᵥ fun _ => (0:ℝ)) = 0 := mulVec_zero B
    simpa [q, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def, hB] using this
  rw [← hW]; omega

lemma delete_ge (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    negIdx A ≤ negIdx (fromBlocks A B Bᵀ D) := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx A
  rw [← hW]
  refine le_negIdx _ (inD.comp W.subtype) fun v hv => ?_
  have := hneg v v.2 (by simpa using hv)
  simpa [q, inD, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using this

end delete

section bound
variable {n : Type} [Fintype n] [DecidableEq n] {K f : ℕ}

/-- `e` lists the vertices as a remaining part `Fin K` and a cut `Fin f`; `ForestAfterCut` says that
the remaining part contains no ring (each vertex has at most one smaller neighbour `p j`). -/
def ForestAfterCut (M : Matrix n n ℍ[ℝ]) (e : Fin K ⊕ Fin f ≃ n) (p : Fin K → Fin K) : Prop :=
  ∀ i j, i < j → M (e (Sum.inl i)) (e (Sum.inl j)) ≠ 0 → i = p j

/-- Same loops and same line lengths outside the cut. Lines touching the cut are unrestricted. -/
def SameLengths (M M' : Matrix n n ℍ[ℝ]) (e : Fin K ⊕ Fin f ≃ n) : Prop :=
  lengths (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) =
    lengths (M'.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))

lemma neg_sandwich (M : Matrix n n ℍ[ℝ]) (hM : M.IsHermitian) (e : Fin K ⊕ Fin f ≃ n)
    (p : Fin K → Fin K) (hp : ForestAfterCut M e p) :
    4 * negIdx (lengths (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) ≤ negIdx (emb M) ∧
    negIdx (emb M) ≤ 4 * negIdx (lengths (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) + 4 * f := by
  set A := M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) with hA
  set B : Matrix (Fin K) (Fin f) ℍ[ℝ] := M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) with hB
  set D : Matrix (Fin f) (Fin f) ℍ[ℝ] := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) with hD
  have hs : M.submatrix e e = fromBlocks A B Bᴴ D := by
    ext1 (x | x) (y | y)
    · rfl
    · rfl
    · exact (herm_app hM _ _).symm
    · rfl
  have hAh : A.IsHermitian := by ext1 x y; exact herm_app hM _ _
  have hr : (emb (fromBlocks A B Bᴴ D)).submatrix (Equiv.sumProdDistrib (Fin K) (Fin f) (Fin 4)).symm
      (Equiv.sumProdDistrib (Fin K) (Fin f) (Fin 4)).symm
        = fromBlocks (emb A) (emb B) (emb B)ᵀ (emb D) := by
    rw [← emb_star]; ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> rfl
  have h1 : negIdx (emb M) = negIdx (fromBlocks (emb A) (emb B) (emb B)ᵀ (emb D)) := by
    have := congrArg Prod.fst (LPI_emb_reindex M e)
    simp only [LPI] at this
    rw [← this, hs, ← hr, negIdx_reindex]
  have h2 : negIdx (emb A) = 4 * negIdx (lengths A) := by
    have := congrArg Prod.fst (forest_spin_orbit A hAh p fun i j hij h => hp i j hij h)
    simpa [LPI] using this
  have h3 := negIdx_delete (emb A) (emb B) (emb D)
  have h4 := delete_ge (emb A) (emb B) (emb D)
  simp only [Fintype.card_prod, Fintype.card_fin] at h3
  rw [h1, ← h2]; omega

lemma lengths_neg {k : Type} [Fintype k] [DecidableEq k] (M M' : Matrix k k ℍ[ℝ])
    (h : lengths M = lengths M') : lengths (-M) = lengths (-M') := by
  ext i j
  have := congrFun (congrFun h i) j
  by_cases hij : i = j
  · subst hij; simpa [lengths] using this
  · simpa [lengths, hij] using this

lemma emb_neg {k : Type} [Fintype k] [DecidableEq k] (M : Matrix k k ℍ[ℝ]) :
    emb (-M) = -emb M := by
  rw [← zero_sub, emb_sub, emb_zero, zero_sub]

lemma RedH.counts {M : Matrix n n ℍ[ℝ]} {t : ℕ × ℕ × ℕ} (hM : M.IsHermitian) (r : RedH n M t) :
    negIdx (emb M) = 4 * t.1 ∧ negIdx (emb (-M)) = 4 * t.2.2 ∧
      t.1 + t.2.1 + t.2.2 = Fintype.card n := by
  have h := r.sound hM
  simp only [LPI, Prod.ext_iff] at h
  have ht := LPI_total (emb M) (emb_symm hM)
  have hc : Fintype.card (n × Fin 4) = Fintype.card n * 4 := by simp
  refine ⟨h.1, by rw [emb_neg]; exact h.2.2, ?_⟩
  have a : negIdx (emb M) = 4 * t.1 := h.1
  have b : zeroIdx (emb M) = 4 * t.2.1 := h.2.1
  have c : posIdx (emb M) = 4 * t.2.2 := h.2.2
  omega

/-- **Ring bound.** Let two molecules have the same loops and line lengths outside a set of `f`
vertices whose deletion leaves no ring. For any twist of the lines, the numbers of electron pairs
below and above any energy differ by at most `f`, and the nonbonding ones by at most `2 f`. -/
theorem ring_bound (H H' : Matrix n n ℍ[ℝ]) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (e : Fin K ⊕ Fin f ≃ n) (p : Fin K → Fin K) (hp : ForestAfterCut H e p)
    (hl : SameLengths H H' e) (E : ℝ) (t t' : ℕ × ℕ × ℕ)
    (ht : RedH n (H - diagonal fun _ => (E : ℍ[ℝ])) t)
    (ht' : RedH n (H' - diagonal fun _ => (E : ℍ[ℝ])) t') :
    t.1 ≤ t'.1 + f ∧ t.2.2 ≤ t'.2.2 + f ∧ t.2.1 ≤ t'.2.1 + 2 * f := by
  have hd : (diagonal fun _ : n => (E : ℍ[ℝ])).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]; congr 1; ext1 i; simp
  have off : ∀ (G : Matrix n n ℍ[ℝ]) i j, i ≠ j →
      (G - (diagonal fun _ => (E : ℍ[ℝ])) : Matrix n n ℍ[ℝ]) (e (Sum.inl i)) (e (Sum.inl j))
        = G (e (Sum.inl i)) (e (Sum.inl j)) := fun G i j h => by
    rw [Matrix.sub_apply, diagonal_apply_ne _ (fun h' => h (Sum.inl.inj (e.injective h'))), sub_zero]
  have hp' : ForestAfterCut H' e p := fun i j hij h => by
    refine hp i j hij fun h0 => h ?_
    have := congrFun (congrFun hl i) j
    simpa [lengths, hij.ne, h0] using this.symm
  have hl2 : SameLengths (H - diagonal fun _ => (E : ℍ[ℝ])) (H' - diagonal fun _ => (E : ℍ[ℝ])) e := by
    ext i j
    have := congrFun (congrFun hl i) j
    by_cases h : i = j
    · subst h; simpa [lengths] using this
    · simp only [lengths, of_apply, h, submatrix_apply, Function.comp, ite_false] at this ⊢
      rw [off H i j h, off H' i j h]; exact this
  have f1 : ForestAfterCut (H - diagonal fun _ => (E : ℍ[ℝ])) e p := fun i j hij h =>
    hp i j hij (by rwa [off H i j hij.ne] at h)
  have f2 : ForestAfterCut (H' - diagonal fun _ => (E : ℍ[ℝ])) e p := fun i j hij h =>
    hp' i j hij (by rwa [off H' i j hij.ne] at h)
  have nf : ∀ G : Matrix n n ℍ[ℝ], ForestAfterCut G e p → ForestAfterCut (-G) e p :=
    fun G h i j hij h0 => h i j hij (by simpa using h0)
  have hM := hH.sub hd
  have hM' := hH'.sub hd
  have a := neg_sandwich _ hM e p f1
  have a' := neg_sandwich _ hM' e p f2
  have b := neg_sandwich _ hM.neg e p (nf _ f1)
  have b' := neg_sandwich _ hM'.neg e p (nf _ f2)
  have hl3 := lengths_neg _ _ hl2
  rw [hl2] at a
  rw [show ∀ G : Matrix n n ℍ[ℝ], (-G).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    = -(G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) from fun _ => rfl] at b b'
  rw [hl3] at b
  have c := ht.counts hM
  have c' := ht'.counts hM'
  omega

/-- **One ring, two electrons.** If one atom lies on every ring, any twist changes the number of
electrons in a closed shell by at most two: the origin of `4n + 2` against `4n`. -/
theorem two_electron_rule (H H' : Matrix n n ℍ[ℝ]) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (e : Fin K ⊕ Fin 1 ≃ n) (p : Fin K → Fin K) (hp : ForestAfterCut H e p)
    (hl : SameLengths H H' e) (E : ℝ) (t t' : ℕ × ℕ × ℕ)
    (ht : RedH n (H - diagonal fun _ => (E : ℍ[ℝ])) t)
    (ht' : RedH n (H' - diagonal fun _ => (E : ℍ[ℝ])) t') : 2 * t.1 ≤ 2 * t'.1 + 2 := by
  have := (ring_bound H H' hH hH' e p hp hl E t t' ht ht').1; omega
end bound

/-! ### The bound is reached for every `f` -/
section sharp
variable {n : Type} [Fintype n] [DecidableEq n]

lemma card_copies (f : ℕ) (P : n → Prop) [DecidablePred P] :
    Fintype.card {x : n × Fin f // P x.1} = f * Fintype.card {i // P i} := by
  rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := P) (β := Fin f))]
  simp [mul_comm]

/-- `f` separate copies of a molecule have `f` times its level pattern. -/
theorem LPI_copies (f : ℕ) (A : Matrix n n ℝ) (hA : A.IsSymm) :
    LPI (blockDiagonal fun _ : Fin f => A) = f • LPI A := by
  obtain ⟨U, d, hU, hd⟩ := exists_orth_diag A hA
  have h1 : (blockDiagonal fun _ : Fin f => U)ᵀ * (blockDiagonal fun _ : Fin f => U) = 1 := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, hU]; exact blockDiagonal_one
  have h2 : (blockDiagonal fun _ : Fin f => U)ᵀ * (blockDiagonal fun _ : Fin f => A)
      * (blockDiagonal fun _ : Fin f => U) = diagonal fun x : n × Fin f => d x.1 := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, hd, blockDiagonal_diagonal]
  rw [← LPI_congr _ _ (isUnit_of_orth h1), h2, ← LPI_congr A U (isUnit_of_orth hU), hd]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Prod.smul_mk, smul_eq_mul]
  rw [card_copies f fun i => d i < 0, card_copies f fun i => d i = 0, card_copies f fun i => 0 < d i]

/-- cyclobutadiene, planar and with one Möbius turn -/
def ring4 : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, -1; -1, 0, -1, 0; 0, -1, 0, -1; -1, 0, -1, 0]
def ring4M : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 1; -1, 0, -1, 0; 0, -1, 0, -1; 1, 0, -1, 0]

lemma LPI_diag4 (a b c d : ℝ) : LPI (diagonal ![a, b, c, d])
    = LPI (diagonal ![a, b]) + LPI (diagonal ![c, d]) := by
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_two, Prod.mk_add_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> congr!

lemma ring4_count : LPI ring4 = (1, 2, 1) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 1, 0; 1, -1, 0, 1; 1, 1, -1, 0; 1, -1, 0, -1]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1/4, 1/4, 1/4, 1/4; 1/4, -1/4, 1/4, -1/4; 1/2, 0, -1/2, 0; 0, 1/2, 0, -1/2]
  have h : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have k : Pᵀ * ring4 * P = diagonal ![-8, 8, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, ring4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [← LPI_congr _ P (IsUnit.of_mul_eq_one _ h), k, LPI_diag4]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_two]
  norm_num

lemma ring4M_count : LPI ring4M = (2, 0, 2) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, -1, -1; 2, -2, 0, 0; 1, 1, 1, 1; 0, 0, 2, -2]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1/4, 1/4, 1/4, 0; 1/4, -1/4, 1/4, 0; -1/4, 0, 1/4, 1/4; -1/4, 0, 1/4, -1/4]
  have h : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have k : Pᵀ * ring4M * P = diagonal ![-8, 8, -8, 8] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, ring4M, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [← LPI_congr _ P (IsUnit.of_mul_eq_one _ h), k, LPI_diag4]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_two]
  norm_num

/-- **Sharpness.** `f` cyclobutadiene rings and their Möbius twists reach all three bounds at once. -/
theorem ring_bound_sharp (f : ℕ) :
    (∀ i j, |ring4 i j| = |ring4M i j|) ∧
    LPI (blockDiagonal fun _ : Fin f => ring4) = (f, 2 * f, f) ∧
    LPI (blockDiagonal fun _ : Fin f => ring4M) = (2 * f, 0, 2 * f) := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [ring4, ring4M], ?_, ?_⟩
  · rw [LPI_copies f ring4 (by ext i j; fin_cases i <;> fin_cases j <;> rfl), ring4_count]
    simp [mul_comm]
  · rw [LPI_copies f ring4M (by ext i j; fin_cases i <;> fin_cases j <;> rfl), ring4M_count]
    simp [mul_comm]
end sharp

/-! ### In-phase bound and energy bound -/
section energy
variable {n : Type} [Fintype n] [DecidableEq n]

lemma phi_len (w : ℍ[ℝ]) (y : Fin 4 → ℝ) :
    ∑ a, (phi w *ᵥ y) a ^ 2 = ‖w‖ ^ 2 * ∑ a, y a ^ 2 := by
  rw [← Quaternion.normSq_eq_norm_mul_self w |>.trans (sq _).symm, Quaternion.normSq_def']
  simp [phi, mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- the same molecule with every line in phase -/
noncomputable def inPhase (M : Matrix n n ℍ[ℝ]) : Matrix n n ℝ :=
  of fun i j => if i = j then (M i i).re else -‖M i j‖

/-- **A twist never lowers the bottom.** If the in-phase molecule has no level below zero, neither
does any twisted one (apply to `H - E` for any `E`). -/
theorem in_phase_lowest (M : Matrix n n ℍ[ℝ]) (hM : M.IsHermitian)
    (h : ∀ y, 0 ≤ q (inPhase M) y) : negIdx (emb M) = 0 := by
  refine negIdx_eq_zero fun x => ?_
  let r : n → ℝ := fun i => √(∑ a, x (i, a) ^ 2)
  have hr : ∀ i, r i ^ 2 = ∑ a, x (i, a) ^ 2 := fun i =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e1 : q (emb M) x = ∑ i, ∑ j, ∑ a, x (i, a) * (phi (M i j) *ᵥ fun b => x (j, b)) a := by
    simp only [q, dotProduct, mulVec, Fintype.sum_prod_type, emb, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have e2 : q (inPhase M) r = ∑ i, ∑ j, r i * (inPhase M i j * r j) := by
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
  refine (h r).trans ?_
  rw [e1, e2]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [herm_diag hM i, phi_coe]
    simp only [inPhase, of_apply, ite_true, mulVec_diagonal]
    have : ∑ a, x (i, a) * ((M i i).re * x (i, a)) = (M i i).re * ∑ a, x (i, a) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, ← hr]; apply le_of_eq; ring
  · simp only [inPhase, of_apply, hij, ite_false]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => x (i, a))
      (phi (M i j) *ᵥ fun b => x (j, b))
    rw [phi_len, ← hr, ← hr] at cs
    have h0 : 0 ≤ r i * (‖M i j‖ * r j) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    have := abs_le_of_sq_le_sq' (a := ∑ a, x (i, a) * (phi (M i j) *ᵥ fun b => x (j, b)) a)
      (b := r i * (‖M i j‖ * r j)) (by nlinarith [cs]) h0
    nlinarith [this.1]

open MeasureTheory in
lemma layer (a μ c : ℝ) (h : c ≤ a) :
    ∫ E in Set.Ioc c μ, (if a < E then (1:ℝ) else 0) = max (μ - a) 0 := by
  have : (fun E => if a < E then (1:ℝ) else 0) = (Set.Ioi a).indicator fun _ => 1 := by
    ext E; simp [Set.indicator]
  rw [this, setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi, max_eq_right h]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']

open MeasureTheory in
/-- **Energy of a twist.** If two level systems bounded below by `c` never differ by more than `f`
levels below any energy, their filled energies `∑ max (μ - ε) 0` differ by at most `f (μ - c)`,
whatever the size of the molecule. -/
theorem twist_energy {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (f : ℕ) (c μ : ℝ)
    (hμ : c ≤ μ) (ha : ∀ i, c ≤ a i) (hb : ∀ i, c ≤ b i)
    (h : ∀ E, Fintype.card {i // a i < E} ≤ Fintype.card {i // b i < E} + f) :
    ∑ i, max (μ - a i) 0 ≤ ∑ i, max (μ - b i) 0 + f * (μ - c) := by
  have int : ∀ d : ℝ, IntegrableOn (fun E => if d < E then (1:ℝ) else 0) (Set.Ioc c μ) := fun d => by
    have : (fun E => if d < E then (1:ℝ) else 0) = (Set.Ioi d).indicator fun _ => 1 := by
      ext E; simp [Set.indicator]
    rw [this]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ioi
  have ea : ∑ i, max (μ - a i) 0 = ∫ E in Set.Ioc c μ, ∑ i, (if a i < E then (1:ℝ) else 0) := by
    rw [integral_finsetSum _ fun i _ => int (a i)]
    exact Finset.sum_congr rfl fun i _ => (layer _ _ _ (ha i)).symm
  have eb : ∑ i, max (μ - b i) 0 + f * (μ - c)
      = ∫ E in Set.Ioc c μ, (∑ i, (if b i < E then (1:ℝ) else 0) + f) := by
    rw [integral_add (integrable_finsetSum _ fun i _ => int (b i)) (integrableOn_const (by simp)),
      integral_finsetSum _ fun i _ => int (b i)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (layer _ _ _ (hb i)).symm
    · simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hμ), mul_comm]
  rw [ea, eb]
  refine setIntegral_mono (integrable_finsetSum _ fun i _ => int (a i))
    ((integrable_finsetSum _ fun i _ => int (b i)).add (integrableOn_const (by simp))) fun E => ?_
  have := h E
  simp only [Fintype.card_subtype, Finset.card_filter] at this
  have h' : ((∑ i, if a i < E then 1 else 0 : ℕ) : ℝ) ≤ ((∑ i, if b i < E then 1 else 0 : ℕ) : ℝ) + f := by
    exact_mod_cast this
  push_cast at h'
  exact h'

/-- **Twist energy of a molecule.** `ε`, `ε'` are the levels of two molecules that differ by a twist
(four real copies of each pair). With all levels above `c`, the filled energies differ by at most
`f (μ - c)` per real copy. The bound does not grow with the number of atoms. -/
theorem molecule_twist_energy {K f : ℕ} (H H' : Matrix n n ℍ[ℝ]) (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) (e : Fin K ⊕ Fin f ≃ n) (p : Fin K → Fin K) (hp : ForestAfterCut H e p)
    (hl : SameLengths H H' e) (C C' : Matrix (n × Fin 4) (n × Fin 4) ℝ) (ε ε' : n × Fin 4 → ℝ)
    (hC : IsUnit C) (h1 : Cᵀ * 1 * C = 1) (h2 : Cᵀ * emb H * C = diagonal ε)
    (hC' : IsUnit C') (h1' : C'ᵀ * 1 * C' = 1) (h2' : C'ᵀ * emb H' * C' = diagonal ε')
    (c μ : ℝ) (hμ : c ≤ μ) (hc : ∀ i, c ≤ ε i) (hc' : ∀ i, c ≤ ε' i) :
    ∑ i, max (μ - ε i) 0 ≤ ∑ i, max (μ - ε' i) 0 + (4 * f : ℕ) * (μ - c) := by
  refine twist_energy ε ε' (4 * f) c μ hμ hc hc' fun E => ?_
  have hd : (diagonal fun _ : n => (E : ℍ[ℝ])).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]; congr 1; ext1 i; simp
  obtain ⟨t, ht⟩ := RedH.complete _ n (H - diagonal fun _ => (E : ℍ[ℝ])) rfl (hH.sub hd)
  obtain ⟨t', ht'⟩ := RedH.complete _ n (H' - diagonal fun _ => (E : ℍ[ℝ])) rfl (hH'.sub hd)
  have b := (ring_bound H H' hH hH' e p hp hl E t t' ht ht').1
  have hE : emb (diagonal fun _ : n => (E : ℍ[ℝ])) = E • 1 := by
    rw [emb_diag fun _ => E]; ext i j; simp [diagonal_apply, one_apply]
  have a := (ht.counts (hH.sub hd)).1
  have a' := (ht'.counts (hH'.sub hd)).1
  have l := congrArg Prod.fst (LPI_counts_levels (emb H) 1 C ε E hC h1 h2)
  have l' := congrArg Prod.fst (LPI_counts_levels (emb H') 1 C' ε' E hC' h1' h2')
  rw [emb_sub, hE] at a a'
  simp only [LPI] at l l'
  omega
end energy
end VIF
