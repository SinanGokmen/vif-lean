import VifGeneral.Competition
/-! Many electrons: the same graph calculus with electron configurations as vertices.
`H` is now any interacting Hamiltonian in a finite set of configurations. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Kramers degeneracy for any interaction -/

/-- A real space carrying two anticommuting complex structures has dimension divisible by four. -/
theorem four_dvd_finrank {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (i j : End ℝ V) (hi : i * i = -1) (hj : j * j = -1) (hij : j * i = -(i * j)) :
    4 ∣ finrank ℝ V := by
  let b : QuaternionAlgebra.Basis (End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := i, j := j, k := i * j
      i_mul_i := by simp [hi], j_mul_j := by simp [hj]
      i_mul_j := rfl, j_mul_i := by simp [hij] }
  let f : ℍ[ℝ] →ₐ[ℝ] End ℝ V := b.liftHom
  letI : Module ℍ[ℝ] V := Module.compHom V f.toRingHom
  haveI : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r a v => by
    change f (r • a) v = r • f a v
    rw [map_smul]; rfl⟩
  have := finrank_mul_finrank ℝ ℍ[ℝ] V
  rw [Quaternion.finrank_eq_four] at this
  exact ⟨_, this.symm⟩

/-- Time-reversal structure of a space of configurations written in real form: `I` is the
imaginary unit and `T` is time reversal. `T² = -1` holds exactly for an odd number of electrons. -/
structure OddTimeReversal (I T : Matrix n n ℝ) : Prop where
  hI : I * I = -1
  hT : T * T = -1
  anti : T * I = -(I * T)

lemma four_dvd_rank {I T : Matrix n n ℝ} (h : OddTimeReversal I T) (M : Matrix n n ℝ)
    (hMI : M * I = I * M) (hMT : M * T = T * M) : 4 ∣ M.rank := by
  let W := LinearMap.range M.mulVecLin
  have st : ∀ A : Matrix n n ℝ, M * A = A * M → ∀ x ∈ W, A.mulVecLin x ∈ W := by
    rintro A hA _ ⟨y, rfl⟩
    exact ⟨A *ᵥ y, by simp [mulVec_mulVec, hA]⟩
  refine four_dvd_finrank (V := W) (I.mulVecLin.restrict (st I hMI)) (T.mulVecLin.restrict (st T hMT))
    ?_ ?_ ?_ <;> ext1 x <;> apply Subtype.ext <;>
    simp [LinearMap.restrict_apply, mulVec_mulVec, h.hI, h.hT, h.anti, neg_mulVec]

lemma four_dvd_zeroIdx {I T : Matrix n n ℝ} (h : OddTimeReversal I T) (M : Matrix n n ℝ)
    (hMI : M * I = I * M) (hMT : M * T = T * M) : 4 ∣ zeroIdx M := by
  have h1 := four_dvd_rank h 1 (by simp) (by simp)
  rw [rank_one] at h1
  exact Nat.dvd_sub h1 (four_dvd_rank h M hMI hMT)

/-- **Kramers degeneracy for interacting electrons.** For an odd number of electrons and any
time-reversal-symmetric Hamiltonian (all Coulomb and spin-orbit terms), the numbers of states below,
at and above every energy are even (divisible by 4 in the real form, which doubles each state). -/
theorem kramers_many_electron {I T : Matrix n n ℝ} (h : OddTimeReversal I T) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (hI : H * I = I * H) (hT : H * T = T * H) (E : ℝ) :
    4 ∣ negIdx (H - E • 1) ∧ 4 ∣ zeroIdx (H - E • 1) ∧ 4 ∣ posIdx (H - E • 1) := by
  obtain ⟨C, e, hC, h1, h2⟩ := exists_levels H 1 hH PosDef.one
  have L := fun F => LPI_counts_levels H 1 C e F hC h1 h2
  have z : ∀ F, 4 ∣ Fintype.card {i // e i = F} := fun F => by
    have := congrArg (fun t => t.2.1) (L F)
    simp only [LPI] at this
    rw [← this]
    exact four_dvd_zeroIdx h _ (by simp [Matrix.sub_mul, Matrix.mul_sub, hI])
      (by simp [Matrix.sub_mul, Matrix.mul_sub, hT])
  have s : ∀ (p : ℝ → Prop) [DecidablePred p], 4 ∣ Fintype.card {i // p (e i)} := by
    intro p _
    rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := e)
      (t := (Finset.univ.filter fun i => p (e i)).image e)
      (fun i hi => Finset.mem_image_of_mem e hi)]
    refine Finset.dvd_sum fun F hF => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
    have hp := (Finset.mem_filter.1 hi).2
    have := z (e i)
    rw [Fintype.card_subtype] at this
    convert this using 2
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
  have hE := L E
  simp only [LPI, Prod.mk.injEq] at hE
  rw [hE.1, hE.2.1, hE.2.2]
  exact ⟨s (· < E), z E, s (E < ·)⟩

/-! ### Adding and folding configurations -/

/-- Adding configurations never removes a state from below `E`. -/
theorem more_configurations (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    negIdx A ≤ negIdx (fromBlocks A B Bᵀ D) := by
  obtain ⟨W, hW, hneg⟩ := exists_negIdx A
  rw [← hW]
  refine le_negIdx _ (inD.comp W.subtype) fun v hv => ?_
  have := hneg v v.2 (by simpa using hv)
  simpa [q, inD, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using this

/-- **Exact folding.** If every excited configuration lies above `E`, the states of the full problem
below / at `E` are those of the reference configurations dressed by `-B D⁻¹ Bᵀ`. -/
theorem fold_excited (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ) (hA : A.IsSymm)
    (hD : D.PosDef) : negIdx (fromBlocks A B Bᵀ D) = negIdx (A - B * D⁻¹ * Bᵀ) ∧
      zeroIdx (fromBlocks A B Bᵀ D) = zeroIdx (A - B * D⁻¹ * Bᵀ) := by
  have h := LPI_eliminate A B D hA (symm_of_posDef hD) hD.isUnit
  have hn : negIdx D = 0 := negIdx_eq_zero fun x => q_nonneg hD x
  have hz : zeroIdx D = 0 := by
    rw [zeroIdx, rank_of_isUnit _ hD.isUnit, Nat.sub_self]
  simp only [LPI, Prod.mk_add_mk, Prod.mk.injEq, hn, hz, add_zero] at h
  exact ⟨h.1, h.2.1⟩

/-- **Interaction window.** If the interaction `V` is bounded by `-a ≤ V ≤ b`, the number of
many-electron states below `E` is squeezed between two counts of the problem without `V`. -/
theorem interaction_window (H V : Matrix n n ℝ) (a b E : ℝ)
    (ha : ∀ x, -a * (x ⬝ᵥ x) ≤ q V x) (hb : ∀ x, q V x ≤ b * (x ⬝ᵥ x)) :
    negIdx (H - (E - b) • 1) ≤ negIdx (H + V - E • 1) ∧
      negIdx (H + V - E • 1) ≤ negIdx (H - (E + a) • 1) := by
  have e : ∀ (M : Matrix n n ℝ) (c : ℝ) x, q (M - c • 1) x = q M x - c * (x ⬝ᵥ x) := fun M c x => by
    simp [q, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
  have f : ∀ x, q (H + V) x = q H x + q V x := fun x => by simp [q, add_mulVec, dotProduct_add]
  constructor <;> refine negIdx_mono _ _ fun x => ?_ <;> rw [e, e, f]
  · linarith [hb x]
  · linarith [ha x]

/-- If the gap survives the bounds, the interacting ground multiplet has exactly the same size. -/
theorem protected_multiplet (H V : Matrix n n ℝ) (a b E : ℝ) (k : ℕ)
    (ha : ∀ x, -a * (x ⬝ᵥ x) ≤ q V x) (hb : ∀ x, q V x ≤ b * (x ⬝ᵥ x))
    (h1 : negIdx (H - (E - b) • 1) = k) (h2 : negIdx (H - (E + a) • 1) = k) :
    negIdx (H + V - E • 1) = k := by
  have := interaction_window H V a b E ha hb; omega

/-! ### Hund's first rule -/

/-- Exchange between singly occupied orbitals, as a graph on spin assignments: every pair of
orbitals swaps its two spins with weight `-K`. -/
def exchangeH {N : ℕ} (K : Fin N → Fin N → ℝ) (x : (Fin N → Bool) → ℝ) : ℝ :=
  -∑ i, ∑ j, K i j * ∑ s, x s * x (s ∘ Equiv.swap i j)

lemma sum_swap {N : ℕ} (i j : Fin N) (f : (Fin N → Bool) → ℝ) :
    ∑ s, f (s ∘ Equiv.swap i j) = ∑ s, f s :=
  Equiv.sum_comp ((Equiv.swap i j).arrowCongr (Equiv.refl Bool)) f

lemma swap_square {N : ℕ} (i j : Fin N) (x : (Fin N → Bool) → ℝ) :
    ∑ s, x s * x (s ∘ Equiv.swap i j)
      = ∑ s, x s ^ 2 - (∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2) / 2 := by
  have h := sum_swap i j fun s => x s ^ 2
  have : ∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2
      = ∑ s, x s ^ 2 + ∑ s, x (s ∘ Equiv.swap i j) ^ 2 - 2 * ∑ s, x s * x (s ∘ Equiv.swap i j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, h]; ring

/-- No state lies below the parallel-spin energy, for any non-negative exchange integrals. -/
theorem hund_bound {N : ℕ} (K : Fin N → Fin N → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (x : (Fin N → Bool) → ℝ) : -(∑ i, ∑ j, K i j) * ∑ s, x s ^ 2 ≤ exchangeH K x := by
  unfold exchangeH
  rw [neg_mul, neg_le_neg_iff, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hK i j)
  rw [swap_square]
  have : 0 ≤ ∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Hund's first rule.** With positive exchange integrals, a state reaches the lowest energy
if and only if its spin function depends only on the number of up spins. These functions form the
`N + 1 = 2S + 1` components of the maximal spin `S = N/2`. -/
theorem hund_first_rule {N : ℕ} (K : Fin N → Fin N → ℝ) (hK : ∀ i j, 0 < K i j)
    (x : (Fin N → Bool) → ℝ) : exchangeH K x = -(∑ i, ∑ j, K i j) * ∑ s, x s ^ 2 ↔
      ∃ g : ℕ → ℝ, ∀ s, x s = g (Finset.univ.filter fun i => s i = true).card := by
  have key : exchangeH K x + (∑ i, ∑ j, K i j) * ∑ s, x s ^ 2
      = ∑ i, ∑ j, K i j * ((∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2) / 2) := by
    unfold exchangeH
    rw [Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [swap_square]; ring
  have nn : ∀ i j, 0 ≤ K i j * ((∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2) / 2) := fun i j =>
    mul_nonneg (hK i j).le (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have step : exchangeH K x = -(∑ i, ∑ j, K i j) * ∑ s, x s ^ 2 ↔
      ∀ i j s, x (s ∘ Equiv.swap i j) = x s := by
    rw [show (exchangeH K x = -(∑ i, ∑ j, K i j) * ∑ s, x s ^ 2) ↔
      exchangeH K x + (∑ i, ∑ j, K i j) * ∑ s, x s ^ 2 = 0 by
        constructor <;> intro h <;> linarith, key,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j]
    constructor
    · intro h i j s
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn i j).1 (h i (Finset.mem_univ _)) j
        (Finset.mem_univ _)
      have h2 : ∑ s, (x s - x (s ∘ Equiv.swap i j)) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h (hK i j).ne'
        · linarith
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 s (Finset.mem_univ _)
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
      linarith
    · intro h i _
      exact Finset.sum_eq_zero fun j _ => by simp [h]
  rw [step]
  constructor
  · intro h
    have perm : ∀ (σ : Equiv.Perm (Fin N)) s, x (s ∘ σ) = x s := by
      intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one => intro s; rfl
      | swap_mul f a b _ ih =>
        intro s
        have : s ∘ ⇑(Equiv.swap a b * f) = (s ∘ Equiv.swap a b) ∘ f := rfl
        rw [this, ih, h]
    have same : ∀ s t : Fin N → Bool, (Finset.univ.filter fun i => s i = true).card
        = (Finset.univ.filter fun i => t i = true).card → x s = x t := by
      intro s t hst
      have e1 : Fintype.card {i // s i = true} = Fintype.card {i // t i = true} := by
        simpa [Fintype.card_subtype] using hst
      let e : {i // s i = true} ≃ {i // t i = true} := Fintype.equivOfCardEq e1
      let σ : Equiv.Perm (Fin N) := e.extendSubtype
      have : t ∘ σ = s := by
        ext1 i
        by_cases hi : s i = true
        · rw [hi]; exact e.extendSubtype_mem i hi
        · have := e.extendSubtype_not_mem i hi
          simp only [Bool.not_eq_true] at this hi
          rw [hi]; exact this
      rw [← this, perm]
    classical
    refine ⟨fun k => if hk : ∃ s : Fin N → Bool,
      (Finset.univ.filter fun i => s i = true).card = k then x hk.choose else 0, fun s => ?_⟩
    have hk : ∃ t : Fin N → Bool, (Finset.univ.filter fun i => t i = true).card
        = (Finset.univ.filter fun i => s i = true).card := ⟨s, rfl⟩
    simp only [dite_eq_left hk]
    exact same _ _ hk.choose_spec.symm
  · rintro ⟨g, hg⟩ i j s
    rw [hg, hg]; congr 1
    refine Finset.card_bij (fun k _ => Equiv.swap i j k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro a _ b _ hab; exact (Equiv.swap i j).injective hab
    · intro b hb; exact ⟨Equiv.swap i j b, by simpa using hb, by simp⟩
end VIF
