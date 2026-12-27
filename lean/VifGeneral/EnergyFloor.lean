import VifGeneral.DoubleOccupancy
/-! # A guaranteed floor for the energy, computed from one-electron matrices

Electrons on atoms, one orbital per atom, any hopping matrices (rings, heteroatoms, magnetic fields), repulsion
`U i ≥ 0` between two electrons on the same atom, any number of electrons. Müller's expression of 1984 is evaluated
at the one-electron matrices of a state; it never exceeds the true energy of that state. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- `ann j` with complex entries -/
noncomputable def annC (j : Fin L) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ := (ann j).map (algebraMap ℝ ℂ)

lemma annC_star (j : Fin L) : (annC j)ᴴ = ((ann j)ᵀ).map (algebraMap ℝ ℂ) := by
  ext s t; simp [annC, conjTranspose_apply]

theorem removes_ann : Removes (annC (L := L)) := fun i j => by
  have h := congrArg (fun M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ => M.map (algebraMap ℝ ℂ)) (car i j)
  simp only [Matrix.map_add _ (map_add (algebraMap ℝ ℂ)), Matrix.map_mul] at h
  rw [annC_star]; unfold annC; rw [h]
  split_ifs
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Matrix.map_zero _ (map_zero _)

lemma hop_eq (j k : Fin L) : (hop j k).map (algebraMap ℝ ℂ) = (annC j)ᴴ * annC k := by
  rw [annC_star]; unfold annC hop; rw [Matrix.map_mul]

lemma num_ann (i : Fin L) : num (annC (L := L)) i = diagonal fun s => if i ∈ s then 1 else 0 := by
  unfold num; rw [← hop_eq]; ext R S
  rw [map_apply, hop, mul_ann, diagonal_apply]
  by_cases h : i ∈ S
  · by_cases e : R = S
    · subst e; simp [h, ann, sg_sq]
    · have : ¬ (i ∈ R ∧ S.erase i = R.erase i) := by
        rintro ⟨a, b⟩; exact e (by rw [← Finset.insert_erase a, ← b, Finset.insert_erase h])
      simp [h, ann, e, this]
  · by_cases e : R = S
    · subst e; simp [h]
    · simp [h, e]

/-! ### Reading a state -/

/-- a state as a matrix: rows spin up, columns spin down -/
def asMat (ψ : Conf L → ℂ) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ := of fun s t => ψ (s, t)

/-- one-electron matrix of the spin-up electrons, `⟨c_k† c_j⟩`: charges and bond orders -/
noncomputable def bondU (ψ : Conf L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  of fun j k => ∑ x, ∑ y, conj (ψ x) * hopU k j x y * ψ y
/-- the same for spin down -/
noncomputable def bondD (ψ : Conf L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  of fun j k => ∑ x, ∑ y, conj (ψ x) * hopD k j x y * ψ y
/-- probability that atom `i` carries two electrons -/
noncomputable def meet (ψ : Conf L → ℂ) (i : Fin L) : ℝ := ∑ x : Conf L, if i ∈ x.1 ∧ i ∈ x.2 then ‖ψ x‖ ^ 2 else 0

lemma bondU_eq (ψ : Conf L → ℂ) : bondU ψ = oneE annC (asMat ψ * (asMat ψ)ᴴ) := by
  ext j k
  unfold bondU oneE; rw [of_apply, of_apply]
  have e : trace (annC j * (asMat ψ * (asMat ψ)ᴴ) * (annC k)ᴴ)
      = trace ((hop k j).map (algebraMap ℝ ℂ) * (asMat ψ * (asMat ψ)ᴴ)) := by
    rw [hop_eq, trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  simp only [trace, diag, mul_apply, Finset.mul_sum, Fintype.sum_prod_type, hopU, map_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · simp [asMat, conjTranspose_apply]; ring
  · intro t' _ h; simp [Ne.symm h]
  · simp

lemma bondD_eq (ψ : Conf L → ℂ) : bondD ψ = (oneE annC ((asMat ψ)ᴴ * asMat ψ))ᵀ := by
  ext j k
  unfold bondD oneE; rw [of_apply, transpose_apply, of_apply]
  have e : trace (annC k * ((asMat ψ)ᴴ * asMat ψ) * (annC j)ᴴ)
      = trace (((asMat ψ)ᴴ * asMat ψ) * (hop j k).map (algebraMap ℝ ℂ)) := by
    rw [hop_eq, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  have ht : ∀ r s : Finset (Fin L), hop j k s r = hop k j r s := fun r s => by
    have : (hop k j)ᵀ = hop j k := by unfold hop; rw [transpose_mul, transpose_transpose]
    rw [← this, transpose_apply]
  rw [e]
  simp only [trace, diag, mul_apply, Finset.sum_mul, Fintype.sum_prod_type, hopD, map_apply, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : ∀ s : Finset (Fin L), ∀ t : Finset (Fin L),
      ∑ x : Finset (Fin L), conj (ψ (s, r)) * ((if s = x then hop k j r t else 0 : ℝ) : ℂ) * ψ (x, t)
        = conj (ψ (s, r)) * hop k j r t * ψ (s, t) := fun s t => by
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ h; simp [Ne.symm h]
    · simp
  have e2 : ∀ s : Finset (Fin L), ∑ x : Finset (Fin L), ∑ t : Finset (Fin L),
      conj (ψ (s, r)) * ((if s = x then hop k j r t else 0 : ℝ) : ℂ) * ψ (x, t)
        = ∑ t : Finset (Fin L), conj (ψ (s, r)) * hop k j r t * ψ (s, t) := fun s => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => this s t
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp [asMat, conjTranspose_apply]; ring

lemma meet_eq (ψ : Conf L → ℂ) (i : Fin L) :
    (trace (asMat ψ * num annC i * (asMat ψ)ᴴ * num annC i)).re = meet ψ i := by
  unfold meet
  rw [num_ann, Fintype.sum_prod_type]
  simp only [trace, diag, mul_diagonal, mul_apply (M := _ * diagonal _), mul_diagonal, conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := Complex.mul_conj' (ψ (s, t))
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a, b, asMat]
  have := congrArg Complex.re h
  rw [Complex.mul_re] at this; simp at this ⊢
  rw [this, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_eq (ψ : Conf L → ℂ) : trace ((asMat ψ)ᴴ * asMat ψ) = (wt ψ : ℂ) := by
  have h : trace ((asMat ψ)ᴴ * asMat ψ) = ((trace ((asMat ψ)ᴴ * asMat ψ)).re : ℂ) :=
    tr_real (by rw [conjTranspose_mul, conjTranspose_conjTranspose])
  rw [h, trace_mul_comm, ← wt_trace, ← wt_st]; rfl

/-! ### The Hamiltonian and Müller's expression -/

/-- Electrons on atoms: hopping matrices for spin up and spin down, repulsion `U i` on atom `i`. -/
noncomputable def hubH (hu hd : Matrix (Fin L) (Fin L) ℂ) (U : Fin L → ℝ) : Matrix (Conf L) (Conf L) ℂ :=
  of fun x y => ∑ j, ∑ k, (hu j k * hopU j k x y + hd j k * hopD j k x y)
    + if x = y then ((∑ i, if i ∈ x.1 ∧ i ∈ x.2 then U i else 0 : ℝ) : ℂ) else 0

theorem energy_hub (hu hd : Matrix (Fin L) (Fin L) ℂ) (U : Fin L → ℝ) (ψ : Conf L → ℂ) :
    energy (hubH hu hd U) ψ = (trace (hu * bondU ψ)).re + (trace (hd * bondD ψ)).re + ∑ i, U i * meet ψ i := by
  have e : star ψ ⬝ᵥ (hubH hu hd U *ᵥ ψ) = trace (hu * bondU ψ) + trace (hd * bondD ψ)
      + ((∑ i, U i * meet ψ i : ℝ) : ℂ) := by
    have a : ∀ (h : Matrix (Fin L) (Fin L) ℂ) (f : Fin L → Fin L → Conf L → Conf L → ℝ),
        ∑ x, ∑ y, conj (ψ x) * (∑ j, ∑ k, h j k * f j k x y) * ψ y
          = ∑ j, ∑ k, h j k * ∑ x, ∑ y, conj (ψ x) * f j k x y * ψ y := fun h f => by
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ x, ∑ j, ∑ k, ∑ y, conj (ψ x) * (h j k * f j k x y) * ψ y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ x, ∑ y, conj (ψ x) * (h j k * f j k x y) * ψ y := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have d : ∑ x : Conf L, conj (ψ x) * ((∑ i, if i ∈ x.1 ∧ i ∈ x.2 then U i else 0 : ℝ) : ℂ) * ψ x
        = ((∑ i, U i * meet ψ i : ℝ) : ℂ) := by
      unfold meet
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      have h := Complex.conj_mul' (ψ x)
      rw [mul_right_comm, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases c : i ∈ x.1 ∧ i ∈ x.2 <;> simp [c]; ring
    have s1 : star ψ ⬝ᵥ (hubH hu hd U *ᵥ ψ) = ∑ x, ∑ y, conj (ψ x) * (∑ j, ∑ k, hu j k * hopU j k x y) * ψ y
        + ∑ x, ∑ y, conj (ψ x) * (∑ j, ∑ k, hd j k * hopD j k x y) * ψ y
        + ∑ x : Conf L, conj (ψ x) * ((∑ i, if i ∈ x.1 ∧ i ∈ x.2 then U i else 0 : ℝ) : ℂ) * ψ x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      have : conj (ψ x) * ((∑ i, if i ∈ x.1 ∧ i ∈ x.2 then U i else 0 : ℝ) : ℂ) * ψ x
          = ∑ y, conj (ψ x) * (if x = y then ((∑ i, if i ∈ x.1 ∧ i ∈ x.2 then U i else 0 : ℝ) : ℂ) else 0) * ψ y := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ h; simp [Ne.symm h]
        · simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold hubH; rw [of_apply]; simp only [Finset.sum_add_distrib]; ring
    rw [s1, a hu hopU, a hd hopD, d]
    congr 2
  unfold energy; rw [e]; simp

/-- Müller's expression (1984) for repulsion on the atoms, a function of the one-electron matrices alone. -/
noncomputable def mueller (hu hd : Matrix (Fin L) (Fin L) ℂ) (U : Fin L → ℝ) (γu γd : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  (trace (hu * γu)).re + (trace (hd * γd)).re + ∑ i, U i *
    (((γu i i).re + (γd i i).re) ^ 2 / 2 - ((CFC.sqrt γu i i).re ^ 2 + (CFC.sqrt γd i i).re ^ 2) / 2)

lemma root_root {A : Matrix (Fin L) (Fin L) ℂ} (h : A.PosSemidef) :
    (CFC.sqrt A).PosSemidef ∧ CFC.sqrt A * CFC.sqrt A = A :=
  ⟨(CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A h.nonneg⟩

lemma bondU_psd (ψ : Conf L → ℂ) : (bondU ψ).PosSemidef := by
  rw [bondU_eq]; exact oneE_psd _ (posSemidef_self_mul_conjTranspose _)
lemma bondD_psd (ψ : Conf L → ℂ) : (bondD ψ).PosSemidef := by
  rw [bondD_eq]; exact (oneE_psd _ (posSemidef_conjTranspose_mul_self _)).transpose

/-- **Two electrons on one atom.** The probability of finding both is never below a number read from the
one-electron matrices. -/
theorem meet_floor {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    ((bondU ψ i i).re + (bondD ψ i i).re) ^ 2 / 2
      - ((CFC.sqrt (bondU ψ) i i).re ^ 2 + (CFC.sqrt (bondD ψ) i i).re ^ 2) / 2 ≤ meet ψ i := by
  obtain ⟨a1, a2⟩ := root_root (bondU_psd ψ)
  obtain ⟨b1, b2⟩ := root_root (bondD_psd ψ)
  have h := meeting_lower removes_ann removes_ann (asMat ψ) (by rw [norm_eq, h1]; simp) a1 b1.transpose
    (by rw [a2, bondU_eq]) (by rw [← transpose_mul, b2, bondD_eq, transpose_transpose]) i i
  rw [meet_eq, ← bondU_eq] at h
  have e : oneE annC ((asMat ψ)ᴴ * asMat ψ) i i = bondD ψ i i := by rw [bondD_eq, transpose_apply]
  rw [e, transpose_apply] at h
  exact h

/-- **Müller's expression is a floor.** For every molecule with one orbital per atom, every hopping and every
repulsion `U ≥ 0` on the atoms, every number of electrons and every state. -/
theorem mueller_below (hu hd : Matrix (Fin L) (Fin L) ℂ) {U : Fin L → ℝ} (hU : ∀ i, 0 ≤ U i) {ψ : Conf L → ℂ}
    (h1 : wt ψ = 1) : mueller hu hd U (bondU ψ) (bondD ψ) ≤ energy (hubH hu hd U) ψ := by
  rw [energy_hub]; unfold mueller
  have : ∀ i, U i * (((bondU ψ i i).re + (bondD ψ i i).re) ^ 2 / 2
      - ((CFC.sqrt (bondU ψ) i i).re ^ 2 + (CFC.sqrt (bondD ψ) i i).re ^ 2) / 2) ≤ U i * meet ψ i :=
    fun i => mul_le_mul_of_nonneg_left (meet_floor h1 i) (hU i)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i]
end VIF
