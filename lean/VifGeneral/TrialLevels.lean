import VifGeneral.Guarantee
/-! # From trial matrices to a number

For `a` electrons of spin up and `b` of spin down the one-electron matrices of every state lie between 0 and 1 and
have traces `a` and `b`. Together with `trial_floor` this gives a floor that one diagonalisation can certify. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- one-electron matrices never exceed one (Pauli's principle) -/
theorem oneE_le_one {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] {c : ι → Matrix X X ℂ}
    (hc : Removes c) {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (h1 : trace ρ = 1) : (1 - oneE c ρ).PosSemidef := by
  have hH : (1 - oneE c ρ).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_sub, conjTranspose_one, oneE_star c hρ.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [sub_mulVec, dotProduct_sub, one_mulVec, oneE_quad]
  have e : star v ⬝ᵥ v - trace (mix c v * ρ * (mix c v)ᴴ) = trace ((mix c v)ᴴ * ρ * mix c v) := by
    have h := congrArg (fun M => trace (M * ρ)) (mix_car hc v)
    simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, h1, smul_eq_mul, mul_one] at h
    have a : trace (mix c v * ρ * (mix c v)ᴴ) = trace ((mix c v)ᴴ * mix c v * ρ) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc]
    have b : trace ((mix c v)ᴴ * ρ * mix c v) = trace (mix c v * (mix c v)ᴴ * ρ) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc]
    rw [a, b, ← h]; ring
  rw [e]
  have := hρ.conjTranspose_mul_mul_same (mix c v)
  exact this.trace_nonneg

lemma bondU_le {ψ : Conf L → ℂ} (h1 : wt ψ = 1) : (1 - bondU ψ).PosSemidef := by
  rw [bondU_eq]
  exact oneE_le_one removes_ann (posSemidef_self_mul_conjTranspose _) (by rw [trace_mul_comm, norm_eq, h1]; simp)
lemma bondD_le {ψ : Conf L → ℂ} (h1 : wt ψ = 1) : (1 - bondD ψ).PosSemidef := by
  have := (oneE_le_one removes_ann (posSemidef_conjTranspose_mul_self (asMat ψ)) (by rw [norm_eq, h1]; simp)).transpose
  rwa [transpose_sub, transpose_one, ← bondD_eq] at this

/-- number of spin-up electrons as a trace -/
lemma card_diag : ∑ i : Fin L, num (annC (L := L)) i = diagonal fun s => ((s.card : ℕ) : ℂ) := by
  ext s t
  rw [Matrix.sum_apply]
  simp only [num_ann, diagonal_apply]
  by_cases e : s = t
  · subst e; simp [Finset.sum_ite_mem]
  · simp [e]

lemma tr_oneE (ρ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    trace (oneE annC ρ) = ∑ s, ((s.card : ℕ) : ℂ) * ρ s s := by
  have a : trace (oneE annC ρ) = trace (ρ * ∑ i : Fin L, num (annC (L := L)) i) := by
    rw [Finset.mul_sum, trace_sum]
    simp only [trace, diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    change oneE annC ρ i i = trace (ρ * num annC i)
    unfold oneE num; rw [of_apply, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  rw [a, card_diag]
  simp only [trace, diag, mul_diagonal]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma tr_bondU {a b : ℕ} {ψ : Conf L → ℂ} (hs : Sec a b ψ) (h1 : wt ψ = 1) : trace (bondU ψ) = a := by
  rw [bondU_eq, tr_oneE]
  have : ∀ s : Finset (Fin L), ((s.card : ℕ) : ℂ) * (asMat ψ * (asMat ψ)ᴴ) s s = a * (asMat ψ * (asMat ψ)ᴴ) s s := fun s => by
    rw [mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : ψ (s, t) = 0
    · simp [asMat, h]
    · rw [(hs (s, t) h).1]
  simp only [this]
  rw [← Finset.mul_sum]
  have h2 : ∑ s, (asMat ψ * (asMat ψ)ᴴ) s s = trace (asMat ψ * (asMat ψ)ᴴ) := rfl
  rw [h2, trace_mul_comm, norm_eq, h1]; simp

lemma tr_bondD {a b : ℕ} {ψ : Conf L → ℂ} (hs : Sec a b ψ) (h1 : wt ψ = 1) : trace (bondD ψ) = b := by
  rw [bondD_eq, trace_transpose, tr_oneE]
  have : ∀ t : Finset (Fin L), ((t.card : ℕ) : ℂ) * ((asMat ψ)ᴴ * asMat ψ) t t = b * ((asMat ψ)ᴴ * asMat ψ) t t := fun t => by
    rw [mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ψ (s, t) = 0
    · simp [asMat, h, conjTranspose_apply]
    · rw [(hs (s, t) h).2]
  simp only [this]
  rw [← Finset.mul_sum]
  have h2 : ∑ t, ((asMat ψ)ᴴ * asMat ψ) t t = trace ((asMat ψ)ᴴ * asMat ψ) := rfl
  rw [h2, norm_eq, h1]; simp

/-- Filling the lowest levels: `μ` is any level and `N ≥ 0` lifts everything below `μ` up to it. -/
lemma filled {A N γ : Matrix (Fin L) (Fin L) ℂ} {μ : ℝ} {a : ℕ} (hN : N.PosSemidef)
    (hA : (A - (μ : ℂ) • 1 + N).PosSemidef) (h0 : γ.PosSemidef) (h1 : (1 - γ).PosSemidef) (ht : trace γ = a) :
    μ * a - (trace N).re ≤ (trace (A * γ)).re := by
  have k1 := tr_psd_mul hA h0
  have k2 := tr_psd_mul hN h1
  rw [Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul, ht] at k1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub] at k2
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re] at k1 k2
  linarith

/-- **Hückel theory with a guarantee.** Choose numbers `m`, trial roots `q, q'` with their solutions `Y, Y'`, levels
`μ, μ'` and lifts `N, N'`. The number on the left can be computed from matrices of the size of the molecule; it lies
below the energy of every state with `a` electrons of spin up and `b` of spin down. -/
theorem guaranteed_floor (hu hd : Matrix (Fin L) (Fin L) ℂ) {U : Fin L → ℝ} (hU : ∀ i, 0 ≤ U i) (m : Fin L → ℝ)
    {q q' N N' : Matrix (Fin L) (Fin L) ℂ} (hq : q.PosSemidef) (hq' : q'.PosSemidef)
    {Y Y' : Fin L → Matrix (Fin L) (Fin L) ℂ} (hY : ∀ i, (Y i).PosSemidef) (hY' : ∀ i, (Y' i).PosSemidef)
    (e : ∀ i, q * Y i + Y i * q = Matrix.single i i 1) (e' : ∀ i, q' * Y' i + Y' i * q' = Matrix.single i i 1)
    {μ μ' : ℝ} (hN : N.PosSemidef) (hN' : N'.PosSemidef) (hA : (trialH hu U m q Y - (μ : ℂ) • 1 + N).PosSemidef)
    (hA' : (trialH hd U m q' Y' - (μ' : ℂ) • 1 + N').PosSemidef) {a b : ℕ} {ψ : Conf L → ℂ} (hs : Sec a b ψ)
    (h1 : wt ψ = 1) :
    (μ * a - (trace N).re) + (μ' * b - (trace N').re) - ∑ i, U i * m i ^ 2 / 2 ≤ energy (hubH hu hd U) ψ := by
  have k := trial_floor hu hd hU m hq hq' hY hY' e e' h1
  have k1 := filled hN hA (bondU_psd ψ) (bondU_le h1) (tr_bondU hs h1)
  have k2 := filled hN' hA' (bondD_psd ψ) (bondD_le h1) (tr_bondD hs h1)
  linarith

/-- **The floor of a molecule.** A number below Müller's expression for all admissible pairs of one-electron matrices
lies below the energy of every state. -/
theorem mueller_floor (hu hd : Matrix (Fin L) (Fin L) ℂ) {U : Fin L → ℝ} (hU : ∀ i, 0 ≤ U i) {a b : ℕ} {F : ℝ}
    (hF : ∀ γu γd : Matrix (Fin L) (Fin L) ℂ, γu.PosSemidef → (1 - γu).PosSemidef → trace γu = a →
      γd.PosSemidef → (1 - γd).PosSemidef → trace γd = b → F ≤ mueller hu hd U γu γd)
    {ψ : Conf L → ℂ} (hs : Sec a b ψ) (h1 : wt ψ = 1) : F ≤ energy (hubH hu hd U) ψ :=
  (hF _ _ (bondU_psd ψ) (bondU_le h1) (tr_bondU hs h1) (bondD_psd ψ) (bondD_le h1) (tr_bondD hs h1)).trans
    (mueller_below hu hd hU h1)
end VIF
