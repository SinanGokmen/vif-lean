import VifGeneral.EnergyFloor
/-! # Hückel theory with a guarantee

Every choice of trial matrices turns Müller's expression into an ordinary one-electron problem. The sum of the
lowest levels of that problem, minus a constant, is a guaranteed floor for the energy of all correlated states. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

lemma tr_psd_mul {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  obtain ⟨M, rfl⟩ := psd_factor hA
  have : trace (Mᴴ * M * B) = trace (M * B * Mᴴ) := by rw [Matrix.mul_assoc, trace_mul_comm]
  rw [this]
  exact (Complex.le_def.1 (hB.mul_mul_conjTranspose_same M).trace_nonneg).1

/-- **Tangent plane of the root.** `q ≥ 0` is any trial root and `Y ≥ 0` solves `q Y + Y q = |i⟩⟨i|`. Then
`((√γ)_ii)² ≤ 2 q_ii Tr (Y γ)` for every `γ ≥ 0`, with equality at `γ = q²`. -/
theorem root_tangent {ι : Type} [Fintype ι] [DecidableEq ι] {γ s q Y : Matrix ι ι ℂ} (hs : s.PosSemidef) (hsq : s * s = γ)
    (hq : q.PosSemidef) (hY : Y.PosSemidef) (i : ι) (h : q * Y + Y * q = Matrix.single i i 1) :
    (s i i).re ^ 2 ≤ 2 * (q i i).re * (trace (Y * γ)).re := by
  obtain ⟨M, hM⟩ := psd_factor hY
  have hsh := hs.isHermitian.eq
  have hqh := hq.isHermitian.eq
  have t1 : ∀ A : Matrix ι ι ℂ, trace (A * Matrix.single i i 1) = A i i := fun A => by
    rw [trace_mul_comm]; simp [trace, diag, mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and]
  -- `s_ii = 2 Re Tr (s q Y)`
  have e1 : (s i i).re = 2 * (trace ((M * q)ᴴ * (M * s))).re := by
    have a : s i i = trace (s * (q * Y)) + trace (s * (Y * q)) := by
      rw [← trace_add, ← Matrix.mul_add, h, t1]
    have b : trace (s * (Y * q)) = trace ((M * s)ᴴ * (M * q)) := by
      rw [hM, conjTranspose_mul, hsh]; simp only [Matrix.mul_assoc]
    have c : trace (s * (q * Y)) = trace ((M * q)ᴴ * (M * s)) := by
      rw [hM, conjTranspose_mul, hqh, trace_mul_comm]; simp only [Matrix.mul_assoc]
    have d : (trace ((M * s)ᴴ * (M * q))).re = (trace ((M * q)ᴴ * (M * s))).re := by
      have := trace_conjTranspose ((M * q)ᴴ * (M * s))
      rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
      rw [this]; simp
    rw [a, Complex.add_re, b, c, d]; ring
  have e2 : (trace ((M * q)ᴴ * (M * q))).re = (q i i).re / 2 := by
    have a : q i i = trace (q * (q * Y)) + trace (q * (Y * q)) := by
      rw [← trace_add, ← Matrix.mul_add, h, t1]
    have b : trace (q * (q * Y)) = trace (q * (Y * q)) := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have c : trace ((M * q)ᴴ * (M * q)) = trace (q * (Y * q)) := by
      rw [hM, conjTranspose_mul, hqh]; simp only [Matrix.mul_assoc]
    rw [c]; rw [b] at a; rw [a, Complex.add_re]; ring
  have e3 : (trace ((M * s)ᴴ * (M * s))).re = (trace (Y * γ)).re := by
    rw [conjTranspose_mul, hsh, hM, ← hsq]
    have : trace (s * Mᴴ * (M * s)) = trace (Mᴴ * M * (s * s)) := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [this]
  have k : ∀ x : ℝ, 0 ≤ (trace (Y * γ)).re + 2 * x * (trace ((M * q)ᴴ * (M * s))).re + x ^ 2 * ((q i i).re / 2) := by
    intro x
    have z := tr_star_mul (M * s + (x : ℂ) • (M * q))
    have ex : (M * s + (x : ℂ) • (M * q))ᴴ * (M * s + (x : ℂ) • (M * q)) = (M * s)ᴴ * (M * s)
        + (x : ℂ) • ((M * q)ᴴ * (M * s))ᴴ + (x : ℂ) • ((M * q)ᴴ * (M * s)) + ((x : ℂ) * x) • ((M * q)ᴴ * (M * q)) := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, RCLike.star_def, Complex.conj_ofReal]
      module
    rw [ex, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul, ← tr_conj] at z
    simp only [smul_eq_mul, RCLike.star_def, Complex.add_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.conj_re, e2, e3] at z
    linarith
  have dd := discrim_le_zero (a := (q i i).re / 2) (b := 2 * (trace ((M * q)ᴴ * (M * s))).re) (c := (trace (Y * γ)).re)
    fun x => by have := k x; nlinarith
  unfold discrim at dd
  rw [e1]; nlinarith

/-- The one-electron matrix of a trial: hopping, mean repulsion `m`, and the correlation term. -/
noncomputable def trialH (h : Matrix (Fin L) (Fin L) ℂ) (U m : Fin L → ℝ) (q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Fin L → Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  h + ∑ i, ((U i : ℂ) • ((m i : ℂ) • Matrix.single i i 1 - ((q i i).re : ℂ) • Y i))

lemma tr_trialH (h : Matrix (Fin L) (Fin L) ℂ) (U m : Fin L → ℝ) (q : Matrix (Fin L) (Fin L) ℂ)
    (Y : Fin L → Matrix (Fin L) (Fin L) ℂ) (γ : Matrix (Fin L) (Fin L) ℂ) :
    (trace (trialH h U m q Y * γ)).re = (trace (h * γ)).re
      + ∑ i, U i * (m i * (γ i i).re - (q i i).re * (trace (Y i * γ)).re) := by
  unfold trialH
  have t1 : ∀ i, trace (Matrix.single i i 1 * γ) = γ i i := fun i => by
    simp [trace, diag, mul_apply, Matrix.single, ite_and]
  rw [Matrix.add_mul, trace_add, Complex.add_re, Finset.sum_mul, trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_sub, trace_smul,
    trace_smul, t1]
  simp

/-- **Every trial gives a floor.** `m` is any set of numbers, `q, q'` any trial roots for the two spins. -/
theorem trial_floor (hu hd : Matrix (Fin L) (Fin L) ℂ) {U : Fin L → ℝ} (hU : ∀ i, 0 ≤ U i) (m : Fin L → ℝ)
    {q q' : Matrix (Fin L) (Fin L) ℂ} (hq : q.PosSemidef) (hq' : q'.PosSemidef)
    {Y Y' : Fin L → Matrix (Fin L) (Fin L) ℂ} (hY : ∀ i, (Y i).PosSemidef) (hY' : ∀ i, (Y' i).PosSemidef)
    (e : ∀ i, q * Y i + Y i * q = Matrix.single i i 1) (e' : ∀ i, q' * Y' i + Y' i * q' = Matrix.single i i 1)
    {ψ : Conf L → ℂ} (h1 : wt ψ = 1) :
    (trace (trialH hu U m q Y * bondU ψ)).re + (trace (trialH hd U m q' Y' * bondD ψ)).re - ∑ i, U i * m i ^ 2 / 2
      ≤ energy (hubH hu hd U) ψ := by
  refine le_trans ?_ (mueller_below hu hd hU h1)
  rw [tr_trialH, tr_trialH]; unfold mueller
  obtain ⟨a1, a2⟩ := root_root (bondU_psd ψ)
  obtain ⟨b1, b2⟩ := root_root (bondD_psd ψ)
  have k : ∀ i, U i * (m i * (bondU ψ i i).re - (q i i).re * (trace (Y i * bondU ψ)).re)
      + U i * (m i * (bondD ψ i i).re - (q' i i).re * (trace (Y' i * bondD ψ)).re) - U i * m i ^ 2 / 2
      ≤ U i * (((bondU ψ i i).re + (bondD ψ i i).re) ^ 2 / 2
        - ((CFC.sqrt (bondU ψ) i i).re ^ 2 + (CFC.sqrt (bondD ψ) i i).re ^ 2) / 2) := fun i => by
    have h1 := root_tangent a1 a2 hq (hY i) i (e i)
    have h2 := root_tangent b1 b2 hq' (hY' i) i (e' i)
    have h3 := sq_nonneg ((bondU ψ i i).re + (bondD ψ i i).re - m i)
    have : 0 ≤ U i * ((((bondU ψ i i).re + (bondD ψ i i).re) ^ 2 / 2
        - ((CFC.sqrt (bondU ψ) i i).re ^ 2 + (CFC.sqrt (bondD ψ) i i).re ^ 2) / 2)
        - (m i * (bondU ψ i i).re - (q i i).re * (trace (Y i * bondU ψ)).re
          + (m i * (bondD ψ i i).re - (q' i i).re * (trace (Y' i * bondD ψ)).re) - m i ^ 2 / 2)) :=
      mul_nonneg (hU i) (by linarith)
    nlinarith
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at s ⊢
  linarith
end VIF
