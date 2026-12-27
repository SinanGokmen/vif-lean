import VifGeneral.Guarantee
/-! # Holes, bond orders and ionic structures

* The same bound holds for holes, so each atom may use whichever of the two is better.
* Bond orders need ionic structures: the bond orders at an atom are limited by how often the atom is empty or doubly
  filled. Hückel theory of alternant molecules reaches the limit.
* An atom that is never empty and never doubly filled has no bond orders at all. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
section general
variable {X Y ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- holes obey the same rule as electrons -/
theorem Removes.holes {c : ι → Matrix X X ℂ} (hc : Removes c) : Removes fun i => (c i)ᴴ := fun i j => by
  have h := hc j i
  rw [conjTranspose_conjTranspose, add_comm, h]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

lemma num_holes {c : ι → Matrix X X ℂ} (hc : Removes c) (i : ι) : num (fun i => (c i)ᴴ) i = 1 - num c i := by
  have h := hc i i
  unfold num; rw [conjTranspose_conjTranspose]
  rw [ite_eq_left rfl] at h; rw [← h]; abel

/-- **One orbital, hole version.** `f` is the root of the one-hole matrix. -/
theorem one_orbital_holes {c : ι → Matrix X X ℂ} (hc : Removes c) {A : Matrix X X ℂ} (hA : A.PosSemidef)
    (h1 : trace (A * A) = 1) {f : Matrix ι ι ℂ} (hf : f.PosSemidef) (hγ : f * f = oneE (fun i => (c i)ᴴ) (A * A))
    (i : ι) : (trace (A * num c i * (A * num c i))).re ≤ (f i i).re ^ 2 - 1 + 2 * (oneE c (A * A) i i).re := by
  have h := one_orbital hc.holes hA hf hγ i
  have hAA : (A * A).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self A; rwa [hA.isHermitian.eq] at this
  have er := charge_eq c hAA i
  rw [num_holes hc] at h
  have : trace (A * (1 - num c i) * (A * (1 - num c i)))
      = trace (A * A) - 2 * trace (A * A * num c i) + trace (A * num c i * (A * num c i)) := by
    have t1 : trace (A * num c i * A) = trace (A * A * num c i) := by rw [trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub, ← Matrix.mul_assoc]
    rw [t1]; ring
  rw [this, h1, er] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im] at h
  linarith

/-- the rule for two removals -/
def Alternates (c : ι → Matrix X X ℂ) : Prop := ∀ i j, c i * c j + c j * c i = 0

/-- **Bond orders of one orbital.** In any state the squares of its bond orders add up to at most
(weight with the orbital filled) × (weight with the orbital empty). -/
theorem bonds_le {c : ι → Matrix X X ℂ} (hc : Removes c) (ha : Alternates c) {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef)
    (i : ι) : ∑ j ∈ Finset.univ.erase i, ‖oneE c ρ i j‖ ^ 2 ≤
      (trace (ρ * num c i)).re * (trace (ρ * (1 - num c i))).re := by
  obtain ⟨M, hM⟩ := psd_factor hρ
  set v : ι → ℂ := fun j => if j = i then 0 else conj (oneE c ρ i j) with hv
  set N : ℝ := ∑ j ∈ Finset.univ.erase i, ‖oneE c ρ i j‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
  have vv : star v ⬝ᵥ v = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hN, hv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    push_cast
    simp only [ite_true, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp only [RCLike.star_def, Complex.conj_conj]
    exact Complex.mul_conj' _
  -- number operator commutes with removals elsewhere
  have cii : c i * c i = 0 := by
    have := ha i i; rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hb := hc i i
  rw [ite_eq_left rfl] at hb
  have hn : ∀ j, j ≠ i → num c i * c j = c j * num c i := fun j hj => by
    have h1 := ha i j
    have h2 := hc j i
    rw [ite_eq_right hj] at h2
    unfold num
    have h1' : c i * c j = -(c j * c i) := eq_neg_of_add_eq_zero_left h1
    have h2' : (c i)ᴴ * c j = -(c j * (c i)ᴴ) := eq_neg_of_add_eq_zero_right h2
    rw [Matrix.mul_assoc, h1', Matrix.mul_neg, ← Matrix.mul_assoc, h2', Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hnv : num c i * mix c v = mix c v * num c i := by
    unfold mix; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j = i
    · simp [hv, e]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hn j e]
  have nc : num c i * c i = 0 := by unfold num; rw [Matrix.mul_assoc, cii, Matrix.mul_zero]
  have cn : c i * num c i = c i := by
    unfold num
    have : c i * (c i)ᴴ * c i + (c i)ᴴ * c i * c i = c i := by rw [← Matrix.add_mul, hb, Matrix.one_mul]
    rw [Matrix.mul_assoc (c i)ᴴ, cii, Matrix.mul_zero, add_zero] at this
    rw [← Matrix.mul_assoc]; exact this
  have ns := num_star c i
  have nn : num c i * num c i = num c i := by
    unfold num at cn ⊢; rw [Matrix.mul_assoc, cn]
  -- the sum of squares as one trace
  have e1 : (N : ℂ) = trace (c i * ρ * (mix c v)ᴴ) := by
    rw [mix_star]
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hv, ite_true, zero_mul, zero_add, hN]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact (Complex.conj_mul' _).symm
  -- put the two weights in
  set P : Matrix X X ℂ := M * num c i * (c i)ᴴ with hP
  set Q : Matrix X X ℂ := M * (1 - num c i) * (mix c v)ᴴ with hQ
  have e2 : trace (Pᴴ * Q) = (N : ℂ) := by
    rw [e1, hP, hQ]
    have s1 : (M * num c i * (c i)ᴴ)ᴴ = c i * Mᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ns, ← Matrix.mul_assoc, cn]
    have s2 : (1 - num c i) * (mix c v)ᴴ = (mix c v)ᴴ * (1 - num c i) := by
      have := congrArg conjTranspose hnv
      rw [conjTranspose_mul, conjTranspose_mul, ns] at this
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, this]
    rw [s1, Matrix.mul_assoc M, s2, hM]
    have : trace (c i * Mᴴ * (M * ((mix c v)ᴴ * (1 - num c i)))) = trace ((1 - num c i) * c i * (Mᴴ * M) * (mix c v)ᴴ) := by
      rw [show c i * Mᴴ * (M * ((mix c v)ᴴ * (1 - num c i))) = (c i * (Mᴴ * M) * (mix c v)ᴴ) * (1 - num c i) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.sub_mul, nc, Matrix.one_mul, sub_zero]
  have b1 : (trace (Pᴴ * P)).re ≤ (trace (ρ * num c i)).re := by
    have hrel : trace (Pᴴ * P) = trace ((M * num c i)ᴴ * (M * num c i) * ((c i)ᴴ * c i)) := by
      rw [hP, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hz : trace (ρ * num c i) = trace ((M * num c i)ᴴ * (M * num c i) * ((c i)ᴴ * c i)) := by
      change _ = trace ((M * num c i)ᴴ * (M * num c i) * num c i)
      rw [conjTranspose_mul, ns, hM]
      calc trace (Mᴴ * M * num c i) = trace (Mᴴ * M * num c i * num c i) := by rw [Matrix.mul_assoc (Mᴴ * M) (num c i) (num c i), nn]
        _ = trace (num c i * (Mᴴ * M * num c i)) := trace_mul_comm _ _
        _ = trace (num c i * (Mᴴ * M * (num c i * num c i))) := by rw [nn]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hrel, hz]
  have b2 : (trace (Qᴴ * Q)).re ≤ N * (trace (ρ * (1 - num c i))).re := by
    set R : Matrix X X ℂ := M * (1 - num c i) with hR
    have s : (1 - num c i)ᴴ = 1 - num c i := by rw [conjTranspose_sub, conjTranspose_one, ns]
    have ss : (1 - num c i) * (1 - num c i) = 1 - num c i := by
      have : (1 - num c i) * (1 - num c i) = 1 - num c i - num c i + num c i * num c i := by noncomm_ring
      rw [this, nn]; abel
    have r1 : trace (Rᴴ * R) = trace (ρ * (1 - num c i)) := by
      rw [hR, conjTranspose_mul, s, hM]
      calc trace ((1 - num c i) * Mᴴ * (M * (1 - num c i))) = trace ((1 - num c i) * (Mᴴ * M * (1 - num c i))) := by
            simp only [Matrix.mul_assoc]
        _ = trace (Mᴴ * M * (1 - num c i) * (1 - num c i)) := trace_mul_comm _ _
        _ = _ := by rw [Matrix.mul_assoc (Mᴴ * M) (1 - num c i) (1 - num c i), ss]
    have r2 : trace (Qᴴ * Q) + trace ((R * mix c v)ᴴ * (R * mix c v)) = (N : ℂ) * trace (Rᴴ * R) := by
      have a1 : trace (Qᴴ * Q) = trace (Rᴴ * R * ((mix c v)ᴴ * mix c v)) := by
        rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have a2 : trace ((R * mix c v)ᴴ * (R * mix c v)) = trace (Rᴴ * R * (mix c v * (mix c v)ᴴ)) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [a1, a2, ← trace_add, ← Matrix.mul_add, add_comm, mix_car hc, vv]; simp
    have r3 := tr_star_mul (R * mix c v)
    have r4 := congrArg Complex.re r2
    rw [Complex.add_re, Complex.re_ofReal_mul, r1] at r4
    linarith
  -- Cauchy–Schwarz
  have k : ∀ x : ℝ, 0 ≤ (trace (Qᴴ * Q)).re + 2 * x * N + x ^ 2 * (trace (Pᴴ * P)).re := by
    intro x
    have z := tr_star_mul (Q + (x : ℂ) • P)
    have ex : (Q + (x : ℂ) • P)ᴴ * (Q + (x : ℂ) • P) = Qᴴ * Q + (x : ℂ) • (Pᴴ * Q)ᴴ + (x : ℂ) • (Pᴴ * Q)
        + ((x : ℂ) * x) • (Pᴴ * P) := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul Pᴴ, conjTranspose_conjTranspose,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, RCLike.star_def, Complex.conj_ofReal]
      module
    rw [ex, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul, ← tr_conj, e2] at z
    simp only [smul_eq_mul, RCLike.star_def, Complex.add_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.conj_ofReal, Complex.ofReal_re] at z
    linarith
  have dd := discrim_le_zero (a := (trace (Pᴴ * P)).re) (b := 2 * N) (c := (trace (Qᴴ * Q)).re)
    fun x => by have := k x; nlinarith
  unfold discrim at dd
  have p0 := tr_star_mul P
  have q0 := tr_star_mul Q
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    have f1 : 0 ≤ (trace (ρ * num c i)).re := p0.trans b1
    have f2 : 0 ≤ (trace (ρ * (1 - num c i))).re := by
      have : (1 - num c i).PosSemidef := by
        have h := hb; rw [show (1 : Matrix X X ℂ) - num c i = c i * (c i)ᴴ by unfold num; rw [← hb]; abel]
        exact posSemidef_self_mul_conjTranspose _
      exact tr_psd_mul hρ this
    exact mul_nonneg f1 f2
  · have f : N * N ≤ (trace (ρ * num c i)).re * (N * (trace (ρ * (1 - num c i))).re) :=
      calc N * N ≤ (trace (Pᴴ * P)).re * (trace (Qᴴ * Q)).re := by nlinarith
        _ ≤ _ := mul_le_mul b1 b2 q0 (p0.trans b1)
    nlinarith
end general
end VIF
