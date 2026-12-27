import VifGeneral.SpinReflection
/-! # One orbital: what the one-electron matrix says about correlated electrons

`ρ` is any state of many electrons, `γ` its one-electron matrix (charges on the diagonal, bond orders beside it).
The theorem of this file bounds a true many-electron quantity by a number read from `γ` alone:

`Tr (√ρ n √ρ n) ≤ ((√γ)_ii)²`,   `n` = number of electrons in orbital `i`.

Only the anticommutation rule is used, so the space may be the whole Fock space, one sector of it, or either of
them with anything else attached. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- `c i` removes an electron from orbital `i`: the anticommutation rule of Jordan and Wigner. -/
def Removes (c : ι → Matrix X X ℂ) : Prop :=
  ∀ i j, c i * (c j)ᴴ + (c j)ᴴ * c i = if i = j then 1 else 0

/-- number of electrons in orbital `i` -/
def num (c : ι → Matrix X X ℂ) (i : ι) : Matrix X X ℂ := (c i)ᴴ * c i

/-- the one-electron matrix of a state `ρ`: charges on the diagonal, bond orders beside it -/
def oneE (c : ι → Matrix X X ℂ) (ρ : Matrix X X ℂ) : Matrix ι ι ℂ := of fun j k => trace (c j * ρ * (c k)ᴴ)

/-- removing an electron from the mixed orbital `v` -/
def mix (c : ι → Matrix X X ℂ) (v : ι → ℂ) : Matrix X X ℂ := ∑ k, star (v k) • c k

lemma mix_star (c : ι → Matrix X X ℂ) (v : ι → ℂ) : (mix c v)ᴴ = ∑ k, v k • (c k)ᴴ := by
  unfold mix; rw [conjTranspose_sum]; simp

lemma mix_car {c : ι → Matrix X X ℂ} (hc : Removes c) (v : ι → ℂ) :
    mix c v * (mix c v)ᴴ + (mix c v)ᴴ * mix c v = (star v ⬝ᵥ v) • (1 : Matrix X X ℂ) := by
  have h : mix c v * (mix c v)ᴴ + (mix c v)ᴴ * mix c v
      = ∑ j, ∑ k, (star (v j) * v k) • (c j * (c k)ᴴ + (c k)ᴴ * c j) := by
    rw [mix_star]; unfold mix
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => v i • (c i)ᴴ * star (v j) • c j), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add, mul_comm (v k)]
  rw [h]
  simp only [hc _ _, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul]; rfl

lemma tr_star_mul (M : Matrix X X ℂ) : 0 ≤ (trace (Mᴴ * M)).re := by
  have h := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  exact (Complex.le_def.1 h).1

lemma tr_conj (M : Matrix X X ℂ) : star (trace M) = trace Mᴴ := (trace_conjTranspose M).symm

/-- quadratic form of the one-electron matrix -/
lemma oneE_quad (c : ι → Matrix X X ℂ) (ρ : Matrix X X ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (oneE c ρ *ᵥ v) = trace (mix c v * ρ * (mix c v)ᴴ) := by
  rw [mix_star]; unfold mix
  simp only [dotProduct, mulVec, oneE, of_apply, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma oneE_star (c : ι → Matrix X X ℂ) {ρ : Matrix X X ℂ} (h : ρᴴ = ρ) : (oneE c ρ)ᴴ = oneE c ρ := by
  ext j k
  rw [conjTranspose_apply]; unfold oneE; rw [of_apply, of_apply, tr_conj]
  simp [conjTranspose_mul, h, Matrix.mul_assoc]

lemma oneE_psd (c : ι → Matrix X X ℂ) {ρ : Matrix X X ℂ} (h : ρ.PosSemidef) : (oneE c ρ).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (oneE_star c h.isHermitian.eq) fun v => by
    rw [oneE_quad]; exact (h.mul_mul_conjTranspose_same _).trace_nonneg

/-- A Hermitian matrix whose square lies below `g²`, `g ≥ 0`, lies itself below `g`. -/
lemma below_of_square {B g : Matrix ι ι ℂ} (hB : Bᴴ = B) (hg : g.PosSemidef) (h : (g * g - B * B).PosSemidef) :
    (g - B).PosSemidef := by
  have sB : IsSelfAdjoint B := hB
  have h1 : B * B ≤ g * g := Matrix.le_iff.2 h
  have h2 := CFC.sqrt_le_sqrt _ _ h1
  rw [CFC.sqrt_mul_self g hg.nonneg] at h2
  have h3 : CFC.abs B = CFC.sqrt (B * B) := by unfold CFC.abs; rw [sB.star_eq]
  have h4 : B ≤ CFC.abs B := by
    have := CFC.abs_sub_self B sB
    rw [← sub_nonneg, this]; exact smul_nonneg (by norm_num) (CFC.negPart_nonneg B)
  exact Matrix.le_iff.1 (h4.trans (h3 ▸ h2))

/-- **One orbital.** For every state `ρ = A²` of many electrons, correlated or not, and every orbital `i`,
`Tr (√ρ n √ρ n)` is at most the square of the diagonal entry of the root of the one-electron matrix. -/
theorem one_orbital {c : ι → Matrix X X ℂ} (hc : Removes c) {A : Matrix X X ℂ} (hA : A.PosSemidef)
    {g : Matrix ι ι ℂ} (hg : g.PosSemidef) (hγ : g * g = oneE c (A * A)) (i : ι) :
    (trace (A * num c i * (A * num c i))).re ≤ (g i i).re ^ 2 := by
  have hAh : Aᴴ = A := hA.isHermitian.eq
  set Y : Matrix X X ℂ := c i * A * (c i)ᴴ with hY
  have hYh : Yᴴ = Y := by rw [hY]; simp [conjTranspose_mul, hAh, Matrix.mul_assoc]
  have eT : trace (A * num c i * (A * num c i)) = trace (Y * Y) := by
    unfold num; rw [hY]
    calc trace (A * ((c i)ᴴ * c i) * (A * ((c i)ᴴ * c i)))
        = trace (A * (c i)ᴴ * c i * A * (c i)ᴴ * c i) := by simp only [Matrix.mul_assoc]
      _ = trace (c i * (A * (c i)ᴴ * c i * A * (c i)ᴴ)) := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  set T : ℝ := (trace (Y * Y)).re with hT
  have hT0 : 0 ≤ T := by have := tr_star_mul Y; rwa [hYh] at this
  have hTc : trace (Y * Y) = (T : ℂ) := by
    have h := tr_conj (Y * Y); rw [conjTranspose_mul, hYh] at h
    exact (Complex.conj_eq_iff_re.1 h).symm
  rw [eT]; change T ≤ _
  -- the comparison matrix
  set B : Matrix ι ι ℂ := of fun j k => trace (Y * c j * A * (c k)ᴴ) with hB
  have hBh : Bᴴ = B := by
    ext j k
    rw [conjTranspose_apply, hB, of_apply, of_apply, tr_conj]
    have : (Y * c k * A * (c j)ᴴ)ᴴ = c j * A * (c k)ᴴ * Y := by
      simp [conjTranspose_mul, hAh, hYh, Matrix.mul_assoc]
    rw [this, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hBq : ∀ u v : ι → ℂ, star u ⬝ᵥ (B *ᵥ v) = trace (Y * mix c u * A * (mix c v)ᴴ) := by
    intro u v
    rw [mix_star]; unfold mix
    simp only [dotProduct, mulVec, hB, of_apply, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, smul_eq_mul, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have key : ∀ v : ι → ℂ, (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)).re ≤ T * (star v ⬝ᵥ (oneE c (A * A) *ᵥ v)).re := by
    intro v
    set u := B *ᵥ v with hu
    have e1 : star u ⬝ᵥ u = trace (Y * mix c u * A * (mix c v)ᴴ) := by rw [← hBq u v]
    set N : ℝ := (star u ⬝ᵥ u).re with hN
    have hN0 : 0 ≤ N := (Complex.le_def.1 (dotProduct_star_self_nonneg u)).1
    have hNc : star u ⬝ᵥ u = (N : ℂ) := by
      have := (Complex.le_def.1 (dotProduct_star_self_nonneg u)).2
      apply Complex.ext <;> simp [hN]; exact this.symm
    -- the length of `c(u)† Y` is at most `|u| |Y|`
    have b1 : (trace (((mix c u)ᴴ * Y)ᴴ * ((mix c u)ᴴ * Y))).re ≤ N * T := by
      have h1 : trace (((mix c u)ᴴ * Y)ᴴ * ((mix c u)ᴴ * Y)) + trace ((mix c u * Y)ᴴ * (mix c u * Y))
          = (N : ℂ) * T := by
        rw [← trace_add]
        have : ((mix c u)ᴴ * Y)ᴴ * ((mix c u)ᴴ * Y) + (mix c u * Y)ᴴ * (mix c u * Y)
            = Y * (mix c u * (mix c u)ᴴ + (mix c u)ᴴ * mix c u) * Y := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hYh, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
        rw [this, mix_car hc, hNc]; simp [hTc]
      have h2 := tr_star_mul (mix c u * Y)
      have h3 := congrArg Complex.re h1
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
      linarith
    have b2 : (star v ⬝ᵥ (oneE c (A * A) *ᵥ v)).re = (trace ((A * (mix c v)ᴴ)ᴴ * (A * (mix c v)ᴴ))).re := by
      rw [oneE_quad]; congr 2; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hAh, Matrix.mul_assoc]
    rw [b2]
    set Q : ℝ := (trace ((A * (mix c v)ᴴ)ᴴ * (A * (mix c v)ᴴ))).re with hQ
    have hQ0 : 0 ≤ Q := tr_star_mul _
    -- positivity of `‖ x c(u)† Y - A c(v)† ‖²`
    have sq : ∀ x : ℝ, 0 ≤ x ^ 2 * (N * T) - 2 * x * N + Q := by
      intro x
      have h := tr_star_mul ((x : ℂ) • ((mix c u)ᴴ * Y) - A * (mix c v)ᴴ)
      have ex : ((x : ℂ) • ((mix c u)ᴴ * Y) - A * (mix c v)ᴴ)ᴴ * ((x : ℂ) • ((mix c u)ᴴ * Y) - A * (mix c v)ᴴ)
          = ((x : ℂ) * x) • (((mix c u)ᴴ * Y)ᴴ * ((mix c u)ᴴ * Y))
            - (x : ℂ) • (Y * mix c u * A * (mix c v)ᴴ) - (x : ℂ) • (Y * mix c u * A * (mix c v)ᴴ)ᴴ
            + (A * (mix c v)ᴴ)ᴴ * (A * (mix c v)ᴴ) := by
        simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hYh, hAh,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
          RCLike.star_def, Complex.conj_ofReal]
        module
      rw [ex, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, ← tr_conj, ← e1, hNc] at h
      simp only [smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h
      nlinarith [mul_le_mul_of_nonneg_left b1 (mul_self_nonneg x)]
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0] at sq ⊢
      by_contra hcon
      have hNp : 0 < N := by nlinarith
      have := sq ((Q + 1) / (2 * N))
      have e : 2 * ((Q + 1) / (2 * N)) * N = Q + 1 := by field_simp
      nlinarith
    · have := sq (1 / T)
      have e : (1 / T) ^ 2 * (N * T) - 2 * (1 / T) * N + Q = Q - N / T := by field_simp; ring
      rw [e] at this
      have h5 : N / T ≤ Q := by linarith
      rw [div_le_iff₀ h0] at h5; linarith
  set t : ℝ := Real.sqrt T with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t * t = T := Real.mul_self_sqrt hT0
  have hgh : gᴴ = g := hg.isHermitian.eq
  have hle : (((t : ℂ) • g) * ((t : ℂ) • g) - B * B).PosSemidef := by
    have e : ((t : ℂ) • g) * ((t : ℂ) • g) = (T : ℂ) • oneE c (A * A) := by
      rw [smul_mul_smul_comm, hγ, ← Complex.ofReal_mul, htt]
    rw [e]
    have hO : (oneE c (A * A))ᴴ = oneE c (A * A) := oneE_star c (by rw [conjTranspose_mul, hAh])
    have hH : ((T : ℂ) • oneE c (A * A) - B * B).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hBh, hO]; simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    have im := hH.im_star_dotProduct_mulVec_self v
    have eB : star v ⬝ᵥ ((B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← mulVec_mulVec, star_mulVec, hBh, dotProduct_mulVec]
    refine Complex.le_def.2 ⟨?_, by simpa using im.symm⟩
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, eB, Complex.zero_re, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    linarith [key v]
  have htg : ((t : ℂ) • g).PosSemidef := by
    have : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht0
    exact hg.smul this
  have h1 := (below_of_square hBh htg hle).diag_nonneg (i := i)
  have h2 : B i i = (T : ℂ) := by rw [hB, of_apply, ← hTc, hY]; simp only [Matrix.mul_assoc]
  have h3 := (Complex.le_def.1 h1).1
  rw [Matrix.sub_apply, h2, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.zero_re] at h3
  have hgi : 0 ≤ (g i i).re := (Complex.le_def.1 hg.diag_nonneg).1
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← htt, ← h0]; nlinarith
  · have : t ≤ (g i i).re := by
      by_contra hcon; rw [not_le] at hcon; nlinarith
    rw [← htt]; nlinarith
end VIF
