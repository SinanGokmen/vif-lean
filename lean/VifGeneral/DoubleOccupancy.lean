import VifGeneral.OneOrbital
/-! # How often two electrons meet on one atom

A state of spin-up and spin-down electrons is a matrix `Ψ`: rows are the states of the spin-up electrons, columns
those of the spin-down electrons (or of everything else in the molecule). -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {X Y ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

lemma root_exists {A : Matrix X X ℂ} (h : A.PosSemidef) : ∃ P : Matrix X X ℂ, P.PosSemidef ∧ P * P = A :=
  ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A h.nonneg⟩

/-- The two absolute values of a rectangular matrix, and the matrix itself between them. -/
theorem two_roots (Ψ : Matrix X Y ℂ) : ∃ (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ), P.PosSemidef ∧ Q.PosSemidef ∧
    P * P = Ψ * Ψᴴ ∧ Q * Q = Ψᴴ * Ψ ∧ (fromBlocks P Ψ Ψᴴ Q).PosSemidef := by
  obtain ⟨P, pP, sP⟩ := root_exists (posSemidef_self_mul_conjTranspose Ψ)
  obtain ⟨Q, pQ, sQ⟩ := root_exists (posSemidef_conjTranspose_mul_self Ψ)
  refine ⟨P, Q, pP, pQ, sP, sQ, ?_⟩
  obtain ⟨A, hA⟩ := psd_factor pP
  obtain ⟨B, hB⟩ := psd_factor pQ
  have pD : (fromBlocks P 0 0 Q).PosSemidef := by
    have : fromBlocks P 0 0 Q = (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hA, hB]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have hH : (-(fromBlocks 0 Ψ Ψᴴ 0) : Matrix (X ⊕ Y) (X ⊕ Y) ℂ)ᴴ = -(fromBlocks 0 Ψ Ψᴴ 0) := by
    rw [conjTranspose_neg, fromBlocks_conjTranspose]; simp
  have h := below_of_square hH pD (by
    rw [fromBlocks_multiply, neg_mul_neg, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sP, sQ, sub_self]
    exact PosSemidef.zero)
  have e : fromBlocks P 0 0 Q - -(fromBlocks 0 Ψ Ψᴴ 0) = fromBlocks P Ψ Ψᴴ Q := by
    rw [sub_neg_eq_add, fromBlocks_add]; simp
  rwa [e] at h

lemma tr_blocks (A : Matrix X X ℂ) (B : Matrix X Y ℂ) (C : Matrix Y X ℂ) (D : Matrix Y Y ℂ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

/-- Cauchy–Schwarz between the two sides of a state. -/
theorem two_sides {Ψ : Matrix X Y ℂ} {P : Matrix X X ℂ} {Q : Matrix Y Y ℂ} (h : (fromBlocks P Ψ Ψᴴ Q).PosSemidef)
    {M : Matrix X X ℂ} {N : Matrix Y Y ℂ} (hM : Mᴴ = M) (hN : Nᴴ = N) :
    (trace (Ψ * N * Ψᴴ * M)).re ^ 2 ≤ (trace (P * M * (P * M))).re * (trace (Q * N * (Q * N))).re := by
  set a := (trace (P * M * (P * M))).re
  set b := (trace (Q * N * (Q * N))).re
  set d := (trace (Ψ * N * Ψᴴ * M)).re with hd
  have k : ∀ x : ℝ, 0 ≤ a + 2 * x * d + x ^ 2 * b := by
    intro x
    have hZ : (fromBlocks M 0 0 ((x : ℂ) • N))ᴴ = fromBlocks M 0 0 ((x : ℂ) • N) := by
      rw [fromBlocks_conjTranspose]; simp [hM, hN]
    have k := trace_square_nonneg h hZ
    rw [fromBlocks_multiply, fromBlocks_multiply, tr_blocks] at k
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] at k
    have e1 : trace (Ψ * N * (Ψᴴ * M)) = trace (Ψ * N * Ψᴴ * M) := by simp only [Matrix.mul_assoc]
    have e2 : trace (Ψᴴ * M * (Ψ * N)) = trace (Ψ * N * Ψᴴ * M) := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [e1, e2] at k
    linarith
  have h1 := discrim_le_zero (a := b) (b := 2 * d) (c := a) fun x => by have := k x; nlinarith
  unfold discrim at h1; nlinarith

/-- number operators are Hermitian -/
lemma num_star (c : ι → Matrix X X ℂ) (i : ι) : (num c i)ᴴ = num c i := by unfold num; simp [conjTranspose_mul]

lemma tr_real {A : Matrix X X ℂ} (h : Aᴴ = A) : trace A = ((trace A).re : ℂ) := by
  have k := trace_conjTranspose A; rw [h] at k
  exact (Complex.conj_eq_iff_re.1 k.symm).symm

/-- the charge of orbital `i` as an average of the number operator -/
lemma charge_eq (c : ι → Matrix X X ℂ) {ρ : Matrix X X ℂ} (h : ρ.PosSemidef) (i : ι) :
    trace (ρ * num c i) = ((oneE c ρ i i).re : ℂ) := by
  have a : oneE c ρ i i = trace (ρ * num c i) := by
    unfold oneE num; rw [of_apply, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  have b := (oneE_psd c h).isHermitian.coe_re_apply_self i
  rw [← a]; exact b.symm

/-- spread of the number of electrons, measured through the root of the state -/
lemma spread_root (c : ι → Matrix X X ℂ) {P : Matrix X X ℂ} (pP : P.PosSemidef) (h1 : trace (P * P) = 1) (i : ι) :
    (trace (P * (num c i - ((oneE c (P * P) i i).re : ℂ) • 1) * (P * (num c i - ((oneE c (P * P) i i).re : ℂ) • 1)))).re
      = (trace (P * num c i * (P * num c i))).re - (oneE c (P * P) i i).re ^ 2 := by
  have hPP : (P * P).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self P; rwa [pP.isHermitian.eq] at this
  have er := charge_eq c hPP i
  set r := (oneE c (P * P) i i).re
  have : trace (P * (num c i - (r : ℂ) • 1) * (P * (num c i - (r : ℂ) • 1)))
      = trace (P * num c i * (P * num c i)) - (r : ℂ) * trace (P * P * num c i) * 2 + r * r * trace (P * P) := by
    have t1 : trace (P * num c i * P) = trace (P * P * num c i) := by rw [trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub,
      trace_smul, smul_eq_mul, ← Matrix.mul_assoc]
    rw [t1]; ring
  rw [this, er, h1]; norm_cast; simp; ring

lemma shift_star (c : ι → Matrix X X ℂ) (i : ι) (r : ℝ) :
    (num c i - (r : ℂ) • (1 : Matrix X X ℂ))ᴴ = num c i - (r : ℂ) • 1 := by
  rw [conjTranspose_sub, num_star, conjTranspose_smul]; simp

/-- the charge never exceeds the diagonal entry of the root -/
lemma charge_le_root {c : ι → Matrix X X ℂ} (hc : Removes c) {P : Matrix X X ℂ} (pP : P.PosSemidef)
    (h1 : trace (P * P) = 1) {g : Matrix ι ι ℂ} (hg : g.PosSemidef) (e : g * g = oneE c (P * P)) (i : ι) :
    (oneE c (P * P) i i).re ^ 2 ≤ (g i i).re ^ 2 := by
  have a := trace_square_nonneg pP (shift_star c i (oneE c (P * P) i i).re)
  rw [spread_root c pP h1 i] at a
  linarith [one_orbital hc pP hg e i]

/-- **The box.** Take any state `Ψ` of length one, an orbital `i` of the first kind of electrons and an orbital `k`
of the second kind. Let `r, r'` be their charges, `g, g'` the roots of the two one-electron matrices, and `D` the
probability that both orbitals are filled. Then `|D - r r'|² ≤ (g_ii² - r²) (g'_kk² - r'²)`. -/
theorem meeting_box {c : ι → Matrix X X ℂ} {d : κ → Matrix Y Y ℂ} (hc : Removes c) (hd : Removes d)
    (Ψ : Matrix X Y ℂ) (h1 : trace (Ψᴴ * Ψ) = 1) {g : Matrix ι ι ℂ} {g' : Matrix κ κ ℂ} (hg : g.PosSemidef)
    (hg' : g'.PosSemidef) (e : g * g = oneE c (Ψ * Ψᴴ)) (e' : g' * g' = oneE d (Ψᴴ * Ψ)) (i : ι) (k : κ) :
    ((trace (Ψ * num d k * Ψᴴ * num c i)).re - (oneE c (Ψ * Ψᴴ) i i).re * (oneE d (Ψᴴ * Ψ) k k).re) ^ 2 ≤
      ((g i i).re ^ 2 - (oneE c (Ψ * Ψᴴ) i i).re ^ 2) * ((g' k k).re ^ 2 - (oneE d (Ψᴴ * Ψ) k k).re ^ 2) := by
  obtain ⟨P, Q, pP, pQ, sP, sQ, pB⟩ := two_roots Ψ
  have h1' : trace (Ψ * Ψᴴ) = 1 := by rw [trace_mul_comm]; exact h1
  have a1 := spread_root c pP (by rw [sP]; exact h1') i
  have a2 := spread_root d pQ (by rw [sQ]; exact h1) k
  have b1 := one_orbital hc pP hg (by rw [e, sP]) i
  have b2 := one_orbital hd pQ hg' (by rw [e', sQ]) k
  have er := charge_eq c (posSemidef_self_mul_conjTranspose Ψ) i
  have er' := charge_eq d (posSemidef_conjTranspose_mul_self Ψ) k
  rw [sP] at a1; rw [sQ] at a2
  set r := (oneE c (Ψ * Ψᴴ) i i).re
  set r' := (oneE d (Ψᴴ * Ψ) k k).re
  have hM := shift_star c i r
  have hN := shift_star d k r'
  have s := two_sides pB hM hN
  have c3 : (trace (Ψ * (num d k - (r' : ℂ) • 1) * Ψᴴ * (num c i - (r : ℂ) • 1))).re
      = (trace (Ψ * num d k * Ψᴴ * num c i)).re - r * r' := by
    have : trace (Ψ * (num d k - (r' : ℂ) • 1) * Ψᴴ * (num c i - (r : ℂ) • 1))
        = trace (Ψ * num d k * Ψᴴ * num c i) - (r' : ℂ) * trace (Ψ * Ψᴴ * num c i)
          - r * trace (Ψᴴ * Ψ * num d k) + r * r' * trace (Ψ * Ψᴴ) := by
      have t1 : trace (Ψ * num d k * Ψᴴ) = trace (Ψᴴ * Ψ * num d k) := by
        rw [trace_mul_comm, Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub,
        trace_smul, smul_eq_mul]
      rw [t1]; ring
    rw [this, er, er', h1']; norm_cast; simp; ring
  rw [a1, a2, c3] at s
  have p1 := trace_square_nonneg pP hM
  have p2 := trace_square_nonneg pQ hN
  rw [a1] at p1; rw [a2] at p2
  exact s.trans (mul_le_mul (by linarith) (by linarith) p2 (by linarith))

/-- **A lower limit for double occupancy** that needs the one-electron matrix only. -/
theorem meeting_lower {c : ι → Matrix X X ℂ} {d : κ → Matrix Y Y ℂ} (hc : Removes c) (hd : Removes d)
    (Ψ : Matrix X Y ℂ) (h1 : trace (Ψᴴ * Ψ) = 1) {g : Matrix ι ι ℂ} {g' : Matrix κ κ ℂ} (hg : g.PosSemidef)
    (hg' : g'.PosSemidef) (e : g * g = oneE c (Ψ * Ψᴴ)) (e' : g' * g' = oneE d (Ψᴴ * Ψ)) (i : ι) (k : κ) :
    ((oneE c (Ψ * Ψᴴ) i i).re + (oneE d (Ψᴴ * Ψ) k k).re) ^ 2 / 2 - ((g i i).re ^ 2 + (g' k k).re ^ 2) / 2 ≤
      (trace (Ψ * num d k * Ψᴴ * num c i)).re := by
  have h := meeting_box hc hd Ψ h1 hg hg' e e' i k
  obtain ⟨P, Q, pP, pQ, sP, sQ, -⟩ := two_roots Ψ
  have h1' : trace (Ψ * Ψᴴ) = 1 := by rw [trace_mul_comm]; exact h1
  have p1 := charge_le_root hc pP (by rw [sP]; exact h1') hg (by rw [e, sP]) i
  have p2 := charge_le_root hd pQ (by rw [sQ]; exact h1) hg' (by rw [e', sQ]) k
  rw [sP] at p1; rw [sQ] at p2
  generalize (oneE c (Ψ * Ψᴴ) i i).re = r at *
  generalize (oneE d (Ψᴴ * Ψ) k k).re = r' at *
  generalize (trace (Ψ * num d k * Ψᴴ * num c i)).re = D at *
  have := abs_le_of_sq_le_sq (a := D - r * r') (b := ((g i i).re ^ 2 - r ^ 2 + ((g' k k).re ^ 2 - r' ^ 2)) / 2)
    (by nlinarith [sq_nonneg ((g i i).re ^ 2 - r ^ 2 - ((g' k k).re ^ 2 - r' ^ 2))]) (by linarith)
  nlinarith [(abs_le.1 this).1]

/-- **An upper limit for double occupancy** that needs the one-electron matrix only. -/
theorem meeting_upper {c : ι → Matrix X X ℂ} {d : κ → Matrix Y Y ℂ} (hc : Removes c) (hd : Removes d)
    (Ψ : Matrix X Y ℂ) (h1 : trace (Ψᴴ * Ψ) = 1) {g : Matrix ι ι ℂ} {g' : Matrix κ κ ℂ} (hg : g.PosSemidef)
    (hg' : g'.PosSemidef) (e : g * g = oneE c (Ψ * Ψᴴ)) (e' : g' * g' = oneE d (Ψᴴ * Ψ)) (i : ι) (k : κ) :
    (trace (Ψ * num d k * Ψᴴ * num c i)).re ≤
      ((g i i).re ^ 2 + (g' k k).re ^ 2) / 2 - ((oneE c (Ψ * Ψᴴ) i i).re - (oneE d (Ψᴴ * Ψ) k k).re) ^ 2 / 2 := by
  have h := meeting_box hc hd Ψ h1 hg hg' e e' i k
  obtain ⟨P, Q, pP, pQ, sP, sQ, -⟩ := two_roots Ψ
  have h1' : trace (Ψ * Ψᴴ) = 1 := by rw [trace_mul_comm]; exact h1
  have p1 := charge_le_root hc pP (by rw [sP]; exact h1') hg (by rw [e, sP]) i
  have p2 := charge_le_root hd pQ (by rw [sQ]; exact h1) hg' (by rw [e', sQ]) k
  rw [sP] at p1; rw [sQ] at p2
  generalize (oneE c (Ψ * Ψᴴ) i i).re = r at *
  generalize (oneE d (Ψᴴ * Ψ) k k).re = r' at *
  generalize (trace (Ψ * num d k * Ψᴴ * num c i)).re = D at *
  have := abs_le_of_sq_le_sq (a := D - r * r') (b := ((g i i).re ^ 2 - r ^ 2 + ((g' k k).re ^ 2 - r' ^ 2)) / 2)
    (by nlinarith [sq_nonneg ((g i i).re ^ 2 - r ^ 2 - ((g' k k).re ^ 2 - r' ^ 2))]) (by linarith)
  nlinarith [(abs_le.1 this).2]
end VIF
