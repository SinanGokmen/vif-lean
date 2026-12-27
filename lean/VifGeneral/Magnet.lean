import VifGeneral.SpinReflection
/-! # The magnet, part 1: states of a molecule as matrices

A state of the electrons at half filling is written as a matrix `Ψ`: rows are the sets of atoms that carry a
spin-up electron, columns the sets of atoms that carry a spin-down *hole*. In this picture hopping acts from
the left and from the right, and the repulsion on an atom becomes `-U_i · dn_i Ψ dn_i`. This is the setting of
E. H. Lieb, Phys. Rev. Lett. 62, 1201 (1989). -/
set_option linter.unusedSectionVars false
open Matrix Module ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.Magnet
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

abbrev Occ (L : ℕ) := Finset (Fin L)
abbrev Mat (L : ℕ) := Matrix (Occ L) (Occ L) ℂ

/-- a real matrix read as a complex one -/
noncomputable def toC (A : Matrix (Occ L) (Occ L) ℝ) : Mat L := A.map (algebraMap ℝ ℂ)

lemma toC_apply (A : Matrix (Occ L) (Occ L) ℝ) (s t : Occ L) : toC A s t = (A s t : ℂ) := rfl
lemma toC_mul (A B : Matrix (Occ L) (Occ L) ℝ) : toC (A * B) = toC A * toC B := by
  unfold toC; exact Matrix.map_mul
lemma toC_star (A : Matrix (Occ L) (Occ L) ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; rw [conjTranspose_apply, toC_apply, toC_apply, transpose_apply]; simp
lemma toC_add (A B : Matrix (Occ L) (Occ L) ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC_apply]

lemma hop_transpose (i j : Fin L) : (hop i j)ᵀ = hop j i := by
  unfold hop; rw [transpose_mul, transpose_transpose]

/-- A molecule: atoms `0 … L-1` of two colours `±1`, lines between atoms of different colour with strengths
`b l > 0`, a repulsion `U i > 0` between two electrons on the same atom, and all atoms connected. -/
structure Molecule (L : ℕ) (ℓ : Type) where
  hd : ℓ → Fin L
  tl : ℓ → Fin L
  b : ℓ → ℝ
  U : Fin L → ℝ
  col : Fin L → ℝ
  hne : ∀ l, hd l ≠ tl l
  hb : ∀ l, 0 < b l
  hU : ∀ i, 0 < U i
  hc : ∀ k, col k * col k = 1
  ho : ∀ l, col (hd l) * col (tl l) = -1
  conn : ∀ i j, Relation.ReflTransGen
    (fun i j => ∃ l, (hd l = i ∧ tl l = j) ∨ (hd l = j ∧ tl l = i)) i j

noncomputable def nrm (Ψ : Mat L) : ℝ := (trace (Ψᴴ * Ψ)).re

/-- `Ψ` has `a` electrons of spin up and `a` holes of spin down -/
def Supp (a : ℕ) (Ψ : Mat L) : Prop := ∀ s t, Ψ s t ≠ 0 → s.card = a ∧ t.card = a

lemma nrm_eq (Ψ : Mat L) : nrm Ψ = ∑ s, ∑ t, ‖Ψ s t‖ ^ 2 := by
  unfold nrm
  rw [trace_mul_comm]; exact (wt_trace Ψ).symm
lemma nrm_nonneg (Ψ : Mat L) : 0 ≤ nrm Ψ := by
  rw [nrm_eq]; positivity
lemma nrm_zero {Ψ : Mat L} (h : nrm Ψ = 0) : Ψ = 0 := by
  rw [nrm_eq] at h
  ext s t
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h s (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h1 t (Finset.mem_univ _)
  simpa using h2
lemma nrm_pos {Ψ : Mat L} (h : Ψ ≠ 0) : 0 < nrm Ψ :=
  lt_of_le_of_ne (nrm_nonneg Ψ) fun h0 => h (nrm_zero h0.symm)

/-- occupation of atom `i`, measured from one half -/
noncomputable def dn (i : Fin L) : Mat L := diagonal fun s => (occ i s : ℂ)
lemma dn_herm (i : Fin L) : (dn i)ᴴ = dn i := by
  unfold dn; rw [diagonal_conjTranspose]; congr 1; ext s; simp

/-- real part of the inner product of two states -/
noncomputable def ip (Φ Ψ : Mat L) : ℂ := trace (Φᴴ * Ψ)
lemma ip_add (Φ Ψ Ψ' : Mat L) : ip Φ (Ψ + Ψ') = ip Φ Ψ + ip Φ Ψ' := by
  unfold ip; rw [Matrix.mul_add, trace_add]
lemma ip_neg (Φ Ψ : Mat L) : ip Φ (-Ψ) = -ip Φ Ψ := by unfold ip; rw [Matrix.mul_neg, trace_neg]
lemma ip_sub (Φ Ψ Ψ' : Mat L) : ip Φ (Ψ - Ψ') = ip Φ Ψ - ip Φ Ψ' := by
  rw [sub_eq_add_neg, ip_add, ip_neg, sub_eq_add_neg]
lemma ip_smul (z : ℂ) (Φ Ψ : Mat L) : ip Φ (z • Ψ) = z * ip Φ Ψ := by
  unfold ip; rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
lemma ip_sum {ι : Type} (s : Finset ι) (Φ : Mat L) (Ψ : ι → Mat L) : ip Φ (∑ i ∈ s, Ψ i) = ∑ i ∈ s, ip Φ (Ψ i) := by
  unfold ip; rw [Matrix.mul_sum, trace_sum]
lemma ip_star (Φ Ψ : Mat L) : ip Ψ Φ = conj (ip Φ Ψ) := by
  unfold ip; rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
/-- operators on the left and on the right move to the other side -/
lemma ip_left (A Φ Ψ : Mat L) : ip Φ (A * Ψ) = ip (Aᴴ * Φ) Ψ := by
  unfold ip; rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma ip_right (A Φ Ψ : Mat L) : ip Φ (Ψ * A) = ip (Φ * Aᴴ) Ψ := by
  unfold ip
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
lemma ip_self (Ψ : Mat L) : (ip Ψ Ψ).re = nrm Ψ := rfl

namespace Molecule
variable (m : Molecule L ℓ)

/-- hopping of electrons of one spin -/
noncomputable def kin : Matrix (Occ L) (Occ L) ℝ := ∑ l, m.b l • (hop (m.hd l) (m.tl l) + hop (m.tl l) (m.hd l))
noncomputable def K : Mat L := toC m.kin

/-- the Hamiltonian acting on a state written as a matrix -/
noncomputable def ham (Ψ : Mat L) : Mat L := -(m.K * Ψ + Ψ * m.K) - ∑ i, (m.U i : ℂ) • (dn i * Ψ * dn i)
noncomputable def en (Ψ : Mat L) : ℝ := (ip Ψ (m.ham Ψ)).re

lemma kin_transpose : m.kinᵀ = m.kin := by
  unfold kin
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [transpose_smul, transpose_add, hop_transpose, hop_transpose, add_comm]

lemma K_herm : m.Kᴴ = m.K := by unfold K; rw [toC_star, kin_transpose]

lemma K_eq : m.K = ∑ l, (m.b l : ℂ) • (toC (hop (m.hd l) (m.tl l)) + toC (hop (m.tl l) (m.hd l))) := by
  ext s t
  rw [K, toC_apply, kin, Matrix.sum_apply, Matrix.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, toC_apply, toC_apply]
  simp

lemma ham_add (Φ Ψ : Mat L) : m.ham (Φ + Ψ) = m.ham Φ + m.ham Ψ := by
  unfold ham
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]; abel
lemma ham_smul (z : ℂ) (Ψ : Mat L) : m.ham (z • Ψ) = z • m.ham Ψ := by
  unfold ham
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_neg, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
lemma ham_star (Ψ : Mat L) : (m.ham Ψ)ᴴ = m.ham Ψᴴ := by
  unfold ham
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_add, conjTranspose_mul, K_herm,
    conjTranspose_sum, conjTranspose_smul, dn_herm]
  congr 1
  · abel
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_assoc]

/-- the Hamiltonian is symmetric -/
lemma ham_symm (Φ Ψ : Mat L) : ip Φ (m.ham Ψ) = ip (m.ham Φ) Ψ := by
  have e : ∀ Φ Ψ : Mat L, ip Φ (m.ham Ψ) =
      -(ip (m.K * Φ) Ψ + ip (Φ * m.K) Ψ) - ∑ i, (m.U i : ℂ) * ip (dn i * Φ * dn i) Ψ := fun Φ Ψ => by
    unfold ham
    rw [ip_sub, ip_neg, ip_add, ip_left, ip_right, K_herm, ip_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ip_smul, ip_right, ip_left, dn_herm, Matrix.mul_assoc]
  have e' : ∀ Φ Ψ : Mat L, ip Φ (m.ham Ψ) =
      -(ip Φ (m.K * Ψ) + ip Φ (Ψ * m.K)) - ∑ i, (m.U i : ℂ) * ip Φ (dn i * Ψ * dn i) := fun Φ Ψ => by
    unfold ham
    rw [ip_sub, ip_neg, ip_add, ip_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ip_smul _ _ _
  rw [ip_star Ψ (m.ham Φ), e', e]
  simp only [map_sub, map_neg, map_add, map_sum, map_mul, Complex.conj_ofReal, ← ip_star]

/-- the energy of the matrix state is the energy of the electrons -/
theorem energy_hole (Ψ : Mat L) :
    energy (molH m.hd m.tl m.b (fun _ => 1) (fun _ => 1) (hubW m.U)) (hole m.col Ψ) = m.en Ψ := by
  have e : energy (molH m.hd m.tl m.b (fun _ => 1) (fun _ => 1) (hubW m.U)) (hole m.col Ψ) =
      -∑ i, m.U i * dens (occ i) Ψ
        - ∑ l, m.b l * (2 * lineE 1 (hopU (m.hd l) (m.tl l)) (st Ψ)
          + 2 * lineE 1 (hopD (m.hd l) (m.tl l)) (st Ψ)) := by
    rw [energy_molH, hubW_hole m.hc]; unfold gain
    congr 1
    exact Finset.sum_congr rfl fun l _ => by
      rw [hole_up m.hc, hole_down m.hc _ _ _ (m.hne l) (m.ho l), map_one]
  have tU : ∀ i j : Fin L, lineE 1 (hopU i j) (st Ψ) = (ip Ψ (toC (hop i j) * Ψ)).re := fun i j => by
    rw [lineU_mat, ip, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [trace, diag, mul_apply (M := toC _), one_mul]; rfl
  have tU' : ∀ i j : Fin L, lineE 1 (hopU i j) (st Ψ) = (ip Ψ (toC (hop j i) * Ψ)).re := fun i j => by
    rw [tU, ip_left, toC_star, hop_transpose, ip_star, Complex.conj_re]
  have tD : ∀ i j : Fin L, lineE 1 (hopD i j) (st Ψ) = (ip Ψ (Ψ * toC (hop j i))).re := fun i j => by
    rw [lineD_mat, ip, ← Matrix.mul_assoc, trace_mul_comm, ← hop_transpose]
    simp only [trace, diag, mul_apply (M := toC _), one_mul]
    rw [Finset.sum_comm]
    rfl
  have tD' : ∀ i j : Fin L, lineE 1 (hopD i j) (st Ψ) = (ip Ψ (Ψ * toC (hop i j))).re := fun i j => by
    rw [tD, ip_right, toC_star, hop_transpose, ip_star, Complex.conj_re]
  have dT : ∀ i, dens (occ i) Ψ = (ip Ψ (dn i * Ψ * dn i)).re := fun i => by
    rw [dens_trace, ip]
    change (trace (Ψ * dn i * (Ψᴴ * dn i))).re = _
    rw [trace_mul_comm, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
  have hk : (ip Ψ (m.K * Ψ)).re = ∑ l, m.b l * (2 * lineE 1 (hopU (m.hd l) (m.tl l)) (st Ψ)) := by
    rw [K_eq, Matrix.sum_mul, ip_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, ip_smul, Complex.re_ofReal_mul, Matrix.add_mul, ip_add, Complex.add_re,
      ← tU (m.hd l) (m.tl l), ← tU' (m.hd l) (m.tl l)]
    ring
  have hk' : (ip Ψ (Ψ * m.K)).re = ∑ l, m.b l * (2 * lineE 1 (hopD (m.hd l) (m.tl l)) (st Ψ)) := by
    rw [K_eq, Matrix.mul_sum, ip_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, ip_smul, Complex.re_ofReal_mul, Matrix.mul_add, ip_add, Complex.add_re,
      ← tD' (m.hd l) (m.tl l), ← tD (m.hd l) (m.tl l)]
    ring
  have hu : (ip Ψ (∑ i, (m.U i : ℂ) • (dn i * Ψ * dn i))).re = ∑ i, m.U i * dens (occ i) Ψ := by
    rw [ip_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ip_smul, Complex.re_ofReal_mul, dT]
  rw [e, en, ham, ip_sub, ip_neg, ip_add, Complex.sub_re, Complex.neg_re, Complex.add_re, hk, hk', hu,
    ← Finset.sum_add_distrib]
  simp only [mul_add]; ring

/-! ## The lowest state in a sector -/

lemma supp_add {a : ℕ} {Φ Ψ : Mat L} (h : Supp a Φ) (h' : Supp a Ψ) : Supp a (Φ + Ψ) := fun s t hst => by
  by_cases h1 : Φ s t = 0
  · exact h' s t (by intro h2; exact hst (by rw [Matrix.add_apply, h1, h2, add_zero]))
  · exact h s t h1
lemma supp_smul {a : ℕ} {Ψ : Mat L} (z : ℂ) (h : Supp a Ψ) : Supp a (z • Ψ) := fun s t hst =>
  h s t (by intro h2; exact hst (by rw [Matrix.smul_apply, h2, smul_zero]))
lemma supp_star {a : ℕ} {Ψ : Mat L} (h : Supp a Ψ) : Supp a Ψᴴ := fun s t hst => by
  have := h t s (by intro h2; exact hst (by rw [conjTranspose_apply, h2, star_zero]))
  exact ⟨this.2, this.1⟩

/-- hopping keeps the number of electrons -/
lemma K_card {s t : Occ L} (h : m.K s t ≠ 0) : s.card = t.card := by
  by_contra hne
  refine h ?_
  rw [K, toC_apply, kin, Matrix.sum_apply]
  have z : ∀ i j, i ≠ j → hop i j s t = 0 := fun i j hij => by
    rw [hop_apply i j hij]
    split_ifs with hc
    · exfalso; apply hne
      obtain ⟨h1, h2, h3⟩ := hc
      rw [h3, Finset.card_insert_of_notMem (fun h' => h2 (Finset.mem_of_mem_erase h')),
        Finset.card_erase_of_mem h1]
      have := Finset.card_pos.2 ⟨j, h1⟩; omega
    · rfl
  rw [Finset.sum_eq_zero fun l _ => ?_]
  · simp
  · rw [Matrix.smul_apply, Matrix.add_apply, z _ _ (m.hne l), z _ _ (m.hne l).symm]; simp

lemma supp_ham {a : ℕ} {Ψ : Mat L} (h : Supp a Ψ) : Supp a (m.ham Ψ) := by
  intro s t hst
  by_contra hne
  apply hst
  have z : ∀ s t, ¬(s.card = a ∧ t.card = a) → Ψ s t = 0 := fun s t h' => by
    by_contra h0; exact h' (h s t h0)
  have k1 : (m.K * Ψ) s t = 0 := by
    rw [mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hk : m.K s r = 0
    · rw [hk, zero_mul]
    · rw [z r t (by rwa [← m.K_card hk]), mul_zero]
  have k2 : (Ψ * m.K) s t = 0 := by
    rw [mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hk : m.K r t = 0
    · rw [hk, mul_zero]
    · rw [z s r (by rwa [m.K_card hk]), zero_mul]
  have k3 : ∀ i, (dn i * Ψ * dn i : Mat L) s t = 0 := fun i => by
    unfold dn; rw [mul_diagonal, diagonal_mul, z s t hne]; simp
  unfold ham
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, k1, k2, Matrix.sum_apply,
    Finset.sum_eq_zero fun i _ => by rw [Matrix.smul_apply, k3, smul_zero]]
  simp

/-- `e` is a lower bound for the energy in the sector with `a` spin-up electrons -/
def Floor (a : ℕ) (e : ℝ) : Prop := ∀ Φ, Supp a Φ → e * nrm Φ ≤ m.en Φ

lemma en_add_smul (Φ Ψ : Mat L) (t : ℝ) :
    m.en (Ψ + (t : ℂ) • Φ) = m.en Ψ + 2 * t * (ip Φ (m.ham Ψ)).re + t ^ 2 * m.en Φ := by
  have c : ∀ (z : ℂ) (Φ Ψ : Mat L), ip (z • Φ) Ψ = conj z * ip Φ Ψ := fun z Φ Ψ => by
    rw [ip_star, ip_smul, map_mul, ← ip_star]
  have d : ∀ Φ Φ' Ψ : Mat L, ip (Φ + Φ') Ψ = ip Φ Ψ + ip Φ' Ψ := fun Φ Φ' Ψ => by
    rw [ip_star, ip_add, map_add, ← ip_star, ← ip_star]
  unfold en
  rw [ham_add, ham_smul, ip_add, ip_smul, d, d, c, c, Complex.conj_ofReal]
  have e : (ip Ψ (m.ham Φ)).re = (ip Φ (m.ham Ψ)).re := by
    rw [ham_symm, ip_star, Complex.conj_re]
  simp only [Complex.add_re, Complex.re_ofReal_mul, mul_add, e]; ring
lemma nrm_add_smul (Φ Ψ : Mat L) (t : ℝ) :
    nrm (Ψ + (t : ℂ) • Φ) = nrm Ψ + 2 * t * (ip Φ Ψ).re + t ^ 2 * nrm Φ := by
  have c : ∀ (z : ℂ) (Φ Ψ : Mat L), ip (z • Φ) Ψ = conj z * ip Φ Ψ := fun z Φ Ψ => by
    rw [ip_star, ip_smul, map_mul, ← ip_star]
  have d : ∀ Φ Φ' Ψ : Mat L, ip (Φ + Φ') Ψ = ip Φ Ψ + ip Φ' Ψ := fun Φ Φ' Ψ => by
    rw [ip_star, ip_add, map_add, ← ip_star, ← ip_star]
  rw [← ip_self, ← ip_self, ← ip_self, ip_add, ip_smul, d, d, c, c, Complex.conj_ofReal]
  have e : (ip Ψ Φ).re = (ip Φ Ψ).re := by rw [ip_star, Complex.conj_re]
  simp only [Complex.add_re, Complex.re_ofReal_mul, mul_add, e]; ring

/-- **A state that reaches the floor solves the Schrödinger equation.** -/
theorem lowest_solves {a : ℕ} {e : ℝ} (hf : m.Floor a e) {Ψ : Mat L} (hs : Supp a Ψ)
    (he : m.en Ψ = e * nrm Ψ) : m.ham Ψ = (e : ℂ) • Ψ := by
  set G := m.ham Ψ - (e : ℂ) • Ψ with hG
  have sG : Supp a G := by
    rw [hG, sub_eq_add_neg, ← neg_one_smul ℂ]
    exact supp_add (m.supp_ham hs) (supp_smul _ (supp_smul _ hs))
  have h1 : (ip G (m.ham Ψ)).re - e * (ip G Ψ).re = nrm G := by
    rw [← ip_self G]; conv_rhs => rw [hG, ip_sub, ip_smul]
    rw [Complex.sub_re, Complex.re_ofReal_mul]
  have h2 : ∀ t : ℝ, 0 ≤ 2 * t * nrm G + t ^ 2 * (m.en G - e * nrm G) := fun t => by
    have := hf _ (supp_add hs (supp_smul (t : ℂ) sG))
    rw [en_add_smul, nrm_add_smul, he] at this
    linear_combination this + 2 * t * h1
  have hC : 0 ≤ m.en G - e * nrm G := sub_nonneg.2 (hf G sG)
  have hn := nrm_nonneg G
  have : nrm G = 0 := by
    by_contra h0
    have hp : 0 < nrm G := lt_of_le_of_ne hn (Ne.symm h0)
    set C := m.en G - e * nrm G
    have := h2 (-(nrm G) / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have e1 : 2 * (-(nrm G) / (C + 1)) * nrm G + (-(nrm G) / (C + 1)) ^ 2 * C
        = -(nrm G ^ 2) * (C + 2) / (C + 1) ^ 2 := by field_simp; ring
    rw [e1] at this
    have h3 : -(nrm G ^ 2) * (C + 2) / (C + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · have : 0 < nrm G ^ 2 := by positivity
        nlinarith
      · positivity
    linarith
  exact sub_eq_zero.1 (nrm_zero this)

lemma en_of_solves {e : ℝ} {Ψ : Mat L} (h : m.ham Ψ = (e : ℂ) • Ψ) : m.en Ψ = e * nrm Ψ := by
  rw [en, h, ip_smul, Complex.re_ofReal_mul, ip_self]
end Molecule

/-! ## Electrons can reach every arrangement -/

/-- Let `Z` be a property of occupation sets that survives moving one electron along a line `r`. On a
connected molecule it survives moving an electron from any atom to any empty atom. -/
lemma move_far {r : Fin L → Fin L → Prop} {Z : Finset (Fin L) → Prop}
    (hZ : ∀ s i j, r j i → j ∈ s → i ∉ s → Z s → Z (insert i (s.erase j)))
    {j i : Fin L} (h : Relation.ReflTransGen r j i) :
    ∀ s : Finset (Fin L), j ∈ s → i ∉ s → Z s → Z (insert i (s.erase j)) := by
  induction h with
  | refl => intro s h1 h2; exact absurd h1 h2
  | @tail k i hk hki ih =>
    intro s hj hi hs
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    by_cases hkj : k = j
    · subst hkj; exact hZ s i k hki hj hi hs
    by_cases hks : k ∈ s
    · -- first the electron on `k` goes to `i`, then the one on `j` to `k`
      have h1 := hZ s i k hki hks hi hs
      have hki' : k ≠ i := fun h => hi (h ▸ hks)
      have h2 := ih (insert i (s.erase k)) (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hkj, hj⟩))
        (by simp [hki']) h1
      convert h2 using 1
      ext x; simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases x1 : x = i
      · subst x1; simp [Ne.symm hji]
      by_cases x2 : x = k
      · subst x2; simp [hkj, hks]
      by_cases x3 : x = j
      · subst x3; simp [x1, x2]
      · simp [x1, x2, x3]
    · have h1 := ih s hj hks hs
      by_cases hki' : k = i
      · rwa [← hki']
      have h2 := hZ (insert k (s.erase j)) i k hki (Finset.mem_insert_self _ _)
        (by simp [Ne.symm hki', hi]) h1
      convert h2 using 1
      ext x; simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases x1 : x = i
      · simp [x1]
      by_cases x2 : x = k
      · subst x2; simp [x1, hks]
      · simp [x1, x2]

lemma reach_all {r : Fin L → Fin L → Prop} {Z : Finset (Fin L) → Prop}
    (hZ : ∀ s i j, r j i → j ∈ s → i ∉ s → Z s → Z (insert i (s.erase j)))
    (hr : ∀ i j, Relation.ReflTransGen r i j) {s t : Finset (Fin L)} (h : s.card = t.card) (hs : Z s) : Z t := by
  induction hn : (s \ t).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h0 : s \ t = ∅
    · have : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.1 h0
      rwa [← Finset.eq_of_subset_of_card_le this h.ge]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h0
      have hc : (t \ s).card = (s \ t).card := by
        have a := Finset.card_sdiff_add_card_inter s t
        have b := Finset.card_sdiff_add_card_inter t s
        rw [Finset.inter_comm] at b; omega
      have h1 : (t \ s).Nonempty := by
        rw [← Finset.card_pos, hc]; exact Finset.card_pos.2 ⟨j, hj⟩
      obtain ⟨i, hi⟩ := h1
      rw [Finset.mem_sdiff] at hi hj
      have h2 := move_far hZ (hr j i) s hj.1 hi.2 hs
      have hij : i ∉ s.erase j := fun h => hi.2 (Finset.mem_of_mem_erase h)
      refine ih _ ?_ (s := insert i (s.erase j)) ?_ h2 rfl
      · rw [← hn]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
          rcases hx.1 with h | h
          · exact absurd (h ▸ hi.1) hx.2
          · exact Finset.mem_sdiff.2 ⟨h.2, hx.2⟩
        · intro hsub
          have := hsub (Finset.mem_sdiff.2 hj)
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at this
          rcases this.1 with h | h
          · exact hj.2 (h ▸ hi.1)
          · exact h.1 rfl
      · rw [Finset.card_insert_of_notMem hij, Finset.card_erase_of_mem hj.1, ← h]
        have := Finset.card_pos.2 ⟨j, hj.1⟩; omega

/-! ## Kernels of positive states -/

/-- the part of a vector on the configurations that agree with `s` on the atoms `T` -/
noncomputable def cut (s : Finset (Fin L)) (T : Finset (Fin L)) (v : Finset (Fin L) → ℂ) : Finset (Fin L) → ℂ :=
  fun t => if ∀ i ∈ T, (i ∈ t ↔ i ∈ s) then v t else 0

lemma cut_insert (s T : Finset (Fin L)) (v : Finset (Fin L) → ℂ) (i : Fin L) (t : Finset (Fin L)) :
    cut s (insert i T) v t = if (i ∈ t ↔ i ∈ s) then cut s T v t else 0 := by
  have ag : (∀ k ∈ insert i T, (k ∈ t ↔ k ∈ s)) ↔ (i ∈ t ↔ i ∈ s) ∧ ∀ k ∈ T, (k ∈ t ↔ k ∈ s) := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
  unfold cut
  by_cases h : i ∈ t ↔ i ∈ s
  · rw [ite_eq_left h]
    by_cases h' : ∀ k ∈ T, (k ∈ t ↔ k ∈ s)
    · rw [ite_eq_left h', ite_eq_left (ag.2 ⟨h, h'⟩)]
    · rw [ite_eq_right h', ite_eq_right fun h2 => h' (ag.1 h2).2]
  · rw [ite_eq_right h, ite_eq_right fun h2 => h (ag.1 h2).1]

/-- A space of vectors that is mapped into itself by all occupation numbers contains with every vector `v`
all configurations that occur in `v`. -/
lemma basis_in {P : (Finset (Fin L) → ℂ) → Prop} (h0 : ∀ u v, P u → P v → P (u + v))
    (h1 : ∀ (z : ℂ) v, P v → P (z • v)) (hd : ∀ i v, P v → P (fun s => (occ i s : ℂ) * v s))
    {v : Finset (Fin L) → ℂ} (hv : P v) {s : Finset (Fin L)} (hs : v s ≠ 0) : P (Pi.single s 1) := by
  have key : ∀ T : Finset (Fin L), P (cut s T v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => convert hv using 1; ext t; simp [cut]
    | insert i T hi ih =>
      by_cases his : i ∈ s
      · have := h0 _ _ (h1 (1 / 2) _ ih) (hd i _ ih)
        convert this using 1
        ext t
        rw [cut_insert, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        generalize cut s T v t = c
        by_cases hit : i ∈ t <;> (simp [occ, his, hit]; try ring)
      · have := h0 _ _ (h1 (1 / 2) _ ih) (h1 (-1) _ (hd i _ ih))
        convert this using 1
        ext t
        rw [cut_insert, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        generalize cut s T v t = c
        by_cases hit : i ∈ t <;> (simp [occ, his, hit]; try ring)
  have h2 := h1 (v s)⁻¹ _ (key Finset.univ)
  convert h2 using 1
  ext t
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : t = s
  · subst h
    have : cut t Finset.univ v t = v t := by unfold cut; simp
    rw [this, inv_mul_cancel₀ hs, Pi.single_eq_same]
  · have : ¬ ∀ i ∈ Finset.univ, (i ∈ t ↔ i ∈ s) := fun h' => h (Finset.ext fun i => h' i (Finset.mem_univ i))
    have h3 : cut s Finset.univ v t = 0 := by unfold cut; exact ite_eq_right this
    rw [h3, mul_zero, Pi.single_eq_of_ne h]
end VIF.Magnet
