import VifGeneral.CorrelatedRing
/-! Interacting electrons on alternant molecules with any number of rings and side chains. The state is read
as a matrix (rows: spin up, columns: spin down). Its two absolute values are again states, one with equal
twists `u, u` and one with `v, v`, and together they are never higher in energy. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF

/-! ### Two absolute values of a matrix -/
section abs
variable {X : Type} [Fintype X] [DecidableEq X]

lemma psd_factor {A : Matrix X X ℂ} (hA : A.PosSemidef) : ∃ B : Matrix X X ℂ, A = Bᴴ * B := by
  have h : 0 ≤ A := hA.nonneg
  have hs : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  exact ⟨CFC.sqrt A, by rw [hs, CFC.sqrt_mul_sqrt_self A h]⟩

lemma blockDiag_nonneg {P Q : Matrix X X ℂ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ fromBlocks P 0 0 Q := by
  rw [Matrix.nonneg_iff_posSemidef] at *
  obtain ⟨A, rfl⟩ := psd_factor hP
  obtain ⟨B, rfl⟩ := psd_factor hQ
  have : fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) = (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem polar_pair (Ψ : Matrix X X ℂ) : ∃ P Q : Matrix X X ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
    P * P = Ψ * Ψᴴ ∧ Q * Q = Ψᴴ * Ψ ∧ (fromBlocks P Ψ Ψᴴ Q).PosSemidef := by
  have h1 : 0 ≤ Ψ * Ψᴴ := (Matrix.posSemidef_self_mul_conjTranspose Ψ).nonneg
  have h2 : 0 ≤ Ψᴴ * Ψ := (Matrix.posSemidef_conjTranspose_mul_self Ψ).nonneg
  set P := CFC.sqrt (Ψ * Ψᴴ) with hP
  set Q := CFC.sqrt (Ψᴴ * Ψ) with hQ
  have pP : 0 ≤ P := CFC.sqrt_nonneg _
  have pQ : 0 ≤ Q := CFC.sqrt_nonneg _
  have sP : P * P = Ψ * Ψᴴ := CFC.sqrt_mul_sqrt_self _ h1
  have sQ : Q * Q = Ψᴴ * Ψ := CFC.sqrt_mul_sqrt_self _ h2
  set Y : Matrix (X ⊕ X) (X ⊕ X) ℂ := fromBlocks 0 Ψ Ψᴴ 0 with hY
  have sY : IsSelfAdjoint Y := by
    change Yᴴ = Y; rw [hY, fromBlocks_conjTranspose]; simp
  have aY : CFC.abs Y = fromBlocks P 0 0 Q := by
    unfold CFC.abs
    refine CFC.sqrt_unique ?_ (blockDiag_nonneg pP pQ)
    rw [sY.star_eq, hY, fromBlocks_multiply, fromBlocks_multiply]; simp [sP, sQ]
  refine ⟨P, Q, pP.posSemidef, pQ.posSemidef, sP, sQ, ?_⟩
  have h := CFC.abs_add_self Y sY
  have e : fromBlocks P Ψ Ψᴴ Q = CFC.abs Y + Y := by rw [aY, hY, fromBlocks_add]; simp
  rw [e, h, ← Matrix.nonneg_iff_posSemidef, two_smul]
  exact add_nonneg (CFC.posPart_nonneg Y) (CFC.posPart_nonneg Y)

lemma trace_square_nonneg {A N : Matrix X X ℂ} (hA : A.PosSemidef) (hN : Nᴴ = N) :
    0 ≤ (trace (A * N * (A * N))).re := by
  obtain ⟨B, rfl⟩ := psd_factor hA
  have e : trace (Bᴴ * B * N * (Bᴴ * B * N)) = trace ((B * N * Bᴴ)ᴴ * (B * N * Bᴴ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hN]
    calc trace (Bᴴ * B * N * (Bᴴ * B * N)) = trace (Bᴴ * (B * N * Bᴴ * B * N)) := by
          simp only [Matrix.mul_assoc]
      _ = trace (B * N * Bᴴ * B * N * Bᴴ) := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  generalize B * N * Bᴴ = M
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have := Complex.conj_mul' (M j i)
  simp only [RCLike.star_def]; rw [this]; norm_cast; positivity

lemma trace_blocks (A B C D : Matrix X X ℂ) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

/-- interaction energy of a state-matrix through a density `d` -/
noncomputable def dens (d : X → ℝ) (Ψ : Matrix X X ℂ) : ℝ := ∑ s, ∑ t, d s * d t * ‖Ψ s t‖ ^ 2

lemma dens_trace (d : X → ℝ) (Ψ : Matrix X X ℂ) :
    dens d Ψ = (trace (Ψ * diagonal (fun s => (d s : ℂ)) * (Ψᴴ * diagonal fun s => (d s : ℂ)))).re := by
  unfold dens
  simp only [trace, diag, mul_apply (M := Ψ * _), mul_diagonal, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have := Complex.mul_conj' (Ψ s t)
  have e : Ψ s t * (d t : ℂ) * (star (Ψ s t) * (d s : ℂ)) = ((d s * d t * ‖Ψ s t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [← this]; simp only [RCLike.star_def]; ring
  rw [e, Complex.ofReal_re]

/-- The absolute values repel at least as much on average. -/
lemma dens_le (d : X → ℝ) {P Q Ψ : Matrix X X ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : (fromBlocks P Ψ Ψᴴ Q).PosSemidef) : 2 * dens d Ψ ≤ dens d P + dens d Q := by
  set D : Matrix X X ℂ := diagonal fun s => (d s : ℂ) with hD
  have hDh : Dᴴ = D := by rw [hD, diagonal_conjTranspose]; congr 1; ext1 s; simp
  have hN : (fromBlocks D 0 0 (-D))ᴴ = fromBlocks D 0 0 (-D) := by
    rw [fromBlocks_conjTranspose]; simp [hDh]
  have k := trace_square_nonneg h hN
  rw [fromBlocks_multiply, fromBlocks_multiply, trace_blocks] at k
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, trace_add,
    trace_neg, Complex.add_re, Complex.neg_re] at k
  rw [dens_trace, dens_trace, dens_trace, hP.isHermitian.eq, hQ.isHermitian.eq]
  have c : trace (Ψᴴ * D * (Ψ * D)) = trace (Ψ * D * (Ψᴴ * D)) := trace_mul_comm _ _
  rw [c] at k
  linarith
end abs

/-! ### States as matrices -/
section states
variable {L : ℕ}

/-- a matrix read as a state -/
def st (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : Conf L → ℂ := fun x => Ψ x.1 x.2

lemma sum_conf (F : Conf L → ℝ) : ∑ x, F x = ∑ s, ∑ t, F (s, t) := Fintype.sum_prod_type F

lemma lineU_mat (u : ℂ) (i j : Fin L) (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    lineE u (hopU i j) (st Ψ) = (∑ r, ∑ s, u * hop i j r s * (Ψ * Ψᴴ) s r).re := by
  unfold lineE; congr 1
  simp only [Fintype.sum_prod_type, st, hopU]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · simp only [ite_true, conjTranspose_apply, RCLike.star_def]; ring
  · intro t' _ h; simp [h.symm]
  · simp

lemma lineD_mat (v : ℂ) (i j : Fin L) (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    lineE v (hopD i j) (st Ψ) = (∑ r, ∑ s, v * hop i j r s * (Ψᴴ * Ψ) r s).re := by
  unfold lineE; congr 1
  simp only [Fintype.sum_prod_type, st, hopD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm]
  have : ∀ s : Finset (Fin L), ∑ x, ∑ y, conj (Ψ x r) * (v * ((if x = y then hop i j r s else 0 : ℝ) : ℂ)) * Ψ y s
      = v * hop i j r s * (Ψᴴ * Ψ) r s := fun s => by
    rw [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, conjTranspose_apply, RCLike.star_def]; ring
    · intro y _ h; simp [h.symm]
    · simp
  first
    | exact Finset.sum_congr rfl fun s _ => this s
    | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => this s)
    | (simp_rw [← this]
       conv_rhs => rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun x _ => Finset.sum_comm)

lemma herm_swap {A : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ} (hA : Aᴴ = A) (v : ℂ) (i j : Fin L) :
    (∑ r, ∑ s, conj v * hop i j r s * A r s).re = (∑ r, ∑ s, v * hop i j r s * A s r).re := by
  rw [← Complex.conj_re (∑ r, ∑ s, v * hop i j r s * A s r)]
  congr 1
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have : conj (A s r) = A r s := by conv_rhs => rw [← hA]
                                    rfl
  rw [this]

/-! ### Exchanging electrons and holes of spin down -/

/-- complement as a permutation of the occupation sets -/
def compEq : Equiv.Perm (Finset (Fin L)) := ⟨compl, compl, compl_compl, compl_compl⟩
lemma compEq_apply (S : Finset (Fin L)) : compEq S = Sᶜ := rfl

lemma sg_compl (S : Finset (Fin L)) (j : Fin L) : sg Sᶜ j = (-1) ^ j.val * sg S j := by
  unfold sg
  have h : (S.filter (· < j)).card + (Sᶜ.filter (· < j)).card = j.val := by
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
    · have : Finset.univ.filter (· < j) = Finset.Iio j := by ext; simp
      rw [this, Fin.card_Iio]
    · exact Finset.disjoint_filter_filter disjoint_compl_right
  rw [← h, pow_add]
  have : ((-1 : ℝ) ^ (S.filter (· < j)).card) * (-1) ^ (S.filter (· < j)).card = 1 := by
    rw [← mul_pow]; simp
  linear_combination -((-1 : ℝ) ^ (Sᶜ.filter (· < j)).card) * this

lemma ann_compl (j : Fin L) (R S : Finset (Fin L)) : ann j Rᶜ Sᶜ = (-1) ^ j.val * ann j S R := by
  simp only [ann, of_apply]
  have : (j ∈ Sᶜ ∧ Rᶜ = Sᶜ.erase j) ↔ (j ∈ R ∧ S = R.erase j) := by
    constructor
    · rintro ⟨a, b⟩
      have a' : j ∉ S := by simpa using a
      have hr : R = insert j S := by rw [← compl_inj_iff, b, Finset.compl_insert]
      rw [hr]; exact ⟨by simp, (Finset.erase_insert a').symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨by simp, by rw [← Finset.compl_insert, Finset.insert_erase a]⟩
  by_cases h : j ∈ R ∧ S = R.erase j
  · rw [if_pos (this.2 h), if_pos h, sg_compl, h.2, sg_erase_self]
  · rw [if_neg (fun k => h (this.1 k)), if_neg h, mul_zero]

/-- Hopping of an electron is hopping of a hole, with a sign. -/
lemma hop_compl (i j : Fin L) (hij : i ≠ j) (R S : Finset (Fin L)) :
    hop i j Rᶜ Sᶜ = -((-1) ^ i.val * (-1) ^ j.val) * hop i j S R := by
  have h := congrFun (congrFun (car i j) S) R
  rw [if_neg hij] at h
  have hz : (ann i * (ann j)ᵀ) S R = -((ann j)ᵀ * ann i) S R := by
    have : (ann i * (ann j)ᵀ) S R + ((ann j)ᵀ * ann i) S R = 0 := h
    linarith
  have e1 : hop i j Rᶜ Sᶜ = (-1) ^ i.val * (-1) ^ j.val * (ann i * (ann j)ᵀ) R S := by
    rw [hop, mul_apply, mul_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp compEq]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [compEq_apply, transpose_apply, ann_compl]; ring
  have h' := congrFun (congrFun (car i j) R) S
  rw [if_neg hij] at h'
  have h2 : (ann i * (ann j)ᵀ) R S = -hop i j S R := by
    have a : (ann i * (ann j)ᵀ) R S + ((ann j)ᵀ * ann i) R S = 0 := h'
    have b : ((ann j)ᵀ * ann i) R S = hop i j S R := by
      simp only [hop, mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  rw [e1, h2]; ring

/-- sign of a site: position sign times colour (`±1`, the two classes of an alternant molecule) -/
def siteSign (col : Fin L → ℝ) (k : Fin L) : ℝ := (-1) ^ k.val * col k
def chi (col : Fin L → ℝ) (S : Finset (Fin L)) : ℝ := ∏ k ∈ S, siteSign col k

lemma siteSign_sq {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (k : Fin L) :
    siteSign col k * siteSign col k = 1 := by
  have : ((-1 : ℝ) ^ k.val) * (-1) ^ k.val = 1 := by rw [← mul_pow]; simp
  unfold siteSign; linear_combination (col k * col k) * this + hc k
lemma chi_sq {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (S : Finset (Fin L)) :
    chi col S * chi col S = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => siteSign_sq hc k

lemma chi_move {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (i j : Fin L) (S : Finset (Fin L))
    (hj : j ∈ S) (hi : i ∉ S) :
    chi col (insert i (S.erase j)) * chi col S = siteSign col i * siteSign col j := by
  have h := chi_sq hc (S.erase j)
  unfold chi at *
  rw [Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)), ← Finset.mul_prod_erase S _ hj]
  linear_combination siteSign col i * siteSign col j * h

/-- On a line between the two classes the signs cancel completely. -/
lemma hop_hole {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (i j : Fin L) (hij : i ≠ j)
    (ho : col i * col j = -1) (R S : Finset (Fin L)) :
    chi col Rᶜ * hop i j Rᶜ Sᶜ * chi col Sᶜ = hop i j S R := by
  by_cases h0 : hop i j Rᶜ Sᶜ = 0
  · have := hop_compl i j hij R S
    rw [h0] at this
    have p : ((-1 : ℝ) ^ i.val * (-1) ^ j.val) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    rw [h0]; simp only [mul_zero, zero_mul]
    rcases mul_eq_zero.1 this.symm with a | a
    · exact absurd (neg_eq_zero.1 a) p
    · exact a.symm
  · have h1 := h0
    rw [hop_apply i j hij] at h1
    have h2 : j ∈ Sᶜ ∧ i ∉ Sᶜ ∧ Rᶜ = insert i (Sᶜ.erase j) := by
      by_contra h; exact h1 (if_neg h)
    have h3 := chi_move hc i j Sᶜ h2.1 h2.2.1
    rw [← h2.2.2] at h3
    have h4 := hop_compl i j hij R S
    have a1 : ((-1 : ℝ) ^ i.val) * (-1) ^ i.val = 1 := by rw [← mul_pow]; simp
    have a2 : ((-1 : ℝ) ^ j.val) * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
    calc chi col Rᶜ * hop i j Rᶜ Sᶜ * chi col Sᶜ
        = (chi col Rᶜ * chi col Sᶜ) * hop i j Rᶜ Sᶜ := by ring
      _ = hop i j S R := by
        rw [h3, h4]; unfold siteSign
        linear_combination (-(hop i j S R) * (col i * col j)) * ((-1 : ℝ) ^ j.val * (-1) ^ j.val * a1 + a2)
          - hop i j S R * ho

/-- the state whose spin-down holes are described by the columns of `Ψ` -/
noncomputable def hole (col : Fin L → ℝ) (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : Conf L → ℂ :=
  fun x => (chi col x.2 : ℂ) * Ψ x.1 x.2ᶜ

lemma norm_hole {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1)
    (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) (x : Conf L) : ‖hole col Ψ x‖ = ‖Ψ x.1 x.2ᶜ‖ := by
  have : |chi col x.2| = 1 := by
    have := chi_sq hc x.2
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  rw [hole, norm_mul, Complex.norm_real, Real.norm_eq_abs, this, one_mul]

lemma sum_holes {M : Type*} [AddCommMonoid M] (F : Finset (Fin L) → M) : ∑ s, F sᶜ = ∑ s, F s :=
  Equiv.sum_comp compEq F

lemma hole_up {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (u : ℂ) (i j : Fin L)
    (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    lineE u (hopU i j) (hole col Ψ) = lineE u (hopU i j) (st Ψ) := by
  unfold lineE; congr 1
  simp only [Fintype.sum_prod_type, hopU, hole, st]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sum_holes fun t => ∑ s, ∑ t', conj (Ψ r t) *
    (u * ((if t = t' then hop i j r s else 0 : ℝ) : ℂ)) * Ψ s t']
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [h.symm]) (by simp),
    Finset.sum_eq_single tᶜ (fun t' _ h => by simp [h.symm]) (by simp)]
  have := chi_sq hc t
  have k : (chi col t : ℂ) * chi col t = 1 := by exact_mod_cast this
  simp only [ite_true, map_mul, Complex.conj_ofReal]
  linear_combination (conj (Ψ r tᶜ) * (u * hop i j r s) * Ψ s tᶜ) * k

lemma hole_down {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (v : ℂ) (i j : Fin L) (hij : i ≠ j)
    (ho : col i * col j = -1) (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    lineE v (hopD i j) (hole col Ψ) = lineE (conj v) (hopD i j) (st Ψ) := by
  rw [← lineE_sym (conj v)]
  unfold lineE; congr 1
  simp only [Fintype.sum_prod_type, hopD, hole, st, Complex.conj_conj]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sum_holes fun t => ∑ s, ∑ t', conj (Ψ r t) *
    (v * ((if s = r then hop i j t' t else 0 : ℝ) : ℂ)) * Ψ s t']
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_holes fun t' => conj (Ψ r tᶜ) * (v * ((if s = r then hop i j t' tᶜ else 0 : ℝ) : ℂ)) * Ψ s t']
  refine Finset.sum_congr rfl fun t' _ => ?_
  by_cases h : r = s
  · subst h
    have k := hop_hole hc i j hij ho tᶜ t'ᶜ
    rw [compl_compl, compl_compl] at k
    simp only [ite_true, map_mul, Complex.conj_ofReal]
    rw [← k]; push_cast; ring
  · simp [h, Ne.symm h]

/-- Repulsion between spin up and spin down is attraction between electrons and holes. -/
noncomputable def occ (i : Fin L) (S : Finset (Fin L)) : ℝ := if i ∈ S then 1 / 2 else -(1 / 2)
lemma occ_compl (i : Fin L) (S : Finset (Fin L)) : occ i Sᶜ = -occ i S := by
  unfold occ; by_cases h : i ∈ S <;> simp [h]

/-- on-site repulsion `∑ U_i (n_i↑ - 1/2)(n_i↓ - 1/2)`; at half filling and equal `U` this is the Hubbard
repulsion up to a constant -/
noncomputable def hubW (U : Fin L → ℝ) (x : Conf L) : ℝ := ∑ i, U i * (occ i x.1 * occ i x.2)

lemma hubW_hole {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1) (U : Fin L → ℝ)
    (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    ∑ x, hubW U x * ‖hole col Ψ x‖ ^ 2 = -∑ i, U i * dens (occ i) Ψ := by
  simp only [norm_hole hc]
  rw [Fintype.sum_prod_type]
  have : ∀ s : Finset (Fin L), ∑ t, hubW U (s, t) * ‖Ψ s tᶜ‖ ^ 2
      = ∑ t, -(∑ i, U i * (occ i s * occ i t)) * ‖Ψ s t‖ ^ 2 := fun s => by
    rw [← sum_holes]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hubW, occ_compl, compl_compl, mul_neg, Finset.sum_neg_distrib]
  simp only [this, dens, Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-! ### The theorem -/
variable {ℓ : Type} [Fintype ℓ]

lemma wt_st (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : wt (st Ψ) = ∑ s, ∑ t, ‖Ψ s t‖ ^ 2 :=
  sum_conf _
lemma wt_trace (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    ∑ s, ∑ t, ‖Ψ s t‖ ^ 2 = (trace (Ψ * Ψᴴ)).re := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have := Complex.mul_conj' (Ψ s t)
  simp only [RCLike.star_def]; rw [this]; norm_cast
lemma wt_hole {col : Fin L → ℝ} (hc : ∀ k, col k * col k = 1)
    (Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : wt (hole col Ψ) = ∑ s, ∑ t, ‖Ψ s t‖ ^ 2 := by
  unfold wt; simp only [norm_hole hc]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => sum_holes fun t => ‖Ψ s t‖ ^ 2

/-- a state with `a` spin-up and `c` spin-down electrons on any molecule -/
def Sec (a c : ℕ) (ψ : Conf L → ℂ) : Prop := ∀ x, ψ x ≠ 0 → x.1.card = a ∧ x.2.card = c

lemma row_zero {P : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ} (hP : Pᴴ = P) (s : Finset (Fin L))
    (h : (P * P) s s = 0) (t : Finset (Fin L)) : P s t = 0 ∧ P t s = 0 := by
  have h1 : (∑ t, ‖P s t‖ ^ 2 : ℝ) = 0 := by
    have : (P * P) s s = ((∑ t, ‖P s t‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [show P * P = P * Pᴴ by rw [hP]]
      rw [mul_apply]; push_cast
      exact Finset.sum_congr rfl fun t _ => by
        rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
    rw [this] at h; exact_mod_cast h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h1 t (Finset.mem_univ _)
  have h3 : P s t = 0 := by simpa using h2
  refine ⟨h3, ?_⟩
  have : P t s = star (P s t) := by conv_lhs => rw [← hP]
                                    rfl
  rw [this, h3, star_zero]

/-- **Spin reflection for twisted molecules.** Let the lines join atoms of opposite colour (an alternant
molecule with any number of rings and side chains) and let every atom repel, `U_i ≥ 0`. From a state `φ` with
twist `u` for spin up and `v` for spin down one gets a state `φ₁` with twist `u` for both spins and a
state `φ₂` with twist `v` for both, of the same norm, whose average energy is not higher. -/
theorem spin_reflection (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (u v : ℓ → ℂ)
    (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (a c : ℕ) (hcL : c ≤ L) (φ : Conf L → ℂ) (hφ : Sec a c φ) :
    ∃ φ₁ φ₂, Sec a (L - a) φ₁ ∧ Sec (L - c) c φ₂ ∧ wt φ₁ = wt φ ∧ wt φ₂ = wt φ ∧
      energy (molH hd tl b u u (hubW U)) φ₁ + energy (molH hd tl b v v (hubW U)) φ₂
        ≤ 2 * energy (molH hd tl b u v (hubW U)) φ := by
  let Ψ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ := of fun s t => (chi col tᶜ : ℂ) * φ (s, tᶜ)
  have hΨ : hole col Ψ = φ := by
    ext ⟨s, t⟩
    have : (chi col t : ℂ) * chi col t = 1 := by exact_mod_cast chi_sq hc t
    simp only [hole, Ψ, of_apply, compl_compl]; linear_combination φ (s, t) * this
  obtain ⟨P, Q, pP, pQ, sP, sQ, hB⟩ := polar_pair Ψ
  have hPh := pP.isHermitian.eq
  have hQh := pQ.isHermitian.eq
  have supp : ∀ s t, Ψ s t ≠ 0 → s.card = a ∧ t.card = L - c := fun s t h => by
    have h1 := hφ (s, tᶜ) (right_ne_zero_of_mul h)
    have h2 := Finset.card_compl t
    have h3 := Finset.card_le_univ t
    simp only [Fintype.card_fin] at h2 h3
    exact ⟨h1.1, by have := h1.2; simp only at this; omega⟩
  have e : ∀ (u v : ℓ → ℂ) (Φ : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ),
      energy (molH hd tl b u v (hubW U)) (hole col Φ) = -∑ i, U i * dens (occ i) Φ
        - ∑ l, b l * (2 * lineE (u l) (hopU (hd l) (tl l)) (st Φ)
          + 2 * lineE (conj (v l)) (hopD (hd l) (tl l)) (st Φ)) := fun u v Φ => by
    rw [energy_molH, hubW_hole hc]; unfold gain
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [hole_up hc, hole_down hc _ _ _ (hne l) (ho l)]
  -- hopping energies of the two absolute values
  have p1 : ∀ l, lineE (u l) (hopU (hd l) (tl l)) (st P) = lineE (u l) (hopU (hd l) (tl l)) (st Ψ) :=
    fun l => by rw [lineU_mat, lineU_mat, hPh, sP]
  have p2 : ∀ l, lineE (conj (u l)) (hopD (hd l) (tl l)) (st P)
      = lineE (u l) (hopU (hd l) (tl l)) (st Ψ) := fun l => by
    rw [lineD_mat, lineU_mat, hPh, sP]
    exact herm_swap (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) _ _ _
  have q2 : ∀ l, lineE (conj (v l)) (hopD (hd l) (tl l)) (st Q)
      = lineE (conj (v l)) (hopD (hd l) (tl l)) (st Ψ) := fun l => by
    rw [lineD_mat, lineD_mat, hQh, sQ]
  have q1 : ∀ l, lineE (v l) (hopU (hd l) (tl l)) (st Q)
      = lineE (conj (v l)) (hopD (hd l) (tl l)) (st Ψ) := fun l => by
    rw [lineD_mat, lineU_mat, hQh, sQ]
    exact (herm_swap (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) _ _ _).symm
  refine ⟨hole col P, hole col Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h0 : P x.1 x.2ᶜ ≠ 0 := right_ne_zero_of_mul hx
    have z : ∀ s, s.card ≠ a → (P * P) s s = 0 := fun s hs => by
      rw [sP, mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
      have : Ψ s t = 0 := by by_contra h; exact hs (supp s t h).1
      rw [this, zero_mul]
    have h1 : x.1.card = a := by by_contra h; exact h0 (row_zero hPh _ (z _ h) _).1
    have h2 : x.2ᶜ.card = a := by by_contra h; exact h0 (row_zero hPh _ (z _ h) _).2
    have h3 := Finset.card_compl x.2
    have h4 := Finset.card_le_univ x.2
    simp only [Fintype.card_fin] at h3 h4
    exact ⟨h1, by omega⟩
  · intro x hx
    have h0 : Q x.1 x.2ᶜ ≠ 0 := right_ne_zero_of_mul hx
    have z : ∀ s, s.card ≠ L - c → (Q * Q) s s = 0 := fun s hs => by
      rw [sQ, mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
      have : Ψ t s = 0 := by by_contra h; exact hs (supp t s h).2
      rw [this, mul_zero]
    have h1 : x.1.card = L - c := by by_contra h; exact h0 (row_zero hQh _ (z _ h) _).1
    have h2 : x.2ᶜ.card = L - c := by by_contra h; exact h0 (row_zero hQh _ (z _ h) _).2
    have h3 := Finset.card_compl x.2
    have h4 := Finset.card_le_univ x.2
    simp only [Fintype.card_fin] at h3 h4
    exact ⟨h1, by omega⟩
  · conv_rhs => rw [← hΨ]
    rw [wt_hole hc, wt_hole hc, wt_trace, wt_trace, hPh, sP]
  · conv_rhs => rw [← hΨ]
    rw [wt_hole hc, wt_hole hc, wt_trace, wt_trace, hQh, sQ, trace_mul_comm]
  · conv_rhs => rw [← hΨ]
    rw [e, e, e]
    simp only [p1, p2, q1, q2]
    have hd' : 2 * ∑ i, U i * dens (occ i) Ψ
        ≤ ∑ i, U i * dens (occ i) P + ∑ i, U i * dens (occ i) Q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (dens_le (occ i) pP pQ hB) (hU i)
      linarith
    have hk : ∑ l, b l * (2 * lineE (u l) (hopU (hd l) (tl l)) (st Ψ)
          + 2 * lineE (u l) (hopU (hd l) (tl l)) (st Ψ))
        + ∑ l, b l * (2 * lineE (conj (v l)) (hopD (hd l) (tl l)) (st Ψ)
          + 2 * lineE (conj (v l)) (hopD (hd l) (tl l)) (st Ψ))
        = 2 * ∑ l, b l * (2 * lineE (u l) (hopU (hd l) (tl l)) (st Ψ)
          + 2 * lineE (conj (v l)) (hopD (hd l) (tl l)) (st Ψ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    linarith

/-- `e` is a lower bound for the energies of normalised states with `a` up and `c` down electrons -/
def Below (H : Matrix (Conf L) (Conf L) ℂ) (a c : ℕ) (e : ℝ) : Prop :=
  ∀ ψ, Sec a c ψ → wt ψ = 1 → e ≤ energy H ψ

/-- Energy form: `E(u, v; a, c) ≥ [E(u, u; a, L - a) + E(v, v; L - c, c)] / 2`. -/
theorem reflection_bound (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (u v : ℓ → ℂ)
    (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (a c : ℕ) (hcL : c ≤ L) (e₁ e₂ : ℝ)
    (h₁ : Below (molH hd tl b u u (hubW U)) a (L - a) e₁)
    (h₂ : Below (molH hd tl b v v (hubW U)) (L - c) c e₂) :
    Below (molH hd tl b u v (hubW U)) a c ((e₁ + e₂) / 2) := fun φ s w => by
  obtain ⟨φ₁, φ₂, s1, s2, w1, w2, h⟩ := spin_reflection hd tl hne col hc ho b u v U hU a c hcL φ s
  have := h₁ φ₁ s1 (w1.trans w)
  have := h₂ φ₂ s2 (w2.trans w)
  linarith

lemma energy_conj (hd tl : ℓ → Fin L) (b : ℓ → ℝ) (u v : ℓ → ℂ) (W : Conf L → ℝ) (ψ : Conf L → ℂ) :
    energy (molH hd tl b (fun l => conj (u l)) (fun l => conj (v l)) W) (fun x => conj (ψ x))
      = energy (molH hd tl b u v W) ψ := by
  rw [energy_molH, energy_molH]; unfold gain
  simp only [lineE_conj, RCLike.norm_conj]

/-- **Spin-orbit twists never beat magnetic twists.** At half filling, in every alternant molecule with
on-site repulsion, opposite twists of the two spins (`u`, `conj u`: spin-orbit coupling) give an energy at least as high as
the same twist for both spins (`u`, `u`: magnetic field, Möbius turn). -/
theorem magnetic_beats_spin_orbit (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (u : ℓ → ℂ)
    (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (a : ℕ) (ha : a ≤ L) (e : ℝ)
    (h : Below (molH hd tl b u u (hubW U)) a (L - a) e) :
    Below (molH hd tl b u (fun l => conj (u l)) (hubW U)) a (L - a) e := by
  have h' : Below (molH hd tl b (fun l => conj (u l)) (fun l => conj (u l)) (hubW U))
      (L - (L - a)) (L - a) e := fun ψ s w => by
    have k := energy_conj hd tl b (fun l => conj (u l)) (fun l => conj (u l)) (hubW U) ψ
    simp only [Complex.conj_conj] at k
    rw [← k]
    refine h _ (fun x hx => ?_) (by simpa [wt] using w)
    have := s x (by simpa using hx)
    exact ⟨by omega, this.2⟩
  have := reflection_bound hd tl hne col hc ho b u (fun l => conj (u l)) U hU a (L - a)
    (Nat.sub_le _ _) e e h h'
  simpa using this

/-- **Half filling is the bottom.** In the particle-hole symmetric form no charge state lies below the
half-filled ones, for any common twist: removing one electron and adding one together never gains
energy, so the fundamental gap of a correlated alternant molecule is not negative. -/
theorem half_filling_lowest (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (col : Fin L → ℝ)
    (hc : ∀ k, col k * col k = 1) (ho : ∀ l, col (hd l) * col (tl l) = -1) (b : ℓ → ℝ) (u : ℓ → ℂ)
    (U : Fin L → ℝ) (hU : ∀ i, 0 ≤ U i) (e : ℝ)
    (h : ∀ a, a ≤ L → Below (molH hd tl b u u (hubW U)) a (L - a) e) (a c : ℕ) (ha : a ≤ L) (hcL : c ≤ L) :
    Below (molH hd tl b u u (hubW U)) a c e := by
  have h2 := h (L - c) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hcL] at h2
  have := reflection_bound hd tl hne col hc ho b u u U hU a c hcL e e (h a ha) h2
  simpa using this

/-! ### Two electrons on any molecule -/

/-- **Two-electron rule.** With at most one electron of each spin, on a molecule of any shape (triangles,
cages, side chains) and for any interaction, the in-phase molecule has the lowest energy of all twists. -/
theorem two_electron_any_shape (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (b : ℓ → ℝ)
    (hb : ∀ l, 0 ≤ b l) (u v : ℓ → ℂ) (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1) (W : Conf L → ℝ)
    (a c : ℕ) (ha : a ≤ 1) (hc : c ≤ 1) (ψ : Conf L → ℂ) (hψ : Sec a c ψ) :
    energy (molH hd tl b (fun _ => 1) (fun _ => 1) W) (absS ψ) ≤ energy (molH hd tl b u v W) ψ := by
  have sgn : ∀ (i j : Fin L), i ≠ j → ∀ R S : Finset (Fin L), S.card ≤ 1 → hop i j R S = |hop i j R S| := by
    intro i j hij R S hS
    rw [hop_apply i j hij]
    by_cases h : j ∈ S ∧ i ∉ S ∧ R = insert i (S.erase j)
    · have hs : S = {j} := by
        obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (le_antisymm hS (Finset.card_pos.2 ⟨j, h.1⟩))
        have := h.1; rw [hk, Finset.mem_singleton] at this; rw [hk, this]
      have e1 : sg (S.erase j) i = 1 := by rw [hs]; simp [sg]
      have e2 : sg S j = 1 := by rw [hs]; simp [sg, Finset.filter_singleton]
      rw [ite_eq_left h, e1, e2]; norm_num
    · rw [ite_eq_right h, abs_zero]
  rw [energy_molH, energy_molH]
  have e : ∑ x, W x * ‖absS ψ x‖ ^ 2 = ∑ x, W x * ‖ψ x‖ ^ 2 := by simp [absS]
  rw [e]
  refine sub_le_sub_left (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hb l)) _
  have h1 := lineE_good 1 (hopU (hd l) (tl l)) ψ fun x y _ hy => by
    unfold hopU; split_ifs
    · rw [one_mul]; exact sgn _ _ (hne l) _ _ ((hψ y hy).1.le.trans ha)
    · simp
  have h2 := lineE_good 1 (hopD (hd l) (tl l)) ψ fun x y _ hy => by
    unfold hopD; split_ifs
    · rw [one_mul]; exact sgn _ _ (hne l) _ _ ((hψ y hy).2.le.trans hc)
    · simp
  have h3 := lineE_abs (u l) (hu l) (hopU (hd l) (tl l)) ψ
  have h4 := lineE_abs (v l) (hv l) (hopD (hd l) (tl l)) ψ
  rw [Complex.ofReal_one] at h1 h2
  rw [h1, h2]; linarith
end states
end VIF
