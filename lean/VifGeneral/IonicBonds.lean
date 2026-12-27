import VifGeneral.Ionic
/-! # Bond orders need ionic structures, and an energy floor that fits on one line

An atom is *ionic* in a structure when it is empty or carries two electrons.

* The squares of the bond orders at an atom add up to at most `4 I (1 - I)`, where `I` is the weight of the structures
  in which this atom is ionic. No other property of the state enters.
* This gives a floor for the energy with repulsion that needs no matrix at all: each atom contributes
  `U/4 - √(U²/16 + d²)`, where `d²` is the sum of the squares of its bonds. Without repulsion this is a known bound
  (Arizmendi and Juárez-Romero), which is stronger than McClelland's.
* The same floor holds for the Pariser–Parr–Pople model with repulsion between all atoms. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF
variable {L : ℕ}

/-- weight of the structures in which atom `i` is empty or doubly filled -/
noncomputable def ionic (ψ : Conf L → ℂ) (i : Fin L) : ℝ := ∑ x : Conf L, if (i ∈ x.1 ↔ i ∈ x.2) then ‖ψ x‖ ^ 2 else 0

/-- weight of a chosen set of rows and columns -/
lemma weigh (ψ : Conf L → ℂ) (f g : Finset (Fin L) → ℝ) :
    (trace (asMat ψ * diagonal (fun s => (f s : ℂ)) * (asMat ψ)ᴴ * diagonal (fun s => (g s : ℂ)))).re
      = ∑ x : Conf L, f x.2 * g x.1 * ‖ψ x‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [trace, diag, mul_diagonal, mul_apply (M := _ * diagonal _), conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := Complex.mul_conj' (ψ (s, t))
  have : asMat ψ s t * (f t : ℂ) * star (asMat ψ s t) * (g s : ℂ) = ((f t * g s * ‖ψ (s, t)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [← h]; simp only [asMat, of_apply, RCLike.star_def]; ring
  rw [this, Complex.ofReal_re]

lemma num_diag (i : Fin L) : num (annC (L := L)) i = diagonal fun s => (((if i ∈ s then 1 else 0 : ℝ)) : ℂ) := by
  rw [num_ann]; congr 1; ext s; split_ifs <;> simp
lemma num_diag' (i : Fin L) : 1 - num (annC (L := L)) i = diagonal fun s => (((if i ∈ s then 0 else 1 : ℝ)) : ℂ) := by
  rw [num_diag, ← diagonal_one, diagonal_sub]; congr 1; ext s; split_ifs <;> simp

theorem alternates_ann : Alternates (annC (L := L)) := fun i j => by
  have h := congrArg (fun M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℝ => M.map (algebraMap ℝ ℂ)) (car' i j)
  simp only [Matrix.map_add _ (map_add (algebraMap ℝ ℂ)), Matrix.map_mul] at h
  unfold annC; rw [h]; exact Matrix.map_zero _ (map_zero _)

/-- adding two rows of bond orders -/
lemma two_rows {κ : Type} (s : Finset κ) (a b : κ → ℂ) {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (h1 : ∑ j ∈ s, ‖a j‖ ^ 2 ≤ A * B) (h2 : ∑ j ∈ s, ‖b j‖ ^ 2 ≤ C * D) :
    ∑ j ∈ s, ‖a j + b j‖ ^ 2 ≤ (A + C) * (B + D) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖a j‖) fun j => ‖b j‖
  set X := ∑ j ∈ s, ‖a j‖ * ‖b j‖ with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have a0 : 0 ≤ ∑ j ∈ s, ‖a j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have b0 : 0 ≤ ∑ j ∈ s, ‖b j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have k : X ^ 2 ≤ (A * B) * (C * D) := cs.trans (mul_le_mul h1 h2 b0 (by positivity))
  have k2 : X ≤ (A * D + B * C) / 2 := by
    have p : 0 ≤ (A * D + B * C) / 2 := by positivity
    refine le_of_sq_le_sq ?_ p
    nlinarith [sq_nonneg (A * D - B * C)]
  have k3 : ∑ j ∈ s, ‖a j + b j‖ ^ 2 ≤ ∑ j ∈ s, (‖a j‖ ^ 2 + ‖b j‖ ^ 2 + 2 * (‖a j‖ * ‖b j‖)) :=
    Finset.sum_le_sum fun j _ => by
      have := norm_add_le (a j) (b j)
      have q := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at k3
  nlinarith

lemma oneE_add {X ι : Type} [Fintype X] [DecidableEq X] (c : ι → Matrix X X ℂ) (ρ τ : Matrix X X ℂ) (j k : ι) :
    oneE c (ρ + τ) j k = oneE c ρ j k + oneE c τ j k := by
  unfold oneE; simp only [of_apply, Matrix.mul_add, Matrix.add_mul, trace_add]

/-- Split a state by whether an orbital of the partner is filled; both parts obey `bonds_le`. -/
lemma split_row (B : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) (i : Fin L) :
    ∑ j ∈ Finset.univ.erase i, ‖oneE annC (B * Bᴴ) i j‖ ^ 2 ≤
      ((trace (B * num annC i * Bᴴ * num annC i)).re + (trace (B * (1 - num annC i) * Bᴴ * (1 - num annC i))).re)
      * ((trace (B * num annC i * Bᴴ * (1 - num annC i))).re + (trace (B * (1 - num annC i) * Bᴴ * num annC i)).re) := by
  have ns := num_star (annC (L := L)) i
  have nn : num (annC (L := L)) i * num annC i = num annC i := by
    rw [num_ann, diagonal_mul_diagonal]; congr 1; ext s; split_ifs <;> simp
  have es : (1 - num (annC (L := L)) i)ᴴ = 1 - num annC i := by rw [conjTranspose_sub, conjTranspose_one, ns]
  have ee : (1 - num (annC (L := L)) i) * (1 - num annC i) = 1 - num annC i := by
    have : (1 - num (annC (L := L)) i) * (1 - num annC i) = 1 - num annC i - num annC i + num annC i * num annC i := by
      noncomm_ring
    rw [this, nn]; abel
  have psd : ∀ q : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ, qᴴ = q → q * q = q → (B * q * Bᴴ).PosSemidef := by
    intro q h1 h2
    have : B * q * Bᴴ = (B * q) * (B * q)ᴴ := by
      rw [conjTranspose_mul, h1, Matrix.mul_assoc B q (q * Bᴴ), ← Matrix.mul_assoc q q, h2, ← Matrix.mul_assoc]
    rw [this]; exact posSemidef_self_mul_conjTranspose _
  have p1 := psd _ ns nn
  have p2 := psd _ es ee
  have pn : (num (annC (L := L)) i).PosSemidef := posSemidef_conjTranspose_mul_self _
  have pe : (1 - num (annC (L := L)) i).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - num (annC (L := L)) i); rwa [es, ee] at this
  have e : B * Bᴴ = B * num annC i * Bᴴ + B * (1 - num annC i) * Bᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have b1 := bonds_le removes_ann alternates_ann p1 i
  have b2 := bonds_le removes_ann alternates_ann p2 i
  rw [mul_comm] at b2
  have := two_rows (Finset.univ.erase i) (fun j => oneE annC (B * num annC i * Bᴴ) i j)
    (fun j => oneE annC (B * (1 - num annC i) * Bᴴ) i j) (tr_psd_mul p1 pn) (tr_psd_mul p1 pe) (tr_psd_mul p2 pe)
    (tr_psd_mul p2 pn) b1 b2
  rw [e]; simpa only [oneE_add] using this

/-- the four weights of an atom: together the two ionic ones -/
lemma ionic_eq (ψ : Conf L → ℂ) (i : Fin L) :
    (trace (asMat ψ * num annC i * (asMat ψ)ᴴ * num annC i)).re
      + (trace (asMat ψ * (1 - num annC i) * (asMat ψ)ᴴ * (1 - num annC i))).re = ionic ψ i := by
  rw [num_diag', num_diag, weigh, weigh, ← Finset.sum_add_distrib]
  unfold ionic
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : i ∈ x.1 <;> by_cases b : i ∈ x.2 <;> simp [a, b]
/-- and the two covalent ones -/
lemma covalent_eq {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    (trace (asMat ψ * num annC i * (asMat ψ)ᴴ * (1 - num annC i))).re
      + (trace (asMat ψ * (1 - num annC i) * (asMat ψ)ᴴ * num annC i)).re = 1 - ionic ψ i := by
  have k : (trace (asMat ψ * num annC i * (asMat ψ)ᴴ * (1 - num annC i))).re
      + (trace (asMat ψ * (1 - num annC i) * (asMat ψ)ᴴ * num annC i)).re = wt ψ - ionic ψ i := by
    rw [num_diag', num_diag, weigh, weigh, ← Finset.sum_add_distrib]
    unfold ionic wt
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : i ∈ x.1 <;> by_cases b : i ∈ x.2 <;> simp [a, b]
  rw [k, h1]

lemma flip_tr (B : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) (P Q : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    trace (Bᴴ * P * B * Q) = trace (B * Q * Bᴴ * P) := by
  rw [show Bᴴ * P * B * Q = (Bᴴ * P) * (B * Q) by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem bonds_up {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    ∑ j ∈ Finset.univ.erase i, ‖bondU ψ i j‖ ^ 2 ≤ ionic ψ i * (1 - ionic ψ i) := by
  have h := split_row (asMat ψ) i
  rwa [ionic_eq, covalent_eq h1, ← bondU_eq] at h

theorem bonds_down {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    ∑ j ∈ Finset.univ.erase i, ‖bondD ψ i j‖ ^ 2 ≤ ionic ψ i * (1 - ionic ψ i) := by
  have h := split_row (asMat ψ)ᴴ i
  rw [conjTranspose_conjTranspose, flip_tr, flip_tr, flip_tr, flip_tr] at h
  have h2 := h.trans_eq (congrArg₂ (· * ·) (ionic_eq ψ i) ((add_comm _ _).trans (covalent_eq h1 i)))
  have e : ∀ j, ‖bondD ψ i j‖ = ‖oneE annC ((asMat ψ)ᴴ * asMat ψ) i j‖ := fun j => by
    rw [bondD_eq, transpose_apply]
    have hs := congrArg (fun M => M j i)
      (oneE_star (annC (L := L)) (posSemidef_conjTranspose_mul_self (asMat ψ)).isHermitian.eq)
    simp only [conjTranspose_apply] at hs
    rw [← hs, norm_star]
  simp only [e]; exact h2

/-- **Bond orders need ionic structures.** Add the bond orders of the two spins, as Coulson did. Their squares at an atom
sum up to at most `4 I (1 - I)`. This holds for every state of every molecule, whatever the forces. -/
theorem bonds_need_ions {ψ : Conf L → ℂ} (h1 : wt ψ = 1) (i : Fin L) :
    ∑ j ∈ Finset.univ.erase i, ‖bondU ψ i j + bondD ψ i j‖ ^ 2 ≤ 4 * ionic ψ i * (1 - ionic ψ i) := by
  have k : ∑ j ∈ Finset.univ.erase i, ‖bondU ψ i j + bondD ψ i j‖ ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, (2 * ‖bondU ψ i j‖ ^ 2 + 2 * ‖bondD ψ i j‖ ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      have q := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (bondU ψ i j) (bondD ψ i j)) 2
      nlinarith [sq_nonneg (‖bondU ψ i j‖ - ‖bondD ψ i j‖)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at k
  have := bonds_up h1 i; have := bonds_down h1 i
  linarith

/-- An atom that is never empty and never doubly filled has no bond orders. -/
theorem no_ions_no_bonds {ψ : Conf L → ℂ} (h1 : wt ψ = 1) {i : Fin L} (h : ionic ψ i = 0) {j : Fin L} (hj : j ≠ i) :
    bondU ψ i j + bondD ψ i j = 0 := by
  have k := bonds_need_ions h1 i
  rw [h] at k
  have s := Finset.single_le_sum (f := fun j => ‖bondU ψ i j + bondD ψ i j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have : ‖bondU ψ i j + bondD ψ i j‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (by positivity)))
end VIF
