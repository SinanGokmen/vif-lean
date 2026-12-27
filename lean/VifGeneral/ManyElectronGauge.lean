import VifGeneral.SpinOrbit
/-! Interacting electrons on a molecule without rings: the direction of spin-orbit coupling is invisible
to every many-electron energy, for any interaction that depends on positions only. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF
section tens
variable {o : Type} [Fintype o] [DecidableEq o] {N : ℕ}

/-- product operator: `A b` acts on electron `b` -/
def tens (A : Fin N → Matrix o o ℂ) : Matrix (Fin N → o) (Fin N → o) ℂ :=
  of fun s t => ∏ b, A b (s b) (t b)

lemma tens_mul (A B : Fin N → Matrix o o ℂ) : tens A * tens B = tens fun b => A b * B b := by
  ext s t
  simp only [tens, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
lemma tens_star (A : Fin N → Matrix o o ℂ) : (tens A)ᴴ = tens fun b => (A b)ᴴ := by
  ext s t; simp [tens]
lemma tens_one : tens (fun _ : Fin N => (1 : Matrix o o ℂ)) = 1 := by
  ext s t
  simp only [tens, of_apply, one_apply]
  by_cases h : s = t
  · subst h; simp
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 h
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- one-electron operator `h` summed over the electrons -/
def oneBody (N : ℕ) (h : Matrix o o ℂ) : Matrix (Fin N → o) (Fin N → o) ℂ :=
  ∑ a, tens (Function.update (fun _ => 1) a h)

/-- the same unitary on every electron turns `h` into `Uᴴ h U` -/
lemma oneBody_conj (h U : Matrix o o ℂ) (hU : Uᴴ * U = 1) :
    (tens fun _ : Fin N => U)ᴴ * oneBody N h * (tens fun _ => U) = oneBody N (Uᴴ * h * U) := by
  rw [oneBody, oneBody, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tens_star, tens_mul, tens_mul]
  congr 1; ext1 b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb, hU]

/-- exchanging electrons commutes with it, so antisymmetric states stay antisymmetric -/
lemma tens_perm (U : Matrix o o ℂ) (σ : Equiv.Perm (Fin N)) (s t : Fin N → o) :
    tens (fun _ => U) (s ∘ σ) (t ∘ σ) = tens (fun _ => U) s t := by
  simp only [tens, of_apply, Function.comp]
  exact Equiv.prod_comp σ fun b => U (s b) (t b)
end tens

/-- quaternion as a spin operator: `1, i, j, k ↦ 1, -iσx, -iσy, -iσz` -/
noncomputable def psi (a : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨a.re, -a.imK⟩, ⟨-a.imJ, -a.imI⟩; ⟨a.imJ, -a.imI⟩, ⟨a.re, a.imK⟩]
lemma psi_mul (a b : ℍ[ℝ]) : psi (a * b) = psi a * psi b := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [psi, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
lemma psi_star (a : ℍ[ℝ]) : psi (star a) = (psi a)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [psi]
lemma psi_one : psi 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [psi]
lemma psi_zero : psi 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [psi]

variable {n : Type} [Fintype n] [DecidableEq n]
/-- quaternionic graph with spin written out: vertices are spin orbitals -/
noncomputable def spinForm (M : Matrix n n ℍ[ℝ]) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  of fun x y => psi (M x.1 y.1) x.2 y.2

/-- `N` interacting electrons: hopping `M` (with spin-orbit coupling) and any function `W` of the
positions of all electrons (Hubbard, Coulomb, external potentials, many-body forces). -/
noncomputable def manyH (N : ℕ) (M : Matrix n n ℍ[ℝ]) (W : (Fin N → n) → ℂ) :
    Matrix (Fin N → n × Fin 2) (Fin N → n × Fin 2) ℂ :=
  oneBody N (spinForm M) + diagonal fun s => W fun b => (s b).1

lemma spinForm_conj (M : Matrix n n ℍ[ℝ]) (u : n → ℍ[ℝ]) :
    (spinForm (diagonal u))ᴴ * spinForm M * spinForm (diagonal u)
      = spinForm (of fun i j => star (u i) * M i j * u j) := by
  have l : ∀ (i : n) (a : Fin 2) (X : Matrix (n × Fin 2) (n × Fin 2) ℂ) y,
      ((spinForm (diagonal u))ᴴ * X) (i, a) y = ∑ c, (psi (u i))ᴴ a c * X (i, c) y := by
    intro i a X y
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [spinForm]
    · intro k _ hk; simp [spinForm, hk, psi_zero]
    · simp
  have r : ∀ (j : n) (b : Fin 2) (X : Matrix (n × Fin 2) (n × Fin 2) ℂ) x,
      (X * spinForm (diagonal u)) x (j, b) = ∑ c, X x (j, c) * psi (u j) c b := by
    intro j b X x
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [spinForm]
    · intro k _ hk; simp [spinForm, hk, psi_zero]
    · simp
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [r]
  simp only [l]
  simp only [spinForm, of_apply, psi_mul, psi_star, mul_apply]

/-- **Many-electron forest theorem.** On a molecule without rings there is one unitary that commutes
with every exchange of electrons and removes the direction of the spin-orbit coupling from the full
interacting Hamiltonian, for every interaction `W` of the positions at once. All many-electron energies and
their degeneracies are those of the molecule with real lines of the same lengths. -/
theorem forest_many_electron {K : ℕ} (N : ℕ) (M : Matrix (Fin K) (Fin K) ℍ[ℝ]) (hM : M.IsHermitian)
    (p : Fin K → Fin K) (hp : ∀ i j, i < j → M i j ≠ 0 → i = p j) :
    ∃ V : Matrix (Fin N → Fin K × Fin 2) (Fin N → Fin K × Fin 2) ℂ, Vᴴ * V = 1 ∧
      (∀ (σ : Equiv.Perm (Fin N)) s t, V (s ∘ σ) (t ∘ σ) = V s t) ∧
      ∀ W, Vᴴ * manyH N M W * V = manyH N (toQ (lengths M)) W := by
  obtain ⟨u, h1, h2⟩ := forest_gauge M p hp
  let U := spinForm (diagonal u)
  have hone : spinForm (1 : Matrix (Fin K) (Fin K) ℍ[ℝ]) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h; simp [spinForm, psi_one, one_apply]
    · simp [spinForm, h, psi_zero, one_apply]
  have hU : Uᴴ * U = 1 := by
    have := spinForm_conj (1 : Matrix (Fin K) (Fin K) ℍ[ℝ]) u
    rw [hone, Matrix.mul_one] at this
    rw [this, ← hone]; congr 1; ext1 i j
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h]
  have hc : (of fun i j => star (u i) * M i j * u j) = toQ (lengths M) := by
    ext1 i j
    simp only [toQ, lengths, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [h2 i j h, if_neg h.ne]
    · subst h
      rw [if_pos rfl]; conv_lhs => rw [herm_diag hM i]
      rw [← Quaternion.coe_commutes, mul_assoc, h1, mul_one]
    · have := congrArg star (h2 j i h)
      simp only [star_mul, star_star, Quaternion.star_coe, herm_app hM, ← mul_assoc] at this
      rw [this, if_neg h.ne', ← herm_app hM i j, norm_star]
  have hV : (tens fun _ : Fin N => U)ᴴ * (tens fun _ => U) = 1 := by
    rw [tens_star, tens_mul]; simp only [hU]; exact tens_one
  refine ⟨tens fun _ => U, hV, fun σ s t => tens_perm U σ s t, fun W => ?_⟩
  have comm : (diagonal fun s : Fin N → Fin K × Fin 2 => W fun b => (s b).1) * (tens fun _ => U)
      = (tens fun _ => U) * diagonal fun s => W fun b => (s b).1 := by
    ext s t
    rw [diagonal_mul, mul_diagonal]
    by_cases h : ∀ b, (s b).1 = (t b).1
    · rw [show (fun b => (s b).1) = fun b => (t b).1 from funext h, mul_comm]
    · push Not at h
      obtain ⟨b, hb⟩ := h
      have : tens (fun _ : Fin N => U) s t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [U, spinForm, hb, psi_zero])
      rw [this]; simp
  rw [manyH, Matrix.mul_add, Matrix.add_mul, oneBody_conj _ _ hU, spinForm_conj, hc,
    Matrix.mul_assoc _ (diagonal _), comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]; rfl
end VIF
