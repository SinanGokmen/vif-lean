import VifGeneral.DiracMass
import VifGeneral.ManyElectronGauge
/-! # Spin-orbit coupling comes with the shadows
Only the lines between shadows depend on spin. They are quaternions, and the real form of a quaternionic
graph with shadows is again a real graph with shadows, so every theorem on `Dirac` applies to it. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF.Dirac
section graph
variable {n s : Type} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
  (V S : Matrix n n ℍ[ℝ]) (P : Matrix n s ℍ[ℝ]) (Vs M : Matrix s s ℍ[ℝ])

/-- graph with shadows whose lines are quaternions; one dot is one Kramers pair -/
def qgraph (g E : ℝ) : Matrix (n ⊕ s) (n ⊕ s) ℍ[ℝ] :=
  fromBlocks (V - E • S) P Pᴴ (Vs - (g + E) • M)

/-- its real form, four real dots for each -/
def ofQuaternion (hV : V.IsHermitian) (hS : S.IsHermitian) (hVs : Vs.IsHermitian) (hM : M.IsHermitian) :
    Dirac (n × Fin 4) (s × Fin 4) where
  V := emb V
  S := emb S
  P := emb P
  Vs := emb Vs
  M := emb M
  symV := emb_symm hV
  symS := emb_symm hS
  symVs := emb_symm hVs
  symM := emb_symm hM

lemma phi_smul (r : ℝ) (a : ℍ[ℝ]) : phi (r • a) = r • phi a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi]
lemma emb_smul {m : Type} [Fintype m] [DecidableEq m] (r : ℝ) (A : Matrix n m ℍ[ℝ]) :
    emb (r • A) = r • emb A := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [emb, phi_smul]

/-- **Scalar effects and spin-orbit coupling are one graph.** The count of a quaternionic graph with
shadows is the count of a real one, so the mass theorem, the floors, the dive hold with spin. -/
theorem spin_orbit_graph (hV : V.IsHermitian) (hS : S.IsHermitian) (hVs : Vs.IsHermitian)
    (hM : M.IsHermitian) (g E : ℝ) :
    LPI (emb (qgraph V S P Vs M g E)) = LPI ((ofQuaternion V S P Vs M hV hS hVs hM).graph g E) := by
  rw [← LPI_reindex _ (Equiv.sumProdDistrib n s (Fin 4)).symm]
  congr 1
  rw [graph]
  simp only [ofQuaternion]
  rw [← emb_smul, ← emb_smul, ← emb_sub, ← emb_sub, ← emb_star]
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> rfl
end graph

section many
variable {n : Type} [Fintype n] [DecidableEq n]

/-- the lines without their spin part -/
def scalarPart (M : Matrix n n ℍ[ℝ]) : Matrix n n ℍ[ℝ] := toQ (of fun i j => (M i j).re)

/-- four turns of all spins together: none, and half turns about x, y, z -/
def turn : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

lemma turn_unit (t : Fin 4) : star (turn t) * turn t = 1 := by
  fin_cases t <;> ext <;> simp [turn]

/-- averaging over the four turns removes the spin part of a line -/
lemma turn_sum (a : ℍ[ℝ]) : ∑ t, star (turn t) * a * turn t = ((4 * a.re : ℝ) : ℍ[ℝ]) := by
  rw [Fin.sum_univ_four]; ext <;> simp [turn]; ring

/-- the turn acting on `N` electrons -/
noncomputable def turnAll (n : Type) [Fintype n] [DecidableEq n] (N : ℕ) (t : Fin 4) :
    Matrix (Fin N → n × Fin 2) (Fin N → n × Fin 2) ℂ :=
  tens fun _ => spinForm (diagonal fun _ : n => turn t)

lemma spinForm_one : spinForm (1 : Matrix n n ℍ[ℝ]) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp [spinForm, psi_one, one_apply]
  · simp [spinForm, h, psi_zero, one_apply]

lemma spin_turn_unit (t : Fin 4) : (spinForm (diagonal fun _ : n => turn t))ᴴ *
    spinForm (diagonal fun _ : n => turn t) = 1 := by
  have := spinForm_conj (1 : Matrix n n ℍ[ℝ]) fun _ => turn t
  rw [spinForm_one, Matrix.mul_one] at this
  rw [this, ← spinForm_one]; congr 1; ext1 i j
  by_cases h : i = j
  · subst h; simp [turn_unit]
  · simp [h]

lemma turnAll_unit (N : ℕ) (t : Fin 4) : (turnAll n N t)ᴴ * turnAll n N t = 1 := by
  rw [turnAll, tens_star, tens_mul]; simp only [spin_turn_unit]; exact tens_one

/-- a turn changes the hopping and leaves every interaction of positions alone -/
lemma manyH_turn (N : ℕ) (M : Matrix n n ℍ[ℝ]) (W : (Fin N → n) → ℂ) (t : Fin 4) :
    (turnAll n N t)ᴴ * manyH N M W * turnAll n N t
      = manyH N (of fun i j => star (turn t) * M i j * turn t) W := by
  have comm : (diagonal fun s : Fin N → n × Fin 2 => W fun b => (s b).1) * turnAll n N t
      = turnAll n N t * diagonal fun s => W fun b => (s b).1 := by
    ext s u
    rw [diagonal_mul, mul_diagonal]
    by_cases h : ∀ b, (s b).1 = (u b).1
    · rw [show (fun b => (s b).1) = fun b => (u b).1 from funext h, mul_comm]
    · push Not at h
      obtain ⟨b, hb⟩ := h
      have : turnAll n N t s u = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [spinForm, hb, psi_zero])
      rw [this]; simp
  rw [manyH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ (diagonal _), comm, ← Matrix.mul_assoc,
    turnAll_unit, Matrix.one_mul, turnAll, oneBody_conj _ _ (spin_turn_unit t), spinForm_conj]; rfl

lemma psi_add (a b : ℍ[ℝ]) : psi (a + b) = psi a + psi b := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [psi] <;> ring
lemma spinForm_add (A B : Matrix n n ℍ[ℝ]) : spinForm (A + B) = spinForm A + spinForm B := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [spinForm, psi_add]
lemma tens_update_add {o : Type} [Fintype o] [DecidableEq o] {N : ℕ} (a : Fin N) (A B : Matrix o o ℂ) :
    tens (Function.update (fun _ => 1) a (A + B))
      = tens (Function.update (fun _ => 1) a A) + tens (Function.update (fun _ => 1) a B) := by
  ext s t
  simp only [tens, of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have : ∀ C : Matrix o o ℂ, ∏ x ∈ Finset.univ.erase a,
      Function.update (fun _ : Fin N => (1 : Matrix o o ℂ)) a C x (s x) (t x)
      = ∏ x ∈ Finset.univ.erase a, (1 : Matrix o o ℂ) (s x) (t x) := fun C =>
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, this, this]; simp [add_mul]
lemma oneBody_add {o : Type} [Fintype o] [DecidableEq o] (N : ℕ) (A B : Matrix o o ℂ) :
    oneBody N (A + B) = oneBody N A + oneBody N B := by
  simp only [oneBody, tens_update_add, Finset.sum_add_distrib]
lemma turn_average (N : ℕ) (M : Matrix n n ℍ[ℝ]) (W : (Fin N → n) → ℂ) :
    ∑ t, (turnAll n N t)ᴴ * manyH N M W * turnAll n N t
      = manyH N (scalarPart M) W + manyH N (scalarPart M) W + manyH N (scalarPart M) W
        + manyH N (scalarPart M) W := by
  have h1 : (∑ t, of fun i j => star (turn t) * M i j * turn t)
      = scalarPart M + scalarPart M + scalarPart M + scalarPart M := by
    ext1 i j
    rw [Matrix.sum_apply]
    simp only [of_apply, turn_sum, Matrix.add_apply, scalarPart, toQ]
    rw [← Quaternion.coe_add, ← Quaternion.coe_add, ← Quaternion.coe_add]; congr 1; ring
  have h2 : ∑ t, oneBody N (spinForm (of fun i j => star (turn t) * M i j * turn t))
      = oneBody N (spinForm (∑ t, of fun i j => star (turn t) * M i j * turn t)) := by
    simp only [Fin.sum_univ_four, spinForm_add, oneBody_add]
  simp only [manyH_turn]
  simp only [manyH, Finset.sum_add_distrib]
  rw [h2, h1]
  simp only [spinForm_add, oneBody_add, Fin.sum_univ_four]; abel

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- energy expectation value of a state, not normalised -/
noncomputable def energy (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ := (star ψ ⬝ᵥ (H *ᵥ ψ)).re
/-- squared length of a state -/
noncomputable def norm2 (ψ : ι → ℂ) : ℝ := (star ψ ⬝ᵥ ψ).re

lemma energy_conj (H U : Matrix ι ι ℂ) (ψ : ι → ℂ) : energy (Uᴴ * H * U) ψ = energy H (U *ᵥ ψ) := by
  rw [energy, energy, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
lemma energy_add (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) : energy (A + B) ψ = energy A ψ + energy B ψ := by
  simp [energy, add_mulVec, dotProduct_add]
lemma norm2_unit (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (ψ : ι → ℂ) : norm2 (U *ᵥ ψ) = norm2 ψ := by
  rw [norm2, norm2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

/-- states of `N` electrons change sign when two electrons are exchanged -/
def Antisym {o : Type} {N : ℕ} (ψ : (Fin N → o) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → o), ψ (s ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ s

lemma turn_antisym (N : ℕ) (t : Fin 4) (ψ : (Fin N → n × Fin 2) → ℂ) (h : Antisym ψ) :
    Antisym (turnAll n N t *ᵥ ψ) := by
  intro σ s
  let r : (Fin N → n × Fin 2) ≃ (Fin N → n × Fin 2) :=
    ⟨fun u => u ∘ σ, fun u => u ∘ σ.symm, fun u => by ext1 i; simp, fun u => by ext1 i; simp⟩
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e1 : turnAll n N t (s ∘ σ) (u ∘ σ) = turnAll n N t s u := tens_perm _ σ s u
  change turnAll n N t (s ∘ σ) (u ∘ σ) * ψ (u ∘ σ) = _
  rw [e1, h σ u]; ring

/-- **Spin-orbit coupling never raises the ground state**, for any molecule, any number of electrons and
any interaction of their positions: every lower bound `e` for the energy of all antisymmetric states
with the coupling is one without it. So `E₀` with coupling `≤` `E₀` without. -/
theorem spin_orbit_never_raises (N : ℕ) (M : Matrix n n ℍ[ℝ]) (W : (Fin N → n) → ℂ) (e : ℝ)
    (h : ∀ ψ, Antisym ψ → e * norm2 ψ ≤ energy (manyH N M W) ψ)
    (ψ : (Fin N → n × Fin 2) → ℂ) (hψ : Antisym ψ) :
    e * norm2 ψ ≤ energy (manyH N (scalarPart M) W) ψ := by
  have h1 : ∀ t, e * norm2 ψ ≤ energy ((turnAll n N t)ᴴ * manyH N M W * turnAll n N t) ψ := fun t => by
    rw [energy_conj, ← norm2_unit _ (turnAll_unit N t) ψ]
    exact h _ (turn_antisym N t ψ hψ)
  have h2 := congrArg (fun A => energy A ψ) (turn_average N M W)
  simp only [Fin.sum_univ_four, energy_add] at h2
  have a := h1 0; have b := h1 1; have c := h1 2; have d := h1 3
  linarith
end many
end VIF.Dirac
