import VifGeneral.Algorithm
/-! Spin-orbit coupling inside the graph: every line carries a quaternion.
A time-reversal-symmetric one-electron operator in a real orbital basis is a quaternionic Hermitian
matrix; one vertex is one Kramers pair. The same two moves count Kramers pairs. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF

/-- real 4 x 4 matrix of left multiplication by a quaternion -/
def phi (a : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a.re, -a.imI, -a.imJ, -a.imK; a.imI, a.re, -a.imK, a.imJ;
     a.imJ, a.imK, a.re, -a.imI; a.imK, -a.imJ, a.imI, a.re]

lemma phi_mul (a b : ℍ[ℝ]) : phi (a * b) = phi a * phi b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phi, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
lemma phi_star (a : ℍ[ℝ]) : phi (star a) = (phi a)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi]
lemma phi_add (a b : ℍ[ℝ]) : phi (a + b) = phi a + phi b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi] <;> ring
lemma phi_sub (a b : ℍ[ℝ]) : phi (a - b) = phi a - phi b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi] <;> ring
lemma phi_coe (r : ℝ) : phi (r : ℍ[ℝ]) = diagonal fun _ => r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi]
lemma phi_zero : phi 0 = 0 := by simpa using phi_coe 0
lemma phi_one : phi 1 = 1 := by simpa using phi_coe 1
/-- `phi` as an additive map, to push it through sums -/
def phiHom : ℍ[ℝ] →+ Matrix (Fin 4) (Fin 4) ℝ := ⟨⟨phi, phi_zero⟩, phi_add⟩

section emb
variable {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- real form of a quaternionic graph: four real copies of every vertex -/
def emb (M : Matrix n m ℍ[ℝ]) : Matrix (n × Fin 4) (m × Fin 4) ℝ :=
  of fun p r => phi (M p.1 r.1) p.2 r.2

lemma emb_mul (M : Matrix n m ℍ[ℝ]) (N : Matrix m k ℍ[ℝ]) : emb (M * N) = emb M * emb N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h : phi ((M * N) i j) = ∑ l, phi (M i l) * phi (N l j) := by
    rw [mul_apply]; change phiHom _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => phi_mul _ _
  simp only [emb, of_apply, mul_apply, Fintype.sum_prod_type]
  rw [mul_apply] at h
  rw [h, Matrix.sum_apply]; rfl
lemma emb_star (M : Matrix n m ℍ[ℝ]) : emb Mᴴ = (emb M)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [emb, phi_star]
lemma emb_sub (M N : Matrix n m ℍ[ℝ]) : emb (M - N) = emb M - emb N := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [emb, phi_sub]
lemma emb_diag (d : n → ℝ) :
    emb (diagonal fun i => (d i : ℍ[ℝ])) = diagonal fun p : n × Fin 4 => d p.1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp [emb, phi_coe, diagonal_apply]
  · simp [emb, h, phi_zero, diagonal_apply]
lemma emb_one : emb (1 : Matrix n n ℍ[ℝ]) = 1 := by simpa using emb_diag (n := n) fun _ => 1
lemma emb_zero : emb (0 : Matrix n m ℍ[ℝ]) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp [emb, phi_zero]
lemma emb_symm {M : Matrix n n ℍ[ℝ]} (h : M.IsHermitian) : (emb M).IsSymm := by
  unfold Matrix.IsSymm; rw [← emb_star, h.eq]

/-- **Quaternionic congruence keeps the count**: vertices may be rescaled by quaternions, i.e. each
orbital may choose its own spin axis. -/
theorem spin_frame (M P Q : Matrix n n ℍ[ℝ]) (h : P * Q = 1) :
    LPI (emb (Pᴴ * M * P)) = LPI (emb M) := by
  rw [emb_mul, emb_mul, emb_star]
  exact LPI_congr _ _ (IsUnit.of_mul_eq_one (emb Q) (by rw [← emb_mul, h, emb_one]))

/-- Eliminating a block of a spin-orbit graph. -/
theorem quat_eliminate (A : Matrix n n ℍ[ℝ]) (B : Matrix n m ℍ[ℝ]) (D D' : Matrix m m ℍ[ℝ])
    (hA : A.IsHermitian) (hD : D.IsHermitian) (h : D * D' = 1) :
    LPI (emb (fromBlocks A B Bᴴ D)) = LPI (emb (A - B * D' * Bᴴ)) + LPI (emb D) := by
  have e1 : emb D * emb D' = 1 := by rw [← emb_mul, h, emb_one]
  have hs : (emb (fromBlocks A B Bᴴ D)).submatrix (Equiv.sumProdDistrib n m (Fin 4)).symm
      (Equiv.sumProdDistrib n m (Fin 4)).symm = fromBlocks (emb A) (emb B) (emb B)ᵀ (emb D) := by
    rw [← emb_star]; ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> rfl
  rw [← LPI_reindex _ (Equiv.sumProdDistrib n m (Fin 4)).symm, hs,
    LPI_eliminate _ _ _ (emb_symm hA) (emb_symm hD) (IsUnit.of_mul_eq_one _ e1),
    inv_eq_right_inv e1, emb_sub, emb_mul, emb_mul, emb_star]

lemma card_pair (p : n → Prop) [DecidablePred p] :
    Fintype.card {x : n × Fin 4 // p x.1} = 4 * Fintype.card {i // p i} := by
  rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := p) (β := Fin 4))]
  simp [mul_comm]

/-- A real diagonal graph has four real copies of each level. -/
theorem LPI_emb_diag (d : n → ℝ) : LPI (emb (diagonal fun i => (d i : ℍ[ℝ])))
    = 4 • LPI (diagonal d) := by
  rw [emb_diag]
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Prod.smul_mk, smul_eq_mul]
  rw [card_pair (fun i => d i < 0), card_pair (fun i => d i = 0), card_pair (fun i => 0 < d i)]
end emb

lemma herm_app {n : Type*} {M : Matrix n n ℍ[ℝ]} (h : M.IsHermitian) (i j : n) :
    star (M i j) = M j i := h.apply j i
lemma herm_diag {n : Type*} {M : Matrix n n ℍ[ℝ]} (h : M.IsHermitian) (i : n) :
    M i i = ((M i i).re : ℍ[ℝ]) := by
  have := herm_app h i i
  exact (Quaternion.star_eq_self.1 this)

/-- Reduction of a graph with quaternionic lines; `t` counts Kramers pairs. -/
inductive RedH : (n : Type) → [Fintype n] → [DecidableEq n] → Matrix n n ℍ[ℝ] → ℕ × ℕ × ℕ → Prop
  | dots (n : Type) [Fintype n] [DecidableEq n] : RedH n 0 (0, Fintype.card n, 0)
  | loop (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℍ[ℝ]) (i : n) (t : ℕ × ℕ × ℕ)
      (h : M i i ≠ 0)
      (r : RedH {j // j ≠ i} (of fun x y => M x y - M x i * (M i i)⁻¹ * M i y) t) :
      RedH n M (t + if (M i i).re < 0 then (1, 0, 0) else (0, 0, 1))
  | edge (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℍ[ℝ]) (i j : n) (t : ℕ × ℕ × ℕ)
      (hij : i ≠ j) (hi : M i i = 0) (hj : M j j = 0) (h : M i j ≠ 0)
      (r : RedH {k // k ≠ i ∧ k ≠ j}
        (of fun x y => M x y - (M x i * (M j i)⁻¹ * M j y + M x j * (M i j)⁻¹ * M i y)) t) :
      RedH n M (t + (1, 0, 1))

lemma coe_two : ((2 : ℝ) : ℍ[ℝ]) = 2 := map_ofNat (algebraMap ℝ ℍ[ℝ]) 2

lemma LPI_edgeH (w : ℍ[ℝ]) (h : w ≠ 0) : LPI (emb !![0, w; star w, 0]) = 4 • (1, 0, 1) := by
  have h2 : (2 : ℍ[ℝ]) ≠ 0 := by
    rw [← coe_two]; intro h
    have := congrArg QuaternionAlgebra.re h; norm_num at this
  have hq : !![(1 : ℍ[ℝ]), 1; w⁻¹, -w⁻¹] * !![2⁻¹, 2⁻¹ * w; 2⁻¹, -(2⁻¹ * w)] = 1 := by
    have e : (2⁻¹ : ℍ[ℝ]) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
    have c : w⁻¹ * 2⁻¹ * w + w⁻¹ * 2⁻¹ * w = 1 := by
      rw [← add_mul, ← mul_add, e, mul_one, inv_mul_cancel₀ h]
    ext1 i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e, ← mul_assoc, c]
  have hs : star w ≠ 0 := by simpa using h
  have key : !![(1 : ℍ[ℝ]), 1; w⁻¹, -w⁻¹]ᴴ * !![0, w; star w, 0] * !![(1 : ℍ[ℝ]), 1; w⁻¹, -w⁻¹]
      = diagonal fun i => ((![(2:ℝ), -2] i : ℝ) : ℍ[ℝ]) := by
    ext1 i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h, hs, star_inv₀, coe_two] <;> norm_num
  rw [← spin_frame _ _ _ hq, key, LPI_emb_diag]
  congr 1
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_two]
  norm_num

lemma LPI_emb_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℍ[ℝ]) (e : m ≃ n) : LPI (emb (M.submatrix e e)) = LPI (emb M) := by
  rw [← LPI_reindex (emb M) (e.prodCongr (Equiv.refl (Fin 4)))]; rfl

/-- **Soundness with spin-orbit coupling**: the two moves count Kramers pairs. -/
theorem RedH.sound {n : Type} [i1 : Fintype n] [i2 : DecidableEq n] {M : Matrix n n ℍ[ℝ]}
    {t : ℕ × ℕ × ℕ} (r : RedH n M t) : M.IsHermitian → LPI (emb M) = 4 • t := by
  induction r with
  | dots n => intro _; rw [emb_zero, LPI_zero]; simp [mul_comm]
  | loop n M i t h r ih =>
    intro hM
    let f : {j // j ≠ i} ⊕ Unit → n := Sum.elim Subtype.val fun _ => i
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) hab
        · simpa [f] using hab
        · exact absurd (by simpa [f] using hab) ha
        · exact absurd (by simpa [f] using hab.symm) hb
        · rfl
      · intro a; by_cases ha : a = i
        · exact ⟨Sum.inr (), ha.symm⟩
        · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
    let e := Equiv.ofBijective f hf
    let A : Matrix {j // j ≠ i} {j // j ≠ i} ℍ[ℝ] := of fun x y => M x y
    let B : Matrix {j // j ≠ i} Unit ℍ[ℝ] := of fun x _ => M x i
    have hs : M.submatrix e e = fromBlocks A B Bᴴ (diagonal fun _ => M i i) := by
      ext1 (x | x) (y | y)
      · rfl
      · rfl
      · exact (herm_app hM _ _).symm
      · simp [e, f, diagonal]
    have hA : A.IsHermitian := by ext1 x y; exact herm_app hM _ _
    have hD : (diagonal fun _ : Unit => M i i).IsHermitian := by
      ext1 x y; simpa [diagonal] using herm_app hM i i
    have hS : A - B * (diagonal fun _ : Unit => (M i i)⁻¹) * Bᴴ
        = of fun (x y : {j // j ≠ i}) => M x y - M x i * (M i i)⁻¹ * M i y := by
      ext1 x y
      rw [Matrix.sub_apply, mul_apply]
      simp only [mul_diagonal, Finset.univ_unique, Finset.sum_singleton, conjTranspose_apply, A, B,
        of_apply]
      rw [herm_app hM y i]
    have hl : LPI (emb (diagonal fun _ : Unit => M i i))
        = 4 • (if (M i i).re < 0 then ((1, 0, 0) : ℕ × ℕ × ℕ) else (0, 0, 1)) := by
      have hr : (M i i).re ≠ 0 := by
        intro h0; apply h; rw [herm_diag hM i, h0]; simp
      rw [← LPI_loop _ hr, ← LPI_emb_diag]; congr 3; ext1; exact herm_diag hM i
    rw [← LPI_emb_reindex M e, hs, quat_eliminate A B _ (diagonal fun _ : Unit => (M i i)⁻¹) hA hD
      (by rw [diagonal_mul_diagonal, ← diagonal_one]; simp [h]), hS, hl, smul_add,
      ih (by ext1 x y; simp only [conjTranspose_apply, of_apply, star_sub, star_mul, star_inv₀,
               herm_app hM, mul_assoc])]
  | edge n M i j t hij hi hj h r ih =>
    intro hM
    let f : {k // k ≠ i ∧ k ≠ j} ⊕ Fin 2 → n := Sum.elim Subtype.val ![i, j]
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) hab
        · simpa [f] using hab
        · fin_cases b
          · exact absurd (by simpa [f] using hab) ha.1
          · exact absurd (by simpa [f] using hab) ha.2
        · fin_cases a
          · exact absurd (by simpa [f] using hab.symm) hb.1
          · exact absurd (by simpa [f] using hab.symm) hb.2
        · fin_cases a <;> fin_cases b <;> simp_all [f]
      · intro a; by_cases ha : a = i
        · exact ⟨Sum.inr 0, by simp [f, ha]⟩
        · by_cases hb : a = j
          · exact ⟨Sum.inr 1, by simp [f, hb]⟩
          · exact ⟨Sum.inl ⟨a, ha, hb⟩, rfl⟩
    let e := Equiv.ofBijective f hf
    let A : Matrix {k // k ≠ i ∧ k ≠ j} {k // k ≠ i ∧ k ≠ j} ℍ[ℝ] := of fun x y => M x y
    let B : Matrix {k // k ≠ i ∧ k ≠ j} (Fin 2) ℍ[ℝ] := of fun x k => M x (![i, j] k)
    have hs : M.submatrix e e = fromBlocks A B Bᴴ !![0, M i j; star (M i j), 0] := by
      ext1 (x | x) (y | y)
      · rfl
      · rfl
      · exact (herm_app hM _ _).symm
      · fin_cases x <;> fin_cases y <;> simp [e, f, hi, hj, herm_app hM i j]
    have hA : A.IsHermitian := by ext1 x y; exact herm_app hM _ _
    have hD : (!![0, M i j; star (M i j), 0] : Matrix (Fin 2) (Fin 2) ℍ[ℝ]).IsHermitian := by
      ext1 x y; fin_cases x <;> fin_cases y <;> simp
    have h' : M j i ≠ 0 := by rw [← herm_app hM i j]; simpa using h
    have hinv : (!![0, M i j; star (M i j), 0] : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
        * !![0, (M j i)⁻¹; (M i j)⁻¹, 0] = 1 := by
      ext1 x y; fin_cases x <;> fin_cases y <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h, h', herm_app hM i j]
    have hS : A - B * (!![0, (M j i)⁻¹; (M i j)⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * Bᴴ
        = of fun (x y : {k // k ≠ i ∧ k ≠ j}) =>
          M x y - (M x i * (M j i)⁻¹ * M j y + M x j * (M i j)⁻¹ * M i y) := by
      ext1 x y
      rw [Matrix.sub_apply]
      simp only [mul_apply, Fin.sum_univ_two, conjTranspose_apply, A, B, of_apply]
      simp [herm_app hM, add_comm]
    rw [← LPI_emb_reindex M e, hs, quat_eliminate A B _ _ hA hD hinv, hS, LPI_edgeH _ h, smul_add,
      ih (by ext1 x y; simp only [conjTranspose_apply, of_apply, star_sub, star_add, star_mul,
               star_inv₀, herm_app hM, mul_assoc]; rw [add_comm])]

/-- **Completeness with spin-orbit coupling.** -/
theorem RedH.complete (N : ℕ) : ∀ (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n ℍ[ℝ]),
    Fintype.card n = N → M.IsHermitian → ∃ t, RedH n M t := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro n _ _ M hN hM
    by_cases h1 : ∃ i, M i i ≠ 0
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨t, ht⟩ := IH _ (by rw [← hN]; exact Fintype.card_subtype_lt (x := i) (by simp))
        {j // j ≠ i} (of fun x y => M x y - M x i * (M i i)⁻¹ * M i y) rfl
        (by ext1 x y; simp only [conjTranspose_apply, of_apply, star_sub, star_mul, star_inv₀,
              herm_app hM, mul_assoc])
      exact ⟨_, RedH.loop n M i t hi ht⟩
    · push Not at h1
      by_cases h2 : ∃ i j, M i j ≠ 0
      · obtain ⟨i, j, hij⟩ := h2
        have hne : i ≠ j := by rintro rfl; exact hij (h1 i)
        obtain ⟨t, ht⟩ := IH _ (by rw [← hN]; exact Fintype.card_subtype_lt (x := i) (by simp))
          {k // k ≠ i ∧ k ≠ j}
          (of fun x y => M x y - (M x i * (M j i)⁻¹ * M j y + M x j * (M i j)⁻¹ * M i y)) rfl
          (by ext1 x y; simp only [conjTranspose_apply, of_apply, star_sub, star_add, star_mul,
                star_inv₀, herm_app hM, mul_assoc]; rw [add_comm])
        exact ⟨_, RedH.edge n M i j t hne (h1 i) (h1 j) hij ht⟩
      · push Not at h2
        have : M = 0 := by ext1 i j; exact h2 i j
        subst this
        exact ⟨_, RedH.dots n⟩

/-- **Algorithm theorem with spin-orbit coupling and overlap.** Every reduction ends, and its tally
is the number of Kramers pairs below / at / above `E` (each pair is four real levels of `emb`). -/
theorem algorithm_spin_orbit {n : Type} [Fintype n] [DecidableEq n] (H S : Matrix n n ℍ[ℝ]) (E : ℝ)
    (hH : H.IsHermitian) (hS : S.IsHermitian) (hp : (emb S).PosDef) :
    ∃ ε : n × Fin 4 → ℝ, (∃ t, RedH n (H - (E : ℍ[ℝ]) • S) t) ∧
      ∀ t, RedH n (H - (E : ℍ[ℝ]) • S) t →
      4 • t = (Fintype.card {i // ε i < E}, Fintype.card {i // ε i = E},
        Fintype.card {i // E < ε i}) := by
  obtain ⟨C, ε, hC, h1, h2⟩ := exists_levels (emb H) (emb S) (emb_symm hH) hp
  have hE : emb ((E : ℍ[ℝ]) • S) = E • emb S := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [emb, of_apply, Matrix.smul_apply, smul_eq_mul, phi_mul, phi_coe, diagonal_mul]
  have hM : (H - (E : ℍ[ℝ]) • S).IsHermitian := by
    ext1 i j
    simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub,
      star_mul, herm_app hH, herm_app hS, Quaternion.star_coe]
    rw [Quaternion.coe_commutes]
  refine ⟨ε, RedH.complete _ n _ rfl hM, fun t ht => ?_⟩
  rw [← ht.sound hM, emb_sub, hE, LPI_counts_levels _ _ C ε E hC h1 h2]
end VIF
