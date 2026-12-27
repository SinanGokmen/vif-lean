import VifGeneral.Quaternion
/-! What spin-orbit coupling can and cannot do to a graph: only rings feel its direction, and the
t2g shell of one metal atom is a three-membered ring. -/
set_option linter.unusedSectionVars false
open Matrix Module Quaternion
namespace VIF
variable {n : Type} [Fintype n] [DecidableEq n]

/-- a real graph seen as a quaternionic one -/
def toQ (R : Matrix n n ℝ) : Matrix n n ℍ[ℝ] := of fun i j => (R i j : ℍ[ℝ])

lemma coe_sum' {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := map_sum (algebraMap ℝ ℍ[ℝ]) f s
lemma toQ_mul (R T : Matrix n n ℝ) : toQ (R * T) = toQ R * toQ T := by
  ext1 i j; simp only [toQ, of_apply, mul_apply, coe_sum', Quaternion.coe_mul]
lemma toQ_diag (d : n → ℝ) : toQ (diagonal d) = diagonal fun i => (d i : ℍ[ℝ]) := by
  ext1 i j; by_cases h : i = j
  · subst h; simp [toQ]
  · simp [toQ, h]
lemma toQ_star (R : Matrix n n ℝ) : (toQ R)ᴴ = toQ Rᵀ := by ext1 i j; simp [toQ]

/-- Without spin-orbit coupling every orbital level is exactly one Kramers pair. -/
theorem no_spin_orbit (R : Matrix n n ℝ) (hR : R.IsSymm) : LPI (emb (toQ R)) = 4 • LPI R := by
  obtain ⟨U, d, hU, hd⟩ := exists_orth_diag R hR
  have hU' : toQ U * toQ Uᵀ = 1 := by
    rw [← toQ_mul, mul_eq_one_comm.1 hU, ← diagonal_one, toQ_diag, ← diagonal_one]; simp
  rw [← spin_frame _ _ _ hU', toQ_star, ← toQ_mul, ← toQ_mul, hd, toQ_diag, LPI_emb_diag, ← hd,
    LPI_congr _ _ (isUnit_of_orth hU)]

lemma unit_cancel {a : ℍ[ℝ]} (h : star a * a = 1) : a * star a = 1 := by
  rw [Quaternion.star_mul_self] at h; rw [Quaternion.self_mul_star, h]

/-- On a forest (every vertex `j` has at most one smaller neighbour `p j`) spin axes can be chosen
atom by atom so that every line becomes a real number, its own length. -/
theorem forest_gauge {N : ℕ} (M : Matrix (Fin N) (Fin N) ℍ[ℝ]) (p : Fin N → Fin N)
    (hp : ∀ i j, i < j → M i j ≠ 0 → i = p j) :
    ∃ u : Fin N → ℍ[ℝ], (∀ i, star (u i) * u i = 1) ∧
      ∀ i j, i < j → star (u i) * M i j * u j = (‖M i j‖ : ℝ) := by
  suffices h : ∀ k : ℕ, ∃ u : Fin N → ℍ[ℝ], (∀ i, star (u i) * u i = 1) ∧
      ∀ i j, i < j → j.1 < k → star (u i) * M i j * u j = (‖M i j‖ : ℝ) by
    obtain ⟨u, h1, h2⟩ := h N; exact ⟨u, h1, fun i j hij => h2 i j hij j.2⟩
  intro k
  induction k with
  | zero => exact ⟨fun _ => 1, by simp, fun i j _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨u, h1, h2⟩ := ih
    by_cases hk : k < N
    swap
    · exact ⟨u, h1, fun i j hij _ => h2 i j hij (by omega)⟩
    let c : Fin N := ⟨k, hk⟩
    by_cases hc : p c < c ∧ M (p c) c ≠ 0
    · obtain ⟨hlt, hne⟩ := hc
      set w := M (p c) c with hw
      have hn : ‖w‖ ≠ 0 := by simpa using hne
      have hww : w * star w = ((‖w‖ * ‖w‖ : ℝ) : ℍ[ℝ]) := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
      let v : ℍ[ℝ] := ((‖w‖⁻¹ : ℝ) : ℍ[ℝ]) * (star w * u (p c))
      have hv : star (u (p c)) * w * v = (‖w‖ : ℝ) := by
        calc star (u (p c)) * w * v
            = ((‖w‖⁻¹ : ℝ) : ℍ[ℝ]) * (star (u (p c)) * (w * star w) * u (p c)) := by
              simp only [v]; rw [← mul_assoc, ← Quaternion.coe_commutes]; simp only [mul_assoc]
          _ = ((‖w‖⁻¹ * (‖w‖ * ‖w‖) : ℝ) : ℍ[ℝ]) * (star (u (p c)) * u (p c)) := by
              rw [hww, ← Quaternion.coe_commutes, mul_assoc, ← mul_assoc, ← Quaternion.coe_mul]
          _ = _ := by rw [h1, mul_one]; congr 1; field_simp
      have hvu : star v * v = 1 := by
        have : star v = star (u (p c)) * w * ((‖w‖⁻¹ : ℝ) : ℍ[ℝ]) := by
          simp only [v, star_mul, star_star, Quaternion.star_coe]
        rw [this, ← Quaternion.coe_commutes, mul_assoc, hv, ← Quaternion.coe_mul,
          inv_mul_cancel₀ hn]; rfl
      refine ⟨Function.update u c v, fun i => ?_, fun i j hij hj => ?_⟩
      · by_cases h : i = c
        · subst h; simpa using hvu
        · simpa [h] using h1 i
      · have hic : i ≠ c := by
          rintro rfl; have : k < j.1 := hij; omega
        by_cases h : j = c
        · subst h
          rw [Function.update_self, Function.update_of_ne hic]
          by_cases h0 : M i c = 0
          · simp [h0]
          · have := hp i c hij h0; rw [this]; exact hv
        · rw [Function.update_of_ne h, Function.update_of_ne hic]
          exact h2 i j hij (by have : j.1 ≠ k := fun e => h (Fin.ext e); omega)
    · refine ⟨u, h1, fun i j hij hj => ?_⟩
      by_cases h : j = c
      · subst h
        by_cases h0 : M i c = 0
        · simp [h0]
        · have e := hp i c hij h0
          exact absurd ⟨e ▸ hij, e ▸ h0⟩ hc
      · exact h2 i j hij (by have : j.1 ≠ k := fun e => h (Fin.ext e); omega)

/-- lengths of the lines, with the original loops -/
noncomputable def lengths (M : Matrix n n ℍ[ℝ]) : Matrix n n ℝ :=
  of fun i j => if i = j then (M i i).re else ‖M i j‖

/-- **Without a ring, spin-orbit coupling has no direction**: a forest of quaternionic lines has
the level pattern of the ordinary real graph with the same line lengths. -/
theorem forest_spin_orbit {N : ℕ} (M : Matrix (Fin N) (Fin N) ℍ[ℝ]) (hM : M.IsHermitian)
    (p : Fin N → Fin N) (hp : ∀ i j, i < j → M i j ≠ 0 → i = p j) :
    LPI (emb M) = 4 • LPI (lengths M) := by
  obtain ⟨u, h1, h2⟩ := forest_gauge M p hp
  have hP : diagonal u * diagonal (fun i => star (u i)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext1 i; exact unit_cancel (h1 i)
  have hs : (lengths M).IsSymm := by
    ext i j; by_cases h : i = j
    · subst h; rfl
    · simp [lengths, h, Ne.symm h, ← herm_app hM i j]
  rw [← no_spin_orbit _ hs, ← spin_frame M _ _ hP]
  congr 2
  ext1 i j
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [toQ, lengths, of_apply, Pi.star_apply]
  rcases lt_trichotomy i j with h | h | h
  · rw [h2 i j h, ite_eq_right h.ne]
  · subst h
    rw [ite_eq_left rfl]; conv_lhs => rw [herm_diag hM i]
    rw [← Quaternion.coe_commutes, mul_assoc, h1, mul_one]
  · have := congrArg star (h2 j i h)
    simp only [star_mul, star_star, Quaternion.star_coe, herm_app hM, ← mul_assoc] at this
    rw [this, ite_eq_right h.ne', ← herm_app hM i j, norm_star]

/-- Spin-orbit coupling `ζ l·s` in the t2g shell (yz, zx, xy): the lines carry -k, -i, -j. -/
noncomputable def t2gSO (z : ℝ) : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  !![0, ⟨0, 0, 0, -(z/2)⟩, ⟨0, 0, z/2, 0⟩;
     ⟨0, 0, 0, z/2⟩, 0, ⟨0, -(z/2), 0, 0⟩;
     ⟨0, 0, -(z/2), 0⟩, ⟨0, z/2, 0, 0⟩, 0]

/-- local spin axes of the three orbitals -/
noncomputable def t2gFrame : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  diagonal ![1, ⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩]

/-- **The t2g shell is a three-membered ring**: in local spin axes its spin-orbit coupling is the
real triangle with all lines `ζ/2`. -/
theorem t2g_triangle (z : ℝ) :
    t2gFrameᴴ * t2gSO z * t2gFrame = toQ !![0, z/2, z/2; z/2, 0, z/2; z/2, z/2, 0] := by
  ext1 i j
  rw [t2gFrame, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [t2gSO, toQ, -Quaternion.coe_div]

/-- levels of the t2g shell: one pair (j = 1/2) up by `ζ`, two pairs (j = 3/2) down by `ζ/2` -/
noncomputable def t2gLevels (z : ℝ) : Fin 3 → ℝ := ![z, -(z/2), -(z/2)]

/-- These are the levels of a triangle with a **Möbius** sign: `-2|β| cos((2k+1)π/3)`, `|β| = ζ/2`. -/
theorem t2g_moebius (z : ℝ) : t2gLevels z =
    ![-2 * (z/2) * Real.cos (3 * Real.pi / 3), -2 * (z/2) * Real.cos (1 * Real.pi / 3),
      -2 * (z/2) * Real.cos (5 * Real.pi / 3)] := by
  have h5 : Real.cos (5 * Real.pi / 3) = 1/2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have h3 : Real.cos (3 * Real.pi / 3) = -1 := by
    rw [show 3 * Real.pi / 3 = Real.pi by ring, Real.cos_pi]
  ext i; fin_cases i <;> simp [t2gLevels, h3, h5] <;> ring

lemma card_iff (p q : Fin 3 → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ i, p i ↔ q i) :
    Fintype.card {i // p i} = Fintype.card {i // q i} :=
  Fintype.card_congr (Equiv.subtypeEquivRight h)

/-- Exact level count of the t2g shell with spin-orbit coupling at any energy. -/
theorem t2g_count (z E : ℝ) : LPI (emb (t2gSO z - diagonal fun _ => (E : ℍ[ℝ])))
    = 4 • (Fintype.card {i // t2gLevels z i < E}, Fintype.card {i // t2gLevels z i = E},
        Fintype.card {i // E < t2gLevels z i}) := by
  have hF : t2gFrame * t2gFrameᴴ = 1 := by
    rw [t2gFrame, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1
    ext1 i; fin_cases i <;> ext <;> simp
  have hF' : t2gFrameᴴ * t2gFrame = 1 := by
    rw [t2gFrame, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1
    ext1 i; fin_cases i <;> ext <;> simp
  have hc : t2gFrameᴴ * (diagonal fun _ => (E : ℍ[ℝ])) * t2gFrame
      = diagonal fun _ => (E : ℍ[ℝ]) := by
    have : t2gFrameᴴ * (diagonal fun _ => (E : ℍ[ℝ])) = (diagonal fun _ => (E : ℍ[ℝ])) * t2gFrameᴴ := by
      ext1 i j; rw [mul_diagonal, diagonal_mul, Quaternion.coe_commutes]
    rw [this, Matrix.mul_assoc, hF', Matrix.mul_one]
  set R : Matrix (Fin 3) (Fin 3) ℝ := !![-E, z/2, z/2; z/2, -E, z/2; z/2, z/2, -E] with hR
  have e1 : t2gFrameᴴ * (t2gSO z - diagonal fun _ => (E : ℍ[ℝ])) * t2gFrame = toQ R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, t2g_triangle, hc]
    ext1 i j; fin_cases i <;> fin_cases j <;> simp [toQ, hR]
  have hs : R.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hV : IsUnit !![(1:ℝ), 1, 1; 1, -1, 1; 1, 0, -2] := by
    rw [Matrix.isUnit_iff_isUnit_det, det_fin_three]; simp; norm_num
  have e2 : !![(1:ℝ), 1, 1; 1, -1, 1; 1, 0, -2]ᵀ * R * !![(1:ℝ), 1, 1; 1, -1, 1; 1, 0, -2]
      = diagonal ![3 * (z - E), 2 * (-(z/2) - E), 6 * (-(z/2) - E)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hR, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [← spin_frame _ _ _ hF, e1, no_spin_orbit R hs, ← LPI_congr R _ hV, e2]
  congr 1
  simp only [LPI, negIdx_diagonal, zeroIdx_diagonal, posIdx_diagonal]
  rw [card_iff (fun i => _ < 0) (fun i => t2gLevels z i < E) fun i => by
      fin_cases i <;> simp [t2gLevels] <;> constructor <;> intro h <;> linarith,
    card_iff (fun i => _ = 0) (fun i => t2gLevels z i = E) fun i => by
      fin_cases i <;> simp [t2gLevels] <;> constructor <;> intro h <;> linarith,
    card_iff (fun i => 0 < _) (fun i => E < t2gLevels z i) fun i => by
      fin_cases i <;> simp [t2gLevels] <;> constructor <;> intro h <;> linarith]

/-- **Why low-spin d⁴ of heavy metals can be nonmagnetic.** For any `ζ > 0` a t2g shell has exactly
two Kramers pairs below a gap: four electrons close it. Without the coupling the three levels
coincide and four electrons leave it open. -/
theorem t2g4_closed (z : ℝ) (hz : 0 < z) :
    LPI (emb (t2gSO z - diagonal fun _ => ((0 : ℝ) : ℍ[ℝ]))) = 4 • (2, 0, 1) ∧
      LPI (emb (t2gSO 0 - diagonal fun _ => ((0 : ℝ) : ℍ[ℝ]))) = 4 • (0, 3, 0) := by
  constructor
  · rw [t2g_count,
      card_iff (fun i => t2gLevels z i < 0) (fun i => i ≠ 0) fun i => by
        fin_cases i <;> simp [t2gLevels, hz, hz.le],
      card_iff (fun i => t2gLevels z i = 0) (fun _ => False) fun i => by
        fin_cases i <;> simp [t2gLevels, hz.ne'],
      card_iff (fun i => 0 < t2gLevels z i) (fun i => i = 0) fun i => by
        fin_cases i <;> simp [t2gLevels, hz, hz.le, (half_pos hz).le]]
    rfl
  · rw [t2g_count,
      card_iff (fun i => t2gLevels 0 i < 0) (fun _ => False) fun i => by
        fin_cases i <;> simp [t2gLevels],
      card_iff (fun i => t2gLevels 0 i = 0) (fun _ => True) fun i => by
        fin_cases i <;> simp [t2gLevels],
      card_iff (fun i => 0 < t2gLevels 0 i) (fun _ => False) fun i => by
        fin_cases i <;> simp [t2gLevels]]
    rfl

/-- **Twisted ring.** Bloch wave on a ring of `N` atoms whose loop product is `e^{iθ}`
(`θ = 0` Hückel, `θ = π` Möbius, anything between from spin-orbit coupling). -/
theorem twisted_ring (N : ℕ) (hN : N ≠ 0) (θ : ℝ) (k : ℤ) :
    let φ : ℝ := (θ + 2 * Real.pi * k) / N
    let f : ℤ → ℂ := fun m => Complex.exp (Complex.I * φ * m)
    (∀ m, f (m + 1) + f (m - 1) = (2 * Real.cos φ : ℝ) * f m) ∧
      ∀ m, f (m + N) = Complex.exp (Complex.I * θ) * f m := by
  intro φ f
  constructor
  · intro m
    simp only [f]
    push_cast
    rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  · intro m
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    simp only [f]
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    simp only [φ]; push_cast; field_simp; ring

/-- Hückel rings pair the waves `k, -k` and leave `k = 0` single: 4n+2 electrons close a shell.
Möbius rings pair every wave, `k` with `-1-k`: 4n electrons close a shell. -/
theorem ring_pairing (N : ℕ) (k : ℤ) :
    Real.cos ((0 + 2 * Real.pi * k) / N) = Real.cos ((0 + 2 * Real.pi * (-k : ℤ)) / N) ∧
    Real.cos ((Real.pi + 2 * Real.pi * k) / N)
      = Real.cos ((Real.pi + 2 * Real.pi * (-1 - k : ℤ)) / N) := by
  constructor <;> rw [← Real.cos_neg] <;> congr 1 <;> push_cast <;> ring
end VIF
