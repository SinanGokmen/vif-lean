import VifGeneral.Rooms
import VifGeneral.Hydrocarbon
import VifGeneral.CorrelatedRing
/-! # Reactions
A concerted reaction moves double bonds around a ring of atoms. It is forbidden when reactant and product
lie in different rooms (`Rooms`): then a level has to touch `E` on every way from one to the other. For the
ring this is one line of algebra, valid for all bond strengths, and it is the general rule of Woodward and
Hoffmann. With repulsion between the electrons the rule becomes an inequality between energies. -/
set_option linter.unusedSectionVars false
open Matrix Module Set Topology ComplexConjugate
namespace VIF

/-! ## Rings of atoms with any bonds -/
section ring
variable {m : ℕ}

/-- Bonds of a ring of `2(m+1)` atoms, starred atoms as rows, unstarred ones as columns. The double bonds of
the reactant are `o i`, those of the product are `e i`; the last bond of the ring carries the twist `τ`:
`1` if the ring closes on the same side (Hückel), `-1` if it closes with one turn (Möbius). -/
def ringB (o e : Fin (m + 1) → ℝ) (τ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  of fun i j => (if j = i then o i else 0) + (if j.val = i.val + 1 then e i else 0) +
    if i = Fin.last m ∧ j = 0 then τ * e i else 0

/-- **The whole ring in one line**: the product of the breaking bonds against the product of the forming
bonds, with the sign `(-1)^m τ`. -/
theorem det_ringB (o e : Fin (m + 1) → ℝ) (τ : ℝ) :
    (ringB o e τ).det = ∏ i, o i + (-1) ^ m * τ * ∏ i, e i := by
  cases m with
  | zero => simp [ringB]
  | succ k =>
    have c0 : ∀ i : Fin (k + 2), ringB o e τ i 0 = (if i = 0 then o 0 else 0) +
        if i = Fin.last (k + 1) then τ * e (Fin.last (k + 1)) else 0 := by
      intro i
      simp only [ringB, of_apply, and_true]
      have h1 : ¬ ((0 : Fin (k + 2)).val = i.val + 1) := by simp
      rw [ite_eq_right h1, add_zero]
      congr 1
      · by_cases h : i = 0
        · simp [h]
        · simp [h, Ne.symm h]
      · by_cases h : i = Fin.last (k + 1) <;> simp [h]
    have m0 : ((ringB o e τ).submatrix (Fin.succAbove 0) Fin.succ).det = ∏ i : Fin (k + 1), o i.succ := by
      rw [det_of_isUpperTriangular]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [ringB, Fin.succ_ne_zero]
      · intro i j hij
        have hij' : j < i := hij
        have h1 : ¬ j.succ = i.succ := fun h => hij'.ne (Fin.succ_injective _ h)
        have h2 : ¬ (j.val + 1 = i.val + 1 + 1) := by omega
        simp [ringB, Fin.succ_ne_zero, hij'.ne]
        omega
    have ml : ((ringB o e τ).submatrix (Fin.succAbove (Fin.last (k + 1))) Fin.succ).det
        = ∏ i : Fin (k + 1), e i.castSucc := by
      rw [det_of_isLowerTriangular]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : ¬ i.succ = i.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [ringB, Fin.succAbove_last, h1, Fin.succ_ne_zero]
      · intro i j hij
        have hij' : i < j := hij
        have h1 : ¬ j.succ = i.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h2 : ¬ (j.val = i.val) := by omega
        simp [ringB, Fin.succAbove_last, h1, h2, Fin.succ_ne_zero]
    rw [det_succ_column_zero]
    simp only [c0, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [m0, ml, Fin.prod_univ_succ (fun i => o i), Fin.prod_univ_castSucc (fun i => e i)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
    ring

/-- the graph of an alternant molecule with bonds `B` -/
def alt {n : Type} (B : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 B Bᵀ 0

/-- A level of an alternant molecule touches `E` exactly when the determinant of the bonds vanishes, and
then at least two orbitals are nonbonding: a diradical. -/
theorem touches_iff {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    (B.det ≠ 0 ↔ zeroIdx (alt B) = 0) ∧ (B.det = 0 ↔ 2 ≤ zeroIdx (alt B)) := by
  have h := (alternant B).2.2
  have hr := B.rank_le_card_width
  have key : B.det ≠ 0 ↔ B.rank = Fintype.card n := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
    refine ⟨fun h => rank_of_isUnit B h, fun h => ?_⟩
    have r2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have e2 : B.rank = finrank ℝ (LinearMap.range B.mulVecLin) := rfl
    rw [← e2, h, finrank_fintype_fun_eq_card] at r2
    have hk : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact (mulVec_injective_iff_isUnit).1 (LinearMap.ker_eq_bot.1 hk)
  change zeroIdx (alt B) + _ = _ at h
  constructor
  · rw [key]; omega
  · rw [← not_iff_not, ← ne_eq, key]; omega

/-- **A forbidden reaction must pass through a diradical.** If `(-1)^m τ = -1`, then on every way from the
reactant (its own double bonds outweigh) to the product (the new ones outweigh) there is a moment at which
the two products of bonds are equal, and there two electrons lose their bond. Nothing is assumed about
symmetry or bond strengths. -/
theorem forbidden_must_touch {τ : ℝ} (hτ : (-1) ^ m * τ = -1) {o e : ℝ → Fin (m + 1) → ℝ}
    (ho : ContinuousOn o (Icc 0 1)) (he : ContinuousOn e (Icc 0 1))
    (h0 : ∏ i, e 0 i < ∏ i, o 0 i) (h1 : ∏ i, o 1 i < ∏ i, e 1 i) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∏ i, o t i = ∏ i, e t i ∧ 2 ≤ zeroIdx (alt (ringB (o t) (e t) τ)) := by
  have hc : ContinuousOn (fun t => ∏ i, o t i - ∏ i, e t i) (Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_finsetProd _ fun i _ => (continuous_apply i).comp_continuousOn ho
    · exact continuousOn_finsetProd _ fun i _ => (continuous_apply i).comp_continuousOn he
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have hz' : ∏ i, o t i = ∏ i, e t i := sub_eq_zero.1 hz
  refine ⟨t, ht, hz', (touches_iff _).2.1 ?_⟩
  rw [det_ringB, hτ, hz']; ring

/-- **An allowed reaction never touches.** If `(-1)^m τ = 1`, the ring has no nonbonding orbital as long as
the double bonds of the reactant or those of the product are all there, however strong or weak. -/
theorem allowed_never_touches {τ : ℝ} (hτ : (-1) ^ m * τ = 1) {o e : Fin (m + 1) → ℝ}
    (ho : ∀ i, 0 ≤ o i) (he : ∀ i, 0 ≤ e i) (h : (∀ i, 0 < o i) ∨ ∀ i, 0 < e i) :
    zeroIdx (alt (ringB o e τ)) = 0 := by
  refine (touches_iff _).1.1 (ne_of_gt ?_)
  rw [det_ringB, hτ, one_mul]
  have h1 : 0 ≤ ∏ i, o i := Finset.prod_nonneg fun i _ => ho i
  have h2 : 0 ≤ ∏ i, e i := Finset.prod_nonneg fun i _ => he i
  rcases h with h | h
  · have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => h i; linarith
  · have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => h i; linarith
end ring

/-! ## The general rule of Woodward and Hoffmann -/
section rule
variable {ι : Type} [Fintype ι]

/-- Twist of the ring formed by components that react suprafacially (`a k = false`) or antarafacially
(`a k = true`): every antarafacial component turns it once. -/
def twist (a : ι → Bool) : ℝ := ∏ k, if a k then -1 else 1

/-- Number of `(4q+2)`-electron suprafacial and `4r`-electron antarafacial components; component `k` brings
`p k` electron pairs. -/
def counted (p : ι → ℕ) (a : ι → Bool) : ℕ :=
  (Finset.univ.filter fun k => (Odd (p k) ∧ a k = false) ∨ (Even (p k) ∧ a k = true)).card

lemma sign_counted (p : ι → ℕ) (a : ι → Bool) :
    (-1 : ℝ) ^ (∑ k, p k) * twist a = (-1) ^ counted p a := by
  unfold twist counted
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Finset.card_filter,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd (p k) with h | h
  · cases hk : a k <;> simp [h, h.neg_one_pow]
  · cases hk : a k <;> simp [h, h.neg_one_pow]

/-- **The Woodward-Hoffmann rule, with nothing left out.** A ring of components with `m + 1` electron pairs
in all goes from reactant (double bonds `o`) to product (double bonds `e`). The two can be deformed into each
other without a level touching `E` *if and only if* the number of `(4q+2)s` and `(4r)a` components is odd.
All ways through real bonds between starred and unstarred atoms are included, not only the direct one. -/
theorem woodward_hoffmann {m : ℕ} (p : ι → ℕ) (a : ι → Bool) (hp : ∑ k, p k = m + 1)
    {o e : Fin (m + 1) → ℝ} (ho : ∀ i, 0 < o i) (he : ∀ i, 0 < e i) :
    JoinedIn (Clear (Fin (m + 1)) ℝ) (ringB o 0 (twist a)) (ringB 0 e (twist a)) ↔
      Odd (counted p a) := by
  have h1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => ho i
  have h2 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => he i
  have s := sign_counted p a
  rw [hp, pow_succ] at s
  have z : ∏ _i : Fin (m + 1), (0 : ℝ) = 0 := by simp
  rw [alternant_rooms, det_ringB, det_ringB]
  simp only [Pi.zero_apply, z, mul_zero, add_zero, zero_add]
  have e1 : (-1 : ℝ) ^ m * twist a = -(-1) ^ counted p a := by linear_combination -s
  rw [e1]
  rcases Nat.even_or_odd (counted p a) with h | h
  · have hn : ¬ Odd (counted p a) := Nat.not_odd_iff_even.2 h
    simp only [h.neg_one_pow, hn, iff_false, not_lt]
    nlinarith [mul_pos h1 h2]
  · simp only [h.neg_one_pow, h, iff_true]
    nlinarith [mul_pos h1 h2]

/-- **With phases there is always a way round.** In a magnetic field, or with spin-orbit coupling, every
reaction between closed shells can be led past the crossing, including the forbidden ones. -/
theorem phases_lift_the_ban {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    JoinedIn (Clear n ℂ) (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) := by
  have key : ∀ C : Matrix n n ℝ, C.det ≠ 0 → (C.map (algebraMap ℝ ℂ)).det ≠ 0 := fun C h => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using h
  exact one_room_with_phases (key A hA) (key B hB)
end rule

/-! ## Kekulé structures -/
section kekule
variable {n : Type} [Fintype n] [DecidableEq n]

/-- the bonds of a Kekulé structure: starred atom `i` is doubly bonded to unstarred atom `σ i` -/
def kekule (σ : Equiv.Perm n) (w : n → ℝ) : Matrix n n ℝ := of fun i j => if j = σ i then w i else 0

lemma det_kekule (σ : Equiv.Perm n) (w : n → ℝ) :
    (kekule σ w).det = (Equiv.Perm.sign σ : ℤ) * (∏ i, w i) := by
  have e : kekule σ w = diagonal w * (1 : Matrix n n ℝ).submatrix σ id := by
    ext i j
    rw [diagonal_mul]
    simp only [kekule, of_apply, submatrix_apply, id, one_apply]
    by_cases h : j = σ i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e, det_mul, det_diagonal, det_permute, det_one]; ring

/-- **Any number of rings at once.** A reaction that turns one Kekulé structure into another one, around as
many rings as it likes, can avoid touching `E` if and only if the number of its rings with `4q` atoms is
even. Two forbidden reactions done together, in one step, are allowed. -/
theorem kekule_rule (σ σ' : Equiv.Perm n) {w w' : n → ℝ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) :
    JoinedIn (Clear n ℝ) (kekule σ w) (kekule σ' w') ↔
      Even ((σ⁻¹ * σ').cycleType.countP Even) := by
  have h1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hw i
  have h2 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hw' i
  have key : ∀ s : Multiset ℕ, (s.map fun k => -(-1 : ℤˣ) ^ k).prod = (-1) ^ s.countP Even := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.countP_cons]
      rcases Nat.even_or_odd a with h | h
      · simp [h, h.neg_one_pow, pow_succ]
      · simp [Nat.not_even_iff_odd.2 h, h.neg_one_pow]
  have hs := Equiv.Perm.sign_of_cycleType' (σ⁻¹ * σ')
  rw [key, map_mul, Equiv.Perm.sign_inv] at hs
  rw [alternant_rooms, det_kekule, det_kekule]
  have hs' : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ' : ℤ) : ℝ) =
      (-1) ^ (σ⁻¹ * σ').cycleType.countP Even := by
    have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs
    push_cast at this ⊢; exact this
  have e : ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, w i) * (((Equiv.Perm.sign σ' : ℤ) : ℝ) * ∏ i, w' i)
      = (-1) ^ (σ⁻¹ * σ').cycleType.countP Even * ((∏ i, w i) * ∏ i, w' i) := by rw [← hs']; ring
  rw [e]
  rcases Nat.even_or_odd ((σ⁻¹ * σ').cycleType.countP Even) with h | h
  · simp only [h.neg_one_pow, h, iff_true]; nlinarith [mul_pos h1 h2]
  · have hn := Nat.not_even_iff_odd.2 h
    simp only [h.neg_one_pow, hn, iff_false, not_lt]; nlinarith [mul_pos h1 h2]
end kekule

/-! ## The rule with repulsion -/
section repulsion
variable {ι : Type} [Fintype ι] {m : ℕ}

/-- closing sign of the ring: an odd number of antarafacial components turns it into a Möbius ring -/
noncomputable def closing (a : ι → Bool) : Fin (m + 2) → ℂ :=
  if Odd (Finset.univ.filter fun k => a k = true).card then moebius else fun _ => 1

lemma counted_parity (p : ι → ℕ) (a : ι → Bool) :
    (Odd (counted p a) ↔ (Odd (∑ k, p k) ↔ ¬ Odd (Finset.univ.filter fun k => a k = true).card)) := by
  have h : ((counted p a : ℕ) : ZMod 2) =
      ((∑ k, p k : ℕ) : ZMod 2) + (((Finset.univ.filter fun k => a k = true).card : ℕ) : ZMod 2) := by
    unfold counted
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.even_or_odd (p k) with h | h
    · have e : ((p k : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 h
      cases hk : a k <;> simp [h, e]
    · have e : ((p k : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 h
      have h' := Nat.not_even_iff_odd.2 h
      cases hk : a k <;> simp [h, h', e]
      decide
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, h]
  generalize ((∑ k, p k : ℕ) : ZMod 2) = x
  generalize (((Finset.univ.filter fun k => a k = true).card : ℕ) : ZMod 2) = y
  revert x y; decide

/-- **The rule with repulsion.** Close the components to a ring of any number of atoms, with any bond
strengths and any repulsion `W` between the electrons (which may depend on the positions of all of them).
If the number of `(4q+2)s` and `(4r)a` components is odd, the ring closed in this way has the lowest energy
of all ways to close it, at every point of the reaction. `k = ∑ p` is the number of electron pairs. -/
theorem rule_with_repulsion (p : ι → ℕ) (a : ι → Bool) (h : Odd (counted p a)) (b : Fin (m + 2) → ℝ)
    (hb : ∀ l, 0 ≤ b l) (W : Conf (m + 2) → ℝ) (e : ℝ)
    (he : LowerBound (ringH b (closing a) (closing a) W) (∑ k, p k) (∑ k, p k) e)
    (u v : Fin (m + 2) → ℂ) (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1) :
    LowerBound (ringH b u v W) (∑ k, p k) (∑ k, p k) e := by
  have hp := (counted_parity p a).1 h
  unfold closing at he
  by_cases ho : Odd (∑ k, p k)
  · rw [ite_eq_right (hp.1 ho)] at he
    exact correlated_hueckel _ _ ho ho b hb u v hu hv W e he
  · rw [ite_eq_left (by by_contra hc; exact ho (hp.2 hc))] at he
    have hev := Nat.not_odd_iff_even.1 ho
    exact correlated_moebius _ _ hev hev b hb u v hu hv W e he

/-- **In the triplet state the rule turns round.** With one more electron of spin up than pairs and one less
of spin down, the ring that was the worst becomes the best, again for all bonds and every repulsion. -/
theorem rule_reversed_for_triplet (p : ι → ℕ) (a : ι → Bool) (h : Even (counted p a))
    (h1 : 1 ≤ ∑ k, p k) (b : Fin (m + 2) → ℝ) (hb : ∀ l, 0 ≤ b l) (W : Conf (m + 2) → ℝ) (e : ℝ)
    (he : LowerBound (ringH b (closing a) (closing a) W) (∑ k, p k + 1) (∑ k, p k - 1) e)
    (u v : Fin (m + 2) → ℂ) (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1) :
    LowerBound (ringH b u v W) (∑ k, p k + 1) (∑ k, p k - 1) e := by
  have hp := (not_congr (counted_parity p a)).1 (Nat.not_odd_iff_even.2 h)
  unfold closing at he
  by_cases ho : Odd (∑ k, p k)
  · have hc : Odd (Finset.univ.filter fun k => a k = true).card := by by_contra hc; exact hp ⟨fun _ => hc, fun _ => ho⟩
    rw [ite_eq_left hc] at he
    exact correlated_moebius _ _ ho.add_one (Nat.Odd.sub_odd ho odd_one) b hb u v hu hv W e he
  · have hc : ¬ Odd (Finset.univ.filter fun k => a k = true).card := fun hc =>
      hp ⟨fun h => absurd h ho, fun h => absurd hc h⟩
    have hev := Nat.not_odd_iff_even.1 ho
    rw [ite_eq_right hc] at he
    exact correlated_hueckel _ _ hev.add_one (Nat.Even.sub_odd h1 hev odd_one) b hb u v hu hv W e he

/-- a change of sign of the orbitals at the atoms up to `s` -/
noncomputable def turn (s : Fin (m + 2)) (k : Fin (m + 2)) : ℂ := if k ≤ s then -1 else 1

lemma turn_unit (s k : Fin (m + 2)) : conj (turn s k) * turn s k = 1 := by
  unfold turn; split_ifs <;> simp

/-- moving the twist from the last line to line `s` -/
lemma turn_step (s l : Fin (m + 2)) (h : l ≠ s) :
    conj (turn s (l + 1)) * moebius l * turn s l = 1 := by
  unfold turn moebius
  by_cases hl : l = Fin.last (m + 1)
  · subst hl
    have h1 : ¬ Fin.last (m + 1) ≤ s := fun hs => h (le_antisymm (Fin.le_last _) hs).symm
    rw [show Fin.last (m + 1) + 1 = 0 by simp]
    simp [h1]
  · have hlt : l < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last l) hl
    have hv := Fin.val_add_one_of_lt hlt
    have hne : l.val ≠ s.val := fun h' => h (Fin.ext h')
    have : (l + 1 ≤ s) ↔ (l ≤ s) := by
      rw [Fin.le_def, Fin.le_def, hv]; omega
    by_cases hs : l ≤ s
    · simp [hl, hs, this.2 hs]
    · simp [hl, hs, (not_congr this).2 hs]

/-- **Both ways start and end at the same molecules.** As long as one bond of the ring is open, the two ways
of closing it are the same up to signs of orbitals: same energies, whatever the repulsion. The difference
between the allowed and the forbidden way exists only while the ring is closed. -/
theorem open_ring_same (b : Fin (m + 2) → ℝ) (s : Fin (m + 2)) (hs : b s = 0) (W : Conf (m + 2) → ℝ)
    (ψ : Conf (m + 2) → ℂ) :
    let G : Conf (m + 2) → ℂ := fun x => (∏ j ∈ x.1, turn s j) * ∏ j ∈ x.2, turn s j
    (∀ x, ‖G x * ψ x‖ = ‖ψ x‖) ∧ energy (ringH b moebius moebius W) (fun x => G x * ψ x) =
      energy (ringH b (fun _ => 1) (fun _ => 1) W) ψ := by
  intro G
  have hS : ∀ S : Finset (Fin (m + 2)), conj (∏ j ∈ S, turn s j) * ∏ j ∈ S, turn s j = 1 := fun S => by
    rw [map_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => turn_unit s k
  have hG : ∀ x, conj (G x) * G x = 1 := fun x => by
    simp only [G, map_mul]; linear_combination
      (conj (∏ j ∈ x.2, turn s j) * ∏ j ∈ x.2, turn s j) * hS x.1 + hS x.2
  have hn : ∀ x, ‖G x‖ = 1 := fun x => by
    have := congrArg norm (hG x)
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg (G x)]
  refine ⟨fun x => by rw [norm_mul, hn, one_mul], ?_⟩
  unfold ringH
  rw [energy_molH, energy_molH]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hn, one_mul]
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = s
    · subst hl; rw [hs]; simp
    rw [lineE_gauge 1 (moebius l) _ G ψ fun x y h => ?_, lineE_gauge 1 (moebius l) _ G ψ fun x y h => ?_]
    · obtain ⟨⟨p, r⟩, _, t, _⟩ := (hopD_move (l + 1) l (succ_ne l)).supp x y h
      have q := prod_move (turn s) (turn_unit s) (l + 1) l y.2 p r
      have w := turn_step s l hl
      rw [t]; simp only [G, map_mul]
      linear_combination moebius l * (conj (∏ j ∈ y.1, turn s j) * ∏ j ∈ y.1, turn s j) * q
        + moebius l * (conj (turn s (l + 1)) * turn s l) * hS y.1 + w
    · obtain ⟨⟨p, r⟩, _, t, _⟩ := (hopU_move (l + 1) l (succ_ne l)).supp x y h
      have q := prod_move (turn s) (turn_unit s) (l + 1) l y.1 p r
      have w := turn_step s l hl
      rw [t]; simp only [G, map_mul]
      linear_combination moebius l * (conj (∏ j ∈ y.2, turn s j) * ∏ j ∈ y.2, turn s j) * q
        + moebius l * (conj (turn s (l + 1)) * turn s l) * hS y.2 + w
end repulsion
end VIF
