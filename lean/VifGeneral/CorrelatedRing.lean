import VifGeneral.Fermion
/-! Hückel's rule for interacting electrons. `W` is an arbitrary real function of the positions of all
electrons of both spins, so every Coulomb, Hubbard, heteroatom and many-body term is included. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
namespace VIF

/-! ### Abstract lines -/
section line
variable {X : Type} [Fintype X] [DecidableEq X]

/-- half of the energy gain of one line with phase `u` in the state `ψ` -/
def lineE (u : ℂ) (h : X → X → ℝ) (ψ : X → ℂ) : ℝ :=
  (∑ x, ∑ y, conj (ψ x) * (u * h x y) * ψ y).re

/-- weight of a state -/
noncomputable def wt (ψ : X → ℂ) : ℝ := ∑ x, ‖ψ x‖ ^ 2

/-- the state with all phases removed -/
noncomputable def absS (ψ : X → ℂ) : X → ℂ := fun x => (‖ψ x‖ : ℂ)

lemma lineE_abs (u : ℂ) (hu : ‖u‖ ≤ 1) (h : X → X → ℝ) (ψ : X → ℂ) :
    lineE u h ψ ≤ ∑ x, ∑ y, ‖ψ x‖ * |h x y| * ‖ψ y‖ := by
  unfold lineE
  rw [Complex.re_sum]; refine Finset.sum_le_sum fun x _ => ?_
  rw [Complex.re_sum]; refine Finset.sum_le_sum fun y _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have : ‖u‖ * |h x y| ≤ |h x y| := by nlinarith [abs_nonneg (h x y)]
  gcongr

lemma lineE_good (s : ℝ) (h : X → X → ℝ) (ψ : X → ℂ)
    (hs : ∀ x y, ψ x ≠ 0 → ψ y ≠ 0 → s * h x y = |h x y|) :
    lineE s h (absS ψ) = ∑ x, ∑ y, ‖ψ x‖ * |h x y| * ‖ψ y‖ := by
  unfold lineE absS
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : ψ x = 0
  · simp [hx]
  by_cases hy : ψ y = 0
  · simp [hy]
  rw [← hs x y hx hy, Complex.conj_ofReal]; norm_cast

lemma lineE_add (u v : ℂ) (h : X → X → ℝ) (ψ : X → ℂ) :
    lineE (u + v) h ψ = lineE u h ψ + lineE v h ψ := by
  unfold lineE
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring

lemma lineE_smul (r : ℝ) (u : ℂ) (h : X → X → ℝ) (ψ : X → ℂ) :
    lineE (r * u) h ψ = r * lineE u h ψ := by
  unfold lineE
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

lemma lineE_conj (u : ℂ) (h : X → X → ℝ) (ψ : X → ℂ) :
    lineE (conj u) h (fun x => conj (ψ x)) = lineE u h ψ := by
  unfold lineE
  rw [← Complex.conj_re (∑ x, ∑ y, conj (ψ x) * (u * h x y) * ψ y)]
  simp only [map_sum, map_mul, Complex.conj_ofReal]

lemma lineE_gauge (u u' : ℂ) (h : X → X → ℝ) (g ψ : X → ℂ)
    (hg : ∀ x y, h x y ≠ 0 → conj (g x) * u' * g y = u) :
    lineE u' h (fun x => g x * ψ x) = lineE u h ψ := by
  unfold lineE
  congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : h x y = 0
  · simp [h0]
  · rw [← hg x y h0, map_mul]; ring

/-- A move of one electron: `y` with property `A` goes to `x` with property `B`, uniquely. -/
structure IsMove (h : X → X → ℝ) (A B : X → Prop) (f g : X → X) : Prop where
  le1 : ∀ x y, |h x y| ≤ 1
  supp : ∀ x y, h x y ≠ 0 → A y ∧ B x ∧ x = f y ∧ y = g x
  disj : ∀ x, ¬ (A x ∧ B x)

lemma lineE_bound {h : X → X → ℝ} {A B : X → Prop} {f g : X → X} (m : IsMove h A B f g) (u : ℂ)
    (ψ : X → ℂ) : 2 * lineE u h ψ ≤ ‖u‖ * wt ψ := by
  classical
  have h1 : lineE u h ψ ≤ ∑ x, ∑ y, ‖u‖ * (|h x y| * (‖ψ x‖ ^ 2 + ‖ψ y‖ ^ 2) / 2) := by
    unfold lineE
    rw [Complex.re_sum]; refine Finset.sum_le_sum fun x _ => ?_
    rw [Complex.re_sum]; refine Finset.sum_le_sum fun y _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have := two_mul_le_add_sq ‖ψ x‖ ‖ψ y‖
    have p : 0 ≤ ‖u‖ * |h x y| := by positivity
    nlinarith
  have hx : ∀ x, ∑ y, |h x y| ≤ if B x then 1 else 0 := fun x => by
    by_cases hb : B x
    · rw [if_pos hb, Finset.sum_eq_single (g x)]
      · exact m.le1 _ _
      · intro y _ hy; by_contra h0
        exact hy (m.supp x y (by simpa using h0)).2.2.2
      · simp
    · rw [if_neg hb]; refine (Finset.sum_eq_zero fun y _ => ?_).le
      by_contra h0; exact hb (m.supp x y (by simpa using h0)).2.1
  have hy : ∀ y, ∑ x, |h x y| ≤ if A y then 1 else 0 := fun y => by
    by_cases ha : A y
    · rw [if_pos ha, Finset.sum_eq_single (f y)]
      · exact m.le1 _ _
      · intro x _ hx; by_contra h0
        exact hx (m.supp x y (by simpa using h0)).2.2.1
      · simp
    · rw [if_neg ha]; refine (Finset.sum_eq_zero fun x _ => ?_).le
      by_contra h0; exact ha (m.supp x y (by simpa using h0)).1
  have h2 : ∑ x, ∑ y, |h x y| * (‖ψ x‖ ^ 2 + ‖ψ y‖ ^ 2) ≤ wt ψ := by
    have e : ∑ x, ∑ y, |h x y| * (‖ψ x‖ ^ 2 + ‖ψ y‖ ^ 2)
        = ∑ x, ((∑ y, |h x y|) + ∑ y, |h y x|) * ‖ψ x‖ ^ 2 := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
    rw [e]; refine Finset.sum_le_sum fun x _ => ?_
    have := hx x; have := hy x; have := m.disj x
    have k : (∑ y, |h x y|) + ∑ y, |h y x| ≤ 1 := by
      by_cases a : A x <;> by_cases b : B x <;> simp_all <;> linarith
    nlinarith [sq_nonneg ‖ψ x‖]
  have e3 : ∑ x, ∑ y, ‖u‖ * (|h x y| * (‖ψ x‖ ^ 2 + ‖ψ y‖ ^ 2) / 2)
      = ‖u‖ * (∑ x, ∑ y, |h x y| * (‖ψ x‖ ^ 2 + ‖ψ y‖ ^ 2)) / 2 := by
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e3] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg u)]
end line

/-! ### Molecules -/
section molecule
variable {L : ℕ} {ℓ : Type} [Fintype ℓ]

/-- positions of the spin-up and of the spin-down electrons -/
abbrev Conf (L : ℕ) := Finset (Fin L) × Finset (Fin L)

/-- hopping of a spin-up / spin-down electron from `j` to `i` -/
def hopU (i j : Fin L) (x y : Conf L) : ℝ := if x.2 = y.2 then hop i j x.1 y.1 else 0
def hopD (i j : Fin L) (x y : Conf L) : ℝ := if x.1 = y.1 then hop i j x.2 y.2 else 0

/-- Hamiltonian of interacting electrons. Line `l` joins sites `tl l` and `hd l` with strength `b l` and has phase
`u l` for spin up and `v l` for spin down. -/
noncomputable def molH (hd tl : ℓ → Fin L) (b : ℓ → ℝ) (u v : ℓ → ℂ) (W : Conf L → ℝ) :
    Matrix (Conf L) (Conf L) ℂ :=
  diagonal (fun x => (W x : ℂ)) - of fun x y => ∑ l, (b l : ℂ) *
    ((u l * hopU (hd l) (tl l) x y + conj (u l) * hopU (hd l) (tl l) y x) +
      (v l * hopD (hd l) (tl l) x y + conj (v l) * hopD (hd l) (tl l) y x))

/-- expectation value `⟨ψ, H ψ⟩` -/
noncomputable def energy {X : Type} [Fintype X] (H : Matrix X X ℂ) (ψ : X → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- kinetic energy gain (minus the hopping energy) -/
noncomputable def gain (hd tl : ℓ → Fin L) (b : ℓ → ℝ) (u v : ℓ → ℂ) (ψ : Conf L → ℂ) : ℝ :=
  ∑ l, b l * (2 * lineE (u l) (hopU (hd l) (tl l)) ψ + 2 * lineE (v l) (hopD (hd l) (tl l)) ψ)

lemma lineE_sym {X : Type} [Fintype X] (u : ℂ) (h : X → X → ℝ) (ψ : X → ℂ) :
    (∑ x, ∑ y, conj (ψ x) * (conj u * h y x) * ψ y).re = lineE u h ψ := by
  unfold lineE
  rw [← Complex.conj_re (∑ x, ∑ y, conj (ψ x) * (u * h x y) * ψ y), Finset.sum_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem energy_molH (hd tl : ℓ → Fin L) (b : ℓ → ℝ) (u v : ℓ → ℂ) (W : Conf L → ℝ) (ψ : Conf L → ℂ) :
    energy (molH hd tl b u v W) ψ = ∑ x, W x * ‖ψ x‖ ^ 2 - gain hd tl b u v ψ := by
  unfold energy molH gain
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  congr 1
  · simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : star (ψ x) * ((W x : ℂ) * ψ x) = ((W x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.conj_mul' (ψ x)
      push_cast; rw [← this]; simp only [RCLike.star_def]; ring
    rw [this, Complex.ofReal_re]
  · have e : (star ψ ⬝ᵥ ((of fun x y => ∑ l, (b l : ℂ) *
        ((u l * hopU (hd l) (tl l) x y + conj (u l) * hopU (hd l) (tl l) y x) +
        (v l * hopD (hd l) (tl l) x y + conj (v l) * hopD (hd l) (tl l) y x))) *ᵥ ψ))
      = ∑ l, (b l : ℂ) * (((∑ x, ∑ y, conj (ψ x) * (u l * hopU (hd l) (tl l) x y) * ψ y)
          + ∑ x, ∑ y, conj (ψ x) * (conj (u l) * hopU (hd l) (tl l) y x) * ψ y)
        + ((∑ x, ∑ y, conj (ψ x) * (v l * hopD (hd l) (tl l) x y) * ψ y)
          + ∑ x, ∑ y, conj (ψ x) * (conj (v l) * hopD (hd l) (tl l) y x) * ψ y)) := by
      simp only [dotProduct, mulVec, of_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      conv_rhs => rw [Finset.sum_comm]; enter [2, x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [e, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re, lineE_sym, lineE_sym]
    unfold lineE; ring

lemma hopU_move (i j : Fin L) (hij : i ≠ j) : IsMove (hopU i j) (fun y => j ∈ y.1 ∧ i ∉ y.1)
    (fun x => i ∈ x.1 ∧ j ∉ x.1) (fun y => (insert i (y.1.erase j), y.2))
    (fun x => (insert j (x.1.erase i), x.2)) where
  le1 x y := by
    unfold hopU; split_ifs
    · rw [hop_apply i j hij]; split_ifs
      · rw [abs_mul, abs_sg, abs_sg]; norm_num
      · simp
    · simp
  supp x y h := by
    unfold hopU at h
    by_cases h2 : x.2 = y.2
    swap
    · simp [h2] at h
    rw [if_pos h2, hop_apply i j hij] at h
    by_cases h3 : j ∈ y.1 ∧ i ∉ y.1 ∧ x.1 = insert i (y.1.erase j)
    swap
    · simp [h3] at h
    obtain ⟨a, b, c⟩ := h3
    refine ⟨⟨a, b⟩, ⟨by simp [c], by simp [c, Ne.symm hij]⟩, Prod.ext c h2, Prod.ext ?_ h2.symm⟩
    simp only
    rw [c, Finset.erase_insert (by simp [b]), Finset.insert_erase a]
  disj x h := h.1.2 h.2.1

lemma hopD_swap (i j : Fin L) (x y : Conf L) : hopD i j x y = hopU i j x.swap y.swap := rfl

lemma hopD_move (i j : Fin L) (hij : i ≠ j) : IsMove (hopD i j) (fun y => j ∈ y.2 ∧ i ∉ y.2)
    (fun x => i ∈ x.2 ∧ j ∉ x.2) (fun y => (y.1, insert i (y.2.erase j)))
    (fun x => (x.1, insert j (x.2.erase i))) where
  le1 x y := (hopU_move i j hij).le1 x.swap y.swap
  supp x y h := by
    obtain ⟨a, b, c, d⟩ := (hopU_move i j hij).supp x.swap y.swap h
    exact ⟨a, b, Prod.swap_injective c, Prod.swap_injective d⟩
  disj x h := h.1.2 h.2.1

/-- **Twists of a correlated molecule.** For any molecule, any interaction and any number of electrons, changing
the phases of the lines changes the energy of every state by at most `∑ b (|Δu| + |Δv|)`. A Möbius turn
of one line costs at most `4 b`. -/
theorem molecule_twist_bound (hd tl : ℓ → Fin L) (hne : ∀ l, hd l ≠ tl l) (b : ℓ → ℝ)
    (hb : ∀ l, 0 ≤ b l) (u v u' v' : ℓ → ℂ) (W : Conf L → ℝ) (ψ : Conf L → ℂ) :
    energy (molH hd tl b u' v' W) ψ ≤ energy (molH hd tl b u v W) ψ
      + (∑ l, b l * (‖u l - u' l‖ + ‖v l - v' l‖)) * wt ψ := by
  rw [energy_molH, energy_molH, Finset.sum_mul]
  have : gain hd tl b u v ψ - gain hd tl b u' v' ψ
      ≤ ∑ l, b l * (‖u l - u' l‖ + ‖v l - v' l‖) * wt ψ := by
    unfold gain; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have s : ∀ (p r : ℂ) h, lineE p h ψ = lineE (p - r) h ψ + lineE r h ψ := fun p r h => by
      rw [← lineE_add]; simp
    have a := lineE_bound (hopU_move _ _ (hne l)) (u l - u' l) ψ
    have c := lineE_bound (hopD_move _ _ (hne l)) (v l - v' l) ψ
    rw [s (u l) (u' l), s (v l) (v' l)]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add a c) (hb l)]
  linarith
end molecule

/-! ### Rings -/
section ring
variable {m : ℕ}

/-- Line `l` of the ring joins site `l` to site `l + 1`; the last line returns to site `0`. -/
noncomputable def ringH (b : Fin (m + 2) → ℝ) (u v : Fin (m + 2) → ℂ) (W : Conf (m + 2) → ℝ) :
    Matrix (Conf (m + 2)) (Conf (m + 2)) ℂ := molH (fun l => l + 1) id b u v W

/-- `ψ` describes `a` spin-up and `c` spin-down electrons -/
def Sector (a c : ℕ) (ψ : Conf (m + 2) → ℂ) : Prop := ∀ x, ψ x ≠ 0 → x.1.card = a ∧ x.2.card = c

/-- Favoured closing sign for `a` electrons of one spin: `+1` (Hückel) for odd `a`, `-1` (Möbius) for even `a`. -/
def favR (a : ℕ) (l : Fin (m + 2)) : ℝ := if l = Fin.last (m + 1) then (-1) ^ (a + 1) else 1
noncomputable def fav (a : ℕ) (l : Fin (m + 2)) : ℂ := (favR a l : ℂ)

lemma succ_ne (l : Fin (m + 2)) : l + 1 ≠ l := by
  intro h; have : (1 : Fin (m + 2)) = 0 := by simpa using h
  exact absurd this (by simp)

/-- The sign an electron collects on each line of the ring. -/
lemma hop_ring_sign (l : Fin (m + 2)) (R S : Finset (Fin (m + 2))) :
    favR S.card l * hop (l + 1) l R S = |hop (l + 1) l R S| := by
  rw [hop_apply _ _ (succ_ne l)]
  by_cases h : l ∈ S ∧ l + 1 ∉ S ∧ R = insert (l + 1) (S.erase l)
  swap
  · simp [h]
  rw [if_pos h, abs_mul, abs_sg, abs_sg, mul_one]
  by_cases hl : l = Fin.last (m + 1)
  · subst hl
    have h0 : Fin.last (m + 1) + 1 = 0 := by simp
    have e1 : sg (S.erase (Fin.last (m + 1))) (Fin.last (m + 1) + 1) = 1 := by
      rw [h0]; unfold sg; simp
    have e2 : S.filter (· < Fin.last (m + 1)) = S.erase (Fin.last (m + 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, lt_of_le_of_ne (Fin.le_last x) h.1⟩⟩
    have hc : 1 ≤ S.card := Finset.card_pos.2 ⟨_, h.1⟩
    rw [e1, one_mul]; unfold sg favR
    rw [e2, Finset.card_erase_of_mem h.1, if_pos rfl, ← pow_add]
    exact Even.neg_one_pow ⟨S.card, by omega⟩
  · have hlt : l < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last l) hl
    have hv : (l + 1).val = l.val + 1 := Fin.val_add_one_of_lt hlt
    have e : (S.erase l).filter (· < l + 1) = S.filter (· < l) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def, hv, ne_eq, Fin.ext_iff]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, by omega⟩
      · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, by omega⟩
    unfold sg favR
    rw [e, if_neg hl, one_mul, ← mul_pow]; simp

/-- **Correlated Hückel rule, general form.** For any interaction, any bond strengths and any phases on the
lines, separately for the two spins, the energy of a state is not below the energy of its modulus on the
ring with the favoured closing signs. -/
theorem favoured_ring (a c : ℕ) (b : Fin (m + 2) → ℝ) (hb : ∀ l, 0 ≤ b l) (u v : Fin (m + 2) → ℂ)
    (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1) (W : Conf (m + 2) → ℝ) (ψ : Conf (m + 2) → ℂ)
    (hψ : Sector a c ψ) :
    energy (ringH b (fav a) (fav c) W) (absS ψ) ≤ energy (ringH b u v W) ψ := by
  unfold ringH
  rw [energy_molH, energy_molH]
  have e : ∑ x, W x * ‖absS ψ x‖ ^ 2 = ∑ x, W x * ‖ψ x‖ ^ 2 := by simp [absS]
  rw [e]
  refine sub_le_sub_left (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hb l)) _
  have h1 : lineE (fav a l) (hopU (l + 1) l) (absS ψ) = _ :=
    lineE_good (favR a l) (hopU (l + 1) l) ψ fun x y _ hy => by
      unfold hopU; split_ifs
      · rw [← (hψ y hy).1]; exact hop_ring_sign l _ _
      · simp
  have h2 : lineE (fav c l) (hopD (l + 1) l) (absS ψ) = _ :=
    lineE_good (favR c l) (hopD (l + 1) l) ψ fun x y _ hy => by
      unfold hopD; split_ifs
      · rw [← (hψ y hy).2]; exact hop_ring_sign l _ _
      · simp
  have h3 := lineE_abs (u l) (hu l) (hopU (l + 1) l) ψ
  have h4 := lineE_abs (v l) (hv l) (hopD (l + 1) l) ψ
  simp only [id] at *
  rw [h1, h2]; linarith

lemma absS_wt (ψ : Conf (m + 2) → ℂ) : wt (absS ψ) = wt ψ := by simp [wt, absS]
lemma absS_sector {a c : ℕ} {ψ : Conf (m + 2) → ℂ} (h : Sector a c ψ) : Sector a c (absS ψ) :=
  fun x hx => h x (by intro h0; exact hx (by simp [absS, h0]))

/-- `e` is a lower bound for the energies of all normalised states with `a` up and `c` down electrons -/
def LowerBound (H : Matrix (Conf (m + 2)) (Conf (m + 2)) ℂ) (a c : ℕ) (e : ℝ) : Prop :=
  ∀ ψ, Sector a c ψ → wt ψ = 1 → e ≤ energy H ψ

lemma fav_odd {a : ℕ} (h : Odd a) : (fav a : Fin (m + 2) → ℂ) = fun _ => 1 := by
  ext l; unfold fav favR; split_ifs
  · rw [Even.neg_one_pow (by exact h.add_one)]; simp
  · simp

/-- closing sign `-1`: one Möbius turn -/
noncomputable def moebius (l : Fin (m + 2)) : ℂ := if l = Fin.last (m + 1) then -1 else 1

lemma fav_even {a : ℕ} (h : Even a) : (fav a : Fin (m + 2) → ℂ) = moebius := by
  ext l; unfold fav favR moebius; split_ifs
  · rw [Odd.neg_one_pow (by exact h.add_one)]; simp
  · simp

/-- **Hückel's rule survives any interaction (4n + 2).** With an odd number of electrons of each spin the
untwisted ring has the lowest energy among all twists. -/
theorem correlated_hueckel (a c : ℕ) (ha : Odd a) (hc : Odd c) (b : Fin (m + 2) → ℝ)
    (hb : ∀ l, 0 ≤ b l) (u v : Fin (m + 2) → ℂ) (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1)
    (W : Conf (m + 2) → ℝ) (e : ℝ) (h : LowerBound (ringH b (fun _ => 1) (fun _ => 1) W) a c e) :
    LowerBound (ringH b u v W) a c e := fun ψ h1 h2 => by
  have := favoured_ring a c b hb u v hu hv W ψ h1
  rw [fav_odd ha, fav_odd hc] at this
  exact (h _ (absS_sector h1) (by rw [absS_wt, h2])).trans this

/-- **Möbius counterpart (4n).** With an even number of electrons of each spin the Möbius ring has the
lowest energy among all twists. -/
theorem correlated_moebius (a c : ℕ) (ha : Even a) (hc : Even c) (b : Fin (m + 2) → ℝ)
    (hb : ∀ l, 0 ≤ b l) (u v : Fin (m + 2) → ℂ) (hu : ∀ l, ‖u l‖ ≤ 1) (hv : ∀ l, ‖v l‖ ≤ 1)
    (W : Conf (m + 2) → ℝ) (e : ℝ) (h : LowerBound (ringH b moebius moebius W) a c e) :
    LowerBound (ringH b u v W) a c e := fun ψ h1 h2 => by
  have := favoured_ring a c b hb u v hu hv W ψ h1
  rw [fav_even ha, fav_even hc] at this
  exact (h _ (absS_sector h1) (by rw [absS_wt, h2])).trans this

/-! ### How large can the stabilisation be? -/

/-- phase of a configuration when an electron on site `j` carries `z ^ j` -/
noncomputable def frame (z : ℂ) (x : Conf (m + 2)) : ℂ := (∏ j ∈ x.1, z ^ j.val) * ∏ j ∈ x.2, z ^ j.val

lemma prod_move (g : Fin (m + 2) → ℂ) (hg : ∀ j, conj (g j) * g j = 1) (i j : Fin (m + 2))
    (S : Finset (Fin (m + 2))) (hj : j ∈ S) (hi : i ∉ S) :
    conj (∏ k ∈ insert i (S.erase j), g k) * ∏ k ∈ S, g k = conj (g i) * g j := by
  have hp : conj (∏ k ∈ S.erase j, g k) * ∏ k ∈ S.erase j, g k = 1 := by
    rw [map_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => hg k
  rw [Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)), ← Finset.mul_prod_erase S g hj,
    map_mul]
  linear_combination conj (g i) * g j * hp

lemma pow_unit {z : ℂ} (hz : conj z * z = 1) (k : ℕ) : conj (z ^ k) * z ^ k = 1 := by
  rw [map_pow, ← mul_pow, hz, one_pow]

lemma frame_unit {z : ℂ} (hz : conj z * z = 1) (x : Conf (m + 2)) :
    conj (frame z x) * frame z x = 1 := by
  have h : ∀ S : Finset (Fin (m + 2)), conj (∏ j ∈ S, z ^ j.val) * ∏ j ∈ S, z ^ j.val = 1 := fun S => by
    rw [map_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => pow_unit hz _
  unfold frame; rw [map_mul]; linear_combination
    (conj (∏ j ∈ x.2, z ^ j.val) * ∏ j ∈ x.2, z ^ j.val) * h x.1 + h x.2

/-- the ring with the other closing sign -/
noncomputable def other (a : ℕ) (l : Fin (m + 2)) : ℂ :=
  if l = Fin.last (m + 1) then -fav a l else fav a l

lemma step_phase {z : ℂ} (hz : conj z * z = 1) (hL : z ^ (m + 2) = -1) (a : ℕ) (l : Fin (m + 2)) :
    conj (z ^ (l + 1).val) * (other a l) * z ^ l.val = conj z * fav a l := by
  unfold other
  by_cases hl : l = Fin.last (m + 1)
  · subst hl
    rw [if_pos rfl, show Fin.last (m + 1) + 1 = 0 by simp]
    have : z ^ (m + 1) = -conj z := by
      have h1 : conj z * z ^ (m + 2) = z ^ (m + 1) := by
        rw [pow_succ' z (m + 1), ← mul_assoc, hz, one_mul]
      rw [← h1, hL]; ring
    simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_last]
    rw [this]; ring
  · have hlt : l < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last l) hl
    rw [if_neg hl, Fin.val_add_one_of_lt hlt, pow_succ, map_mul]
    linear_combination conj z * fav a l * pow_unit hz l.val

/-- Spreading the closing sign evenly over all lines is only a change of frame. -/
lemma spread {z : ℂ} (hz : conj z * z = 1) (hL : z ^ (m + 2) = -1) (a c : ℕ)
    (b : Fin (m + 2) → ℝ) (W : Conf (m + 2) → ℝ) (ψ : Conf (m + 2) → ℂ) :
    energy (ringH b (other a) (other c) W) (fun x => frame z x * ψ x)
      = energy (ringH b (fun l => conj z * fav a l) (fun l => conj z * fav c l) W) ψ := by
  unfold ringH
  rw [energy_molH, energy_molH]
  have hn : ∀ x : Conf (m + 2), ‖frame z x‖ = 1 := fun x => by
    have := congrArg norm (frame_unit hz x)
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg (frame z x)]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hn, one_mul]
  · have hS : ∀ S : Finset (Fin (m + 2)), conj (∏ j ∈ S, z ^ j.val) * ∏ j ∈ S, z ^ j.val = 1 :=
      fun S => by
        rw [map_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => pow_unit hz _
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lineE_gauge (conj z * fav a l) (other a l) _ (frame z) ψ fun x y h => ?_,
      lineE_gauge (conj z * fav c l) (other c l) _ (frame z) ψ fun x y h => ?_]
    · obtain ⟨⟨p, r⟩, _, s, _⟩ := (hopD_move (l + 1) l (succ_ne l)).supp x y h
      have q := prod_move (fun j => z ^ j.val) (fun j => pow_unit hz _) (l + 1) l y.2 p r
      rw [← step_phase hz hL c l, s]; unfold frame; simp only [map_mul]
      linear_combination other c l * (conj (∏ j ∈ y.1, z ^ j.val) * ∏ j ∈ y.1, z ^ j.val) * q
        + other c l * (conj (z ^ (l + 1).val) * z ^ l.val) * hS y.1
    · obtain ⟨⟨p, r⟩, _, s, _⟩ := (hopU_move (l + 1) l (succ_ne l)).supp x y h
      have q := prod_move (fun j => z ^ j.val) (fun j => pow_unit hz _) (l + 1) l y.1 p r
      rw [← step_phase hz hL a l, s]; unfold frame; simp only [map_mul]
      linear_combination other a l * (conj (∏ j ∈ y.2, z ^ j.val) * ∏ j ∈ y.2, z ^ j.val) * q
        + other a l * (conj (z ^ (l + 1).val) * z ^ l.val) * hS y.2

/-- **Upper bound.** From any state `ψ` of the favoured ring one obtains a state of the ring with the other
closing sign, with the same electrons and norm, whose energy is higher by at most `(1 - cos (π/L))` times the
kinetic energy gain of `ψ`, whatever the interaction. -/
theorem stabilisation_cap (a c : ℕ) (b : Fin (m + 2) → ℝ) (W : Conf (m + 2) → ℝ)
    (ψ : Conf (m + 2) → ℂ) (hψ : Sector a c ψ) :
    ∃ φ, Sector a c φ ∧ wt φ = wt ψ ∧ energy (ringH b (other a) (other c) W) φ ≤
      energy (ringH b (fav a) (fav c) W) ψ
        + (1 - Real.cos (Real.pi / (m + 2 : ℕ))) * gain (fun l => l + 1) id b (fav a) (fav c) ψ := by
  set t : ℝ := Real.pi / (m + 2 : ℕ) with ht
  set z : ℂ := Complex.exp (t * Complex.I) with hzd
  have hc : conj z = Complex.exp (-(t * Complex.I)) := by
    rw [hzd, ← Complex.exp_conj]; congr 1; simp
  have hz : conj z * z = 1 := by rw [hc, hzd, ← Complex.exp_add]; simp
  have hL : z ^ (m + 2) = -1 := by
    rw [hzd, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
    rw [ht]; push_cast
    have : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    field_simp
  have hs : conj z + z = ((2 * Real.cos t : ℝ) : ℂ) := by
    rw [hc, hzd]; push_cast; rw [Complex.two_cos, neg_mul]; ring
  have hn : ∀ x : Conf (m + 2), ‖frame z x‖ = 1 := fun x => by
    have := congrArg norm (frame_unit hz x)
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg (frame z x)]
  -- energies of `ψ` and of its complex conjugate on the evenly twisted ring
  let F : (Conf (m + 2) → ℂ) → ℝ := fun χ =>
    energy (ringH b (fun l => conj z * fav a l) (fun l => conj z * fav c l) W) χ
  have hsum : F ψ + F (fun x => conj (ψ x)) = 2 * (energy (ringH b (fav a) (fav c) W) ψ
      + (1 - Real.cos t) * gain (fun l => l + 1) id b (fav a) (fav c) ψ) := by
    simp only [F, ringH, energy_molH]
    have w : ∑ x, W x * ‖conj (ψ x)‖ ^ 2 = ∑ x, W x * ‖ψ x‖ ^ 2 := by simp
    rw [w]
    have key : ∀ (d : ℕ) (l : Fin (m + 2)) h, lineE (conj z * fav d l) h ψ
        + lineE (conj z * fav d l) h (fun x => conj (ψ x)) = 2 * Real.cos t * lineE (fav d l) h ψ := by
      intro d l h
      have r : conj (fav d l : ℂ) = fav d l := by unfold fav; simp
      have : lineE (conj z * fav d l) h (fun x => conj (ψ x)) = lineE (z * fav d l) h ψ := by
        rw [← lineE_conj (z * fav d l), map_mul, r]
      rw [this, ← lineE_add, ← add_mul, hs, lineE_smul]
    have g : gain (fun l => l + 1) id b (fun l => conj z * fav a l) (fun l => conj z * fav c l) ψ
        + gain (fun l => l + 1) id b (fun l => conj z * fav a l) (fun l => conj z * fav c l)
          (fun x => conj (ψ x)) = 2 * Real.cos t * gain (fun l => l + 1) id b (fav a) (fav c) ψ := by
      unfold gain
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      linear_combination 2 * b l * key a l (hopU (l + 1) (id l)) + 2 * b l * key c l (hopD (l + 1) (id l))
    linear_combination -g
  have fin : ∀ χ : Conf (m + 2) → ℂ, Sector a c χ → wt χ = wt ψ →
      F χ ≤ energy (ringH b (fav a) (fav c) W) ψ
        + (1 - Real.cos t) * gain (fun l => l + 1) id b (fav a) (fav c) ψ →
      ∃ φ, Sector a c φ ∧ wt φ = wt ψ ∧ energy (ringH b (other a) (other c) W) φ ≤
        energy (ringH b (fav a) (fav c) W) ψ
          + (1 - Real.cos t) * gain (fun l => l + 1) id b (fav a) (fav c) ψ := fun χ h1 h2 h3 =>
    ⟨fun x => frame z x * χ x, fun x hx => h1 x (right_ne_zero_of_mul hx),
      by rw [← h2]; unfold wt; exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hn, one_mul],
      by rw [spread hz hL]; exact h3⟩
  rcases le_total (F ψ) (F fun x => conj (ψ x)) with h | h
  · exact fin ψ hψ rfl (by linarith)
  · exact fin (fun x => conj (ψ x)) (fun x hx => hψ x (by simpa using hx)) (by simp [wt]) (by linarith)

/-- The kinetic energy gain is at most twice the sum of the bond strengths. -/
theorem gain_le (a c : ℕ) (b : Fin (m + 2) → ℝ) (hb : ∀ l, 0 ≤ b l) (ψ : Conf (m + 2) → ℂ) :
    gain (fun l => l + 1) id b (fav a) (fav c) ψ ≤ 2 * (∑ l, b l) * wt ψ := by
  have n1 : ∀ d (l : Fin (m + 2)), ‖(fav d l : ℂ)‖ = 1 := fun d l => by
    unfold fav favR; split_ifs <;> simp
  unfold gain; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := lineE_bound (hopU_move (l + 1) l (succ_ne l)) (fav a l) ψ
  have h2 := lineE_bound (hopD_move (l + 1) l (succ_ne l)) (fav c l) ψ
  rw [n1, one_mul] at h1 h2
  simp only [id]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hb l)]

/-- **The aromatic window.** Let `ψ` be a normalised ground state of the favoured ring, with energy `e`.
For any interaction, the ring with the other closing sign has no state below `e`, and it has one at most
`(1 - cos (π/L)) · 2 ∑ b` above `e`. For equal bonds this is at most `π² b / L`: aromatic stabilisation
fades at least as fast as one over the ring size, however strongly the electrons interact. -/
theorem aromatic_window (a c : ℕ) (b : Fin (m + 2) → ℝ) (hb : ∀ l, 0 ≤ b l) (W : Conf (m + 2) → ℝ)
    (ψ : Conf (m + 2) → ℂ) (hψ : Sector a c ψ) (h1 : wt ψ = 1)
    (hg : LowerBound (ringH b (fav a) (fav c) W) a c (energy (ringH b (fav a) (fav c) W) ψ)) :
    LowerBound (ringH b (other a) (other c) W) a c (energy (ringH b (fav a) (fav c) W) ψ) ∧
    ∃ φ, Sector a c φ ∧ wt φ = 1 ∧ energy (ringH b (other a) (other c) W) φ ≤
      energy (ringH b (fav a) (fav c) W) ψ
        + (1 - Real.cos (Real.pi / (m + 2 : ℕ))) * (2 * ∑ l, b l) := by
  have n1 : ∀ d (l : Fin (m + 2)), ‖(other d l : ℂ)‖ ≤ 1 := fun d l => by
    unfold other fav favR; split_ifs <;> simp
  refine ⟨fun χ s w => ?_, ?_⟩
  · exact (hg _ (absS_sector s) (by rw [absS_wt, w])).trans
      (favoured_ring a c b hb _ _ (n1 a) (n1 c) W χ s)
  · obtain ⟨φ, s, w, h⟩ := stabilisation_cap a c b W ψ hψ
    refine ⟨φ, s, w.trans h1, h.trans ?_⟩
    have g := gain_le a c b hb ψ
    rw [h1, mul_one] at g
    have := mul_le_mul_of_nonneg_left g
      (sub_nonneg.2 (Real.cos_le_one (Real.pi / (m + 2 : ℕ))))
    linarith

/-- The size law for equal bonds. -/
theorem size_law (b : ℝ) (hb : 0 ≤ b) :
    (1 - Real.cos (Real.pi / (m + 2 : ℕ))) * (2 * ∑ _l : Fin (m + 2), b)
      ≤ Real.pi ^ 2 * b / (m + 2 : ℕ) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (m + 2 : ℕ))
  have hL : (0:ℝ) < (m + 2 : ℕ) := by positivity
  have h1 : 1 - Real.cos (Real.pi / (m + 2 : ℕ)) ≤ (Real.pi / (m + 2 : ℕ)) ^ 2 / 2 := by linarith
  have h2 : ∑ _l : Fin (m + 2), b = (m + 2 : ℕ) * b := by simp
  rw [h2]
  calc _ ≤ (Real.pi / (m + 2 : ℕ)) ^ 2 / 2 * (2 * ((m + 2 : ℕ) * b)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by field_simp
end ring
end VIF
