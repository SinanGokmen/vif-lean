import VifGeneral.RepulsionWindow
import VifGeneral.SignObstruction
import VifGeneral.Elimination
/-! The one-ring sign rule fails for interacting electrons as soon as the ring carries one side atom.
The smallest example is a square with one tail: five atoms, five electrons, alternant, every atom on the rim, every atom
repulsive. All numbers are exact. The lower bound comes from the certified elimination, the upper bound from an
explicit state. -/
open Matrix ComplexConjugate
namespace VIF
namespace Tail

/-! ### The molecule: ring 0-1-2-3, tail atom 4 on atom 3 -/
def hd : Fin 5 → Fin 5 := ![0, 1, 2, 0, 3]
def tl : Fin 5 → Fin 5 := ![1, 2, 3, 3, 4]
/-- bond strengths 2, 2, 3, 3 in the ring and 5 to the tail -/
def bondZ : Fin 5 → ℤ := ![2, 2, 3, 3, 5]
noncomputable def bond (l : Fin 5) : ℝ := bondZ l
/-- repulsions 60, 2, 60, 2, 2 -/
def repZ : Fin 5 → ℤ := ![30, 1, 30, 1, 1]
noncomputable def rep (i : Fin 5) : ℝ := 2 * repZ i
/-- signs of the lines: `false` is the plain (Hückel) ring, `true` has one reversed line (Möbius) -/
def sgnZ (t : Bool) (l : Fin 5) : ℤ := if t && decide (l = 0) then -1 else 1
noncomputable def sgn (t : Bool) (l : Fin 5) : ℂ := ((sgnZ t l : ℝ) : ℂ)
noncomputable def ham (t : Bool) : Matrix (Conf 5) (Conf 5) ℂ := molH hd tl bond (sgn t) (sgn t) (hubW rep)
def colour : Fin 5 → ℝ := ![1, -1, 1, -1, 1]

/-! ### Integer tables -/
def subs : ℕ → List (Finset (Fin 5))
  | 0 => [{}]
  | 1 => [{0}, {1}, {2}, {3}, {4}]
  | 2 => [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]
  | 3 => [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}]
  | 4 => [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}]
  | 5 => [{0, 1, 2, 3, 4}]
  | _ => []
def tabH : ℕ → List (List ℤ)
  | 0 => [[0]]
  | 1 => [[0, 2, 0, 3, 0], [2, 0, 2, 0, 0], [0, 2, 0, 3, 0], [3, 0, 3, 0, 5], [0, 0, 0, 5, 0]]
  | 2 => [[0, 2, 0, 0, 0, -3, 0, 0, 0, 0], [2, 0, 3, 0, 2, 0, 0, -3, 0, 0], [0, 3, 0, 5, 0, 2, 0, 0, 0, 0], [0, 0, 5, 0, 0, 0, 2, 0, 0, 3], [0, 2, 0, 0, 0, 3, 0, 0, 0, 0], [-3, 0, 2, 0, 3, 0, 5, 2, 0, 0], [0, 0, 0, 2, 0, 5, 0, 0, 2, 0], [0, -3, 0, 0, 0, 2, 0, 0, 5, 0], [0, 0, 0, 0, 0, 0, 2, 5, 0, 3], [0, 0, 0, 3, 0, 0, 0, 0, 3, 0]]
  | 3 => [[0, 3, 0, 0, 0, 0, 3, 0, 0, 0], [3, 0, 5, 2, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 2, 0, 0, 0, -3, 0], [0, 2, 0, 0, 5, 0, 2, 0, 0, 0], [0, 0, 2, 5, 0, 3, 0, 2, 0, -3], [0, 0, 0, 0, 3, 0, 0, 0, 2, 0], [3, 0, 0, 2, 0, 0, 0, 5, 0, 0], [0, 0, 0, 0, 2, 0, 5, 0, 3, 0], [0, 0, -3, 0, 0, 2, 0, 3, 0, 2], [0, 0, 0, 0, -3, 0, 0, 0, 2, 0]]
  | 4 => [[0, 5, 0, 0, 0], [5, 0, 3, 0, 3], [0, 3, 0, 2, 0], [0, 0, 2, 0, 2], [0, 3, 0, 2, 0]]
  | 5 => [[0]]
  | _ => []
def tabM : ℕ → List (List ℤ)
  | 0 => [[0]]
  | 1 => [[0, -2, 0, 3, 0], [-2, 0, 2, 0, 0], [0, 2, 0, 3, 0], [3, 0, 3, 0, 5], [0, 0, 0, 5, 0]]
  | 2 => [[0, 2, 0, 0, 0, -3, 0, 0, 0, 0], [2, 0, 3, 0, -2, 0, 0, -3, 0, 0], [0, 3, 0, 5, 0, -2, 0, 0, 0, 0], [0, 0, 5, 0, 0, 0, -2, 0, 0, 3], [0, -2, 0, 0, 0, 3, 0, 0, 0, 0], [-3, 0, -2, 0, 3, 0, 5, 2, 0, 0], [0, 0, 0, -2, 0, 5, 0, 0, 2, 0], [0, -3, 0, 0, 0, 2, 0, 0, 5, 0], [0, 0, 0, 0, 0, 0, 2, 5, 0, 3], [0, 0, 0, 3, 0, 0, 0, 0, 3, 0]]
  | 3 => [[0, 3, 0, 0, 0, 0, 3, 0, 0, 0], [3, 0, 5, 2, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 2, 0, 0, 0, -3, 0], [0, 2, 0, 0, 5, 0, -2, 0, 0, 0], [0, 0, 2, 5, 0, 3, 0, -2, 0, -3], [0, 0, 0, 0, 3, 0, 0, 0, -2, 0], [3, 0, 0, -2, 0, 0, 0, 5, 0, 0], [0, 0, 0, 0, -2, 0, 5, 0, 3, 0], [0, 0, -3, 0, 0, -2, 0, 3, 0, 2], [0, 0, 0, 0, -3, 0, 0, 0, 2, 0]]
  | 4 => [[0, 5, 0, 0, 0], [5, 0, 3, 0, 3], [0, 3, 0, 2, 0], [0, 0, 2, 0, -2], [0, 3, 0, -2, 0]]
  | 5 => [[0]]
  | _ => []
def trial : List ℤ := [2, 0, -9, -10, -2, -21, -21, -9, -10, -11, 2, 7, -1, -2, -11, -19, -19, -86, -95, -10, 2, 8, -1, -1, -11, -19, -16, -94, -86, -9, 15, 0, -16, -19, -15, -171, -179, -16, -19, -21, 18, 0, -19, -19, -18, -200, -171, -19, -19, -21, 2, 0, -2, -2, -10, -18, -15, -11, -11, -2, 11, -7, -86, -95, -2, -19, -19, -1, -2, -10, 11, -8, -94, -86, -2, -19, -16, -1, -1, -9, 0, -9, -8, -7, 0, 0, 0, 8, 7, 0, -10, 0, 11, 11, 2, 18, 15, 2, 2, 2]
def kinZ (t : Bool) (R S : Finset (Fin 5)) : ℤ :=
  ∑ l, bondZ l * sgnZ t l * (hopZ (hd l) (tl l) R S + hopZ (hd l) (tl l) S R)
def repW (R S : Finset (Fin 5)) : ℤ := ∑ i, repZ i * (if (i ∈ R ↔ i ∈ S) then 1 else -1)
def tabs (t : Bool) (a : ℕ) : List (List ℤ) := if t then tabM a else tabH a
def sub (a i : ℕ) : Finset (Fin 5) := (subs a).getD i ∅
def dim (a : ℕ) : ℕ := (subs a).length

lemma hd_ne (l : Fin 5) : hd l ≠ tl l := by fin_cases l <;> decide
lemma tables_ok : ∀ t : Bool, ∀ a < 6, ∀ i < dim a, ∀ j < dim a,
    kinZ t (sub a i) (sub a j) = ent (tabs t a) i j := by decide +kernel
lemma subs_ok : ∀ a < 6, (subs a).Nodup ∧ ∀ R : Finset (Fin 5), R ∈ subs a ↔ R.card = a := by decide +kernel

/-- `250 (2 H) + 20954`, that is `500 (H + 41.908)`, times `2^14` -/
def cert (t : Bool) (a : ℕ) (p q : ℕ) : ℤ :=
  let d := dim (5 - a)
  16384 * ((if p = q then 250 * repW (sub a (p / d)) (sub (5 - a) (p % d)) + 20954 else 0)
    - 500 * ((if p % d = q % d then ent (tabs t a) (p / d) (q / d) else 0)
      + (if p / d = q / d then ent (tabs t (5 - a)) (p % d) (q % d) else 0)))

/-! ### From states to finite sums -/
lemma sum_list {M : Type*} [AddCommMonoid M] {X : Type*} (g : X → M) (z : X) : ∀ l : List X,
    (l.map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i z)
  | [] => by simp
  | a :: l => by rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, sum_list g z l, add_comm]; simp

lemma sum_sub {a : ℕ} (ha : a < 6) (g : Finset (Fin 5) → ℝ) (h : ∀ R, R.card ≠ a → g R = 0) :
    ∑ R, g R = ∑ i ∈ Finset.range (dim a), g (sub a i) := by
  obtain ⟨h1, h2⟩ := subs_ok a ha
  unfold dim sub
  rw [← sum_list g ∅, ← List.sum_toFinset _ h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun R _ hR => h R fun hc => hR ?_).symm
  exact List.mem_toFinset.2 ((h2 R).2 hc)

lemma sum_pairs (d : ℕ) (hd : 0 < d) (G : ℕ → ℕ → ℝ) : ∀ n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range d, G i k
    = ∑ p ∈ Finset.range (n * d), G (p / d) (p % d)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_pairs d hd G n, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [Nat.mul_comm n d, Nat.mul_add_div hd, Nat.div_eq_of_lt hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, add_zero]

def cfg (a p : ℕ) : Conf 5 := (sub a (p / dim (5 - a)), sub (5 - a) (p % dim (5 - a)))
def size (a : ℕ) : ℕ := dim a * dim (5 - a)

lemma dim_pos : ∀ a < 6, 0 < dim a := by decide

lemma sum_cfg {a : ℕ} (ha : a < 6) (F : Conf 5 → ℝ) (h : ∀ x, ¬(x.1.card = a ∧ x.2.card = 5 - a) → F x = 0) :
    ∑ x, F x = ∑ p ∈ Finset.range (size a), F (cfg a p) := by
  rw [Fintype.sum_prod_type]
  rw [sum_sub ha (fun R => ∑ S, F (R, S)) fun R hR => Finset.sum_eq_zero fun S _ => h _ fun k => hR k.1]
  have : ∀ i, ∑ S, F (sub a i, S) = ∑ k ∈ Finset.range (dim (5 - a)), F (sub a i, sub (5 - a) k) := fun i =>
    sum_sub (by omega) (fun S => F (sub a i, S)) fun S hS => h _ fun k => hS k.2
  simp only [this]
  exact sum_pairs _ (dim_pos _ (by omega)) (fun i k => F (sub a i, sub (5 - a) k)) _

/-! ### The Hamiltonian as a real table -/
noncomputable def entry (t : Bool) (x y : Conf 5) : ℝ :=
  (if x = y then (repW x.1 x.2 : ℝ) / 2 else 0)
    - ((if x.2 = y.2 then (kinZ t x.1 y.1 : ℝ) else 0) + (if x.1 = y.1 then (kinZ t x.2 y.2 : ℝ) else 0))

lemma hubW_rep (x : Conf 5) : hubW rep x = (repW x.1 x.2 : ℝ) / 2 := by
  unfold hubW repW rep occ; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ x.1 <;> by_cases h2 : i ∈ x.2 <;> simp [h1, h2] <;> ring

lemma ham_entry (t : Bool) (x y : Conf 5) : ham t x y = ((entry t x y : ℝ) : ℂ) := by
  have e : ∀ l, conj (sgn t l) = sgn t l := fun l => Complex.conj_ofReal _
  unfold ham molH entry
  rw [Matrix.sub_apply, of_apply, Complex.ofReal_sub]
  congr 1
  · rw [diagonal_apply]; split_ifs with h
    · rw [hubW_rep]
    · simp
  · have : ((if x.2 = y.2 then (kinZ t x.1 y.1 : ℝ) else 0) + (if x.1 = y.1 then (kinZ t x.2 y.2 : ℝ) else 0))
        = ∑ l, bond l * ((sgnZ t l * hopU (hd l) (tl l) x y + sgnZ t l * hopU (hd l) (tl l) y x)
          + (sgnZ t l * hopD (hd l) (tl l) x y + sgnZ t l * hopD (hd l) (tl l) y x)) := by
      have s1 : ∀ i j, hopU i j y x = if x.2 = y.2 then hop i j y.1 x.1 else 0 := fun i j => by
        simp only [hopU, eq_comm (a := y.2)]
      have s2 : ∀ i j, hopD i j y x = if x.1 = y.1 then hop i j y.2 x.2 else 0 := fun i j => by
        simp only [hopD, eq_comm (a := y.1)]
      have k : ∀ R S, (kinZ t R S : ℝ) = ∑ l, bond l * sgnZ t l * (hop (hd l) (tl l) R S + hop (hd l) (tl l) S R) :=
        fun R S => by unfold kinZ bond; push_cast; simp only [hopZ_cast _ _ (hd_ne _)]
      simp only [s1, s2, k]
      simp only [hopU, hopD]
      by_cases h1 : x.2 = y.2 <;> by_cases h2 : x.1 = y.1
      · simp only [h1, h2, ite_true, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      · simp only [h1, h2, ite_true, ite_false, add_zero, mul_zero]
        exact Finset.sum_congr rfl fun l _ => by ring
      · simp only [h1, h2, ite_true, ite_false, zero_add, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun l _ => by ring
      · simp [h1, h2]
    rw [this]; push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [e]; simp only [sgn]; push_cast; ring

lemma energy_entry (t : Bool) (ψ : Conf 5 → ℂ) : energy (ham t) ψ
    = ∑ x, ∑ y, entry t x y * ((ψ x).re * (ψ y).re + (ψ x).im * (ψ y).im) := by
  unfold energy
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ham_entry, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [Complex.mul_re, Complex.mul_im]; ring

lemma sub_inj : ∀ a < 6, ∀ i < dim a, ∀ j < dim a, sub a i = sub a j → i = j := by decide +kernel

lemma cert_entry (t : Bool) {a : ℕ} (ha : a < 6) {p q : ℕ} (hp : p < size a) (hq : q < size a) :
    (cert t a p q : ℝ) = 16384 * 500 * (entry t (cfg a p) (cfg a q) + if p = q then 41.908 else 0) := by
  have hd := dim_pos (5 - a) (by omega)
  have p1 : p / dim (5 - a) < dim a := (Nat.div_lt_iff_lt_mul hd).2 hp
  have q1 : q / dim (5 - a) < dim a := (Nat.div_lt_iff_lt_mul hd).2 hq
  have p2 := Nat.mod_lt p hd
  have q2 := Nat.mod_lt q hd
  have i1 : (sub a (p / dim (5 - a)) = sub a (q / dim (5 - a))) ↔ p / dim (5 - a) = q / dim (5 - a) :=
    ⟨sub_inj a ha _ p1 _ q1, fun h => by rw [h]⟩
  have i2 : (sub (5 - a) (p % dim (5 - a)) = sub (5 - a) (q % dim (5 - a))) ↔ p % dim (5 - a) = q % dim (5 - a) :=
    ⟨sub_inj (5 - a) (by omega) _ p2 _ q2, fun h => by rw [h]⟩
  have i3 : cfg a p = cfg a q ↔ p = q := by
    constructor
    · intro h
      have h1 := i1.1 (congrArg Prod.fst h)
      have h2 := i2.1 (congrArg Prod.snd h)
      rw [← Nat.div_add_mod p (dim (5 - a)), ← Nat.div_add_mod q (dim (5 - a)), h1, h2]
    · rintro rfl; rfl
  unfold cert entry
  simp only [i3]
  simp only [cfg, i1, i2, tables_ok t a ha _ p1 _ q1, tables_ok t (5 - a) (by omega) _ p2 _ q2]
  push_cast
  split_ifs <;> norm_num <;> ring

/-- energy above `-41.908`, as a finite integer sum -/
lemma energy_cert (t : Bool) {a : ℕ} (ha : a < 6) (ψ : Conf 5 → ℂ) (hs : Sec a (5 - a) ψ) :
    16384 * 500 * (energy (ham t) ψ + 41.908 * wt ψ)
      = ∑ p ∈ Finset.range (size a), ∑ q ∈ Finset.range (size a), (cert t a p q : ℝ) * (ψ (cfg a p)).re * (ψ (cfg a q)).re
      + ∑ p ∈ Finset.range (size a), ∑ q ∈ Finset.range (size a), (cert t a p q : ℝ) * (ψ (cfg a p)).im * (ψ (cfg a q)).im := by
  have z : ∀ x : Conf 5, ¬(x.1.card = a ∧ x.2.card = 5 - a) → ψ x = 0 := fun x hx => by
    by_contra h; exact hx (hs x h)
  have w : wt ψ = ∑ p ∈ Finset.range (size a), ‖ψ (cfg a p)‖ ^ 2 :=
    sum_cfg ha _ fun x hx => by simp [z x hx]
  rw [energy_entry, w, sum_cfg ha _ fun x hx => by simp [z x hx]]
  have : ∀ p, ∑ y, entry t (cfg a p) y * ((ψ (cfg a p)).re * (ψ y).re + (ψ (cfg a p)).im * (ψ y).im)
      = ∑ q ∈ Finset.range (size a), entry t (cfg a p) (cfg a q) *
        ((ψ (cfg a p)).re * (ψ (cfg a q)).re + (ψ (cfg a p)).im * (ψ (cfg a q)).im) := fun p =>
    sum_cfg ha _ fun x hx => by simp [z x hx]
  simp only [this]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib]
  have d : 16384 * 500 * (41.908 * ‖ψ (cfg a p)‖ ^ 2) = ∑ q ∈ Finset.range (size a),
      16384 * 500 * (if p = q then 41.908 else 0) * ((ψ (cfg a p)).re * (ψ (cfg a q)).re + (ψ (cfg a p)).im * (ψ (cfg a q)).im) := by
    rw [Finset.sum_eq_single p (fun q _ h => by simp [Ne.symm h]) (fun h => absurd hp h)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [d, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [cert_entry t ha (Finset.mem_range.1 hp) (Finset.mem_range.1 hq)]; ring

/-! ### The two bounds -/
lemma run_ok : ∀ a < 6, 3 ≤ a → certified (size a) (cert true a) = true := by decide +kernel
lemma elim_ok (a : ℕ) (ha : a < 6) (h3 : 3 ≤ a) : elim (size a : ℕ) (size a) 0 (tab (size a) (cert true a)) = true := by
  rw [← certified_eq]; exact run_ok a ha h3

lemma floor_up (a : ℕ) (ha : a ≤ 5) (h3 : 3 ≤ a) : Below (ham true) a (5 - a) (-41.908) := fun ψ hs w => by
  have h := energy_cert true (by omega : a < 6) ψ hs
  have e := elim_ok a (by omega) h3
  have h1 := elim_nonneg _ _ e fun p => (ψ (cfg a p)).re
  have h2 := elim_nonneg _ _ e fun p => (ψ (cfg a p)).im
  rw [w] at h; linarith

/-! Exchanging the two spins changes nothing. -/
lemma repW_comm (R S : Finset (Fin 5)) : repW R S = repW S R :=
  Finset.sum_congr rfl fun i _ => by rw [if_congr (iff_comm (a := i ∈ R)) rfl rfl]
lemma entry_swap (t : Bool) (x y : Conf 5) : entry t x.swap y.swap = entry t x y := by
  unfold entry
  simp only [Prod.swap_inj, Prod.fst_swap, Prod.snd_swap]
  rw [repW_comm, add_comm (if x.1 = y.1 then _ else _)]
lemma energy_swap (t : Bool) (ψ : Conf 5 → ℂ) :
    energy (ham t) (fun x : Conf 5 => ψ x.swap) = energy (ham t) ψ := by
  rw [energy_entry, energy_entry]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x =>
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun y => ?_
  simp only [Equiv.prodComm_apply, entry_swap]
lemma wt_swap (ψ : Conf 5 → ℂ) : wt (fun x : Conf 5 => ψ x.swap) = wt ψ :=
  Equiv.sum_comp (Equiv.prodComm (Finset (Fin 5)) (Finset (Fin 5))) fun x => ‖ψ x‖ ^ 2

/-- the Möbius molecule never goes below `-41.908` -/
theorem moebius_floor (a : ℕ) (ha : a ≤ 5) : Below (ham true) a (5 - a) (-41.908) := by
  by_cases h3 : 3 ≤ a
  · exact floor_up a ha h3
  · intro ψ hs w
    rw [← energy_swap]
    refine floor_up (5 - a) (by omega) (by omega) _ (fun x hx => ?_) ((wt_swap ψ).trans w)
    have := hs _ hx
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    exact ⟨this.2, by omega⟩

/-- an explicit state of the plain molecule -/
noncomputable def trialS (x : Conf 5) : ℂ :=
  if x.1.card = 3 ∧ x.2.card = 2 then ((trial.getD ((subs 3).idxOf x.1 * 10 + (subs 2).idxOf x.2) 0 : ℤ) : ℂ) else 0
lemma idx_ok : ∀ p < 100, (cfg 3 p).1.card = 3 ∧ (cfg 3 p).2.card = 2 ∧
    (subs 3).idxOf (cfg 3 p).1 * 10 + (subs 2).idxOf (cfg 3 p).2 = p := by decide +kernel
lemma trial_low : ∑ p ∈ Finset.range 100, ∑ q ∈ Finset.range 100, cert false 3 p q * trial.getD p 0 * trial.getD q 0 < 0 := by
  decide +kernel
lemma trial_sec : Sec 3 2 trialS := fun x hx => by
  by_contra h; exact hx (by simp [trialS, h])
lemma trial_energy : energy (ham false) trialS < -41.908 * wt trialS := by
  have h := energy_cert false (by norm_num : 3 < 6) trialS trial_sec
  have e : ∀ p ∈ Finset.range 100, trialS (cfg 3 p) = ((trial.getD p 0 : ℤ) : ℂ) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := idx_ok p (Finset.mem_range.1 hp)
    rw [trialS, ite_eq_left ⟨h1, h2⟩, h3]
  have s : size 3 = 100 := by decide
  rw [s] at h
  have r1 : ∑ p ∈ Finset.range 100, ∑ q ∈ Finset.range 100, (cert false 3 p q : ℝ) * (trialS (cfg 3 p)).re * (trialS (cfg 3 q)).re
      = ((∑ p ∈ Finset.range 100, ∑ q ∈ Finset.range 100, cert false 3 p q * trial.getD p 0 * trial.getD q 0 : ℤ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
      rw [e p hp, e q hq, Complex.intCast_re, Complex.intCast_re]
  have r2 : ∑ p ∈ Finset.range 100, ∑ q ∈ Finset.range 100, (cert false 3 p q : ℝ) * (trialS (cfg 3 p)).im * (trialS (cfg 3 q)).im = 0 :=
    Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by rw [e p hp, Complex.intCast_im]; ring
  rw [r1, r2] at h
  have := (Int.cast_lt (R := ℝ)).2 trial_low
  rw [Int.cast_zero] at this
  linarith

lemma energy_scale (r : ℝ) (ψ : Conf 5 → ℂ) (t : Bool) :
    energy (ham t) (fun x => (r : ℂ) * ψ x) = r ^ 2 * energy (ham t) ψ := by
  rw [energy_entry, energy_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
  simp; ring

/-- **The ring rule fails for correlated electrons.** A square with one tail atom is alternant, all its atoms lie on the
rim and all repulsions are positive. The rule for four-membered rings asks for the Möbius sign. Yet the plain
(Hückel) molecule has a normalised state with five electrons whose energy lies strictly below that of every
state of the Möbius molecule, whatever its numbers of spin-up and spin-down electrons. -/
theorem ring_rule_fails : (∀ i, 0 < rep i) ∧ (∀ l, colour (hd l) * colour (tl l) = -1) ∧
    ∃ ψ, Sec 3 2 ψ ∧ wt ψ = 1 ∧ ∀ a c, a ≤ 5 → c ≤ 5 → ∀ φ, Sec a c φ → wt φ = 1 →
      energy (ham false) ψ < energy (ham true) φ := by
  have hU : ∀ i, 0 < rep i := by intro i; fin_cases i <;> norm_num [rep, repZ]
  have hcol : ∀ l, colour (hd l) * colour (tl l) = -1 := by
    intro l; fin_cases l <;> simp [colour, hd, tl]
  have hc : ∀ k, colour k * colour k = 1 := by intro k; fin_cases k <;> norm_num [colour]
  refine ⟨hU, hcol, ?_⟩
  have hlow := half_filling_lowest hd tl hd_ne colour hc hcol bond (sgn true) rep (fun i => (hU i).le) (-41.908) moebius_floor
  have hw : 0 < wt trialS := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => ?_
    have z : ∀ x, trialS x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h.symm x (Finset.mem_univ x)
      simpa using this
    have := trial_energy
    rw [energy_entry] at this; simp [z, ← h] at this
  set r := (Real.sqrt (wt trialS))⁻¹
  have hr : r ^ 2 * wt trialS = 1 := by
    simp only [r, inv_pow]; rw [Real.sq_sqrt hw.le]; exact inv_mul_cancel₀ hw.ne'
  have hr0 : 0 < r ^ 2 := by positivity
  refine ⟨fun x => (r : ℂ) * trialS x, fun x hx => trial_sec x (right_ne_zero_of_mul hx), ?_, fun a c ha hc φ hs w => ?_⟩
  · rw [← hr]; unfold wt; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [energy_scale]
    have h1 := hlow a c ha hc φ hs w
    have h2 := mul_lt_mul_of_pos_left trial_energy hr0
    have h3 : r ^ 2 * (-41.908 * wt trialS) = -41.908 := by linear_combination (-41.908 : ℝ) * hr
    exact lt_of_lt_of_le (h3 ▸ h2) h1
end Tail
end VIF
