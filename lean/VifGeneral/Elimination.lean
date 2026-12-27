import Mathlib
/-! A lower bound for the lowest level of a matrix, proved by integer elimination with rounding. -/
namespace VIF
open Finset

/-- entry of a table -/
def ent (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-- Integer elimination. The pivots must stay above `k`, and `k` grows by `n` at every step to pay for rounding. -/
def elim (n : ℤ) : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | _ + 1, _, [] :: _ => false
  | m + 1, k, (a :: r) :: rows =>
    decide (0 < a - k) && decide (rows.map (fun c => c.headD 0) = r) &&
      elim n m (k + n) (rows.map fun c =>
        List.zipWith (fun x y => ((a - k) * x - c.headD 0 * y) / (a - k)) c.tail r)

def Square (m : ℕ) (M : List (List ℤ)) : Prop := M.length = m ∧ ∀ c ∈ M, c.length = m

lemma rounding (m : ℕ) (d : ℕ → ℕ → ℝ) (hd : ∀ i < m, ∀ j < m, |d i j| ≤ 1) (x : ℕ → ℝ) :
    -((m : ℝ) * ∑ i ∈ range m, x i ^ 2) ≤ ∑ i ∈ range m, ∑ j ∈ range m, d i j * x i * x j := by
  have h1 : |∑ i ∈ range m, ∑ j ∈ range m, d i j * x i * x j| ≤ ∑ i ∈ range m, ∑ j ∈ range m, |x i| * |x j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j hj => ?_))
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (hd i (mem_range.1 hi) j (mem_range.1 hj))
  have h2 : ∑ i ∈ range m, ∑ j ∈ range m, |x i| * |x j| = (∑ i ∈ range m, |x i|) ^ 2 := by
    rw [sq, sum_mul_sum]
  have h3 := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun i => |x i|)
  simp only [card_range, sq_abs] at h3
  have := (abs_le.1 h1).1
  linarith

theorem elim_sound (n : ℕ) : ∀ (m : ℕ) (k : ℤ) (M : List (List ℤ)), m ≤ n → Square m M →
    elim n m k M = true → ∀ x : ℕ → ℝ, (k : ℝ) * ∑ i ∈ range m, x i ^ 2 ≤
      ∑ i ∈ range m, ∑ j ∈ range m, (ent M i j : ℝ) * x i * x j
  | 0, _, _, _, _, _, x => by simp
  | m + 1, k, [], _, h, _, _ => by simp [Square] at h
  | m + 1, k, [] :: _, _, h, _, _ => by have := h.2 [] (by simp); simp at this
  | m + 1, k, (a :: r) :: rows, hmn, hsq, h, x => by
    simp only [elim, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hr⟩, hrec⟩ := h
    have hl : rows.length = m := by simpa using hsq.1
    have hrl : r.length = m := by rw [← hr]; simpa using hl
    have hcl : ∀ c ∈ rows, c.length = m + 1 := fun c hc => hsq.2 c (by simp [hc])
    set p := a - k with hpdef
    set N := rows.map fun c => List.zipWith (fun x y => (p * x - c.headD 0 * y) / p) c.tail r with hN
    have hsqN : Square m N := by
      refine ⟨by simp [hN, hl], fun c hc => ?_⟩
      rw [hN, List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      simp [hcl c' hc', hrl]
    have ih := elim_sound n m (k + n) N (by omega) hsqN hrec (fun i => x (i + 1))
    let R : ℕ → ℤ := fun i => r.getD i 0
    have e00 : ent ((a :: r) :: rows) 0 0 = a := by simp [ent]
    have e0 : ∀ j, ent ((a :: r) :: rows) 0 (j + 1) = R j := fun j => by simp [ent, R]
    have hrow : ∀ i < m, ∃ c0 ct, rows.getD i [] = c0 :: ct ∧ c0 = R i ∧ ct.length = m := by
      intro i hi
      have hi' : i < rows.length := by omega
      have g : rows.getD i [] = rows[i] := by simp [hi']
      have hlen := hcl rows[i] (List.getElem_mem hi')
      match hh : rows[i], hlen with
      | c0 :: ct, hlen =>
        refine ⟨c0, ct, by rw [g, hh], ?_, by simpa using hlen⟩
        have : R i = (rows.map fun c => c.headD 0).getD i 0 := by rw [hr]
        rw [this]; simp [hi', hh]
    have e1 : ∀ i < m, ent ((a :: r) :: rows) (i + 1) 0 = R i := fun i hi => by
      obtain ⟨c0, ct, h1, h2, _⟩ := hrow i hi
      simp only [ent, List.getD_cons_succ, h1, List.getD_cons_zero, h2]
    have eN : ∀ i < m, ∀ j < m, ent N i j = (p * ent ((a :: r) :: rows) (i + 1) (j + 1) - R i * R j) / p := by
      intro i hi j hj
      obtain ⟨c0, ct, h1, h2, h3⟩ := hrow i hi
      have hi' : i < rows.length := by omega
      have g : rows[i] = c0 :: ct := by rw [← h1]; simp [hi']
      have : N.getD i [] = List.zipWith (fun x y => (p * x - c0 * y) / p) ct r := by
        simp [hN, hi', g]
      have hj1 : j < ct.length := by omega
      have hj2 : j < r.length := by omega
      simp only [ent, this, List.getD_cons_succ, h1, R]
      have h2' : r.getD i 0 = c0 := h2.symm
      rw [h2']; simp [hj1, hj2]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    let d : ℕ → ℕ → ℝ := fun i j => (ent ((a :: r) :: rows) (i + 1) (j + 1) : ℝ) - ent N i j - R i * R j / p
    have hd : ∀ i < m, ∀ j < m, |d i j| ≤ 1 := by
      intro i hi j hj
      set z := p * ent ((a :: r) :: rows) (i + 1) (j + 1) - R i * R j with hz
      have q := Int.mul_ediv_add_emod z p
      have q1 := Int.emod_nonneg z hp.ne'
      have q2 := Int.emod_lt_of_pos z hp
      have : d i j = ((z % p : ℤ) : ℝ) / p := by
        simp only [d, eN i hi j hj, ← hz]
        have q' : (p : ℝ) * ((z / p : ℤ) : ℝ) + ((z % p : ℤ) : ℝ) = p * ent ((a :: r) :: rows) (i + 1) (j + 1) - R i * R j := by
          rw [hz] at q ⊢; exact_mod_cast q
        field_simp; linarith
      rw [this, abs_of_nonneg (div_nonneg (by exact_mod_cast q1) hpR.le), div_le_one hpR]
      exact_mod_cast q2.le
    have hround := rounding m d hd (fun i => x (i + 1))
    set y : ℕ → ℝ := fun i => x (i + 1) with hy
    set T := ∑ i ∈ range m, (R i : ℝ) * y i with hT
    have split : ∑ i ∈ range m, ∑ j ∈ range m, (ent ((a :: r) :: rows) (i + 1) (j + 1) : ℝ) * y i * y j
        = ∑ i ∈ range m, ∑ j ∈ range m, (ent N i j : ℝ) * y i * y j + T ^ 2 / p
          + ∑ i ∈ range m, ∑ j ∈ range m, d i j * y i * y j := by
      rw [hT, sq, sum_mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [d]; ring
    have total : ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), (ent ((a :: r) :: rows) i j : ℝ) * x i * x j
        = a * x 0 ^ 2 + 2 * x 0 * T
          + ∑ i ∈ range m, ∑ j ∈ range m, (ent ((a :: r) :: rows) (i + 1) (j + 1) : ℝ) * y i * y j := by
      simp only [sum_range_succ', sum_add_distrib, e00, e0]
      have : ∑ i ∈ range m, (ent ((a :: r) :: rows) (i + 1) 0 : ℝ) * x (i + 1) * x 0 = x 0 * T := by
        rw [hT, mul_sum]; exact sum_congr rfl fun i hi => by rw [e1 i (mem_range.1 hi)]; ring
      have t2 : ∑ j ∈ range m, (R j : ℝ) * x 0 * x (j + 1) = x 0 * T := by
        rw [hT, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, t2]; ring
    rw [total, split, sum_range_succ']
    have hm : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    have hS : 0 ≤ ∑ i ∈ range m, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hmS := mul_le_mul_of_nonneg_right hm hS
    push_cast at ih
    have sqr : 0 ≤ (p : ℝ) * x 0 ^ 2 + 2 * x 0 * T + T ^ 2 / p := by
      have : (p : ℝ) * x 0 ^ 2 + 2 * x 0 * T + T ^ 2 / p = (p * x 0 + T) ^ 2 / p := by field_simp; ring
      rw [this]; positivity
    have hpe : (p : ℝ) = a - k := by rw [hpdef]; push_cast; ring
    rw [hpe] at sqr
    have : (k : ℝ) * (∑ i ∈ range m, x (i + 1) ^ 2 + x 0 ^ 2) = k * ∑ i ∈ range m, y i ^ 2 + k * x 0 ^ 2 := by
      rw [mul_add]
    rw [this]; rw [hpe]
    nlinarith

/-! ### The same elimination with every number evaluated at once
`run` returns the same answer as `elim`. It passes each new number on only after evaluating it, which keeps the terms small when
the Lean kernel carries out the computation. -/
def evalN {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | m + 1 => f (Nat.succ m)
def evalZ {α : Type} (z : ℤ) (f : ℤ → α) : α := match z with
  | .ofNat n => evalN n fun m => f (.ofNat m)
  | .negSucc n => evalN n fun m => f (.negSucc m)
lemma evalN_eq {α : Type} (n : ℕ) (f : ℕ → α) : evalN n f = f n := by cases n <;> rfl
lemma evalZ_eq {α : Type} (z : ℤ) (f : ℤ → α) : evalZ z f = f z := by cases z <;> simp [evalZ, evalN_eq]

def newRow {α : Type} (p c : ℤ) : List ℤ → List ℤ → (List ℤ → α) → α
  | x :: xs, y :: ys, k =>
    evalZ (Int.ediv (Int.sub (Int.mul p x) (Int.mul c y)) p) fun z => newRow p c xs ys fun zs => k (z :: zs)
  | [], _, k => k []
  | _ :: _, [], k => k []
lemma newRow_eq {α : Type} (p c : ℤ) : ∀ (xs ys : List ℤ) (k : List ℤ → α),
    newRow p c xs ys k = k (List.zipWith (fun x y => (p * x - c * y) / p) xs ys)
  | x :: xs, y :: ys, k => by rw [newRow, evalZ_eq, newRow_eq p c xs ys]; rfl
  | [], _, k => by simp [newRow]
  | _ :: _, [], k => by simp [newRow]

def newRows {α : Type} (p : ℤ) (r : List ℤ) : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | c :: rows, k => newRow p (c.headD 0) c.tail r fun z => newRows p r rows fun zs => k (z :: zs)
lemma newRows_eq {α : Type} (p : ℤ) (r : List ℤ) : ∀ (rows : List (List ℤ)) (k : List (List ℤ) → α),
    newRows p r rows k = k (rows.map fun c => List.zipWith (fun x y => (p * x - c.headD 0 * y) / p) c.tail r)
  | [], k => rfl
  | c :: rows, k => by rw [newRows, newRow_eq, newRows_eq p r rows]; rfl

def evalRow {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | x :: xs, k => evalZ x fun z => evalRow xs fun zs => k (z :: zs)
lemma evalRow_eq {α : Type} : ∀ (xs : List ℤ) (k : List ℤ → α), evalRow xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by rw [evalRow, evalZ_eq, evalRow_eq xs]
def evalTab {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | x :: xs, k => evalRow x fun z => evalTab xs fun zs => k (z :: zs)
lemma evalTab_eq {α : Type} : ∀ (xs : List (List ℤ)) (k : List (List ℤ) → α), evalTab xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by rw [evalTab, evalRow_eq, evalTab_eq xs]

def run (n : ℤ) : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | _ + 1, _, [] :: _ => false
  | m + 1, k, (a :: r) :: rows =>
    evalZ (Int.sub a k) fun p => evalZ (Int.add k n) fun k' =>
      decide (0 < p) && decide (rows.map (fun c => c.headD 0) = r) && newRows p r rows fun N => run n m k' N
lemma run_eq (n : ℤ) : ∀ (m : ℕ) (k : ℤ) (M : List (List ℤ)), run n m k M = elim n m k M
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, [] :: _ => rfl
  | m + 1, k, (a :: r) :: rows => by
    rw [run, elim, evalZ_eq, evalZ_eq, newRows_eq, run_eq n m]; rfl

/-- table of a function -/
def tab (n : ℕ) (f : ℕ → ℕ → ℤ) : List (List ℤ) := (List.range n).map fun i => (List.range n).map (f i)
lemma tab_square (n : ℕ) (f : ℕ → ℕ → ℤ) : Square n (tab n f) := by
  refine ⟨by simp [tab], fun c hc => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc; simp
lemma ent_tab {n : ℕ} (f : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) : ent (tab n f) i j = f i j := by
  simp [ent, tab, hi, hj]

/-- the table is evaluated once and then eliminated -/
def certified (n : ℕ) (f : ℕ → ℕ → ℤ) : Bool := evalTab (tab n f) fun M => run n n 0 M
lemma certified_eq (n : ℕ) (f : ℕ → ℕ → ℤ) : certified n f = elim n n 0 (tab n f) := by
  rw [certified, evalTab_eq, run_eq]

/-- if the elimination succeeds, the matrix has no negative level -/
theorem elim_nonneg (n : ℕ) (f : ℕ → ℕ → ℤ) (h : elim n n 0 (tab n f) = true) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (f i j : ℝ) * x i * x j := by
  have := elim_sound n n 0 _ le_rfl (tab_square n f) h x
  simp only [Int.cast_zero, zero_mul] at this
  refine this.trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
  rw [ent_tab f (mem_range.1 hi) (mem_range.1 hj)]
end VIF
