import VifGeneral.Guarantee
/-! # One partner for every electron: a floor under Müller's expression

The setting is a finite set `X` of points (for electrons: place and spin), any one-electron matrix `h` and any positive
repulsion `W` between the points. Müller's expression is written with the root `s` of the one-electron matrix `γ = s²`.
Read `s` as a function of two points, as Frank, Lieb, Seiringer and Siedentop did in 2007. Up to a constant the expression then is
the energy of *two particles that attract each other* with the strength `W`. The lowest level of this pair gives a floor for every admissible matrix at once
(`partner_floor`). For a filled shell `P` the constants add up to the energy of Hartree and Fock (`shell_constant`), and the
pair is disturbed only by the exchange operator between empty levels (`shell`). Hence the energy that Müller's expression
gains beyond Hartree and Fock is bounded by that one operator (`mueller_correlation`).

These are the steps 3 to 5 of the proof in `notes/mueller.md`, for a finite number of points instead of space. -/
set_option linter.unusedSectionVars false
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace VIF.Partner
variable {X : Type} [Fintype X] [DecidableEq X]

/-- density of the one-electron matrix `s²` -/
def dens (s : Matrix X X ℂ) (x : X) : ℝ := ((s * s) x x).re

/-- multiply a function of two points by the repulsion between them -/
def rep (W : Matrix X X ℝ) (ψ : Matrix X X ℂ) : Matrix X X ℂ := of fun x y => (W x y : ℂ) * ψ x y

/-- classical repulsion of two densities -/
def coulomb (W : Matrix X X ℝ) (r r' : X → ℝ) : ℝ := ∑ x, ∑ y, W x y * r x * r' y

/-- Müller's expression for the one-electron matrix `s²` -/
noncomputable def mueller (h : Matrix X X ℂ) (W : Matrix X X ℝ) (s : Matrix X X ℂ) : ℝ :=
  (trace (h * (s * s))).re + coulomb W (dens s) (dens s) / 2 - (∑ x, ∑ y, W x y * ‖s x y‖ ^ 2) / 2

/-- potential of a density -/
noncomputable def pot (W : Matrix X X ℝ) (r : X → ℝ) : Matrix X X ℂ := diagonal fun x => ((∑ y, W x y * r y : ℝ) : ℂ)

/-- two particles, each with the one-particle operator `g`, that attract each other with the strength `W` -/
def pair (g : Matrix X X ℂ) (W : Matrix X X ℝ) (ψ : Matrix X X ℂ) : Matrix X X ℂ := g * ψ + ψ * g - rep W ψ

lemma pot_trace (W : Matrix X X ℝ) (r : X → ℝ) (s : Matrix X X ℂ) :
    (trace (pot W r * (s * s))).re = coulomb W (dens s) r := by
  simp only [trace, diag, pot, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul, coulomb, dens, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma rep_trace (W : Matrix X X ℝ) {s : Matrix X X ℂ} (hs : sᴴ = s) (hW : Wᵀ = W) :
    (trace (s * rep W s)).re = ∑ x, ∑ y, W x y * ‖s x y‖ ^ 2 := by
  simp only [trace, diag, mul_apply, rep, of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h1 : s y x = conj (s x y) := by
    have := congrFun (congrFun hs y) x; rw [conjTranspose_apply] at this; exact this.symm
  have h2 : W y x = W x y := congrFun (congrFun hW x) y
  rw [h1, h2, show s x y * ((W x y : ℂ) * conj (s x y)) = (W x y : ℂ) * (s x y * conj (s x y)) by ring, Complex.mul_conj',
    Complex.re_ofReal_mul]
  norm_cast

lemma coulomb_symm {W : Matrix X X ℝ} (hW : Wᵀ = W) (r r' : X → ℝ) : coulomb W r r' = coulomb W r' r := by
  unfold coulomb; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show W y x = W x y from congrFun (congrFun hW x) y]; ring

/-- the classical repulsion lies above its tangent -/
lemma coulomb_tangent {W : Matrix X X ℝ} (hW : W.PosSemidef) (r r' : X → ℝ) :
    coulomb W r r' - coulomb W r' r' / 2 ≤ coulomb W r r / 2 := by
  have hs : Wᵀ = W := by have := hW.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have k := hW.dotProduct_mulVec_nonneg (r - r')
  have e : star (r - r') ⬝ᵥ (W *ᵥ (r - r')) = coulomb W r r - 2 * coulomb W r r' + coulomb W r' r' := by
    have a : star (r - r') ⬝ᵥ (W *ᵥ (r - r')) = coulomb W r r - coulomb W r r' - coulomb W r' r + coulomb W r' r' := by
      simp only [coulomb, dotProduct, mulVec, star_trivial, Finset.mul_sum, Pi.sub_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [a, coulomb_symm hs r' r]; ring
  rw [e] at k; linarith

/-- energy of the pair in the state `s` -/
lemma pair_energy (g : Matrix X X ℂ) {W : Matrix X X ℝ} {s : Matrix X X ℂ} (hs : sᴴ = s) (hW : Wᵀ = W) :
    (trace (sᴴ * pair g W s)).re = 2 * (trace (g * (s * s))).re - ∑ x, ∑ y, W x y * ‖s x y‖ ^ 2 := by
  have a : trace (s * (g * s)) = trace (g * (s * s)) := by rw [trace_mul_comm, Matrix.mul_assoc]
  have b : trace (s * (s * g)) = trace (g * (s * s)) := by rw [← Matrix.mul_assoc, trace_mul_comm]
  rw [hs, pair, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, a, b, Complex.sub_re, Complex.add_re, rep_trace W hs hW]
  ring

/-- Müller's expression against the energy of the pair, for one matrix -/
lemma mueller_ge_pair (h : Matrix X X ℂ) {W : Matrix X X ℝ} (hW : W.PosSemidef) (r : X → ℝ) {B s : Matrix X X ℂ}
    (hB : B.PosSemidef) (hs : sᴴ = s) (h1 : (1 - s * s).PosSemidef) :
    (trace (sᴴ * pair (h + pot W r + B) W s)).re / 2 - (trace B).re - coulomb W r r / 2 ≤ mueller h W s := by
  have hWs : Wᵀ = W := by have := hW.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [pair_energy _ hs hWs, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Complex.add_re, Complex.add_re, pot_trace]
  have b := tr_psd_mul hB h1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at b
  have c := coulomb_tangent hW (dens s) r
  unfold mueller; linarith

/-- **One partner for every electron.** `r` is any density and `B ≥ 0` any penalty. If `t` is a floor for the pair with the
one-particle operator `h + potential of r + B`, then `t/2` for every electron, minus two constants, is a floor for Müller's
expression, for every one-electron matrix `s²` with at most one electron in each state. -/
theorem partner_floor (h : Matrix X X ℂ) {W : Matrix X X ℝ} (hW : W.PosSemidef) (r : X → ℝ) {B s : Matrix X X ℂ}
    (hB : B.PosSemidef) (hs : sᴴ = s) (h1 : (1 - s * s).PosSemidef) {t : ℝ}
    (ht : ∀ ψ : Matrix X X ℂ, t * (trace (ψᴴ * ψ)).re ≤ (trace (ψᴴ * pair (h + pot W r + B) W ψ)).re) :
    t / 2 * (trace (s * s)).re - (trace B).re - coulomb W r r / 2 ≤ mueller h W s := by
  have a := ht s
  have b := mueller_ge_pair h hW r hB hs h1
  rw [hs] at a b; linarith

/-! ### A filled shell -/

/-- Hartree–Fock operator of the shell `P` -/
noncomputable def fock (h : Matrix X X ℂ) (W : Matrix X X ℝ) (P : Matrix X X ℂ) : Matrix X X ℂ := h + pot W (dens P) - rep W P

/-- the penalty of the shell -/
noncomputable def penalty (h : Matrix X X ℂ) (W : Matrix X X ℝ) (P : Matrix X X ℂ) (μ : ℝ) : Matrix X X ℂ :=
  (μ : ℂ) • P - fock h W P * P - (1 / 2 : ℂ) • (P * rep W P * P)

/-- the one-particle operator of the pair -/
noncomputable def partner (h : Matrix X X ℂ) (W : Matrix X X ℝ) (P : Matrix X X ℂ) (μ : ℝ) : Matrix X X ℂ :=
  h + pot W (dens P) + penalty h W P μ

/-- **The shell is disturbed only between empty levels.** For a filled shell `P` that commutes with its Hartree–Fock operator, the
pair in the state `P` has the level `2 μ`, up to the exchange operator between empty levels. -/
theorem shell {h : Matrix X X ℂ} {W : Matrix X X ℝ} {P : Matrix X X ℂ} (hP : P * P = P)
    (hF : fock h W P * P = P * fock h W P) (μ : ℝ) :
    pair (partner h W P μ) W P = (2 * μ : ℂ) • P - (1 - P) * rep W P * (1 - P) := by
  set k := rep W P with hk
  set F := fock h W P with hFd
  have e : partner h W P μ = F + k + penalty h W P μ := by rw [partner, hFd, fock, ← hk]; abel
  have p1 : penalty h W P μ * P = (μ : ℂ) • P - F * P - (1 / 2 : ℂ) • (P * k * P) := by
    rw [penalty, ← hFd, ← hk, Matrix.sub_mul, Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc F, hP,
      Matrix.mul_assoc (P * k), hP]
  have p2 : P * penalty h W P μ = (μ : ℂ) • P - F * P - (1 / 2 : ℂ) • (P * k * P) := by
    rw [penalty, ← hFd, ← hk, Matrix.mul_sub, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, hP, ← Matrix.mul_assoc P F, ← hF,
      Matrix.mul_assoc F, hP, ← Matrix.mul_assoc P (P * k), ← Matrix.mul_assoc P P, hP]
  have q : (1 - P) * k * (1 - P) = k - k * P - P * k + P * k * P := by noncomm_ring
  rw [pair, e, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, p1, p2, ← hF, q, ← hk]
  module

/-- **The constants are the energy of Hartree and Fock**, whatever `μ` is. -/
theorem shell_constant {h : Matrix X X ℂ} {W : Matrix X X ℝ} (hW : Wᵀ = W) {P : Matrix X X ℂ} (hPs : Pᴴ = P) (hP : P * P = P) (μ : ℝ) :
    μ * (trace P).re - (trace (penalty h W P μ)).re - coulomb W (dens P) (dens P) / 2 = mueller h W P := by
  have a : trace (P * rep W P * P) = trace (P * rep W P) := by rw [trace_mul_comm, ← Matrix.mul_assoc, hP]
  have b : (trace (rep W P * P)).re = ∑ x, ∑ y, W x y * ‖P x y‖ ^ 2 := by rw [trace_mul_comm, rep_trace W hPs hW]
  have c := pot_trace W (dens P) P
  rw [hP] at c
  have d : ((1 / 2 : ℂ) * trace (P * rep W P)).re = (∑ x, ∑ y, W x y * ‖P x y‖ ^ 2) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, rep_trace W hPs hW]; ring
  rw [penalty, fock, mueller, hP, trace_sub, trace_sub, trace_smul, trace_smul, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, a,
    smul_eq_mul, smul_eq_mul]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, b, c, d]
  ring

/-- **Inside the shell nothing is gained.** A pair state inside the filled shell has at least the energy `2 μ`: the difference is a sum
of squares of commutators. -/
theorem inside_shell {h : Matrix X X ℂ} {W : Matrix X X ℝ} (hW : W.PosSemidef) {P s : Matrix X X ℂ} (hPs : Pᴴ = P) (hP : P * P = P)
    (hF : fock h W P * P = P * fock h W P) (μ : ℝ) (h1 : P * s = s) (h2 : s * P = s) :
    2 * μ * (trace (sᴴ * s)).re ≤ (trace (sᴴ * pair (partner h W P μ) W s)).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  set D : X → Matrix X X ℂ := fun p => diagonal fun x => (R p x : ℂ) with hD
  have Ds : ∀ p, (D p)ᴴ = D p := fun p => by
    rw [hD]; simp only [diagonal_conjTranspose]; congr 1; funext x; simp
  have Wx : ∀ x y, (W x y : ℂ) = ∑ p, (R p x : ℂ) * R p y := fun x y => by
    rw [hR]; simp [mul_apply, star_eq_conjTranspose]
  have rw' : ∀ A : Matrix X X ℂ, rep W A = ∑ p, D p * A * D p := fun A => by
    ext x y
    rw [Matrix.sum_apply, rep, of_apply, Wx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hD, mul_diagonal, diagonal_mul]; ring
  have h1' : sᴴ * P = sᴴ := by have := congrArg conjTranspose h1; rwa [conjTranspose_mul, hPs] at this
  have h2' : P * sᴴ = sᴴ := by have := congrArg conjTranspose h2; rwa [conjTranspose_mul, hPs] at this
  set f : X → Matrix X X ℂ := fun p => P * D p * P with hf
  have fs : ∀ p, (f p)ᴴ = f p := fun p => by
    simp only [hf, conjTranspose_mul, hPs, Ds, Matrix.mul_assoc]
  set k := rep W P with hk
  -- the operator of the pair inside the shell
  have in1 : P * partner h W P μ * P = (μ : ℂ) • P + (1 / 2 : ℂ) • (P * k * P) := by
    have e : partner h W P μ = fock h W P + k + penalty h W P μ := by rw [partner, fock, ← hk]; abel
    rw [e, penalty, ← hk]
    set F := fock h W P
    have a1 : P * F * P = F * P := by rw [← hF, Matrix.mul_assoc, hP]
    have a2 : P * (F * P) * P = F * P := by rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, hP]
    have a3 : P * (P * k * P) * P = P * k * P := by
      rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hP, Matrix.mul_assoc (P * k), hP]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, a1, a2, a3, hP]
    have h2 : P * k * P = (1 / 2 : ℂ) • (P * k * P) + (1 / 2 : ℂ) • (P * k * P) := by rw [← add_smul]; norm_num
    nth_rewrite 1 [h2]; abel
  have t1 : trace (sᴴ * (partner h W P μ * s)) = (μ : ℂ) * trace (sᴴ * s) + (1 / 2 : ℂ) * trace (sᴴ * (k * s)) := by
    have : sᴴ * (partner h W P μ * s) = sᴴ * (P * partner h W P μ * P) * s := by
      have a : sᴴ * (partner h W P μ * s) = sᴴ * P * (partner h W P μ * (P * s)) := by rw [h1', h1]
      rw [a]; simp only [Matrix.mul_assoc]
    rw [this, in1, Matrix.mul_add, Matrix.add_mul, trace_add, mul_smul_comm, smul_mul_assoc, trace_smul, mul_smul_comm, smul_mul_assoc,
      trace_smul, h1', smul_eq_mul, smul_eq_mul]
    congr 2
    rw [← Matrix.mul_assoc sᴴ, ← Matrix.mul_assoc sᴴ, h1', Matrix.mul_assoc (sᴴ * k), h1, Matrix.mul_assoc]
  have t2 : trace (sᴴ * (s * partner h W P μ)) = (μ : ℂ) * trace (sᴴ * s) + (1 / 2 : ℂ) * trace (sᴴ * (s * k)) := by
    have : trace (sᴴ * (s * partner h W P μ)) = trace (sᴴ * (s * (P * partner h W P μ * P))) := by
      have a : trace (sᴴ * (s * partner h W P μ)) = trace (P * sᴴ * (s * P * partner h W P μ)) := by rw [h2', h2]
      rw [a, Matrix.mul_assoc P, trace_mul_comm P]; simp only [Matrix.mul_assoc]
    rw [this, in1, Matrix.mul_add, Matrix.mul_add, trace_add, mul_smul_comm, mul_smul_comm, trace_smul, mul_smul_comm, mul_smul_comm,
      trace_smul, h2, smul_eq_mul, smul_eq_mul]
    congr 2
    have : trace (sᴴ * (s * (P * k * P))) = trace (P * sᴴ * (s * P * k)) := by
      rw [show P * sᴴ * (s * P * k) = P * (sᴴ * (s * P * k)) from Matrix.mul_assoc _ _ _, trace_mul_comm P]
      simp only [Matrix.mul_assoc]
    rw [this, h2', h2]
  -- the three terms as sums over the factors of the repulsion
  have u1 : trace (sᴴ * (k * s)) = ∑ p, trace ((f p * s)ᴴ * (f p * s)) := by
    rw [hk, rw', Finset.sum_mul, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_mul, fs]
    have : sᴴ * f p * (f p * s) = sᴴ * P * D p * (P * P) * D p * (P * s) := by simp only [hf, Matrix.mul_assoc]
    rw [this, h1', hP, h1]; simp only [Matrix.mul_assoc]
  have u2 : trace (sᴴ * (s * k)) = ∑ p, trace ((s * f p)ᴴ * (s * f p)) := by
    rw [hk, rw', Finset.mul_sum, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_mul, fs]
    have a : trace (f p * sᴴ * (s * f p)) = trace (sᴴ * (s * (f p * f p))) := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    have b : trace (sᴴ * (s * (f p * f p))) = trace (P * sᴴ * (s * P * (D p * (P * P) * D p))) := by
      rw [Matrix.mul_assoc P, trace_mul_comm P]; simp only [hf, Matrix.mul_assoc]
    rw [a, b, h2', h2, hP]; 
  have u3 : trace (sᴴ * rep W s) = ∑ p, trace ((f p * s)ᴴ * (s * f p)) := by
    rw [rw', Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [conjTranspose_mul, fs]
    have b : trace (sᴴ * f p * (s * f p)) = trace (P * (sᴴ * P) * D p * (P * s * P) * D p) := by
      rw [show P * (sᴴ * P) * D p * (P * s * P) * D p = P * (sᴴ * P * D p * (P * s * P) * D p) by simp only [Matrix.mul_assoc],
        trace_mul_comm P]
      simp only [hf, Matrix.mul_assoc]
    rw [b, h1', h2', h1, h2]; simp only [Matrix.mul_assoc]
  have sq : ∀ p, 0 ≤ (trace ((f p * s)ᴴ * (f p * s))).re + (trace ((s * f p)ᴴ * (s * f p))).re - 2 * (trace ((f p * s)ᴴ * (s * f p))).re := fun p => by
    have z := tr_star_mul (f p * s - s * f p)
    have c : (trace ((s * f p)ᴴ * (f p * s))).re = (trace ((f p * s)ᴴ * (s * f p))).re := by
      have := trace_conjTranspose ((f p * s)ᴴ * (s * f p))
      rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
      rw [this]; simp
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub] at z
    simp only [Complex.sub_re] at z; rw [c] at z; linarith
  have tot := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => sq p
  rw [pair, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, t1, t2, u1, u2, u3]
  have half : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := fun z => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, half, Complex.re_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  linarith

/-- the energy of the pair is a symmetric bilinear form -/
lemma pair_symm (g : Matrix X X ℂ) {W : Matrix X X ℝ} (hW : Wᵀ = W) (a b : Matrix X X ℂ) :
    trace (a * pair g W b) = trace (b * pair g W a) := by
  have e1 : trace (a * (g * b)) = trace (b * (a * g)) := by rw [← Matrix.mul_assoc, trace_mul_comm]
  have e2 : trace (a * (b * g)) = trace (b * (g * a)) := by
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e3 : trace (a * rep W b) = trace (b * rep W a) := by
    simp only [trace, diag, mul_apply, rep, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [show W x y = W y x from congrFun (congrFun hW y) x]; ring
  rw [pair, pair, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, trace_sub, trace_sub, trace_add, trace_add, e1, e2, e3]
  ring

lemma pair_line (g : Matrix X X ℂ) (W : Matrix X X ℝ) (a : ℂ) (P φ : Matrix X X ℂ) :
    pair g W (a • P + φ) = a • pair g W P + pair g W φ := by
  have : rep W (a • P + φ) = a • rep W P + rep W φ := by
    ext x y; simp [rep]; ring
  rw [pair, pair, pair, this, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]; module

/-- **What Müller's expression can gain beyond Hartree and Fock.** Let the filled shell `P` commute with its Hartree–Fock operator and let the
penalty be positive. Let `K = Q k Q` be the exchange operator between empty levels, and let `-τ` be a floor for
`⟨φ, (T - 2 μ) φ⟩ - 2 ⟨φ, K⟩` over all pair states `φ` orthogonal to `P`: this is the second-order energy of the pair. Then for every
admissible matrix, with any number of electrons, Müller's expression is at least the Hartree–Fock energy, plus `μ` for every electron more
than in the shell, minus `τ / 2`. One operator `K` for all electrons: every electron has one partner. -/
theorem mueller_correlation {h : Matrix X X ℂ} {W : Matrix X X ℝ} (hW : W.PosSemidef) {P s : Matrix X X ℂ} (hPs : Pᴴ = P) (hP : P * P = P)
    (hF : fock h W P * P = P * fock h W P) {μ τ : ℝ} (hB : (penalty h W P μ).PosSemidef)
    (second : ∀ φ : Matrix X X ℂ, trace (P * φ) = 0 →
      2 * μ * (trace (φᴴ * φ)).re + 2 * (trace (φᴴ * ((1 - P) * rep W P * (1 - P)))).re - τ
        ≤ (trace (φᴴ * pair (partner h W P μ) W φ)).re)
    (hs : sᴴ = s) (h1 : (1 - s * s).PosSemidef) :
    mueller h W P + μ * ((trace (s * s)).re - (trace P).re) - τ / 2 ≤ mueller h W s := by
  have hWs : Wᵀ = W := by have := hW.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  set K := (1 - P) * rep W P * (1 - P) with hK
  have pP : P.PosSemidef := by have := posSemidef_conjTranspose_mul_self P; rwa [hPs, hP] at this
  have nP : 0 ≤ (trace P).re := (Complex.le_def.1 pP.trace_nonneg).1
  have rP : trace P = ((trace P).re : ℂ) := tr_real hPs
  have rPs : trace (P * s) = ((trace (P * s)).re : ℂ) := by
    have := trace_conjTranspose (P * s)
    rw [conjTranspose_mul, hs, hPs, trace_mul_comm] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  -- the part of the state along the shell
  obtain ⟨a, ha, ha1⟩ : ∃ a : ℝ, trace (P * (s - (a : ℂ) • P)) = 0 ∧ a ^ 2 ≤ 1 := by
    rcases eq_or_lt_of_le nP with h0 | h0
    · have z : P = 0 := pP.trace_eq_zero_iff.1 (by rw [rP, ← h0]; simp)
      exact ⟨0, by simp [z], by norm_num⟩
    · refine ⟨(trace (P * s)).re / (trace P).re, ?_, ?_⟩
      · rw [Matrix.mul_sub, mul_smul_comm, hP, trace_sub, trace_smul, smul_eq_mul, Complex.ofReal_div, ← rPs, ← rP]
        have : trace P ≠ 0 := fun z => by rw [z] at h0; simp at h0
        field_simp; ring
      · set a := (trace (P * s)).re / (trace P).re with had
        have e : a * (trace P).re = (trace (P * s)).re := by rw [had]; field_simp
        have z := tr_star_mul (P * s - (a : ℂ) • P)
        have b := tr_psd_mul pP h1
        rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at b
        have e1 : trace (s * P * (P * s)) = trace (P * (s * s)) := by
          rw [show s * P * (P * s) = s * (P * P * s) by simp only [Matrix.mul_assoc], hP, trace_mul_comm, Matrix.mul_assoc]
        have e2 : trace (s * P * P) = trace (P * s) := by rw [Matrix.mul_assoc, hP, trace_mul_comm]
        have e3 : trace (P * (P * s)) = trace (P * s) := by rw [← Matrix.mul_assoc, hP]
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hs, hPs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at z
        simp only [smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul, e1, e2, e3, hP, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal,
          Complex.sub_re, Complex.re_ofReal_mul] at z
        have : a ^ 2 * (trace P).re ≤ 1 * (trace P).re := by
          rw [show a ^ 2 * (trace P).re = a * (a * (trace P).re) by ring]; rw [← e] at z; linarith
        exact le_of_mul_le_mul_right this h0
  set φ := s - (a : ℂ) • P with hφ
  have sφ : s = (a : ℂ) • P + φ := by rw [hφ]; abel
  have φs : φᴴ = φ := by rw [hφ, conjTranspose_sub, conjTranspose_smul, hs, hPs]; simp
  have ha' : trace (φ * P) = 0 := by rw [trace_mul_comm]; exact ha
  have KP : P * K = 0 := by
    have : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
    rw [hK, Matrix.mul_assoc (1 - P), ← Matrix.mul_assoc P, this, Matrix.zero_mul]
  have kP := shell hP hF μ
  rw [← hK] at kP
  have f1 : trace (P * pair (partner h W P μ) W P) = (2 * μ : ℂ) * trace P := by
    rw [kP, Matrix.mul_sub, mul_smul_comm, hP, KP, sub_zero, trace_smul, smul_eq_mul]
  have f2 : trace (φ * pair (partner h W P μ) W P) = - trace (φ * K) := by
    rw [kP, Matrix.mul_sub, mul_smul_comm, trace_sub, trace_smul, ha', smul_zero, zero_sub]
  have f3 := pair_symm (partner h W P μ) hWs P φ
  -- energy of the pair and norm in the two parts
  have E : (trace (sᴴ * pair (partner h W P μ) W s)).re = a ^ 2 * (2 * μ * (trace P).re) - 2 * a * (trace (φ * K)).re
      + (trace (φ * pair (partner h W P μ) W φ)).re := by
    have : trace (sᴴ * pair (partner h W P μ) W s) = (a : ℂ) * a * ((2 * μ : ℂ) * trace P) - 2 * a * trace (φ * K)
        + trace (φ * pair (partner h W P μ) W φ) := by
      have q : trace (sᴴ * pair (partner h W P μ) W s)
          = trace (((a : ℂ) • P + φ) * pair (partner h W P μ) W ((a : ℂ) • P + φ)) := by rw [← sφ, hs]
      rw [q, pair_line, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, f1, f3, f2]; ring
    rw [this, rP]
    have c1 : (a : ℂ) * a * ((2 * μ : ℂ) * ((trace P).re : ℂ)) = ((a ^ 2 * (2 * μ * (trace P).re) : ℝ) : ℂ) := by push_cast; ring
    have c2 : (2 * a : ℂ) * trace (φ * K) = ((2 * a : ℝ) : ℂ) * trace (φ * K) := by push_cast; ring
    rw [c1, c2, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]; rfl
  have Nn : (trace (s * s)).re = a ^ 2 * (trace P).re + (trace (φ * φ)).re := by
    have : trace (s * s) = (a : ℂ) * a * trace P + trace (φ * φ) := by
      have q : trace (s * s) = trace (((a : ℂ) • P + φ) * ((a : ℂ) • P + φ)) := by rw [← sφ]
      rw [q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, hP, ha, ha']; ring
    rw [this, rP, show (a : ℂ) * a * ((trace P).re : ℂ) = ((a ^ 2 * (trace P).re : ℝ) : ℂ) by push_cast; ring, Complex.add_re,
      Complex.ofReal_re]; rfl
  -- the second-order energy, scaled to the part of the state along the shell
  have scaled : ∀ x : ℝ, 2 * μ * (x ^ 2 * (trace (φ * φ)).re) + 2 * (x * (trace (φ * K)).re) - τ
      ≤ x ^ 2 * (trace (φ * pair (partner h W P μ) W φ)).re := fun x => by
    have g := second ((x : ℂ) • φ) (by rw [mul_smul_comm, trace_smul, ha, smul_zero])
    have l : pair (partner h W P μ) W ((x : ℂ) • φ) = (x : ℂ) • pair (partner h W P μ) W φ := by
      have := pair_line (partner h W P μ) W (x : ℂ) φ 0
      have z : pair (partner h W P μ) W 0 = 0 := by ext i j; simp [pair, rep]
      rwa [z, add_zero, add_zero] at this
    rw [l, conjTranspose_smul, φs] at g
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at g
    nlinarith
  have key : 2 * μ * (trace (φ * φ)).re + 2 * a * (trace (φ * K)).re - τ ≤ (trace (φ * pair (partner h W P μ) W φ)).re := by
    have p := scaled 1
    have m := scaled (-1)
    have τ0 : 0 ≤ τ := by have := scaled 0; norm_num at this; linarith
    rcases abs_le.1 ((sq_le_one_iff_abs_le_one a).1 ha1) with ⟨l1, l2⟩
    norm_num at p m
    nlinarith
  have M := mueller_ge_pair h hW (dens P) hB hs h1
  have S := shell_constant (h := h) hWs hPs hP μ
  rw [show h + pot W (dens P) + penalty h W P μ = partner h W P μ from rfl, E] at M
  rw [Nn]
  linarith

/-- The same with a gap: if every pair state orthogonal to `P` lies at least `c > 0` above the level `2 μ`, the gain is at most
`‖Q k Q‖² / (2 c)`. -/
theorem mueller_correlation_gap {h : Matrix X X ℂ} {W : Matrix X X ℝ} (hW : W.PosSemidef) {P s : Matrix X X ℂ} (hPs : Pᴴ = P)
    (hP : P * P = P) (hF : fock h W P * P = P * fock h W P) {μ c : ℝ} (hc : 0 < c) (hB : (penalty h W P μ).PosSemidef)
    (gap : ∀ φ : Matrix X X ℂ, trace (P * φ) = 0 →
      (2 * μ + c) * (trace (φᴴ * φ)).re ≤ (trace (φᴴ * pair (partner h W P μ) W φ)).re)
    (hs : sᴴ = s) (h1 : (1 - s * s).PosSemidef) :
    mueller h W P + μ * ((trace (s * s)).re - (trace P).re)
      - (trace (((1 - P) * rep W P * (1 - P))ᴴ * ((1 - P) * rep W P * (1 - P)))).re / c / 2 ≤ mueller h W s := by
  refine mueller_correlation hW hPs hP hF hB (fun φ ha => ?_) hs h1
  set K := (1 - P) * rep W P * (1 - P)
  have g := gap φ ha
  have sq := tr_star_mul ((c : ℂ) • φ - K)
  have Ks : (trace (Kᴴ * φ)).re = (trace (φᴴ * K)).re := by
    have := trace_conjTranspose (φᴴ * K)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [this]; simp
  rw [conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at sq
  simp only [smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, Complex.sub_re,
    Complex.re_ofReal_mul, Ks] at sq
  have : 2 * (trace (φᴴ * K)).re - c * (trace (φᴴ * φ)).re ≤ (trace (Kᴴ * K)).re / c := by rw [le_div_iff₀ hc]; nlinarith
  linarith
end VIF.Partner
