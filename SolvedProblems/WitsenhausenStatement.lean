module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
The definitions of `Challenge.lean` for the proofs. The text of the definitions must stay
identical to that file. Comparator checks this. `WitsenhausenOptima` proves that they agree
with the definitions used in the other modules.
-/

@[expose] public section
noncomputable section
namespace WitsenhausenProblem
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### The two-control problem -/

/-- The standard Gaussian law. -/
abbrev normal := gaussianReal 0 1

/-- A control is a Borel function of its observation. -/
abbrev Policy := {f : ℝ → ℝ // Measurable f}

/-- The law `N(0, σ²)` of the initial state. -/
def prior (σ : ℝ) := gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))

/-- The expected cost of two controls. It may be infinite. -/
def objective (lam σ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal lam * (∫⁻ x, ENNReal.ofReal ((u₁ x)^2) ∂prior σ) +
    ∫⁻ x, ∫⁻ n, ENNReal.ofReal ((x + u₁ x + u₂ (x + u₁ x + n))^2) ∂normal ∂prior σ

/-- The infimum of the cost over all pairs of Borel controls. -/
def optimum (lam σ : ℝ) : ℝ≥0∞ :=
  ⨅ u₁ : Policy, ⨅ u₂ : Policy, objective lam σ u₁.val u₂.val

/-! ### From thresholds to controls -/

/-- The nondecreasing map with values in `[-R, R]` encoded by a threshold `a` on `[-R, R]`. -/
def encode (R : ℝ) (a : ℝ → ℝ) (s : ℝ) := -R + volume.real ({t | a t < s} ∩ Icc (-R) R)

/-- The nondecreasing map whose inverse is `b`: the last `t` with `b t ≤ s`. -/
def inverse (b : ℝ → ℝ) (s : ℝ) := sSup {t | b t ≤ s}

/-- The conditional mean of the state `f s` given that `f s + n = z`, where `s` and `n` are
independent standard Gaussian variables. The denominator is always positive. -/
def posteriorMean (f : ℝ → ℝ) (z : ℝ) :=
  (∫ s, f s * Real.exp (-((z - f s)^2 / 2)) ∂normal) /
    ∫ s, Real.exp (-((z - f s)^2 / 2)) ∂normal

/-! ### Parameters of level `n` -/

/-- The integer `B ≥ 2` bounds both parameters and their inverses. Every pair of positive
parameters has such a bound, see `construction_exists`. -/
structure ParameterBound (lam σ : ℝ) (B : ℕ) : Prop where
  two_le : 2 ≤ B
  lam_lower : (B:ℝ)⁻¹ ≤ lam
  lam_upper : lam ≤ B
  sigma_lower : (B:ℝ)⁻¹ ≤ σ
  sigma_upper : σ ≤ B

/-- The height `h` of the level. -/
def height (B n : ℕ) : ℕ := n + 1 + B + 10
/-- The precision `τ = 2^(-h²)`. -/
def tau (B n : ℕ) : ℝ := (1/2)^(height B n ^ 2)
/-- The window radius `R = 32 B² h`, which tends to infinity with the level. -/
def radius (B n : ℕ) : ℕ := 32*B^2*height B n
/-- The window `[-R, R]` of states. -/
def window (B n : ℕ) : Set ℝ := Icc (-(radius B n : ℝ)) (radius B n)
/-- The radius `Z = R + 16 h` of the window of observations. -/
def observationRadius (B n : ℕ) : ℕ := radius B n + 16*height B n
/-- The bound `512 B⁴ R` for the values of a threshold. -/
def valueBound (B n : ℕ) : ℝ := 16*(32*(B:ℝ)^4)*radius B n
/-- A bound for every argument at which the truncated exponential series is used. -/
def width (B n : ℕ) : ℕ :=
  16*(32*B^4)*radius B n + (2*radius B n + 16*height B n) + 2

/-! ### The finite set of admissible thresholds -/

/-- `x` is an integer multiple of `δ`. -/
def OnGrid (δ x : ℝ) : Prop := ∃ m : ℤ, x = δ*m

/-- `Word P δ η K i k x y A` says that `A` is made on `[x, y]` of `k` pieces of positive
length with endpoints on the grid `δ ℤ`. Each piece is `P` or a grid constant of modulus at
most `K`, plus the small slope `η (t + 4 j)` where `j` is the number of the piece. The pieces
are numbered from `i + 1` on the left, and a cut belongs to the piece on its right. -/
inductive Word (P : ℝ → ℝ) (δ η K : ℝ) : ℕ → ℕ → ℝ → ℝ → (ℝ → ℝ) → Prop where
  | piece {x y Q} (i : ℕ) (hx : OnGrid δ x) (hy : OnGrid δ y) (hxy : x < y)
      (hQ : Q = P ∨ ∃ c, OnGrid δ c ∧ |c| ≤ K ∧ Q = fun _ => c) :
      Word P δ η K i 1 x y (fun t => Q t + η*(t + 4*(i+1 : ℕ)))
  | join {i k l x y z A C}
      (left : Word P δ η K i k x y A) (right : Word P δ η K (i+k) l y z C) :
      Word P δ η K i (k+l) x z (fun t => if t < y then A t else C t)

/-- The admissible thresholds of level `n`. In the variable `t / R` they are words of at most
`256 R²` pieces built from one polynomial of degree at most `128 R²`. The polynomial has
coefficients of modulus at most `2^(64 R²)` on the grid with spacing `τ^256`. A threshold must
be nondecreasing and pass a size and a growth test. No cost and no optimal control enters this
definition. -/
def Admissible (B n : ℕ) (a : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, OnGrid (tau B n ^ 256) (c j) ∧ |c j| ≤ 2^(64*radius B n^2)) ∧
    ∃ k ≤ 256*radius B n^2, ∃ p : ℝ → ℝ,
      Word (fun x => ∑ j ∈ Finset.range (128*radius B n^2 + 1), c j * x^j)
        (tau B n ^ 256) (tau B n ^ 64) (valueBound B n) 0 k (-1) 1 p ∧
      a = (fun t => p (t / radius B n)) ∧ MonotoneOn a (window B n) ∧
      ∀ t ∈ window B n, |a t| ≤ valueBound B n ∧
        t^2/(2*B) - 32*(B:ℝ)^4 - |t| ≤ t * a t

/-- A numbered finite list, at every level, of exactly the admissible thresholds. The order is
arbitrary and repetitions are allowed. The order decides which path is first at a tie. -/
structure Catalogue (B : ℕ) where
  entries : ℕ → Finset ℕ
  threshold : ℕ → ℕ → ℝ → ℝ
  complete : ∀ n a, Admissible B n a ↔ ∃ i ∈ entries n, threshold n i = a

/-! ### The score of a threshold

If `S` is standard Gaussian and `Y = encode R a S`, then `E[u Y]` equals
`u (-R) + ∫ u' t (1 - Φ (a t)) dt` over the window, and `E[S Y]` equals the integral of the
Gaussian density at `a t`. The score replaces the density and `Φ` by polynomials in these
identities. It estimates the cost of `encode R a` with its best estimator. -/

/-- The first `100 W² + 1` terms of the series of `exp (-x² / 2)`. -/
def kernelSeries (W : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (100*W^2 + 1), (-x^2/2)^j/(j.factorial:ℝ)

/-- The polynomial approximation of the Gaussian distribution function `Φ`. The number `c`
approximates the density constant `(2π)^(-1/2)`. -/
def cdfSeries (W : ℕ) (c x : ℝ) : ℝ := 1/2 + ∫ t in (0:ℝ)..x, c*kernelSeries W t

/-- The approximation of the mean of `u` at the encoded state. -/
def moment (B n : ℕ) (c : ℝ) (a u : ℝ → ℝ) : ℝ :=
  u (-(radius B n : ℝ)) + ∫ t in window B n, deriv u t * (1 - cdfSeries (width B n) c (a t))

/-- The approximation of the denominator of the posterior mean, a polynomial in `z`. -/
def denominator (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) : ℝ :=
  moment B n c a (fun t => kernelSeries (width B n) (z-t))

/-- The approximation of the numerator of the posterior mean, a polynomial in `z`. -/
def numerator (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) : ℝ :=
  moment B n c a (fun t => t*kernelSeries (width B n) (z-t))

/-- The observation window is divided into cells of length `1 / (10 (Z + R))`. This is the
left endpoint of the cell that contains `z`. -/
def cellStart (B n : ℕ) (z : ℝ) : ℝ :=
  let Z : ℝ := observationRadius B n
  let d : ℝ := 1/(10*(Z + radius B n))
  min (-Z + d*⌊(z+Z)/d⌋) (Z-d)

/-- The approximation of `numerator² / denominator` by a finite geometric sum around the value
of the denominator at the left endpoint of the cell. It is a polynomial on each cell. -/
def quotient (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) : ℝ :=
  let d := denominator B n c a (cellStart B n z)
  numerator B n c a z ^ 2 / d *
    ∑ j ∈ Finset.range (32*height B n^2 + 1), (1 - denominator B n c a z / d)^j

/-- Rational approximations, at every level, of `λ`, `σ` and the density constant
`(2π)^(-1/2)`. If `λ` and `σ` are rational they may be used exactly. -/
structure Inputs (lam σ : ℝ) (B : ℕ) where
  l : ℕ → ℚ
  s : ℕ → ℚ
  c : ℕ → ℚ
  lam_error : ∀ n, |(l n:ℝ) - lam| ≤ tau B n ^ 32
  sigma_error : ∀ n, |(s n:ℝ) - σ| ≤ tau B n ^ 32
  constant_error : ∀ n, |(c n:ℝ) - (Real.sqrt (2*Real.pi))⁻¹| ≤ (1/2)^(100*width B n^2)

/-- The score of a threshold at level `n`. It combines the approximations of the second moment
of the state, its mean product with the input, and the integral of the quotient. -/
def score {lam σ : ℝ} {B : ℕ} (r : Inputs lam σ B) (n : ℕ) (a : ℝ → ℝ) : ℝ :=
  (1 + r.l n) * moment B n (r.c n) a (fun t => t^2)
    - 2 * r.l n * r.s n * (∫ t in window B n, r.c n * kernelSeries (width B n) (a t))
    + r.l n * r.s n ^ 2
    - r.c n * ∫ z in Icc (-(observationRadius B n : ℝ)) (observationRadius B n),
        quotient B n (r.c n) a z

/-- The estimator used with a single threshold: a quotient of two polynomials on the window of
observations and zero outside. -/
def estimator (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) : ℝ :=
  if |z| ≤ observationRadius B n then numerator B n c a z / denominator B n c a z else 0

/-! ### Paths of nearly optimal thresholds -/

/-- Entry `i` of the list at level `n` has a score within `τ^12` of the minimum. -/
def Retained {lam σ : ℝ} {B : ℕ} (r : Inputs lam σ B) (d : Catalogue B) (n i : ℕ) : Prop :=
  i ∈ d.entries n ∧
    ∀ j ∈ d.entries n, score r n (d.threshold n i) ≤ score r n (d.threshold n j) + tau B n ^ 12

/-- Entries of levels `n` and `n + 1` differ by at most `τ^48` on the window of level `n`. -/
def Linked {B : ℕ} (d : Catalogue B) (n i j : ℕ) : Prop :=
  ∀ t ∈ window B n, |d.threshold n i t - d.threshold (n+1) j t| ≤ tau B n ^ 48

/-- The list `p` contains one retained entry for each level `0, ..., n`, and consecutive
entries are linked. -/
def IsPath {lam σ : ℝ} {B : ℕ} (r : Inputs lam σ B) (d : Catalogue B) (n : ℕ)
    (p : List ℕ) : Prop :=
  p.length = n+1 ∧ (∀ j ≤ n, Retained r d j (p.getD j 0)) ∧
    ∀ j < n, Linked d j (p.getD j 0) (p.getD (j+1) 0)

/-- The path `p` through level `n` is lexicographically first among all such paths. -/
def IsFirstPath {lam σ : ℝ} {B : ℕ} (r : Inputs lam σ B) (d : Catalogue B) (n : ℕ)
    (p : List ℕ) : Prop :=
  IsPath r d n p ∧ ∀ q, IsPath r d n q → p = q ∨ List.Lex (· < ·) p q

/-- An infinite sequence of linked retained entries, one for each level. -/
def IsInfinitePath {lam σ : ℝ} {B : ℕ} (r : Inputs lam σ B) (d : Catalogue B)
    (x : ℕ → ℕ) : Prop :=
  (∀ n, Retained r d n (x n)) ∧ ∀ n, Linked d n (x n) (x (n+1))

/-- The thresholds `a n` converge to `b` uniformly on compact sets. The limit is nondecreasing
and unbounded in both directions, so the supremum in `inverse b` is over a nonempty set that is
bounded above. -/
def IsThresholdLimit (a : ℕ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  TendstoLocallyUniformly a b atTop ∧ Monotone b ∧
    Tendsto b atBot atBot ∧ Tendsto b atTop atTop

end WitsenhausenProblem
