module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Sequences
@[expose] public section
noncomputable section
namespace Coupon
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
end Coupon
namespace Coupon.Impact
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def corrections (y : R) (b : Nat) : List Nat → R
  | [] => 0
  | a :: xs => (-y)^a * cycle y (b-a) * coverProduct y xs + corrections y (a+b) xs
end Coupon.Impact
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) := heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat := (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop := ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
def sameSupport [DecidableEq α] (w v : List α) : Bool := w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool := clauses.all fun C => C.any fun a => w.contains a
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
def scaledTerm (L N z i : Nat) : Nat := falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat := falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
def extend (A : List α) : List (Option α) := none :: A.map some
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool := (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool := decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
end Coupon.Deletion
namespace Coupon.LogSwitch
open Real Finset
def F (u v : ℝ) (G : List ℕ) : ℝ := (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
variable {u v x : ℝ}
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ := (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ := (univ.image fun s => a s i).max' (univ_nonempty.image _)
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ := copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ := if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ := ((words n).map (weight y b c)).sum
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ := if cyclic w then y^(w.count false) else 0
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) := ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
end Coupon.LogSwitch
namespace Coupon.SaddleReal
open Set Real
structure Data where
  m : ℕ
  r : ℕ
  a : ℕ → ℝ
  mpos : 0 < m
  a0 : 0 < a 0
  an : ∀ i ≤ r, 0 ≤ a i
noncomputable def mom (P : Data) (j : ℕ) (y : ℝ) := ∑ i ∈ Finset.range (P.r+1), (i:ℝ)^j * P.a i * y^i
noncomputable def degreeMean (P : Data) (y : ℝ) := (P.m:ℝ) + mom P 1 y / mom P 0 y
noncomputable def packet (t : ℝ) := t * exp t / (exp t - 1)
noncomputable def mean (P : Data) (t : ℝ) := packet t * degreeMean P (exp t - 1)
noncomputable def Q (P : Data) (y : ℝ) := y^P.m * mom P 0 y
noncomputable def psi (P : Data) (z : ℝ) := log (Q P (exp (exp z) - 1))
variable (P : Data) {y t : ℝ}
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
variable (P : Data)
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
def remTerm (t : ℝ) := t+2*√(exp t-1)
end Coupon.SaddleFamily
namespace Coupon.WordSeries
open Finset Real
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop := ∀ d, W d = ((List.range (r+1)).map (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) := ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
def atom (p : ℝ) (A M : List ℕ) : ℝ := (A.map fun i => if i ∈ M then 1-p else p).prod
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) := (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) := (L.filter fun M => decide (M.length = j)).length
end Coupon.WordSeries
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ := if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
def mass (t : ℝ) (d : ℕ) := ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
def coefficient (d : ℕ) : ℝ := ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) * (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) := (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) := ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
def totalMass (t : ℝ) (k d : ℕ) := ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) := mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
def window (d : ℕ) := (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
end Coupon.TailWindow
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
variable {α : Type} [DecidableEq α]
end Coupon.TailCounts
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
def Local (f g : Nat → Int) := ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
def step (b : Nat → Int) (i : Nat) : Int := (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int := if i < d then output b i else row b d (i-d)
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int := (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
end Coupon
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat := count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat := count (subsets A) (fun S => S.length = k ∧ ok (seen S))
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop := ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop := ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat := count (subsets A) (fun M => M.length = j ∧ matching a b M)
end Coupon.Words
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
variable {α : Type}
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
def singletons (A : List ℕ) := A.map fun i => [i]
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
end Coupon.TailOnto
namespace Coupon.ExactInterpolation
open Real Complex
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ := iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ := 1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t * Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ := deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ := psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
end Coupon.ExactInterpolation
namespace Coupon.SeriesCoefficient
open ExactInterpolation
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
end Coupon.SeriesCoefficient
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
def egf (W : ℕ → ℝ) (t v : ℝ) := HasSum (fun d : ℕ => W d * t^d / d.factorial) v
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
def kernel (g : List ℕ) (j r d : ℕ) := (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
end Coupon.TailKernel
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys
def times (p : List Nat) : List Nat → List Nat
  | [] => []
  | x::xs => plus (p.map (· * x)) (0 :: times p xs)
def ring : Nat → List Nat
  | 0 => [2]
  | 1 => [1]
  | n+2 => plus (ring (n+1)) (0 :: ring n)
def matching : List Nat → List Nat
  | [] => [1]
  | n::ns => times (ring n) (matching ns)
def sign (a b : Nat) : Int := if a < b then -1 else if b < a then 1 else 0
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) := draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int := (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
def pattern (i : Nat) (x : Int) := (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧ (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def count (l r : Bool) (n k : Nat) : Nat := (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat := (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) := (words n).filter fun w => cyclic w && (w.count true == k)
def path (n k : Nat) := count false false n k
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
end Coupon.CycleCount
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
def block (P Q : List (List Bool)) := P.flatMap (fun u => Q.map (u ++ ·))
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
def supports (g : List Nat) : List Nat := List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by sorry
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
noncomputable def successes (g : List Nat) (d : Nat) : Nat := Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop := left g v = x ∨ right g v = x
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int := m * b i - (if i = 83 then 1 else 0)
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat := Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int := (successes g d : Int) - successes h d
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
def reversedDiff (g h : List Nat) (i : Nat) : Int := ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
noncomputable def cross (g h : List Nat) (d : Nat) : Int := ((successes g d * denominator h d : Nat) : Int) - ((successes h d * denominator g d : Nat) : Int)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop := atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
end Coupon.GraphVariation
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
end Coupon.WordBridgeTest
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
def clauses (g : List ℕ) := (List.finRange g.sum).map fun v => [left g v, right g v]
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
end Coupon.TailWords
namespace Coupon.SmallProbability
open Real LogSwitch Unions
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
def probability (g : List ℕ) (d : ℕ) := (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) := iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
end Coupon.ProbabilityBridge
namespace Coupon.DrawBridge
open Unions TailWords TailKernel Real
def factor (a b : ℕ) : ℝ := (-1:ℝ)^a * (if a=b then 2 else 1)
def counts (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * (successes (blocks (shared ++ xs) a (b-a)) d : ℝ) +
    counts shared d (a+b) xs
def term (n : ℕ) (g : List ℕ) (a b d : ℕ) : ℝ := (1 - (a:ℝ)/n)^d * ProbabilityBridge.probability (blocks g a (b-a)) d
def comparison (n : ℕ) (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * term n (shared ++ xs) a b d + comparison n shared d (a+b) xs
def multiplicity (k b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => (if a=k then (if a=b then 2 else 1) else 0) + multiplicity k (a+b) xs
end Coupon.DrawBridge
namespace Coupon.Hit
open Coupon.Words
def allHit (G : List (List Nat)) (P : Nat → Prop) : Prop := ∀ g ∈ G, ∃ y ∈ g, P y
def oneHit (N l d : Nat) := N^d - (N-l)^d
def chunks (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | 1 => []
  | n+2 => [start,start+1] :: chunks (start+2) n
def selected (start : Nat) : List Nat → List (List Nat)
  | [] => []
  | n::g => chunks start n ++ selected (start+n) g
def residual (g : List Nat) (a r : Nat) := List.replicate a 1 ++ if r = 0 then g else r :: g
end Coupon.Hit
section
open Filter Set Topology
namespace Coupon.MaxProfile
noncomputable def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j : ℝ) / 2) * Real.exp (-x)
noncomputable def s (r : ℕ) : ℝ := (r : ℝ) + 2
noncomputable def u (r : ℕ) : ℝ := (3 * s r + Real.sqrt (s r * (s r + 16))) / 4
noncomputable def profile (r : ℕ) (x : ℝ) : ℝ := q r x * (x / s r - 1)
noncomputable def L (r : ℕ) : ℝ := profile r (u r)
variable {j r : ℕ} {x : ℝ}
variable {α : Type*} {l : Filter α} {v t : α → ℝ}
end Coupon.MaxProfile
end
namespace Coupon.Occupancy
open Finset Real MixtureMoments
variable {n : ℕ}
def occ (w : List (Fin n)) (i : Fin n) := w.count i
def total (c : Fin n → ℕ) := ∑ i, c i
def fac (c : Fin n → ℕ) := ∏ i, (c i).factorial
def drop (c : Fin n → ℕ) (i j : Fin n) := if j=i then c i-1 else c j
def sample (n d : ℕ) := Deletion.words (List.finRange n) d
def num (c : Fin n → ℕ) (d : ℕ) := (sample n d).countP (fun w => decide (occ w = c))
theorem to_words (n d : ℕ) : (sample n d).map (List.map Fin.val) = Words.words (List.range n) d := by sorry
theorem cardinal (n d : ℕ) : (sample n d).length = n^d := by sorry
theorem total_occ (w : List (Fin n)) : total (occ w) = w.length := by sorry
theorem uncons (c : Fin n → ℕ) (i : Fin n) (w : List (Fin n)) : occ (i::w) = c ↔ 0 < c i ∧ occ w = drop c i := by sorry
theorem total_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) : total (drop c i)+1 = total c := by sorry
theorem fac_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) : fac c = fac (drop c i) * c i := by sorry
theorem step (c : Fin n → ℕ) (d : ℕ) : num c (d+1) = ∑ i, if 0 < c i then num (drop c i) d else 0 := by sorry
theorem multinomial (c : Fin n → ℕ) (d : ℕ) (hc : total c = d) : num c d * fac c = d.factorial := by sorry
def joint (t : ℝ) (c : Fin n → ℕ) := ∏ i, poisson t (c i)
theorem product (t : ℝ) (c : Fin n → ℕ) : joint t c = exp (-(n*t)) * t^(total c)/(fac c:ℝ) := by sorry
theorem atom (t : ℝ) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) (hc : total c = d) : joint t c = poisson (n*t) d * ((num c d : ℝ) / (n:ℝ)^d) := by sorry
theorem num_zero (c : Fin n → ℕ) (d : ℕ) (h : total c ≠ d) : num c d = 0 := by sorry
theorem occurrences (W : List (List (Fin n))) : HasSum (fun c => ((W.countP fun w => decide (occ w=c) : ℕ) : ℝ)) (W.length:ℝ) := by sorry
theorem total_mass (t : ℝ) (hn : 0 < n) (d : ℕ) : HasSum (fun c : Fin n → ℕ => if total c = d then joint t c else 0) (poisson (n*t) d) := by sorry
theorem conditional (t : ℝ) (ht : 0 < t) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) : (if total c = d then joint t c else 0) / (∑' a : Fin n → ℕ, if total a = d then joint t a else 0) = (num c d : ℝ) / (sample n d).length := by sorry
end Coupon.Occupancy
namespace Coupon.Alternating
open Filter Real Finset Occupancy
open MixtureMoments (poisson)
theorem joint_mass (t : ℝ) (n : ℕ) : HasSum (joint (n:=n) t) 1 := by sorry
def pair (t : ℝ) (p : ℕ × ℕ) := if 0 < p.1+p.2 then poisson t p.1 * poisson t p.2 else 0
theorem pair_pos {t : ℝ} (ht : 0 < t) : 0 ≤ pair t := by sorry
theorem pair_sum {t : ℝ} (ht : 0 < t) : HasSum (pair t) (1-exp (-2*t)) := by sorry
def hit {n : ℕ} (c : Fin n → ℕ) := ∀ i : ℕ, ∀ l : 2*i < n, ∀ h : 2*i+1 < n, 0 < c ⟨2*i,l⟩ + c ⟨2*i+1,h⟩
theorem shift {n : ℕ} (u v : ℕ) (c : Fin n → ℕ) : hit (Fin.cons u (Fin.cons v c)) ↔ 0 < u+v ∧ hit c := by sorry
open scoped Classical in
def mass (t : ℝ) {n : ℕ} (c : Fin n → ℕ) := if hit c then joint t c else 0
theorem two_more (t : ℝ) {n : ℕ} (x : ℕ × ℕ) (c : Fin n → ℕ) : mass t (Fin.cons x.1 (Fin.cons x.2 c)) = pair t x * mass t c := by sorry
theorem probability {t : ℝ} (ht : 0 < t) (n : ℕ) (he : n%2 = 0) : HasSum (mass (n:=n) t) ((1-exp (-2*t))^(n/2)) := by sorry
open Unions
theorem successor (g : List ℕ) (hg : admissible g) (i : ℕ) (hi : i < g.sum) (he : i%2 = 0) : following g i = i+1 := by sorry
def selected (g : List ℕ) (c : Fin g.sum → ℕ) := ∀ v : Fin g.sum, v.val%2=0 → 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem iff_hit (g : List ℕ) (hg : admissible g) (c : Fin g.sum → ℕ) : selected g c ↔ hit c := by sorry
theorem partition (g : List ℕ) (hg : admissible g) (i : Fin g.sum) : ∃! v : Fin g.sum, v.val%2=0 ∧ (left g v = i.val ∨ right g v = i.val) := by sorry
open scoped Classical
theorem selected_mass (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) : HasSum (fun c : Fin g.sum → ℕ => if selected g c then joint t c else 0) ((1-exp (-2*t))^(g.sum/2)) := by sorry
def full (g : List ℕ) (c : Fin g.sum → ℕ) := ∀ v : Fin g.sum, 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem full_occ (g : List ℕ) (w : List (Fin g.sum)) : Words.covered (left g) (right g) (Words.seen (w.map Fin.val)) ↔ full g (occ w) := by sorry
theorem success_sum (g : List ℕ) (d : ℕ) : HasSum (fun c : Fin g.sum → ℕ => if full g c then (num c d:ℝ) else 0) (successes g d:ℝ) := by sorry
theorem conditioned_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) (hd : 0 < d) : poisson d d * ProbabilityBridge.probability g d ≤ (1-exp (-2*d/(g.sum:ℝ)))^(g.sum/2) := by sorry
theorem mode_lower (d : ℕ) (hd : 0 < d) : (3:ℝ)/20 / √(d:ℝ) ≤ poisson d d := by sorry
end Coupon.Alternating
namespace Coupon.Isolated
open Finset Unions Occupancy
open scoped Classical
variable {n j : ℕ}
def collision (f : Fin n → Fin n) (a b : Fin j) := univ.filter (fun x : Fin j → Fin n => a ≠ b ∧ x a = f (x b))
theorem collision_card (f : Fin n → Fin n) (a b : Fin j) : (collision f a b).card ≤ n^(j-1) := by sorry
def avoid (f : Fin n → Fin n) (x : Fin j → Fin n) := ∀ a b, a ≠ b → x a ≠ x b ∧ x a ≠ f (x b)
def separated (f : Fin n → Fin n) (j : ℕ) := univ.filter (fun x : Fin j → Fin n => avoid f x)
theorem bound (f : Fin n → Fin n) (j : ℕ) : (separated f j).card ≤ n^j ∧ n^j ≤ (separated f j).card + 2*j^2*n^(j-1) := by sorry
def after (g : List ℕ) (i : Fin g.sum) : Fin g.sum := ⟨following g i.val,following_lt g _ i.isLt⟩
theorem injective (g : List ℕ) : Function.Injective (after g) := by sorry
def edges (f : Fin n → Fin n) (x : Fin j → Fin n) := univ.image x ∪ univ.image (f ∘ x)
theorem size (g : List ℕ) (hg : admissible g) (x : Fin j → Fin g.sum) (hx : avoid (after g) x) : (edges (after g) x).card = 2*j := by sorry
def missed (E : Finset (Fin n)) (w : List (Fin n)) := ∀ a ∈ w, a ∉ E
theorem block (A : List (Fin n)) (E : Finset (Fin n)) (W : List (List (Fin n))) : (Deletion.block A W).countP (fun w => decide (missed E w)) = (A.countP (fun a => decide (a ∉ E))) * W.countP (fun w => decide (missed E w)) := by sorry
theorem letters (E : Finset (Fin n)) : (List.finRange n).countP (fun a => decide (a ∉ E)) = n-E.card := by sorry
theorem omit_count (E : Finset (Fin n)) (d : ℕ) : (sample n d).countP (fun w => decide (missed E w)) = (n-E.card)^d := by sorry
def uncovered (g : List ℕ) (w : List (Fin g.sum)) (v : Fin g.sum) := v ∉ w ∧ after g v ∉ w
theorem omission (g : List ℕ) (x : Fin j → Fin g.sum) (w : List (Fin g.sum)) : (∀ i, uncovered g w (x i)) ↔ missed (edges (after g) x) w := by sorry
def probability (g : List ℕ) (d : ℕ) (x : Fin j → Fin g.sum) := ((sample g.sum d).countP (fun w => decide (∀ i, uncovered g w (x i))) : ℝ) / (sample g.sum d).length
theorem exact_omit (g : List ℕ) (hn : 0 < g.sum) (d : ℕ) (x : Fin j → Fin g.sum) : probability g d x = (1-((edges (after g) x).card:ℝ)/g.sum)^d := by sorry
theorem joint (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) (x : Fin j → Fin g.sum) (hx : avoid (after g) x) : probability g d x = (1-2*(j:ℝ)/g.sum)^d := by sorry
end Coupon.Isolated
namespace Coupon.Components
open Finset Relation Isolated
open scoped Classical
variable {j n : ℕ}
def part (R : Fin j → Fin j → Prop) : Setoid (Fin j) := ⟨EqvGen R, EqvGen.equivalence R⟩
def label (R : Fin j → Fin j → Prop) (i : Fin j) : Fin j := (Quotient.mk (part R) i).out
def classes (R : Fin j → Fin j → Prop) := univ.image (label R)
def sinks (R : Fin j → Fin j → Prop) := univ.filter (fun i => ∀ k, ¬ R i k)
def paths (R : Fin j → Fin j → Prop) := (sinks R).image (label R)
def cycles (R : Fin j → Fin j → Prop) := classes R \ paths R
def edge (f : Fin n → Fin n) (x : Fin j → Fin n) (i k : Fin j) := f (x i) = x k
theorem same (R : Fin j → Fin j → Prop) (i k : Fin j) : label R i = label R k ↔ EqvGen R i k := by sorry
theorem related (R : Fin j → Fin j → Prop) (i : Fin j) : EqvGen R i (label R i) := by sorry
theorem propagate (R : Fin j → Fin j → Prop) (P : Fin j → Prop) (h : ∀ i k, R i k → (P i ↔ P k)) (i k : Fin j) (e : EqvGen R i k) : P i ↔ P k := by sorry
theorem reaches (R : Fin j → Fin j → Prop) (hr : ∀ i a b, R i a → R i b → a=b) {s : Fin j} (hs : s ∈ sinks R) (i : Fin j) (h : label R i = label R s) : ReflTransGen R i s := by sorry
theorem sink_inj (R : Fin j → Fin j → Prop) (hr : ∀ i a b, R i a → R i b → a=b) : Set.InjOn (label R) (sinks R : Set (Fin j)) := by sorry
theorem path_card (f : Fin n → Fin n) (x : Fin j → Fin n) (hx : Function.Injective x) : (paths (edge f x)).card = (sinks (edge f x)).card := by sorry
theorem split (R : Fin j → Fin j → Prop) : (paths R).card + (cycles R).card = (classes R).card := by sorry
theorem incident (f : Fin n → Fin n) (hf : Function.Injective f) (x : Fin j → Fin n) (hx : Function.Injective x) : (edges f x).card = j + (paths (edge f x)).card := by sorry
def fiber (R : Fin j → Fin j → Prop) (l : Fin j) := univ.filter (fun i => label R i = l)
theorem step {R : Fin j → Fin j → Prop} {l : Fin j} (hl : l ∈ cycles R) {i : Fin j} (hi : i ∈ fiber R l) : ∃ k ∈ fiber R l, R i k := by sorry
theorem forward (f : Fin n → Fin n) (x : Fin j → Fin n) {l : Fin j} (hl : l ∈ cycles (edge f x)) : ((fiber (edge f x) l).image x).image f ⊆ (fiber (edge f x) l).image x := by sorry
theorem closed_cycle (f : Fin n → Fin n) (hf : Function.Injective f) (x : Fin j → Fin n) {l : Fin j} (hl : l ∈ cycles (edge f x)) : ((fiber (edge f x) l).image x).image f = (fiber (edge f x) l).image x := by sorry
theorem encoding (f : Fin n → Fin n) (hf : Function.Injective f) (R : Fin j → Fin j → Prop) (x y : Fin j → Fin n) (hx : edge f x = R) (hy : edge f y = R) (he : ∀ v ∈ classes R, x v = y v) : x = y := by sorry
def realizes (f : Fin n → Fin n) (R : Fin j → Fin j → Prop) := univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧ edge f x = R)
theorem count (f : Fin n → Fin n) (hf : Function.Injective f) (R : Fin j → Fin j → Prop) : (realizes f R).card ≤ n^((paths R).card + (cycles R).card) := by sorry
theorem fiber_pos {R : Fin j → Fin j → Prop} {l : Fin j} (hl : l ∈ classes R) : 1 ≤ (fiber R l).card := by sorry
theorem cycle_size (g : List ℕ) (hg : Unions.admissible g) (x : Fin j → Fin g.sum) {l : Fin j} (hl : l ∈ cycles (edge (after g) x)) : 3 ≤ (fiber (edge (after g) x) l).card := by sorry
theorem total (R : Fin j → Fin j → Prop) : (∑ l ∈ paths R, (fiber R l).card) + (∑ l ∈ cycles R, (fiber R l).card) = j := by sorry
theorem gap (g : List ℕ) (hg : Unions.admissible g) (x : Fin j → Fin g.sum) (hx : Function.Injective x) (bad : ¬ avoid (after g) x) : (paths (edge (after g) x)).card + 2 * (cycles (edge (after g) x)).card < j := by sorry
def strata (f : Fin n → Fin n) (j p b : ℕ) := univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧ (paths (edge f x)).card = p ∧ (cycles (edge f x)).card = b)
def patterns (j : ℕ) := Fintype.card (Fin j → Fin j → Prop)
theorem population (f : Fin n → Fin n) (hf : Function.Injective f) (j p b : ℕ) : (strata f j p b).card ≤ patterns j * n^(p+b) := by sorry
end Coupon.Components
namespace Coupon.Bonferroni
open Filter Finset Real
open scoped Topology
def alt (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1:ℝ)^j * n.choose j
theorem truncate (n k : ℕ) : alt (n+1) k = (-1:ℝ)^k * n.choose k := by sorry
theorem adjacent (n r : ℕ) : alt n (2*r+1) ≤ (if n=0 then 1 else 0) ∧ (if n=0 then 1 else 0) ≤ alt n (2*r) := by sorry
variable {Ω : Type} [Fintype Ω]
def target (p : Ω → ℝ) (X : Ω → ℕ) := ∑ w, p w * (if X w = 0 then 1 else 0)
def moment (p : Ω → ℝ) (X : Ω → ℕ) (j : ℕ) := ∑ w, p w * ((X w).descFactorial j : ℝ)
def partialSum (m : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range (k+1), (-1:ℝ)^j * m j / j.factorial
theorem expectation (p : Ω → ℝ) (X : Ω → ℕ) (k : ℕ) : partialSum (moment p X) k = ∑ w, p w * alt (X w) k := by sorry
theorem bracket (p : Ω → ℝ) (X : Ω → ℕ) (hp : ∀ w, 0 ≤ p w) (r : ℕ) : partialSum (moment p X) (2*r+1) ≤ target p X ∧ target p X ≤ partialSum (moment p X) (2*r) := by sorry
def pol (x : ℝ) (n : ℕ) := ∑ j ∈ range n, x^j/j.factorial
theorem tendsto (x : ℝ) : Tendsto (pol x) atTop (𝓝 (exp x)) := by sorry
theorem remainder {x B : ℝ} (h : |x| ≤ B) (n : ℕ) :
    |exp x-pol x n| ≤ exp B-pol B n := by sorry
theorem uniform (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x| ≤ B →
      |partialSum (fun j => x^j) k - exp (-x)| < ε := by sorry
theorem stable (m : ℕ → ℝ) (x δ : ℝ) (k : ℕ)
    (h : ∀ j ≤ k, |m j - x^j| ≤ δ) :
    |partialSum m k - partialSum (fun j => x^j) k| ≤ ((k:ℝ)+1)*δ := by sorry
theorem squeeze (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (Ω : Type) [Fintype Ω]
      (p : Ω → ℝ) (X : Ω → ℕ) (x : ℝ), (∀ w, 0 ≤ p w) → |x| ≤ B →
      (∀ j ≤ 2*r+1, |moment p X j - x^j| ≤ δ) →
      |target p X - exp (-x)| < ε := by sorry
end Coupon.Bonferroni
namespace Coupon.WordMoment
open Occupancy Alternating Unions Finset Isolated Bonferroni
open scoped Classical
variable {n j : ℕ}
def distinct (n j : ℕ) := univ.filter (fun x : Fin j → Fin n => Function.Injective x)
theorem factorial (S : Finset (Fin n)) (j : ℕ) : S.card.descFactorial j = ((distinct n j).filter (fun x => ∀ i, x i ∈ S)).card := by sorry
def missing (g : List ℕ) (w : List (Fin g.sum)) := univ.filter (uncovered g w)
def weight (n d : ℕ) (_ : ↥(sample n d).toFinset) : ℝ := 1 / (sample n d).length
def X (g : List ℕ) (d : ℕ) (w : ↥(sample g.sum d).toFinset) := (missing g w.val).card
theorem empirical (n d : ℕ) (P : List (Fin n) → Prop) [DecidablePred P] : (∑ w, weight n d w * (if P w.val then 1 else 0)) = ((sample n d).countP (fun w => decide (P w)) : ℝ) / (sample n d).length := by sorry
theorem zero (g : List ℕ) (w : List (Fin g.sum)) : (missing g w).card = 0 ↔ full g (occ w) := by sorry
theorem completion (g : List ℕ) (d : ℕ) : target (weight g.sum d) (X g d) = ProbabilityBridge.probability g d := by sorry
theorem expand (g : List ℕ) (d j : ℕ) : moment (weight g.sum d) (X g d) j = ∑ x ∈ distinct g.sum j, Isolated.probability g d x := by sorry
theorem squeeze_words (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (g : List ℕ) (d : ℕ) (x : ℝ), |x| ≤ B →
      (∀ j ≤ 2*r+1, |(∑ u ∈ distinct g.sum j, Isolated.probability g d u) - x^j| ≤ δ) →
      |ProbabilityBridge.probability g d - Real.exp (-x)| < ε := by sorry
end Coupon.WordMoment
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
theorem sqrt_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < √x ∧ √x < 1 := by sorry
theorem back_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < back x := by sorry
theorem back_strict : StrictAntiOn back (Ioo (0 : ℝ) 1) := by sorry
theorem X_mem {y : ℝ} (hy : 0 < y) : X y ∈ Ioo (0 : ℝ) 1 := by sorry
theorem back_X {y : ℝ} (hy : 0 < y) : back (X y) = y := by sorry
theorem X_back {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : X (back x) = x := by sorry
theorem X_strict : StrictAntiOn X (Ioi (0 : ℝ)) := by sorry
theorem X_image : X '' Ioi (0 : ℝ) = Ioo 0 1 := by sorry
theorem exp_sub_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 := by sorry
theorem param_mem {t : ℝ} (ht : 0 < t) : param t ∈ Ioo (0 : ℝ) 1 := by sorry
theorem param_strict : StrictAntiOn param (Ioi (0 : ℝ)) := by sorry
theorem param_preimage {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < log (back x + 1) ∧ param (log (back x + 1)) = x := by sorry
theorem param_image : param '' Ioi (0 : ℝ) = Ioo 0 1 := by sorry
theorem sqrt_smooth {z : ℝ} (hz : 0 < z) : ContDiffAt ℝ ∞ Real.sqrt z := by sorry
theorem X_smooth {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ X y := by sorry
theorem back_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ back x := by sorry
theorem param_smooth {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ param t := by sorry
theorem param_smoothOn : ContDiffOn ℝ ∞ param (Ioi (0 : ℝ)) := by sorry
theorem param_continuous : ContinuousOn param (Ioi (0 : ℝ)) := by sorry
theorem X_continuous : ContinuousOn X (Ioi (0 : ℝ)) := by sorry
theorem inverse_derivative {y : ℝ} (hy : 0 < y) : deriv back (X y) * deriv X y = 1 := by sorry
theorem X_deriv_neg {y : ℝ} (hy : 0 < y) : deriv X y < 0 := by sorry
theorem param_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt param (deriv X (exp t - 1) * exp t) t := by sorry
theorem param_deriv_neg {t : ℝ} (ht : 0 < t) : deriv param t < 0 := by sorry
theorem param_deriv_ne {t : ℝ} (ht : 0 < t) : deriv param t ≠ 0 := by sorry
theorem param_at_zero : Tendsto param (𝓝[>] (0 : ℝ)) (𝓝 1) := by sorry
theorem param_at_top : Tendsto param atTop (𝓝 0) := by sorry
end Coupon.RootParam
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
theorem u_pos (ht : 0 < t) : 0 < u t := by sorry
theorem rho_eq (ht : 0 < t) : rho t = √(RootParam.param t) := by sorry
theorem rho_bounds (ht : 0 < t) : 0 < rho t ∧ rho t < 1 := by sorry
theorem rho_strict : StrictAntiOn rho (Ioi (0 : ℝ)) := by sorry
theorem gap_pos (hy : 0 < y) : 0 < gap y := by sorry
theorem gap_sq (hy : 0 < y) : gap y ^ 2 = y^2 + 4*y := by sorry
theorem U_deriv (hy : 0 < y) : HasDerivAt U (U y / y * ((1 + y / gap y) / 2)) y := by sorry
theorem u_deriv (ht : 0 < t) : HasDerivAt u (u t / (exp t - 1) * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) * exp t) t := by sorry
theorem root_identity (ht : 0 < t) : t * deriv u t / u t = SaddleReal.packet t * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) := by sorry
theorem packet_one (ht : 0 < t) : 1 ≤ SaddleReal.packet t := by sorry
theorem gap_fraction (ht : 0 < t) : (exp t - 1) / gap (exp t - 1) ≤ √t := by sorry
theorem root_estimate (ht : 0 < t) (h1 : t ≤ 1) : 1/2 ≤ t * deriv u t / u t ∧ t * deriv u t / u t ≤ 1/2 + 3/2 * √t := by sorry
theorem root_bigO : (fun t : ℝ => t * deriv u t / u t - 1/2) =O[𝓝[>] 0] Real.sqrt := by sorry
theorem y_factor (ht : 0 < t) : exp t - 1 = u t ^ 2 * rho t := by sorry
theorem cycle_factor (ht : 0 < t) {j : ℕ} (hj : j % 2 = 0) : LogSwitch.cycle (exp t - 1) j = u t ^ j * (1 + rho t ^ j) := by sorry
def correction (l : ℕ) (g : List ℕ) (q : ℝ) := q^l * (g.map fun j => 1 + q^j).prod
theorem correction_cons (l j : ℕ) (g : List ℕ) (q : ℝ) : correction l (j::g) q = (1 + q^j) * correction l g q := by sorry
theorem correction_pos (l : ℕ) (g : List ℕ) {q : ℝ} (hq : 0 < q) : 0 < correction l g q := by sorry
theorem correction_mono (l : ℕ) (g : List ℕ) : MonotoneOn (correction l g) (Ioi (0 : ℝ)) := by sorry
theorem family_factor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) (ht : 0 < t) : (exp t - 1)^l * LogSwitch.coverProduct (exp t - 1) g = u t ^ (2*l + g.sum) * correction l g (rho t) := by sorry
theorem field_difference (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 2*l + g.sum = n) (z : ℝ) : SaddleFamily.field l g z - n * log (u (exp z)) = log (correction l g (rho (exp z))) := by sorry
theorem difference_anti (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 2*l + g.sum = n) : Antitone (SaddleFamily.field l g - fun z => (n:ℝ) * log (u (exp z))) := by sorry
theorem leading_deriv (n : ℕ) (z : ℝ) : HasDerivAt (fun x => (n:ℝ) * log (u (exp x))) (n * (exp z * deriv u (exp z) / u (exp z))) z := by sorry
theorem field_root_bound (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) : deriv (SaddleFamily.field l g) (log t) / n ≤ t * deriv u t / u t := by sorry
theorem field_estimate (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) (h1 : t ≤ 1) : 1/2 ≤ deriv (SaddleFamily.field l g) (log t) / n ∧ deriv (SaddleFamily.field l g) (log t) / n ≤ 1/2 + 3/2 * √t := by sorry
theorem field_uniform :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g →
      ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
      |deriv (SaddleFamily.field l g) (log t) / n - 1/2| ≤ 3/2 * √t := by sorry
theorem field_bigO (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) : (fun t : ℝ => deriv (SaddleFamily.field l g) (log t) / n - 1/2) =O[𝓝[>] 0] Real.sqrt := by sorry
theorem saddle_floor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) {a z : ℝ} (ha : 1/2 < a) (hz : n * a ≤ deriv (SaddleFamily.field l g) z) : 0 < min 1 (((2*a-1)/3)^2) ∧ min 1 (((2*a-1)/3)^2) ≤ exp z := by sorry
end Coupon.RootSmall
namespace Coupon.PoissonWindow
open Real Set Filter RootSmall
open scoped Topology
variable {t a q : ℝ}
theorem identities (ht : 0 < t) : u t = exp t - rho t ∧ rho t * exp t = 1-rho t+(rho t)^2 := by sorry
theorem bounds (ht : 0 < t) : rho t ≤ exp (-t) ∧ exp (-t)-rho t ≤ exp (-t)^2 ∧ exp (-t)*u t = 1 - exp (-t)*rho t := by sorry
theorem log_small (hb : a ≤ 1/2) :
    |log (1-a)+a| ≤ 2*a^2 := by sorry
theorem single (ht : 0 < t) (hq : exp (-t) ≤ 1/2) :
    |log (exp (-t)*u t)+exp (-t)^2| ≤ 2*exp (-t)^3 := by sorry
theorem factors (g : List ℕ) (hg : ∀ j ∈ g, 4 ≤ j) (hp : 0 < q) (hq : q ≤ 1) : 0 ≤ log (correction 0 g q) ∧ log (correction 0 g q) ≤ g.sum*q^4 := by sorry
def poisson (g : List ℕ) (t : ℝ) := exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g
theorem normalize {g : List ℕ} (hg : SaddleFamily.even g) (ht : 0 < t) : poisson g t = (exp (-t)*u t)^g.sum * correction 0 g (rho t) := by sorry
theorem estimate {g : List ℕ} (hg : SaddleFamily.even g) (hl : ∀ j ∈ g, 4 ≤ j)
    (ht : 0 < t) (hq : exp (-t) ≤ 1/2) :
    0 < poisson g t ∧
      |log (poisson g t) + g.sum*exp (-t)^2| ≤ 3*g.sum*exp (-t)^3 := by sorry
theorem increase {x y : ℝ} (hx : x ≤ 0) (h : y ≤ x) : exp x - exp y ≤ x-y := by sorry
theorem approximate {g : List ℕ} (hg : SaddleFamily.even g) (hl : ∀ j ∈ g, 4 ≤ j)
    (ht : 0 < t) (hq : exp (-t) ≤ 1/3) :
    |poisson g t - exp (-(g.sum:ℝ)*exp (-t)^2)| ≤ 3*g.sum*exp (-t)^3 := by sorry
end Coupon.PoissonWindow
namespace Coupon.OmissionLimit
open Real Finset Filter Isolated Components WordMoment
open scoped Classical Topology
def center (n d : ℕ) : ℝ := 2*(d:ℝ)/n-log n
def miss (n d k : ℕ) : ℝ := (1-((k:ℝ)/n))^d
def err (n d j : ℕ) : ℝ := 2*(2*(j:ℝ))^2 * (d:ℝ) / (n:ℝ)^2
theorem identity_exp {n : ℕ} (hn : 0 < n) (d j : ℕ) : (n:ℝ)^j * exp (-(d:ℝ)*(2*j/n)) = exp (-center n d)^j := by sorry
theorem basic {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (d : ℕ) : 0 ≤ miss n d k ∧ miss n d k ≤ exp (-(d:ℝ)*(k/n)) := by sorry
theorem close {n j : ℕ} (hn : 0 < n) (hj : 4*j ≤ n) (d : ℕ) : exp (-center n d)^j * (1-err n d j) ≤ (n:ℝ)^j * miss n d (2*j) := by sorry
theorem square_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (d : ℕ) : (n:ℝ)^k * miss n d k ^ 2 ≤ exp (-center n d)^k := by sorry
theorem sparse {n j p b : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) (d : ℕ) (gap : p+2*b < j) {B : ℝ} (h : |center n d| ≤ B) : (n:ℝ)^(p+b) * miss n d (j+p) ≤ exp B^j / √n := by sorry
theorem dense {n j : ℕ} (hn : 0 < n) (hj : 4*j ≤ n) (d s : ℕ)
    (hs : s ≤ n^j) (lo : n^j ≤ s + 2*j^2*n^(j-1)) {B : ℝ} (h : |center n d| ≤ B) :
    |(s:ℝ)*miss n d (2*j) - exp (-center n d)^j| ≤
      (err n d j + 2*(j:ℝ)^2/n)*exp B^j := by sorry
end Coupon.OmissionLimit
namespace Coupon.MomentLimit
open Finset Filter Real Components Isolated WordMoment OmissionLimit
open scoped Classical Topology
def remainder (g : List ℕ) (j : ℕ) := distinct g.sum j \ separated (after g) j
theorem stratum (g : List ℕ) (hn : 0 < g.sum) (d j p b : ℕ) (hj : j+p ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B) : (g.sum:ℝ)^(j+p) * (∑ x ∈ strata (after g) j p b, probability g d x)^2 ≤ ((patterns j:ℝ) * g.sum^(p+b))^2 * exp B^(j+p) := by sorry
theorem clustered (g : List ℕ) (hg : Unions.admissible g) (hn : 0 < g.sum) (d j : ℕ) (hj : 2*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B) : (∑ x ∈ remainder g j, probability g d x) ≤ (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) := by sorry
def envelope (B : ℝ) (n j : ℕ) := ((2*(2*(j:ℝ))^2*(log n/(n:ℝ)) + 2*(j:ℝ)^2/n)*exp B^j) + (patterns j:ℝ) * (exp B ^ j / √(n:ℝ))
theorem estimate (g : List ℕ) (hg : Unions.admissible g) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 4*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B)
    (hb : B ≤ log g.sum) :
    |(∑ x ∈ distinct g.sum j, probability g d x) - exp (-center g.sum d)^j| ≤
      envelope B g.sum j := by sorry
theorem tends (B : ℝ) (j : ℕ) : Tendsto (fun n : ℕ => envelope B n j) atTop (𝓝 0) := by sorry
theorem moments (B : ℝ) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, Unions.admissible g → g.sum = n → ∀ d : ℕ,
      |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < ε := by sorry
theorem uniform (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, Unions.admissible g → g.sum = n →
      ∀ d : ℕ, |2*(d:ℝ)/n-log n| ≤ B →
        |ProbabilityBridge.probability g d - exp (-exp (-(2*(d:ℝ)/n-log n)))| < ε := by sorry
end Coupon.MomentLimit
namespace Coupon.Window42
open Finset Filter Real Isolated Components WordMoment OmissionLimit MomentLimit
open scoped Classical Topology
variable {j : ℕ}
theorem isolated_size (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum) (hx : avoid (after g) x) : (edges (after g) x).card = 2*j := by sorry
theorem whole_cycle (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum) {l : Fin j} (hl : l ∈ cycles (edge (after g) x)) : 3 ≤ (fiber (edge (after g) x) l).card := by sorry
theorem cluster_gap (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum) (hx : Function.Injective x) (bad : ¬ avoid (after g) x) : (paths (edge (after g) x)).card + 2 * (cycles (edge (after g) x)).card < j := by sorry
theorem cluster_bound (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (hn : 0 < g.sum) (d j : ℕ) (hj : 2*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B) : (∑ x ∈ remainder g j, probability g d x) ≤ (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) := by sorry
theorem moment_bound (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 4*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B)
    (hb : B ≤ log g.sum) :
    |(∑ x ∈ distinct g.sum j, probability g d x) - exp (-center g.sum d)^j| ≤
      envelope B g.sum j := by sorry
theorem moment_uniform (B : ℝ) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, (∀ n ∈ g, 3 ≤ n) → g.sum = n → ∀ d : ℕ,
      |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < ε := by sorry
theorem uniform_simple (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, (∀ n ∈ g, 3 ≤ n) → g.sum = n →
      ∀ d : ℕ, |2*(d:ℝ)/n-log n| ≤ B →
        |ProbabilityBridge.probability g d - exp (-exp (-(2*(d:ℝ)/n-log n)))| < ε := by sorry
open Unions Occupancy
def covers {n : ℕ} (g : List ℕ) (w : List (Fin n)) : Prop := Words.covered (left g) (right g) (Words.seen (w.map Fin.val))
theorem empirical_cover (g : List ℕ) (n d : ℕ) (h : g.sum = n) : ProbabilityBridge.probability g d = ∑ w, weight n d w * (if covers g w.val then 1 else 0) := by sorry
theorem empirical_miss {n : ℕ} (i : Fin n) (d : ℕ) : (∑ w, weight n d w * (if i ∉ w.val then 1 else 0)) = miss n d 1 := by sorry
theorem follow_suffix (p g : List ℕ) (i : ℕ) (hi : p.sum ≤ i) : following (p++g) i = p.sum + following g (i-p.sum) := by sorry
theorem transfer_cover {n k : ℕ} (g h : List ℕ) (hg : g.sum = n) (hh : h.sum = n) (f : Fin k → Fin n) (same : ∀ i < n, (∀ j, (f j).val ≠ i) → following g i = following h i) (w : List (Fin n)) (seen : ∀ j, f j ∈ w) (hc : covers g w) : covers h w := by sorry
theorem repair {n k : ℕ} (g h : List ℕ) (hg : g.sum = n) (hh : h.sum = n)
    (f : Fin k → Fin n)
    (same : ∀ i < n, (∀ j, (f j).val ≠ i) → following g i = following h i)
    (d : ℕ) :
    |ProbabilityBridge.probability g d - ProbabilityBridge.probability h d| ≤
      (k:ℝ) * miss n d 1 := by sorry
theorem block_split (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (a r : ℕ) : ∃ p h : List ℕ, TailWords.blocks g a r = p++h ∧ p.sum ≤ a+2 ∧ ∀ n ∈ h, 3 ≤ n := by sorry
theorem splice (p h : List ℕ) (hh : ∀ x ∈ h, 3 ≤ x) (n : ℕ) (hn : (p++h).sum = n) (h3 : 3 ≤ n) : ∃ z : List ℕ, z.sum = n ∧ (∀ x ∈ z, 3 ≤ x) ∧ ∃ f : Fin (p.sum+1) → Fin n, ∀ i < n, (∀ j, (f j).val ≠ i) → following (p++h) i = following z i := by sorry
theorem repaired_probability (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n)
    (a r n d : ℕ) (h3 : 3 ≤ n) (hn : (TailWords.blocks g a r).sum = n) :
    ∃ z : List ℕ, z.sum = n ∧ (∀ k ∈ z, 3 ≤ k) ∧
      |ProbabilityBridge.probability (TailWords.blocks g a r) d -
        ProbabilityBridge.probability z d| ≤ ((a:ℝ)+3)*miss n d 1 := by sorry
variable {ι : Type*} {l : Filter ι} {L : ℝ}
theorem shift_center (a : ℕ) (n d : ι → ℕ) (hn : Tendsto n l atTop) (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) : Tendsto (fun i => center (n i-a) (d i)) l (𝓝 L) := by sorry
theorem miss_one_zero (n d : ι → ℕ) (hn : Tendsto n l atTop) (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) : Tendsto (fun i => miss (n i) (d i) 1) l (𝓝 0) := by sorry
theorem blocks_limit (a : ℕ) (m d r : ι → ℕ) (g : ι → List ℕ) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => center (m i) (d i)) l (𝓝 L)) (ht : ∀ᶠ i in l, (TailWords.blocks (g i) a (r i)).sum = m i ∧ ∀ x ∈ g i, 3 ≤ x) : Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (r i)) (d i)) l (𝓝 (exp (-exp (-L)))) := by sorry
theorem residual_limit (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ) (hn : Tendsto n l atTop) (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) : Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (b i-a)) (d i)) l (𝓝 (exp (-exp (-L)))) := by sorry
theorem lambda_limit (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ) (hn : Tendsto n l atTop) (hL : 0 < L) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 L)) (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) : Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (b i-a)) (d i)) l (𝓝 (exp (-L))) := by sorry
theorem scaled_term (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ) (hn : Tendsto n l atTop) (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) (hm : Tendsto (fun i => (n i:ℝ)^((a:ℝ)/2) * (1-(a:ℝ)/n i)^(d i)) l (𝓝 (exp (-L)^((a:ℝ)/2)))) : Tendsto (fun i => (n i:ℝ)^((a:ℝ)/2) * DrawBridge.term (n i) (g i) a (b i) (d i)) l (𝓝 (exp (-L)^((a:ℝ)/2) * exp (-exp (-L)))) := by sorry
end Coupon.Window42
namespace Coupon.Ends
open OmissionLimit Real Filter
open scoped Topology
theorem miss_lower (m d j : ℕ) (hj : j < m) : exp (-(d:ℝ) * j / (m-j:ℝ)) ≤ miss m d j := by sorry
theorem normalized_upper {n d j s : ℕ} (hn : 0 < n) (hj : j ≤ n) (hs : s ≤ j) : (n:ℝ)^((s:ℝ)/2) * miss n d j ≤ exp (-center n d)^((s:ℝ)/2) := by sorry
theorem normalized_lower {n d j : ℕ} (hj : j < n) : exp (-center n d)^((j:ℝ)/2) * exp (-((j:ℝ)^2)*((d:ℝ)/n)/((n:ℝ)-j)) ≤ (n:ℝ)^((j:ℝ)/2) * miss n d j := by sorry
variable {ι : Type*} {l : Filter ι} {n d a b : ι → ℕ} {g : ι → List ℕ} {L : ℝ}
theorem normalized (j : ℕ) (hn : Tendsto n l atTop) (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) : Tendsto (fun i => (n i:ℝ)^((j:ℝ)/2) * (1-(j:ℝ)/n i)^(d i)) l (𝓝 (exp (-L)^((j:ℝ)/2))) := by sorry
theorem probability_unit (g : List ℕ) (d : ℕ) (hg : 0 < g.sum) : 0 ≤ ProbabilityBridge.probability g d ∧ ProbabilityBridge.probability g d ≤ 1 := by sorry
theorem term_unit {g : List ℕ} {n a b d : ℕ} (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) : 0 ≤ DrawBridge.term n g a b d ∧ DrawBridge.term n g a b d ≤ miss n d a := by sorry
theorem late {s : ℕ} (hs : 0 < s) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, s ≤ a i ∧ a i ≤ b i ∧ n i = a i+b i+(g i).sum) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * DrawBridge.term (n i) (g i) (a i) (b i) (d i)) l (𝓝 0) := by sorry
theorem pair_bound {g : List ℕ} {n a b : ℕ} (d : ℕ) (hn : 15 ≤ n) (ha : 6*a ≤ n) (h : a ≤ b) (he : n = a+b+g.sum) (hg : ∀ i ∈ g, 3 ≤ i) : ∃ k : ℕ, n ≤ 5*k ∧ ProbabilityBridge.probability (TailWords.blocks g a (b-a)) d ≤ exp (-(k:ℝ) * miss (n-a) d 2) := by sorry
theorem pair_lower {n a d : ℕ} (hn : 15 ≤ n) (ha : 6*a ≤ n) (h : 2*((d:ℝ)/n)*(a+2) ≤ (n:ℝ)/2) : exp (-1) * exp (-center n d) ≤ (n:ℝ) * miss (n-a) d 2 := by sorry
theorem early_bound {g : List ℕ} {n a b d s : ℕ} (hn : 15 ≤ n) (hs : s ≤ a) (h : a ≤ b) (he : n = a+b+g.sum) (hg : ∀ i ∈ g, 3 ≤ i) (hw : 1 ≤ exp (-center n d)) (hl : (12*((s:ℝ)/2+1)+4)*log n ≤ n) : (n:ℝ)^((s:ℝ)/2)*DrawBridge.term n g a b d ≤ (n:ℝ)⁻¹ + exp (-center n d)^((s:ℝ)/2)*exp (-(exp (-1)/5)*exp (-center n d)) := by sorry
theorem early (s : ℕ) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, s ≤ a i ∧ a i ≤ b i ∧ n i = a i+b i+(g i).sum ∧ ∀ j ∈ g i, 3 ≤ j) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l atTop) : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * DrawBridge.term (n i) (g i) (a i) (b i) (d i)) l (𝓝 0) := by sorry
open WordMoment Bonferroni Isolated Finset
open scoped Classical
theorem successor {g : List ℕ} {b : ℕ} (hg : ∀ i ∈ g, 3 ≤ i) (i : ℕ) (hi : i < (TailWords.blocks g 0 (b-0)).sum) (hp : i ≠ 0) : Unions.following (TailWords.blocks g 0 (b-0)) i ≠ i := by sorry
theorem union_bound (g : List ℕ) (d : ℕ) (hn : 2 ≤ g.sum) (hg : ∀ i, i < g.sum → i ≠ 0 → Unions.following g i ≠ i) : 1 - ProbabilityBridge.probability g d ≤ exp (-center g.sum d) + exp (-(d:ℝ)/g.sum) := by sorry
theorem late_zero (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, n i = b i+(g i).sum ∧ ∀ j ∈ g i, 3 ≤ j) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) : Tendsto (fun i => DrawBridge.term (n i) (g i) 0 (b i) (d i)) l (𝓝 1) := by sorry
end Coupon.Ends
namespace Coupon.GapUniform
open Filter Real Set OmissionLimit MaxProfile DrawBridge
open scoped Topology
theorem compact_or_infinite (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) : Tendsto v atTop atTop ∨ ∃ L : ℝ, 0 ≤ L ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (v ∘ f) atTop (𝓝 L) := by sorry
variable {n d b : ℕ → ℕ} {g : ℕ → List ℕ}
theorem finite_error (s : ℕ) (hn : Tendsto n atTop atTop) (h : ∀ᶠ i in atTop, s ≤ b i ∧ n i = s+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) {L : ℝ} (hl : 0 ≤ L) (hv : Tendsto (fun i => exp (-center (n i) (d i))) atTop (𝓝 L)) : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2)*term (n i) (g i) s (b i) (d i) - q s (exp (-center (n i) (d i)))) atTop (𝓝 0) := by sorry
theorem uniform (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
      (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((s:ℝ)/2) * term n g s b d - q s (exp (-center n d))| < ε := by sorry
theorem bounded (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), s ≤ a → a ≤ b → n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((s:ℝ)/2) * term n g a b d ≤ C := by sorry
end Coupon.GapUniform
namespace Coupon.Diameter
open ProbabilityBridge
def admits (m : ℕ) (evenOnly : Bool) (n : ℕ) (g : List ℕ) : Prop := g.sum = n ∧ ∀ x ∈ g, m ≤ x ∧ (evenOnly = true → Even x)
def P (g h : List ℕ) : ℝ := sSup {x : ℝ | ∃ d, x = probability g d - probability h d}
def R (g h : List ℕ) : ℝ := min (P g h) (P h g)
def D (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = probability g d - probability h d}
def Rmax (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = R g h}
variable {n m : ℕ} {evenOnly : Bool}
theorem cycle (hn : m ≤ n) (he : evenOnly = true → Even n) : admits m evenOnly n [n] := by sorry
theorem length_bound (g : List ℕ) (hg : ∀ x ∈ g, m ≤ x) : g.length * m ≤ g.sum := by sorry
theorem count_bound (g : List ℕ) (hg : ∀ x ∈ g, m ≤ x) : g.count m * m ≤ g.sum := by sorry
theorem count_fraction {g : List ℕ} (hm : 0 < m) (hn : 0 < n) (hg : g.sum = n) (h : ∀ x ∈ g, m ≤ x) : (g.count m : ℝ) / n ≤ 1 / (m : ℝ) := by sorry
end Coupon.Diameter
namespace Coupon.Diameter
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
theorem zero_draw (hg : 0 < g.sum) : probability g 0 = 0 := by sorry
theorem difference_vanishes (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : Tendsto (fun d => probability g d - probability h d) atTop (𝓝 0) := by sorry
theorem discrete_peak (f : ℕ → ℝ) (h0 : f 0 = 0) (hf : Tendsto f atTop (𝓝 0)) : ∃ d, ∀ e, f e ≤ f d := by sorry
theorem P_greatest (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : IsGreatest {x : ℝ | ∃ d, x = probability g d - probability h d} (P g h) := by sorry
theorem P_attained (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : ∃ d, P g h = probability g d - probability h d := by sorry
theorem R_attained (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : ∃ d e, P g h = probability g d - probability h d ∧ P h g = probability h e - probability g e ∧ R g h = min (probability g d - probability h d) (probability h e - probability g e) := by sorry
theorem R_greatest (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : IsGreatest {x : ℝ | ∃ d e, x = min (probability g d - probability h d) (probability h e - probability g e)} (R g h) := by sorry
theorem finite_lists (n k : ℕ) : {g : List ℕ | g.length ≤ k ∧ g.sum ≤ n}.Finite := by sorry
theorem finite_class (hm : 0 < m) : {g : List ℕ | admits m evenOnly n g}.Finite := by sorry
theorem pair_peak (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) (F : List ℕ → List ℕ → ℝ) : ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ ∀ u v, admits m evenOnly n u → admits m evenOnly n v → F u v ≤ F g h := by sorry
theorem D_greatest (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : IsGreatest {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = probability g d - probability h d} (D m evenOnly n) := by sorry
theorem D_attained (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧ D m evenOnly n = probability g d - probability h d := by sorry
theorem Rmax_greatest (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : IsGreatest {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = R g h} (Rmax m evenOnly n) := by sorry
theorem Rmax_attained (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ Rmax m evenOnly n = R g h := by sorry
theorem Rmax_deadlines (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : ∃ g h d e, admits m evenOnly n g ∧ admits m evenOnly n h ∧ Rmax m evenOnly n = min (probability g d - probability h d) (probability h e - probability g e) := by sorry
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
theorem deadline_bound (x : ℝ) : ∀ᶠ n : ℕ in atTop, -log x ≤ center n (deadline x n) ∧ center n (deadline x n) < -log x + 2/(n:ℝ) := by sorry
theorem center_approx (x : ℝ) : Tendsto (fun n => center n (deadline x n)) atTop (𝓝 (-log x)) := by sorry
theorem lambda_approx (x : ℝ) (hx : 0 < x) : Tendsto (fun n => exp (-center n (deadline x n))) atTop (𝓝 x) := by sorry
end Coupon.Diameter
