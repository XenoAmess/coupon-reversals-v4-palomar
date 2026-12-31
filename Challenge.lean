module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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
namespace Coupon.Impact.Girth
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
open Std
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
end Coupon.Impact.Girth
namespace Coupon.Diameter
open ProbabilityBridge
def admits (m : ℕ) (evenOnly : Bool) (n : ℕ) (g : List ℕ) : Prop := g.sum = n ∧ ∀ x ∈ g, m ≤ x ∧ (evenOnly = true → Even x)
def P (g h : List ℕ) : ℝ := sSup {x : ℝ | ∃ d, x = probability g d - probability h d}
def R (g h : List ℕ) : ℝ := min (P g h) (P h g)
def D (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = probability g d - probability h d}
def Rmax (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = R g h}
variable {n m : ℕ} {evenOnly : Bool}
end Coupon.Diameter
namespace Coupon.Occupancy
open Finset Real MixtureMoments
variable {n : ℕ}
def occ (w : List (Fin n)) (i : Fin n) := w.count i
def total (c : Fin n → ℕ) := ∑ i, c i
def fac (c : Fin n → ℕ) := ∏ i, (c i).factorial
def drop (c : Fin n → ℕ) (i j : Fin n) := if j=i then c i-1 else c j
def sample (n d : ℕ) := Deletion.words (List.finRange n) d
def num (c : Fin n → ℕ) (d : ℕ) := (sample n d).countP (fun w => decide (occ w = c))
def joint (t : ℝ) (c : Fin n → ℕ) := ∏ i, poisson t (c i)
end Coupon.Occupancy
namespace Coupon.Alternating
open Filter Real Finset Occupancy
open MixtureMoments (poisson)
def pair (t : ℝ) (p : ℕ × ℕ) := if 0 < p.1+p.2 then poisson t p.1 * poisson t p.2 else 0
def hit {n : ℕ} (c : Fin n → ℕ) := ∀ i : ℕ, ∀ l : 2*i < n, ∀ h : 2*i+1 < n, 0 < c ⟨2*i,l⟩ + c ⟨2*i+1,h⟩
open scoped Classical in
def mass (t : ℝ) {n : ℕ} (c : Fin n → ℕ) := if hit c then joint t c else 0
open Unions
def selected (g : List ℕ) (c : Fin g.sum → ℕ) := ∀ v : Fin g.sum, v.val%2=0 → 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
open scoped Classical
def full (g : List ℕ) (c : Fin g.sum → ℕ) := ∀ v : Fin g.sum, 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
end Coupon.Alternating
namespace Coupon.Isolated
open Finset Unions Occupancy
open scoped Classical
variable {n j : ℕ}
def collision (f : Fin n → Fin n) (a b : Fin j) := univ.filter (fun x : Fin j → Fin n => a ≠ b ∧ x a = f (x b))
def avoid (f : Fin n → Fin n) (x : Fin j → Fin n) := ∀ a b, a ≠ b → x a ≠ x b ∧ x a ≠ f (x b)
def separated (f : Fin n → Fin n) (j : ℕ) := univ.filter (fun x : Fin j → Fin n => avoid f x)
def after (g : List ℕ) (i : Fin g.sum) : Fin g.sum := ⟨following g i.val,following_lt g _ i.isLt⟩
def edges (f : Fin n → Fin n) (x : Fin j → Fin n) := univ.image x ∪ univ.image (f ∘ x)
def missed (E : Finset (Fin n)) (w : List (Fin n)) := ∀ a ∈ w, a ∉ E
def uncovered (g : List ℕ) (w : List (Fin g.sum)) (v : Fin g.sum) := v ∉ w ∧ after g v ∉ w
def probability (g : List ℕ) (d : ℕ) (x : Fin j → Fin g.sum) := ((sample g.sum d).countP (fun w => decide (∀ i, uncovered g w (x i))) : ℝ) / (sample g.sum d).length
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
def fiber (R : Fin j → Fin j → Prop) (l : Fin j) := univ.filter (fun i => label R i = l)
def realizes (f : Fin n → Fin n) (R : Fin j → Fin j → Prop) := univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧ edge f x = R)
def strata (f : Fin n → Fin n) (j p b : ℕ) := univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧ (paths (edge f x)).card = p ∧ (cycles (edge f x)).card = b)
def patterns (j : ℕ) := Fintype.card (Fin j → Fin j → Prop)
end Coupon.Components
namespace Coupon.Bonferroni
open Filter Finset Real
open scoped Topology
def alt (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1:ℝ)^j * n.choose j
variable {Ω : Type} [Fintype Ω]
def target (p : Ω → ℝ) (X : Ω → ℕ) := ∑ w, p w * (if X w = 0 then 1 else 0)
def moment (p : Ω → ℝ) (X : Ω → ℕ) (j : ℕ) := ∑ w, p w * ((X w).descFactorial j : ℝ)
def partialSum (m : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range (k+1), (-1:ℝ)^j * m j / j.factorial
def pol (x : ℝ) (n : ℕ) := ∑ j ∈ range n, x^j/j.factorial
end Coupon.Bonferroni
namespace Coupon.WordMoment
open Occupancy Alternating Unions Finset Isolated Bonferroni
open scoped Classical
variable {n j : ℕ}
def distinct (n j : ℕ) := univ.filter (fun x : Fin j → Fin n => Function.Injective x)
def missing (g : List ℕ) (w : List (Fin g.sum)) := univ.filter (uncovered g w)
def weight (n d : ℕ) (_ : ↥(sample n d).toFinset) : ℝ := 1 / (sample n d).length
def X (g : List ℕ) (d : ℕ) (w : ↥(sample g.sum d).toFinset) := (missing g w.val).card
end Coupon.WordMoment
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
end Coupon.RootParam
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
def correction (l : ℕ) (g : List ℕ) (q : ℝ) := q^l * (g.map fun j => 1 + q^j).prod
end Coupon.RootSmall
namespace Coupon.PoissonWindow
open Real Set Filter RootSmall
open scoped Topology
variable {t a q : ℝ}
def poisson (g : List ℕ) (t : ℝ) := exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g
end Coupon.PoissonWindow
namespace Coupon.OmissionLimit
open Real Finset Filter Isolated Components WordMoment
open scoped Classical Topology
def center (n d : ℕ) : ℝ := 2*(d:ℝ)/n-log n
def miss (n d k : ℕ) : ℝ := (1-((k:ℝ)/n))^d
def err (n d j : ℕ) : ℝ := 2*(2*(j:ℝ))^2 * (d:ℝ) / (n:ℝ)^2
end Coupon.OmissionLimit
namespace Coupon.MomentLimit
open Finset Filter Real Components Isolated WordMoment OmissionLimit
open scoped Classical Topology
def remainder (g : List ℕ) (j : ℕ) := distinct g.sum j \ separated (after g) j
def envelope (B : ℝ) (n j : ℕ) := ((2*(2*(j:ℝ))^2*(log n/(n:ℝ)) + 2*(j:ℝ)^2/n)*exp B^j) + (patterns j:ℝ) * (exp B ^ j / √(n:ℝ))
end Coupon.MomentLimit
namespace Coupon.Window42
open Finset Filter Real Isolated Components WordMoment OmissionLimit MomentLimit
open scoped Classical Topology
variable {j : ℕ}
open Unions Occupancy
def covers {n : ℕ} (g : List ℕ) (w : List (Fin n)) : Prop := Words.covered (left g) (right g) (Words.seen (w.map Fin.val))
variable {ι : Type*} {l : Filter ι} {L : ℝ}
end Coupon.Window42
namespace Coupon.Ends
open OmissionLimit Real Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {n d a b : ι → ℕ} {g : ι → List ℕ} {L : ℝ}
open WordMoment Bonferroni Isolated Finset
open scoped Classical
end Coupon.Ends
namespace Coupon.Diameter
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
end Coupon.Diameter
namespace Coupon.Strict
open Diameter ProbabilityBridge DrawBridge
variable {n r d : ℕ} {G H : List ℕ}
end Coupon.Strict
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
def sequence (g : List ℕ) (m k d i : ℕ) := kernel g (k+2*i) (m-2*(k+2*i)) d
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
def choices (g : List ℕ) (j : ℕ) := (pairs g).countP (fun p => decide (p.2 = j))
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) := (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) := (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
end Coupon.TailPair
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) := ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
end Coupon.TailDifference
namespace Coupon.Subset42
open Finset TailSubsets TailDifference TailKernel TailWords ProbabilityBridge Real
def V (l : List ℕ) (z : ℝ) := (l.map (fun a => 1 + z^a)).prod
def T (n d : ℕ) (g : List ℕ) (N j : ℕ) := kernel g j (N-2*j) d / (n:ℝ)^d
def J (s i : ℕ) := s+2*(i+1)
def remainder (g l : List ℕ) (n d s : ℕ) := ∑ i ∈ range ((l.sum-2*s)/4), (choices l (J s i):ℝ) * T n d g l.sum (J s i)
def z (n d : ℕ) := exp (-(d:ℝ) / n)
def cost (n d s M h : ℕ) := ((M:ℝ) * z n d ^ (s+2) + (h:ℝ)^2 * z n d ^ (2*s)) * exp ((n:ℝ) * z n d ^ s)
def B (n d j : ℕ) := T n d [] n j
def constant (s : ℕ) (L : ℝ) := L^((s+2)/2) * ((1+L^2) * exp L + (1+L))
end Coupon.Subset42
namespace Coupon.SubsetPriority
open Filter Real TailDifference TailKernel OmissionLimit ProbabilityBridge Subset42
open scoped Topology
def traceB (n d s : ℕ) := ((d.factorial:ℝ) * (iteratedDeriv d (fun t : ℝ => (exp t - 1)^s * Coupon.cycle (exp t - 1) (n-2*s)) 0 / d.factorial)) / (n:ℝ)^d
variable {ι : Type*} {f : Filter ι} {n d : ι → ℕ} {u : ℝ}
def advantage (g l : List ℕ) (r d : ℕ) := probability (g++l) d - probability (g++[r,l.sum-r]) d
def shape (g l : List ℕ) (n r s : ℕ) := (∀ a ∈ g, a=r) ∧ good l s ∧ n=g.sum+l.sum
end Coupon.SubsetPriority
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
namespace Coupon.GapUniform
open Filter Real Set OmissionLimit MaxProfile DrawBridge
open scoped Topology
variable {n d b : ℕ → ℕ} {g : ℕ → List ℕ}
end Coupon.GapUniform
namespace Coupon.SubsetTie
open Filter Real ProbabilityBridge Subset42 SubsetPriority OmissionLimit
open MaxProfile (q u L profile)
open scoped Topology
def order (r h : ℕ) := (r+2)*h+2*r
def copies (r h : ℕ) := List.replicate h (r+2)
def H (r h : ℕ) (two : Bool) := copies r h ++ if two then [r,r] else [2*r]
def G (r h : ℕ) (two : Bool) := if two then [r,r,r,order r h-3*r] else [r,order r h-r]
def D (r h : ℕ) (two : Bool) (d : ℕ) := probability (H r h two) d - probability (G r h two) d
def peak (r h : ℕ) (two : Bool) := Diameter.P (H r h two) (G r h two)
def window (r h d : ℕ) := exp (-center (order r h) d)
def Band (n d j p : ℕ) (ε : ℝ) :=
  ∀ g N, (∀ i ∈ g, 3 ≤ i) → n=g.sum+N → 2*j ≤ N →
    |(n:ℝ)^p * T n d g N j - q j (exp (-center n d))| ≤ ε
end Coupon.SubsetTie
namespace Coupon.Diameter
open DrawBridge OmissionLimit MaxProfile Real Filter ProbabilityBridge
open scoped Topology
def Uniform : Prop := ∀ (s : ℕ) {ε : ℝ}, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) →
    |(n:ℝ)^((s:ℝ)/2) * term n g s b d - q s (exp (-center n d))| < ε
def Bounded : Prop := ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), s ≤ a → a ≤ b → n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((s:ℝ)/2) * term n g a b d ≤ C
variable {m n : ℕ} {δ : ℝ}
end Coupon.Diameter
namespace Coupon.Diameter
open Filter
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def pack (m n : ℕ) : List ℕ := (m + n%m) :: List.replicate (n/m-1) m
end Coupon.Diameter
namespace Coupon.EvenGap
open DrawBridge Diameter MaxProfile Real ProbabilityBridge OmissionLimit Filter
open scoped Topology
variable {r n d b : ℕ} {g h p xs ys : List ℕ}
def good (r : ℕ) (xs : List ℕ) : Prop := ∀ i ∈ xs, r ≤ i ∧ Even i
variable {X A B Q e : ℝ}
def band (r n d : ℕ) (X A B Q e : ℝ) : Prop := ∀ (a b : ℕ) (z : List ℕ), r ≤ a → Even a → a ≤ b → n = a+b+z.sum → (∀ i ∈ z, 3 ≤ i) → (if a=r then A else 0) + (if a=r+2 then Q else 0) - e ≤ X * term n z a b d ∧ X * term n z a b d ≤ (if a=r then B else 0) + (if a=r+2 then Q else 0) + e
def base (n d : ℕ) := exp (-center n d)
def scale (r n : ℕ) := (n:ℝ)^((r:ℝ)/2)
def delta (r : ℕ) (g h : List ℕ) : ℕ := g.count r - h.count r
def signedNext (r : ℕ) (g h : List ℕ) : ℝ := (h.count (r+2) : ℝ) - (g.count (r+2) : ℝ)
def value (r n d : ℕ) (g h : List ℕ) := scale r n * (probability h d - probability g d)
def model (r n d : ℕ) (g h : List ℕ) (k : ℕ) := (signedNext r g h / n) * q (r+2) (base n d) - (k:ℝ) * q r (base n d)
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
variable {r n : ℕ} {g h : List ℕ}
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter OmissionLimit
open scoped Topology
variable {r : ℕ} {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
def near (r : ℕ) (m : ℕ → ℕ) (G H : ℕ → List ℕ) : Prop := (∀ᶠ i in atTop, (G i).count r = (H i).count r + 1) ∧ Tendsto (fun i => signedNext r (G i) (H i) / m i) atTop (𝓝 (1 / s r))
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
variable {r n : ℕ} {g h : List ℕ}
def U (r n : ℕ) := sSup {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧ h.count r < g.count r ∧ x = P h g}
def first (r n : ℕ) := [r,n-r]
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
end Coupon.EvenGap
namespace Coupon.Packing
open Diameter
def reprOrder (r n h M : ℕ) : Prop := n = (r+2)*h + M ∧ M%2 = 0 ∧ (M=0 ∨ M=r ∨ (r+4 ≤ M ∧ M ≤ 2*r))
def proposed (r n : ℕ) (G H : List ℕ) : Prop := ∃ h M, reprOrder r n h M ∧ G.Perm (if M=r then [r,r,n-2*r] else [r,n-r]) ∧ H.Perm (List.replicate h (r+2) ++ if M=0 then [] else [M])
variable {r n h M k m : ℕ} {p l G H : List ℕ}
theorem no_extra (hr : 4 ≤ r) (a : reprOrder r n h M) (b : reprOrder r n k m) : h ≤ k := by sorry
theorem unique_order (hr : 4 ≤ r) (a : reprOrder r n h M) (b : reprOrder r n k m) : h=k ∧ M=m := by sorry
theorem unique_pair {G' H' : List ℕ} (hr : 4 ≤ r) (a : proposed r n G H) (b : proposed r n G' H') : G.Perm G' ∧ H.Perm H' := by sorry
theorem peel (hl : ∀ i ∈ l, r+2 ≤ i ∧ i%2=0) : ∃ t, l.Perm (List.replicate (l.count (r+2)) (r+2) ++ t) ∧ ∀ i ∈ t, r+4 ≤ i ∧ i%2=0 ∨ i=r+3 ∧ i%2=0 := by sorry
theorem classify (hr : 4 ≤ r) (he : r%2=0) (hp : ∀ i ∈ p, i=r) (hl : ∀ i ∈ l, r+2 ≤ i ∧ i%2=0) (size : n=p.sum+l.sum) (small : n-(r+2)*l.count (r+2) ≤ 2*r) (hH : H.Perm (p++l)) (hG : G.Perm (p++[r,l.sum-r])) : proposed r n G H ∨ ∃ k, n=(r+2)*k+2*r ∧ G.Perm [r,r,r,n-3*r] ∧ H.Perm (List.replicate k (r+2) ++ [r,r]) := by sorry
theorem table (k : ℕ) : proposed 4 (6*k) [4,6*k-4] (List.replicate k 6) ∧ (0 < k → proposed 4 (6*k+2) [4,6*k+2-4] (List.replicate (k-1) 6 ++ [8])) ∧ proposed 4 (6*k+4) [4,4,6*k+4-8] (List.replicate k 6 ++ [4]) := by sorry
end Coupon.Packing
namespace Coupon.Packing
open Filter Real Diameter ProbabilityBridge SubsetPriority
open scoped Topology
variable {r n d : ℕ} {p l G H : List ℕ}
theorem competitor (hr : 4 ≤ r) (he : r%2=0) (e : shape p l n r (r+2)) (large : 3 ≤ l.count (r+2)) : admits r true n (p++[r,l.sum-r]) ∧ admits r true n (p++l) ∧ (p++l).count r < (p++[r,l.sum-r]).count r := by sorry
def optimalAt (r n d : ℕ) (G H : List ℕ) : Prop := admits r true n G ∧ admits r true n H ∧ H.count r < G.count r ∧ (∀ g h, admits r true n g → admits r true n h → h.count r < g.count r → P h g ≤ P H G) ∧ P H G = probability H d - probability G d
theorem dense (hr : 4 ≤ r) (he : r%2=0) (hd : n ≤ d) (best : optimalAt r n d G H) (big : 3 ≤ H.count (r+2)) (improve : ∀ a b, shape a b n r (r+2) → 3 ≤ b.count (r+2) → 2*r < n-(r+2)*b.count (r+2) → ∃ a' b', shape a' b' n r (r+2) ∧ n-(r+2)*b'.count (r+2) ≤ 2*r ∧ b.count (r+2) < b'.count (r+2) ∧ advantage a b r d < advantage a' b' r d) : proposed r n G H ∨ ∃ k, n=(r+2)*k+2*r ∧ G.Perm [r,r,r,n-3*r] ∧ H.Perm (List.replicate k (r+2) ++ [r,r]) := by sorry
theorem eventual_dense {m t : ℕ → ℕ} {A B : ℕ → List ℕ} {u : ℝ} (hr : 4 ≤ r) (he : r%2=0) (hm : Tendsto m atTop atTop) (hu : 0 < u) (hl : Tendsto (fun i => exp (-OmissionLimit.center (m i) (t i))) atTop (𝓝 u)) (hb : ∀ᶠ i in atTop, (m i)%2 = 0 ∧ m i ≤ t i ∧ 3 ≤ (B i).count (r+2) ∧ optimalAt r (m i) (t i) (A i) (B i)) : ∀ᶠ i in atTop, proposed r (m i) (A i) (B i) ∨ ∃ k, m i=(r+2)*k+2*r ∧ (A i).Perm [r,r,r,m i-3*r] ∧ (B i).Perm (List.replicate k (r+2) ++ [r,r]) := by sorry
end Coupon.Packing
namespace Coupon.Packing
open Filter Real Diameter ProbabilityBridge EvenGap MaxProfile
open scoped Topology
variable {r n k : ℕ} {g h a b : List ℕ} {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
def wins (r n : ℕ) (g h : List ℕ) : Prop := admits r true n g ∧ admits r true n h ∧ h.count r ≤ g.count r ∧ Rmax r true n = R g h
theorem peak_perm (hr : 4 ≤ r) (hg : admits r true n g) (hh : admits r true n h) (ga : g.Perm a) (hb : h.Perm b) : P g h = P a b := by sorry
theorem ordinary_tie (he : r%2=0) (hk : 3*r ≤ SubsetTie.order r k) : admits r true (SubsetTie.order r k) (SubsetTie.H r k false) ∧ admits r true (SubsetTie.order r k) (SubsetTie.G r k false) := by sorry
theorem exclude_tie (hr : 4 ≤ r) (he : r%2=0) : ∃ N, ∀ n ≥ N, ∀ g h, wins r n g h → ∀ k, n=(r+2)*k+2*r → g.Perm [r,r,r,n-3*r] → h.Perm (List.replicate k (r+2) ++ [r,r]) → False := by sorry
theorem optimal_sequence (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) (had : ∀ᶠ i in atTop, wins r (m i) (G i) (H i)) (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) : (∀ᶠ i in atTop, proposed r (m i) (G i) (H i) ∧ P (H i) (G i) < P (G i) (H i)) ∧ Tendsto (fun i => OmissionLimit.center (m i) (d i)) atTop (𝓝 (-log (u r))) := by sorry
theorem eventually_proposed (hr : 4 ≤ r) (he : Even r) : ∃ N, ∀ n ≥ N, Even n → ∀ g h, wins r n g h → proposed r n g h ∧ P h g < P g h := by sorry
theorem exchange {u : ℝ} : u = R g h → u = R h g := by sorry
theorem orient (hg : admits r true n g) (hh : admits r true n h) (eq : Rmax r true n = R g h) : wins r n g h ∨ wins r n h g := by sorry
theorem transfer (hr : 4 ≤ r) (hw : wins r n g h) (p : g.Perm a) (q : h.Perm b) : wins r n a b := by sorry
theorem unique_maximum (hr : 4 ≤ r) (he : Even r) : ∃ N, ∀ n ≥ N, Even n → (∃ g h, proposed r n g h) ∧ ∀ a b, (admits r true n a ∧ admits r true n b ∧ Rmax r true n = R a b) ↔ proposed r n a b ∨ proposed r n b a := by sorry
end Coupon.Packing
namespace Coupon.Four
open Diameter ProbabilityBridge DrawBridge TailWords Real
theorem local_identity (y : ℝ) (a j : ℕ) (ha : a%2=0) : Coupon.cycle y a * Coupon.cycle y (a+(j+4)) - Coupon.cycle y (a+2) * Coupon.cycle y (a+2+j) = y^(a+1)*Coupon.cycle y (j+3) + y^(a+2)*Coupon.cycle y (j+1) := by sorry
theorem shift_counts (g : List ℕ) (a j d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (he : a%2=0) : (Unions.successes (g++[a,a+(j+4)]) d:ℝ) - Unions.successes (g++[a+2,a+2+j]) d = (Unions.successes (blocks g (a+1) (j+3)) d:ℝ) + Unions.successes (blocks g (a+2) (j+1)) d := by sorry
theorem shift (g : List ℕ) (a j d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (he : a%2=0) : probability (g++[a+2,a+2+j]) d ≤ probability (g++[a,a+(j+4)]) d := by sorry
theorem to_four (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 4 ≤ a) (he : a%2=0) (hb : a ≤ b) : probability (g++[a,b]) d ≤ probability (g++[4,a+b-4]) d := by sorry
theorem signed_pair (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (hb : a ≤ b) : probability (g++[a,b]) d - probability (g++[a+b]) d = factor a b * term (g.sum+(a+b)) g a b d := by sorry
theorem odd_merge (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (he : a%2 ≠ 0) (hb : a ≤ b) : probability (g++[a,b]) d ≤ probability (g++[a+b]) d := by sorry
theorem split_four (g : List ℕ) (n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : 8 ≤ n) : probability (g++[n]) d ≤ probability (g++[4,n-4]) d := by sorry
theorem reduce_pair (p x : List ℕ) (a b d : ℕ) (hp : ∀ i ∈ p, 0 < i) (hx : ∀ i ∈ x, 3 ≤ i) (ha : 3 ≤ a) (hb : 3 ≤ b) : probability (p++a::b::x) d ≤ probability (p++(a+b)::x) d ∨ (8 ≤ a+b ∧ probability (p++a::b::x) d ≤ probability (p++4::(a+b-4)::x) d) := by sorry
theorem pack_step (n : ℕ) (hn : 4 ≤ n) : (4::pack 4 n).Perm (pack 4 (4+n)) := by sorry
theorem pack_pos (n : ℕ) (hn : 4 ≤ n) : ∀ i ∈ pack 4 n, 0 < i := by sorry
theorem common (d k : ℕ) (p g : List ℕ) (hp : ∀ i ∈ p, 0 < i) (hg : ∀ i ∈ g, 3 ≤ i) (hn : 4 ≤ g.sum) (hk : g.sum+g.length < k) : probability (p++g) d ≤ probability (p++pack 4 g.sum) d := by sorry
theorem simultaneous (n : ℕ) (hn : 4 ≤ n) : admits 3 false n (pack 4 n) ∧ ∀ g, admits 3 false n g → ∀ d, probability g d ≤ probability (pack 4 n) d := by sorry
end Coupon.Four
namespace Coupon.Boundary
open Filter Real Unions OmissionLimit ProbabilityBridge
open scoped Classical Topology
theorem term_eq_word_count (g : List ℕ) (a b n d : ℕ) (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) : DrawBridge.term n g a b d = (successes (TailWords.blocks g a (b-a)) d : ℝ) / (n:ℝ)^d := by sorry
theorem term_eq_coefficient (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) : DrawBridge.term n g a b d = TailKernel.kernel g a (b-a) d / (n:ℝ)^d := by sorry
theorem term_cut (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) (hd : 2*d < n) : DrawBridge.term n g a b d = 0 := by sorry
def T (n : ℕ) (S : List ℕ) (j d : ℕ) : ℝ := (d.factorial:ℝ) * (iteratedDeriv d (fun t : ℝ => (exp t-1)^j * coverProduct (exp t-1) S) 0 / d.factorial) / (n:ℝ)^d
def short (S : List ℕ) := S.filter (fun x => decide (x < 3))
def long (S : List ℕ) := S.filter (fun x => !(decide (x < 3)))
def valid (n j : ℕ) (S : List ℕ) : Prop := n = 2*j+S.sum ∧ (∀ i ∈ S, 0 < i) ∧ (short S).length ≤ 1
def alphabet (j : ℕ) (S : List ℕ) := List.replicate j 1 ++ S
theorem alphabet_size (n j : ℕ) (S : List ℕ) (he : n = 2*j+S.sum) : (alphabet j S).sum = n-j := by sorry
theorem direct (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) : T n S j d = DrawBridge.term n S j j d := by sorry
theorem kernelword (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) : T n S j d = ((↑(n-j):ℝ)/n)^d * probability (alphabet j S) d := by sorry
theorem word_count (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) : T n S j d = (successes (alphabet j S) d : ℝ) / (n:ℝ)^d := by sorry
theorem cutoff (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) (hd : 2*d < n) : T n S j d = 0 := by sorry
theorem decompose (n j : ℕ) (S : List ℕ) (h : valid n j S) : (short S).sum ≤ 2 ∧ S.Perm (TailTrace.rest (long S) (short S).sum) ∧ (∀ i ∈ long S, 3 ≤ i) ∧ n = j+(j+(short S).sum)+(long S).sum := by sorry
theorem as_term (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) : T n S j d = DrawBridge.term n (long S) j (j+(short S).sum) d := by sorry
theorem from_term (g : List ℕ) (a b n : ℕ) (hg : ∀ i ∈ g, 3 ≤ i) (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) : valid n a (TailTrace.rest g (b-a)) ∧ ∀ d, T n (TailTrace.rest g (b-a)) a d = DrawBridge.term n g a b d := by sorry
theorem uniform (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (S : List ℕ), valid n s S →
      |(n:ℝ)^((s:ℝ)/2) * T n S s d - MaxProfile.q s (exp (-center n d))| < ε := by sorry
theorem bounded (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d j : ℕ) (S : List ℕ), s ≤ j → valid n j S → (n:ℝ)^((s:ℝ)/2) * T n S j d ≤ C := by sorry
set_option bootstrap.genMatcherCode false in
def ignored : List ℕ → List ℕ
  | [] => []
  | a::g => (if a < 3 then List.range a else []) ++ (ignored g).map (a+·)
theorem ignored_length (g : List ℕ) : (ignored g).length = (short g).sum := by sorry
theorem ignored_mem (g : List ℕ) (i : ℕ) : i ∈ ignored g ↔ ∃ p a t, g = p ++ a::t ∧ a < 3 ∧ p.sum ≤ i ∧ i < p.sum+a := by sorry
theorem ignored_lt (g : List ℕ) (i : ℕ) (hi : i ∈ ignored g) : i < g.sum := by sorry
theorem ignored_size (n j : ℕ) (S : List ℕ) (h : valid n j S) : (ignored (alphabet j S)).length ≤ j+2 := by sorry
open WordMoment Window42
def relaxed {n : ℕ} (g : List ℕ) (w : List (Fin n)) : Prop := ∀ v : Fin g.sum, v.val ∉ ignored g → left g v ∈ w.map Fin.val ∨ right g v ∈ w.map Fin.val
def loose (g : List ℕ) (n d : ℕ) : ℝ := ∑ w, weight n d w * (if relaxed g w.val then 1 else 0)
theorem drop_tests (g : List ℕ) (m d : ℕ) (sz : g.sum = m) : 0 ≤ loose g m d - probability g d ∧ loose g m d - probability g d ≤ ((ignored g).length:ℝ) * miss m d 1 := by sorry
theorem omission_error (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) : 0 ≤ loose (alphabet j S) (n-j) d - probability (alphabet j S) d ∧ loose (alphabet j S) (n-j) d - probability (alphabet j S) d ≤ ((j:ℝ)+2) * (1-1/(↑(n-j):ℝ))^d := by sorry
variable {ι : Type*} {l : Filter ι} {n d j : ι → ℕ} {S : ι → List ℕ}
theorem omission_limit (s : ℕ) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, valid (n i) s (S i)) {L : ℝ} (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) : Tendsto (fun i => loose (alphabet s (S i)) (n i-s) (d i) - probability (alphabet s (S i)) (d i)) l (𝓝 0) := by sorry
theorem early (s : ℕ) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, s ≤ j i ∧ valid (n i) (j i) (S i)) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l atTop) : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * T (n i) (S i) (j i) (d i)) l (𝓝 0) := by sorry
theorem late {s : ℕ} (hs : 0 < s) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, s ≤ j i ∧ valid (n i) (j i) (S i)) (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * T (n i) (S i) (j i) (d i)) l (𝓝 0) := by sorry
end Coupon.Boundary
namespace Coupon.Coloring
open Unions Isolated Diameter
variable {g : List ℕ} {n : ℕ}
def adjacent (g : List ℕ) (i j : Fin g.sum) : Prop := after g i = j ∨ after g j = i
def bipartite (g : List ℕ) : Prop := ∃ c : Fin g.sum → Bool, ∀ i, c i ≠ c (after g i)
def triangle (g : List ℕ) : Prop := ∃ x y z : Fin g.sum, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ adjacent g x y ∧ adjacent g y z ∧ adjacent g z x
theorem adjacent_coloring (g : List ℕ) : bipartite g ↔ ∃ c : Fin g.sum → Bool, ∀ i j, adjacent g i j → c i ≠ c j := by sorry
theorem alternating (c : ℕ → Bool) (h : ∀ i < (n::g).sum, c i ≠ c (following (n::g) i)) (i : ℕ) (hi : i < n) : c i = c 0 ↔ i % 2 = 0 := by sorry
theorem coloring_forces_even (g : List ℕ) (c : ℕ → Bool) (h : ∀ i < g.sum, c i ≠ c (following g i)) : ∀ j ∈ g, Even j := by sorry
theorem successor_parity (g : List ℕ) (he : ∀ j ∈ g, Even j) (i : ℕ) (hi : i < g.sum) : i % 2 ≠ following g i % 2 := by sorry
theorem bipartite_iff (g : List ℕ) : bipartite g ↔ ∀ j ∈ g, Even j := by sorry
theorem close_triangle {x y z : Fin g.sum} (xy : after g x = y) (yz : adjacent g y z) (zx : adjacent g z x) (hyz : y ≠ z) (hzx : z ≠ x) : after g (after g (after g x)) = x := by sorry
def returns (g : List ℕ) : Prop := ∃ i < g.sum, following g i ≠ i ∧ following g (following g (following g i)) = i
theorem triangle_iff_returns (g : List ℕ) : triangle g ↔ returns g := by sorry
theorem head_return {i : ℕ} (hi : i < n) (hne : following (n::g) i ≠ i) (h : following (n::g) (following (n::g) (following (n::g) i)) = i) : n = 3 := by sorry
theorem returns_iff (g : List ℕ) : returns g ↔ 3 ∈ g := by sorry
theorem triangle_iff (g : List ℕ) : triangle g ↔ 3 ∈ g := by sorry
theorem bipartite_class (n : ℕ) (g : List ℕ) : admits 3 false n g ∧ bipartite g ↔ admits 4 true n g := by sorry
theorem triangle_free_class (n : ℕ) (g : List ℕ) : admits 3 false n g ∧ ¬triangle g ↔ admits 4 false n g := by sorry
end Coupon.Coloring
namespace Coupon.ContextTail
open Real Filter ProbabilityBridge OmissionLimit
open scoped Topology
variable {g h : List ℕ} {n d : ℕ} {b η ε : ℝ}
theorem density (hn : 15 ≤ n) (size : g.sum = n) (hg : ∀ i ∈ g, 3 ≤ i) (hd : (d:ℝ)/n ≤ b) : probability g d ≤ exp (-(n:ℝ) * exp (-4*b) / 5) := by sorry
theorem larger (hn : 15 ≤ n) (sg : g.sum = n) (sh : h.sum = n) (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (hd : (d:ℝ)/n ≤ b) : max (probability g d) (probability h d) ≤ exp (-(n:ℝ)*exp (-4*b)/5) := by sorry
theorem cdf (he : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) → ∀ d : ℕ, |probability g d - exp (-exp (-center n d))| < ε := by sorry
theorem concentration (hη : 0 < η) (he : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) → ∀ d : ℕ, ((d:ℝ) ≤ (1-η)*((n:ℝ)*log n/2) → probability g d < ε) ∧ ((1+η)*((n:ℝ)*log n/2) ≤ d → 1-ε < probability g d) := by sorry
theorem interval (hη : 0 < η) (hη' : η ≤ 1) (he : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) → 1-ε < probability g ⌊(1+η)*((n:ℝ)*log n/2)⌋₊ - probability g ⌊(1-η)*((n:ℝ)*log n/2)⌋₊ := by sorry
theorem interval_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ} {G : ι → List ℕ} (hη : 0 < η) (hη' : η ≤ 1) (hn : Tendsto n l atTop) (hg : ∀ᶠ i in l, (G i).sum = n i ∧ ∀ x ∈ G i, 3 ≤ x) : Tendsto (fun i => probability (G i) ⌊(1+η)*((n i:ℝ)*log (n i)/2)⌋₊ - probability (G i) ⌊(1-η)*((n i:ℝ)*log (n i)/2)⌋₊) l (𝓝 1) := by sorry
end Coupon.ContextTail
