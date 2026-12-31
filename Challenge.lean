module
public import Mathlib.Algebra.BigOperators.Fin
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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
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
namespace Coupon.Diameter
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
end Coupon.Diameter
namespace Coupon.Diameter
open Filter
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def pack (m n : ℕ) : List ℕ := (m + n%m) :: List.replicate (n/m-1) m
end Coupon.Diameter
namespace Coupon.Orbit
open Function Isolated Unions
variable {V : Type*} {m : ℕ}
def advance (i : Fin m) : Fin m := ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem extract [Finite V] (σ : Equiv.Perm V) (h : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) (v : V) : ∃ m : ℕ, 3 ≤ m ∧ ∃ f : Fin m → V, Injective f ∧ ∀ i, σ (f i) = f (advance i) := by sorry
theorem restrict_complement [Finite V] (σ : Equiv.Perm V) (s : Set V) (hs : ∀ x ∈ s, σ x ∈ s) : ∃ τ : Equiv.Perm ↥(sᶜ : Set V), ∀ x, (τ x).val = σ x.val := by sorry
theorem prepend (σ : Equiv.Perm V) (f : Fin m → V) (hf : Injective f) (step : ∀ i, σ (f i) = f (advance i)) (g : List ℕ) (e : Fin g.sum ≃ ↥((Set.range f)ᶜ : Set V)) (tail : ∀ j, σ (e j).val = (e (after g j)).val) : ∃ t : Fin (m::g).sum ≃ V, ∀ i, σ (t i) = t (after (m::g) i) := by sorry
theorem decomposition_aux (n : ℕ) : ∀ {W : Type*} [Fintype W], Fintype.card W ≤ n → ∀ (σ : Equiv.Perm W), (∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) → ∃ (g : List ℕ) (e : Fin g.sum ≃ W), (∀ i ∈ g, 3 ≤ i) ∧ ∀ i, σ (e i) = e (after g i) := by sorry
theorem decomposition [Finite V] (σ : Equiv.Perm V) (h : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) : ∃ (g : List ℕ) (e : Fin g.sum ≃ V), (∀ i ∈ g, 3 ≤ i) ∧ ∀ i, σ (e i) = e (after g i) := by sorry
end Coupon.Orbit
namespace Coupon.Orbit
open Function Isolated Unions
theorem period_map {U V : Type*} {s : U → U} {t : V → V} (f : U → V) (hinj : Injective f) (hf : Semiconj f s t) (i : U) : minimalPeriod t (f i) = minimalPeriod s i := by sorry
theorem advance_val {m : ℕ} (i : Fin m) (k : ℕ) : (advance^[k] i).val = (i.val + k) % m := by sorry
theorem advance_period {m : ℕ} (i : Fin m) : minimalPeriod advance i = m := by sorry
theorem head_period {m : ℕ} (g : List ℕ) (i : Fin m) : minimalPeriod (after (m::g)) (Fin.castAdd g.sum i) = m := by sorry
theorem tail_period (m : ℕ) (g : List ℕ) (i : Fin g.sum) : minimalPeriod (after (m::g)) (Fin.natAdd m i) = minimalPeriod (after g) i := by sorry
theorem points (g : List ℕ) (k : ℕ) : (∑ i : Fin g.sum, if minimalPeriod (after g) i = k then 1 else 0) = g.count k * k := by sorry
theorem perm_of_period {g h : List ℕ} (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i) (f : Fin g.sum ≃ Fin h.sum) (hf : ∀ i, minimalPeriod (after h) (f i) = minimalPeriod (after g) i) : g.Perm h := by sorry
theorem perm_of_conjugate {g h : List ℕ} (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i) (f : Fin g.sum ≃ Fin h.sum) (hf : ∀ i, f (after g i) = after h (f i)) : g.Perm h := by sorry
theorem period_adjacent {U V : Type*} {s : U → U} {t : V → V} (f : U → V) (hi : Injective f) (ht : Injective t) (hs : ∀ i, s (s i) ≠ i) (hf : ∀ i, t (f i) = f (s i) ∨ t (f (s i)) = f i) (i : U) : minimalPeriod t (f i) = minimalPeriod s i := by sorry
theorem perm_of_adjacent {g h : List ℕ} (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (f : Fin g.sum ≃ Fin h.sum) (hf : ∀ i, after h (f i) = f (after g i) ∨ after h (f (after g i)) = f i) : g.Perm h := by sorry
end Coupon.Orbit
namespace Coupon.Orbit
open Function Isolated Unions
theorem join_step (m : ℕ) (g : List ℕ) : Semiconj (finSumFinEquiv : Fin m ⊕ Fin g.sum ≃ Fin (m::g).sum) (Sum.map advance (after g)) (after (m::g)) := by sorry
theorem split_step (m : ℕ) (g : List ℕ) : Semiconj (finSumFinEquiv : Fin m ⊕ Fin g.sum ≃ Fin (m::g).sum).symm (after (m::g)) (Sum.map advance (after g)) := by sorry
def swap_first (a b : ℕ) (g : List ℕ) : Fin a ⊕ (Fin b ⊕ Fin g.sum) ≃ Fin b ⊕ (Fin a ⊕ Fin g.sum) := (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
theorem swap_step (a b : ℕ) (g : List ℕ) : Semiconj (swap_first a b g) (Sum.map advance (Sum.map advance (after g))) (Sum.map advance (Sum.map advance (after g))) := by sorry
theorem lift_step {A B : Type} {s : A → A} {t : B → B} (a : ℕ) (e : A ≃ B) (he : Semiconj e s t) : Semiconj (Equiv.sumCongr (Equiv.refl (Fin a)) e) (Sum.map advance s) (Sum.map advance t) := by sorry
theorem conjugate_of_perm {g h : List ℕ} (p : g.Perm h) : ∃ e : Fin g.sum ≃ Fin h.sum, ∀ i, e (after g i) = after h (e i) := by sorry
theorem incidence_step (g : List ℕ) (i j : Fin g.sum) : incident g i.val j ↔ j = i ∨ after g j = i := by sorry
theorem relabel_of_perm {g h : List ℕ} {E V E' V' : Type*} {I : E → V → Prop} {J : E' → V' → Prop} (e : Fin g.sum ≃ E) (f : Fin g.sum ≃ V) (e' : Fin h.sum ≃ E') (f' : Fin h.sum ≃ V') (p : g.Perm h) (a : ∀ i j, I (e i) (f j) ↔ incident g i.val j) (b : ∀ i j, J (e' i) (f' j) ↔ incident h i.val j) : ∃ (u : E ≃ E') (v : V ≃ V'), ∀ i j, I i j ↔ J (u i) (v j) := by sorry
end Coupon.Orbit
namespace Coupon.Relabel
open Unions Words
open scoped Classical
variable {V E : Type*} {I : E → V → Prop} {d n : ℕ}
def full (incident : E → V → Prop) (w : Fin d → E) : Prop := ∀ v, ∃ t, incident (w t) v
def favorable (incident : E → V → Prop) (d : ℕ) : ℕ := Nat.card {w : Fin d → E // full incident w}
def P (incident : E → V → Prop) (d : ℕ) : ℝ := (favorable incident d : ℝ) / Nat.card (Fin d → E)
def encode (e : Fin n ≃ E) (w : Fin d → E) := List.ofFn fun t => (e.symm (w t)).val
theorem encode_mem (e : Fin n ≃ E) (w : Fin d → E) : encode e w ∈ words (List.range n) d := by sorry
theorem encode_injective (e : Fin n ≃ E) : Function.Injective (encode (d := d) e) := by sorry
theorem encode_onto (e : Fin n ≃ E) (x : List ℕ) (hx : x ∈ words (List.range n) d) : ∃ w : Fin d → E, encode e w = x := by sorry
theorem transport (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E) (h : ∀ i j : Fin g.sum, I (e i) (f j) ↔ incident g i.val j) (w : Fin d → E) : full I w ↔ covered (left g) (right g) (seen (encode e w)) := by sorry
def accepted (g : List ℕ) (d : ℕ) := (words (List.range g.sum) d).filter fun x => decide (covered (left g) (right g) (seen x))
theorem favorable_count (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E) (h : ∀ i j : Fin g.sum, I (e i) (f j) ↔ incident g i.val j) (d : ℕ) : favorable I d = Unions.successes g d := by sorry
theorem total (e : Fin n ≃ E) (d : ℕ) : Nat.card (Fin d → E) = n^d := by sorry
theorem equal {incident : E → V → Prop} (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E) (h : ∀ i j : Fin g.sum, incident (e i) (f j) ↔ Unions.incident g i.val j) (d : ℕ) : P incident d = ProbabilityBridge.probability g d := by sorry
end Coupon.Relabel
namespace Coupon.Sides
open Function
variable {X B : Type*}
def pairs (f : X → B) : Prop := ∀ b, ∃ u v, u ≠ v ∧ ∀ x, f x = b ↔ x = u ∨ x = v
theorem other_unique {f : X → B} (h : pairs f) (x : X) : ∃! y, f y = f x ∧ y ≠ x := by sorry
def other {f : X → B} (h : pairs f) (x : X) : X := Classical.choose (other_unique h x)
theorem same {f : X → B} (h : pairs f) (x : X) : f (other h x) = f x := by sorry
theorem different {f : X → B} (h : pairs f) (x : X) : other h x ≠ x := by sorry
theorem other_iff {f : X → B} (h : pairs f) (x y : X) : f y = f x ↔ y = x ∨ y = other h x := by sorry
theorem twice {f : X → B} (h : pairs f) : Involutive (other h) := by sorry
theorem transversal {f : X → B} (h : pairs f) {pick : X → Prop} (hp : ∀ x, pick (other h x) ↔ ¬ pick x) (b : B) : ∃! x, f x = b ∧ pick x := by sorry
theorem no_reflection {a b : X → X} (ha : Involutive a) (hb : Involutive b) (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) (x : X) (k : ℕ) : (b ∘ a)^[k] x ≠ a x := by sorry
def orbit (f : X → X) (x : X) : Set X := Set.range fun k : ℕ => f^[k] x
theorem orbit_step [Finite X] {f : X → X} (hf : Injective f) (x : X) : orbit f (f x) = orbit f x := by sorry
def select (s t : Set X) : Set X := Classical.choose (show ({s,t} : Set (Set X)).Nonempty from ⟨s,Set.mem_insert _ _⟩)
theorem select_flip {s t : Set X} (h : s ≠ t) : select t s = t ↔ ¬ select s t = s := by sorry
theorem orientation [Finite X] {a b : X → X} (ha : Involutive a) (hb : Involutive b) (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) : ∃ pick : X → Prop, (∀ x, pick (a x) ↔ ¬pick x) ∧ (∀ x, pick (b x) ↔ ¬pick x) := by sorry
end Coupon.Sides
namespace Coupon.Packets
open Sides
variable {V E : Type*} {I : E → V → Prop}
structure Valid (I : E → V → Prop) : Prop where
  packet : ∀ e, ∃ u v, u ≠ v ∧ ∀ w, I e w ↔ w = u ∨ w = v
  coupon : ∀ v, ∃ e f, e ≠ f ∧ ∀ a, I a v ↔ a = e ∨ a = f
  distinct : ∀ e f, (∀ v, I e v ↔ I f v) → e = f
abbrev Inc (I : E → V → Prop) := {p : E × V // I p.1 p.2}
def edge (x : Inc I) : E := x.val.1
def vertex (x : Inc I) : V := x.val.2
theorem inc_eq {x y : Inc I} (e : edge x = edge y) (v : vertex x = vertex y) : x = y := by sorry
theorem edge_pairs (h : Valid I) : Sides.pairs (edge (I := I)) := by sorry
theorem vertex_pairs (h : Valid I) : Sides.pairs (vertex (I := I)) := by sorry
theorem endpoints (h : Valid I) (x : Inc I) (v : V) : I (edge x) v ↔ v = vertex x ∨ v = vertex (other (edge_pairs h) x) := by sorry
theorem orient [Finite V] [Finite E] (h : Valid I) : ∃ (σ : Equiv.Perm V) (p : V ≃ E), (∀ v, σ v ≠ v ∧ σ (σ v) ≠ v) ∧ ∀ v w, I (p v) w ↔ w = v ∨ w = σ v := by sorry
end Coupon.Packets
namespace Coupon.Packets
open Isolated Unions Diameter
variable {V E : Type*} {I : E → V → Prop}
def model (g : List ℕ) (i j : Fin g.sum) : Prop := incident g i.val j
theorem model_adj (g : List ℕ) (i j : Fin g.sum) : model g i j ↔ j = i ∨ after g j = i := by sorry
theorem model_valid (g : List ℕ) (hg : ∀ i ∈ g, 3 ≤ i) : Valid (model g) := by sorry
theorem model_probability (g : List ℕ) : Relabel.P (model g) = ProbabilityBridge.probability g := by sorry
def represents (I : E → V → Prop) (g : List ℕ) : Prop := ∃ (f : Fin g.sum ≃ V) (p : Fin g.sum ≃ E), ∀ i j, I (p i) (f j) ↔ model g i j
theorem transfer {g : List ℕ} (h : represents I g) : Relabel.P I = ProbabilityBridge.probability g := by sorry
theorem decompose [Finite V] [Finite E] (h : Valid I) : ∃ g : List ℕ, (∀ i ∈ g, 3 ≤ i) ∧ represents I g := by sorry
theorem sizes {g : List ℕ} (h : represents I g) : Nat.card E = g.sum ∧ Nat.card V = g.sum := by sorry
theorem all_draws [Finite V] [Finite E] (h : Valid I) : ∃ g, admits 3 false (Nat.card V) g ∧ Nat.card E = Nat.card V ∧ represents I g ∧ ∀ d, Relabel.P I d = ProbabilityBridge.probability g d := by sorry
theorem marginal [Finite V] [Finite E] (h : Valid I) (v : V) : (Nat.card {e // I e v} : ℝ) / Nat.card E = 2 / (Nat.card V:ℝ) := by sorry
theorem full_class (n : ℕ) (q : ℕ → ℝ) : (∃ I : Fin n → Fin n → Prop, Valid I ∧ q = Relabel.P I) ↔ ∃ g, admits 3 false n g ∧ q = ProbabilityBridge.probability g := by sorry
theorem permitted_class (m n : ℕ) (evenOnly : Bool) (hm : 3 ≤ m) (q : ℕ → ℝ) : (∃ I : Fin n → Fin n → Prop, Valid I ∧ q = Relabel.P I ∧ ∃ g, represents I g ∧ ∀ i ∈ g, m ≤ i ∧ (evenOnly = true → Even i)) ↔ ∃ g, admits m evenOnly n g ∧ q = ProbabilityBridge.probability g := by sorry
end Coupon.Packets
namespace Coupon.Packets
open Isolated Diameter
variable {V E : Type*} {I : E → V → Prop} {g h : List ℕ}
theorem adjacent (hg : ∀ i ∈ g, 3 ≤ i) (eg : represents I g) (eh : represents I h) : ∃ f : Fin g.sum ≃ Fin h.sum, ∀ i, after h (f i) = f (after g i) ∨ after h (f (after g i)) = f i := by sorry
theorem unique (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (eg : represents I g) (eh : represents I h) : g.Perm h := by sorry
theorem invariant (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (eg : represents I g) (eh : represents I h) : (∀ i, g.count i = h.count i) ∧ (∀ m evenOnly n, admits m evenOnly n g ↔ admits m evenOnly n h) := by sorry
theorem relabel_iff {V' E' : Type*} {J : E' → V' → Prop} (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (eg : represents I g) (eh : represents J h) : (∃ (u : E ≃ E') (v : V ≃ V'), ∀ i j, I i j ↔ J (u i) (v j)) ↔ g.Perm h := by sorry
end Coupon.Packets
namespace Coupon.Packets
open Diameter ProbabilityBridge Filter
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def allowed (m : ℕ) (evenOnly : Bool) {n : ℕ} (I : Fin n → Fin n → Prop) : Prop := Valid I ∧ ∃ g, represents I g ∧ ∀ i ∈ g, m ≤ i ∧ (evenOnly = true → Even i)
theorem profile_sets (hm : 3 ≤ m) : {q | ∃ I : Fin n → Fin n → Prop, allowed m evenOnly I ∧ q = Relabel.P I} = {q | ∃ g, admits m evenOnly n g ∧ q = probability g} := by sorry
theorem allowed_all (I : Fin n → Fin n → Prop) : allowed 3 false I ↔ Valid I := by sorry
theorem D_packets (hm : 3 ≤ m) (n : ℕ) (evenOnly : Bool) : D m evenOnly n = sSup {x : ℝ | ∃ (I J : Fin n → Fin n → Prop) (d : ℕ), allowed m evenOnly I ∧ allowed m evenOnly J ∧ x = Relabel.P I d - Relabel.P J d} := by sorry
def directed (p q : ℕ → ℝ) : ℝ := sSup {x : ℝ | ∃ d, x = p d - q d}
def reversal (p q : ℕ → ℝ) : ℝ := min (directed p q) (directed q p)
theorem R_packets (hm : 3 ≤ m) (n : ℕ) (evenOnly : Bool) : Rmax m evenOnly n = sSup {x : ℝ | ∃ I J : Fin n → Fin n → Prop, allowed m evenOnly I ∧ allowed m evenOnly J ∧ x = reversal (Relabel.P I) (Relabel.P J)} := by sorry
def coefficients (m : ℕ) (evenOnly : Bool) (n : ℕ) : Set ℝ := {x | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = (g.count m:ℝ)/n - (h.count m:ℝ)/n}
theorem coefficient_max (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : IsGreatest (coefficients m evenOnly n) (sSup (coefficients m evenOnly n)) := by sorry
theorem coefficient_limit {ι : Type*} {l : Filter ι} {order : ι → ℕ} (hm : 0 < m) (hp : evenOnly = true → Even m) (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) : Tendsto (fun i => sSup (coefficients m evenOnly (order i))) l (𝓝 (1 / (m:ℝ))) := by sorry
end Coupon.Packets
