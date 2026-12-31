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
namespace Coupon.GapUniform
open Filter Real Set OmissionLimit MaxProfile DrawBridge
open scoped Topology
variable {n d b : ℕ → ℕ} {g : ℕ → List ℕ}
end Coupon.GapUniform
namespace Coupon.Diameter
open ProbabilityBridge
def admits (m : ℕ) (evenOnly : Bool) (n : ℕ) (g : List ℕ) : Prop := g.sum = n ∧ ∀ x ∈ g, m ≤ x ∧ (evenOnly = true → Even x)
def P (g h : List ℕ) : ℝ := sSup {x : ℝ | ∃ d, x = probability g d - probability h d}
def R (g h : List ℕ) : ℝ := min (P g h) (P h g)
def D (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = probability g d - probability h d}
def Rmax (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ := sSup {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = R g h}
variable {n m : ℕ} {evenOnly : Bool}
end Coupon.Diameter
namespace Coupon.Diameter
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
end Coupon.Diameter
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
theorem geometric {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) (q : ℕ) : (∑ i ∈ Finset.range q, 2 * e^(i+1)) ≤ 2/3 := by sorry
theorem decay (n e : ℝ) (K : ℕ → ℝ) (q : ℕ) (hn : 0 < n) (hp : 0 ≤ e) (h : ∀ i, i < q → 0 < K i ∧ K (i+1)/K i ≤ e/n) (i : ℕ) (hi : i ≤ q) : n^i*K i ≤ e^i*K 0 := by sorry
theorem leading (n e : ℝ) (K b : ℕ → ℝ) (q : ℕ) (hn : 0 < n) (hp : 0 ≤ e) (he : e ≤ 1/4) (hk : ∀ i, i ≤ q → 0 < K i) (h : ∀ i, i < q → K (i+1)/K i ≤ e/n) (h₀ : 1 ≤ b 0) (hb : ∀ i, 0 < i → i ≤ q → |b i| ≤ 2*n^i) : 0 < ∑ i ∈ Finset.range (q+1), b i * K i := by sorry
def sequence (g : List ℕ) (m k d i : ℕ) := kernel g (k+2*i) (m-2*(k+2*i)) d
theorem sign : ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m k d : ℕ) (b : ℕ → ℝ), n = m+g.sum → 2*k ≤ m → start n 20 ≤ d → 1 ≤ b 0 → (∀ i : ℕ, 0 < i → i ≤ (m-2*k)/4 → |b i| ≤ 2*(n:ℝ)^i) → 0 < ∑ i ∈ Finset.range ((m-2*k)/4+1), b i * sequence g m k d i := by sorry
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
def choices (g : List ℕ) (j : ℕ) := (pairs g).countP (fun p => decide (p.2 = j))
theorem nil (j : ℕ) : choices [] j = if j=0 then 1 else 0 := by sorry
theorem cons (g : List ℕ) (r j : ℕ) : choices (r::g) j = choices g j + if r ≤ j then choices g (j-r) else 0 := by sorry
theorem max_count (k s j : ℕ) (g : List ℕ) (hg : ∀ r ∈ g, k ≤ r) (hj : j < (s+1)*k) : choices g j ≤ (g.length+1)^s := by sorry
theorem empty (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) : choices g 0 = 1 := by sorry
theorem below (g : List ℕ) (k j : ℕ) (hg : ∀ i ∈ g, k ≤ i) (p : 0 < j) (l : j < k) : choices g j = 0 := by sorry
theorem first (g : List ℕ) (k : ℕ) (hk : 0 < k) (hg : ∀ i ∈ g, k ≤ i) : choices g k = g.count k := by sorry
theorem coarse (g : List ℕ) (k : ℕ) (hk : 4 ≤ k) (hg : ∀ i ∈ g, k ≤ i) : 4*g.length ≤ g.sum := by sorry
theorem bound (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k) (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) (hi : 0 < i) : choices g (k+2*i) ≤ n^i := by sorry
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
theorem diff_bound (l r : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hl : ∀ a ∈ l, k ≤ a) (hr : ∀ a ∈ r, k ≤ a)
    (ul : l.sum ≤ n) (ur : r.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    |diff l r (k+2*i)| ≤ 2*(n:ℝ)^i := by sorry
theorem dominant : ∀ᶠ n : ℕ in atTop, ∀ (g l r : List ℕ) (k d : ℕ), n = l.sum+g.sum → r.sum = l.sum → 4 ≤ k → 2*k ≤ l.sum → (∀ a ∈ l, k ≤ a) → (∀ a ∈ r, k ≤ a) → r.count k < l.count k → TailWindow.start n 20 ≤ d → 0 < ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * TailSign.sequence g l.sum k d i := by sorry
theorem sharp (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k) (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) : choices g (k+2*i) ≤ n^(1+2*i/k) := by sorry
theorem sum_small {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) : 2 * (∑' i : ℕ, e^(i+1)) < 1 := by sorry
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
theorem member (g : List ℕ) (p : ℕ × ℕ) (h : p ∈ pairs g) : p.1+p.2 = g.sum := by sorry
theorem flipped (g : List ℕ) : ((pairs g).map Prod.swap).Perm (pairs g) := by sorry
theorem mirror (g : List ℕ) (j : ℕ) (h : j ≤ g.sum) : choices g (g.sum-j) = choices g j := by sorry
theorem parity (g : List ℕ) (hg : ∀ r ∈ g, r%2=0) (j : ℕ) (hj : j%2 ≠ 0) : choices g j = 0 := by sorry
theorem group (u v : ℂ) (m : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1+p.2 = m) : termSum (fun p => u^p.1*v^p.2) l = ∑ j ∈ Finset.range (m+1), (l.countP fun p => decide (p.2=j) : ℂ)*(u^(m-j)*v^j) := by sorry
theorem product (g : List ℕ) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) : coverProduct y g = ∑ j ∈ Finset.range (g.sum+1), (choices g j:ℂ)*(u^(g.sum-j)*v^j) := by sorry
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) := (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
theorem pack (F : ℕ → ℂ) (m : ℕ) : ∑ j ∈ Finset.range (m+1), F j = ∑ j ∈ Finset.range (m+1), fold m F j := by sorry
theorem roots (y : ℝ) : ∃ u v : ℂ, u+v=y ∧ u*v= -(y:ℂ) := by sorry
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) := (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
theorem signed (l r : List ℕ) (e : r.sum = l.sum) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) : coverProduct y l - coverProduct y r = ∑ i ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) i := by sorry
theorem even_term (l r : List ℕ) (e : r.sum = l.sum) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) (i : ℕ) (p : i%2=0) (hi : 2*i ≤ l.sum) : fold l.sum (part l r u v) i = (diff l r i:ℂ)*y^i* (if l.sum-2*i = 0 then 1 else Coupon.cycle y (l.sum-2*i)) := by sorry
theorem vanish (l r : List ℕ) (k j : ℕ) (e : r.sum = l.sum) (hk : 0 < k) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i) (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (h : j < k ∨ j%2 ≠ 0) (hj : 2*j ≤ l.sum) (u v : ℂ) : fold l.sum (part l r u v) j = 0 := by sorry
theorem restrict (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum) (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i) (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (u v : ℂ) : ∑ j ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) j = ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), fold l.sum (part l r u v) (k+2*i) := by sorry
theorem coe_cycle (y : ℝ) (r : ℕ) : ((Coupon.cycle y r:ℝ):ℂ) = Coupon.cycle (y:ℂ) r := by sorry
theorem coe_product (y : ℝ) (g : List ℕ) : ((Coupon.coverProduct y g:ℝ):ℂ) = Coupon.coverProduct (y:ℂ) g := by sorry
theorem real_difference (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum) (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i) (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (y : ℝ) : coverProduct y l - coverProduct y r = ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * y^(k+2*i) * (if l.sum-2*(k+2*i) = 0 then 1 else Coupon.cycle y (l.sum-2*(k+2*i))) := by sorry
end Coupon.TailPair
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
theorem append (y : ℝ) (g a : List ℕ) : Coupon.coverProduct y (g++a) = Coupon.coverProduct y g * Coupon.coverProduct y a := by sorry
theorem perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) : Coupon.coverProduct y g = Coupon.coverProduct y h := by sorry
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) := ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
theorem series (g l r : List ℕ) (k : ℕ) (e : r.sum = l.sum) (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k) (t : ℝ) : egf (sum g l r k) t (value g l r t) := by sorry
theorem unique {U V : ℕ → ℝ} {f : ℝ → ℝ} (a : ∀ t, egf U t (f t)) (b : ∀ t, egf V t (f t)) (d : ℕ) : U d = V d := by sorry
theorem actual (A B g l r : List ℕ) (k d : ℕ) (e : r.sum = l.sum) (ha : admissible A) (hb : admissible B) (pa : A.Perm (g++l)) (pb : B.Perm (g++r)) (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k) : (successes A d:ℝ) - successes B d = sum g l r k d := by sorry
end Coupon.TailDifference
namespace Coupon.Subset42
open Finset TailSubsets TailDifference TailKernel TailWords ProbabilityBridge Real
def V (l : List ℕ) (z : ℝ) := (l.map (fun a => 1 + z^a)).prod
theorem V_cons (l : List ℕ) (a : ℕ) (z : ℝ) : V (a::l) z = (1 + z^a) * V l z := by sorry
theorem V_pairs (l : List ℕ) (z : ℝ) : (V l z : ℂ) = termSum (fun p => (1:ℂ)^p.1*(z:ℂ)^p.2) (pairs l) := by sorry
theorem V_choices (l : List ℕ) (z : ℝ) : V l z = ∑ j ∈ range (l.sum+1), (choices l j:ℝ) * z^j := by sorry
theorem V_exp (l : List ℕ) (s : ℕ) (hl : good l s) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : V l z ≤ exp ((l.length:ℝ) * z^s) := by sorry
theorem budget (l : List ℕ) (s : ℕ) (hl : good l s) : s * l.count s ≤ l.sum := by sorry
theorem V_marked (l : List ℕ) (s : ℕ) (hs : s%2=0) (hl : good l s) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : V l z - 1 - (l.count s:ℝ) * z^s ≤ (((l.sum:ℝ) - s * (l.count s:ℝ)) * z^(s+2) + (l.count s:ℝ)^2 * z^(2*s)) * exp ((l.length:ℝ)*z^s) := by sorry
def T (n d : ℕ) (g : List ℕ) (N j : ℕ) := kernel g j (N-2*j) d / (n:ℝ)^d
theorem T_word (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i) : T n d g N j = (Unions.successes (blocks g j (N-2*j)) d:ℝ) / (n:ℝ)^d := by sorry
theorem T_draw (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : n = g.sum+N) (hp : 0 < j) (hj : 2*j ≤ N) : T n d g N j = DrawBridge.term n g j (N-j) d := by sorry
theorem single_zero (N j : ℕ) (hp : 0 < j) (hj : 2*j ≤ N) : choices [N] j = 0 := by sorry
theorem even_sum (l : List ℕ) (s : ℕ) (hl : good l s) : l.sum%2=0 := by sorry
theorem expansion (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g) (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum) (hN : 2*s ≤ l.sum) : probability (g++l) d - probability (g++[l.sum]) d = ∑ i ∈ range ((l.sum-2*s)/4+1), (choices l (s+2*i):ℝ) * T n d g l.sum (s+2*i) := by sorry
def J (s i : ℕ) := s+2*(i+1)
def remainder (g l : List ℕ) (n d s : ℕ) := ∑ i ∈ range ((l.sum-2*s)/4), (choices l (J s i):ℝ) * T n d g l.sum (J s i)
theorem H_exact (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g) (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum) (hN : 2*s ≤ l.sum) : probability (g++l) d - probability (g++[l.sum]) d = (l.count s:ℝ) * T n d g l.sum s + remainder g l n d s := by sorry
theorem G_exact (g : List ℕ) (n d r N : ℕ) (hg : Unions.admissible g) (hr : 0 < r) (he : r%2=0) (hn : n = g.sum+N) (hN : 2*r < N) : probability (g++[r,N-r]) d - probability (g++[N]) d = T n d g N r := by sorry
theorem difference (g l : List ℕ) (n d r s : ℕ) (hg : Unions.admissible g) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hl : good l s) (hn : n = g.sum+l.sum) (hN : 2*s ≤ l.sum) : probability (g++l) d - probability (g++[r,l.sum-r]) d = -T n d g l.sum r + (l.count s:ℝ) * T n d g l.sum s + remainder g l n d s := by sorry
def z (n d : ℕ) := exp (-(d:ℝ) / n)
theorem z_unit (n d : ℕ) : 0 < z n d ∧ z n d ≤ 1 := by sorry
theorem T_bound (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : n = g.sum+N) (hp : 0 < j) (hj : 2*j ≤ N) : 0 ≤ T n d g N j ∧ T n d g N j ≤ z n d ^ j := by sorry
theorem truncate (l : List ℕ) (s : ℕ) (hs : 0 < s) (hl : good l s) (hN : 2*s ≤ l.sum) (w : ℝ) (hw : 0 ≤ w) : (∑ i ∈ range ((l.sum-2*s)/4), (choices l (J s i):ℝ) * w^(J s i)) ≤ V l w - 1 - (l.count s:ℝ) * w^s := by sorry
def cost (n d s M h : ℕ) := ((M:ℝ) * z n d ^ (s+2) + (h:ℝ)^2 * z n d ^ (2*s)) * exp ((n:ℝ) * z n d ^ s)
theorem remainder_bound (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g) (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum) (hN : 2*s ≤ l.sum) : 0 ≤ remainder g l n d s ∧ remainder g l n d s ≤ cost n d s (n-s*l.count s) (l.count s) := by sorry
theorem T_merge (n d r N j : ℕ) (g : List ℕ) (he : r%2=0) (hN : 2*j+r < N) : T n d (r::g) N j = T n d g (r+N) j + T n d g (r+N) (j+r) := by sorry
def B (n d j : ℕ) := T n d [] n j
theorem common_bound (n d r N j : ℕ) (g : List ℕ) (hr : 0 < r) (he : r%2=0) (hj : 0 < j) (hg : ∀ a ∈ g, a=r) (hn : n = g.sum+N) (hN : 2*j+r < N) : 0 ≤ T n d g N j - B n d j ∧ T n d g N j - B n d j ≤ (g.length:ℝ) * z n d ^ (j+r) := by sorry
theorem sharp (g l : List ℕ) (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0)
    (hs : s=r+2) (hg : ∀ a ∈ g, a=r) (hl : good l s)
    (hn : n = g.sum+l.sum) (hN : 2*s+r < l.sum) :
    |(probability (g++l) d - probability (g++[r,l.sum-r]) d) -
      (-B n d r + (l.count s:ℝ) * B n d s)| ≤
      cost n d s (n-s*l.count s) (l.count s) +
      (g.length:ℝ) * (z n d ^ (r+r) + (l.count s:ℝ) * z n d ^ (s+r)) := by sorry
theorem z_lambda (n d : ℕ) : (n:ℝ) * z n d ^ 2 = (n:ℝ) * exp (-2*(d:ℝ)/n) := by sorry
def constant (s : ℕ) (L : ℝ) := L^((s+2)/2) * ((1+L^2) * exp L + (1+L))
theorem scaled_bound (n d r s h x M : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hh : h ≤ n) (hx : x ≤ M) (L : ℝ) (hl : (n:ℝ) * z n d ^ 2 ≤ L) : (n:ℝ)^((s+2)/2) * (cost n d s M h + (x:ℝ) * (z n d ^ (r+r) + (h:ℝ) * z n d ^ (s+r))) ≤ ((M:ℝ)+1) * constant s L := by sorry
theorem sharp_scaled (g l : List ℕ) (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hg : ∀ a ∈ g, a=r) (hl : good l s) (hn : n = g.sum+l.sum) (hN : 2*s+r < l.sum) (L : ℝ) (hL : (n:ℝ) * exp (-2*(d:ℝ)/n) ≤ L) : (n:ℝ)^((s+2)/2) * |(probability (g++l) d - probability (g++[r,l.sum-r]) d) - (-B n d r + (l.count s:ℝ) * B n d s)| ≤ ((↑(n-s*l.count s):ℝ)+1) * constant s L := by sorry
end Coupon.Subset42
namespace Coupon.SubsetPriority
open Filter Real TailDifference TailKernel OmissionLimit ProbabilityBridge Subset42
open scoped Topology
def traceB (n d s : ℕ) := ((d.factorial:ℝ) * (iteratedDeriv d (fun t : ℝ => (exp t - 1)^s * Coupon.cycle (exp t - 1) (n-2*s)) 0 / d.factorial)) / (n:ℝ)^d
theorem B_kernel (n d s : ℕ) : B n d s = kernel [] s (n-2*s) d / (n:ℝ)^d := by sorry
theorem B_trace (n d s : ℕ) (hn : 2*s < n) : traceB n d s = B n d s := by sorry
theorem B_midpoint (d s : ℕ) : traceB (2*s) d s = 2 * B (2*s) d s := by sorry
theorem B_pos (n d s : ℕ) (hn : 0 < n) (hs : 2*s ≤ n) (hd : n ≤ d) : 0 < B n d s := by sorry
theorem traceB_pos (n d s : ℕ) (hn : 0 < n) (hs : 2*s ≤ n) (hd : n ≤ d) : 0 < traceB n d s := by sorry
theorem B_term (n d s : ℕ) (hp : 0 < s) (hn : 2*s ≤ n) : B n d s = DrawBridge.term n [] s (n-s) d := by sorry
theorem B_cut (n d s : ℕ) (hp : 0 < s) (hn : 2*s ≤ n) (hd : 2*d < n) : B n d s = 0 := by sorry
theorem lambda_eq (n d : ℕ) (hn : 0 < n) : exp (-center n d) = (n:ℝ) * exp (-2*(d:ℝ)/n) := by sorry
theorem cast_half (s : ℕ) (he : s%2=0) (x : ℝ) : x^((s:ℝ)/2) = x^(s/2) := by sorry
variable {ι : Type*} {f : Filter ι} {n d : ι → ℕ} {u : ℝ}
theorem B_limit (s : ℕ) (hp : 0 < s) (he : s%2=0) (hn : Tendsto n f atTop) (hu : 0 < u) (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) : Tendsto (fun i => (n i:ℝ)^(s/2) * B (n i) (d i) s) f (𝓝 (u^(s/2) * exp (-u))) := by sorry
theorem B_dominates (s : ℕ) (hp : 0 < s) (he : s%2=0) (hn : Tendsto n f atTop) (hu : 0 < u) (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) : Tendsto (fun i => (n i:ℝ)^((s+2)/2) * B (n i) (d i) s) f atTop := by sorry
theorem compare (r h k m a C p b t v w : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ C) (hp : 0 < p) (hk : 1 ≤ k-h) (ha : a ≤ 2*r) (hm : m = a+(r+2)*(k-h)) (dom : (5*r+4)*C < p*t) (upper : p*|v-(-b+h*t)| ≤ (m+1)*C) (lower : p*|w-(-b+k*t)| ≤ (a+1)*C) : v < w := by sorry
def advantage (g l : List ℕ) (r d : ℕ) := probability (g++l) d - probability (g++[r,l.sum-r]) d
def shape (g l : List ℕ) (n r s : ℕ) := (∀ a ∈ g, a=r) ∧ good l s ∧ n=g.sum+l.sum
theorem priority (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (L : ℝ) (hL : (n:ℝ) * exp (-2*(d:ℝ)/n) ≤ L) (dom : (5*(r:ℝ)+4) * constant s L < (n:ℝ)^((s+2)/2) * B n d s) (g l g' l' : List ℕ) (a : shape g l n r s) (a' : shape g' l' n r s) (large : 3 ≤ l.count s) (more : l.count s < l'.count s) (small : n-s*l'.count s ≤ 2*r) : advantage g l r d < advantage g' l' r d := by sorry
theorem eventual_priority (r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hn : Tendsto n f atTop) (hu : 0 < u) (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) : ∀ᶠ i in f, ∀ g l g' l', shape g l (n i) r s → shape g' l' (n i) r s → 3 ≤ l.count s → l.count s < l'.count s → n i-s*l'.count s ≤ 2*r → advantage g l r (d i) < advantage g' l' r (d i) := by sorry
theorem witness (n r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hn : s ≤ n) (en : n%2=0) : ∃ g l, shape g l n r s ∧ n-s*l.count s ≤ 2*r := by sorry
theorem eventual_improvement (r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hn : Tendsto n f atTop) (hu : 0 < u) (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) : ∀ᶠ i in f, (n i)%2=0 → ∀ g l, shape g l (n i) r s → 3 ≤ l.count s → 2*r < n i-s*l.count s → ∃ g' l', shape g' l' (n i) r s ∧ n i-s*l'.count s ≤ 2*r ∧ l.count s < l'.count s ∧ advantage g l r (d i) < advantage g' l' r (d i) := by sorry
end Coupon.SubsetPriority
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
theorem size (r h : ℕ) : order r h = (copies r h).sum + 2*r := by sorry
theorem copies_pos (r h : ℕ) : ∀ a ∈ copies r h, 0 < a := by sorry
theorem zero_term (n d N : ℕ) (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : n=g.sum+N) (hp : 0 < N) : probability (g++[N]) d = T n d g N 0 := by sorry
theorem first_identity (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 2*r < order r h) : D r h false d = T (order r h) d (copies r h) (2*r) 0 - B (order r h) d 0 - B (order r h) d r := by sorry
theorem H_difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) : probability (H r h true) d - probability (H r h false) d = 2*T (order r h) d (copies r h) (2*r) r := by sorry
theorem G_difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 5*r < order r h) : probability (G r h true) d - probability (G r h false) d = T (order r h) d [r] (order r h-r) r + T (order r h) d [r,r] (order r h-2*r) r := by sorry
theorem difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 5*r < order r h) : D r h true d - D r h false d = 2*(T (order r h) d (copies r h) (2*r) r - B (order r h) d r) - 2*B (order r h) d (2*r) - T (order r h) d [r] (order r h-r) (2*r) := by sorry
theorem double (n d j s : ℕ) (g : List ℕ) (hs : 0 < s) (he : s%2=0) : T n d (s::s::g) (2*j) j = T n d g (2*j+2*s) j + 2*T n d g (2*j+2*s) (j+s) := by sorry
def Band (n d j p : ℕ) (ε : ℝ) :=
  ∀ g N, (∀ i ∈ g, 3 ≤ i) → n=g.sum+N → 2*j ≤ N →
    |(n:ℝ)^p * T n d g N j - q j (exp (-center n d))| ≤ ε
theorem band (j p : ℕ) (hp : 0 < j) (he : j=2*p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d, Band n d j p ε := by sorry
theorem telescope (n d j s p : ℕ) {ε : ℝ} (hs : 3 ≤ s) (he : s%2=0)
    (a : Band n d (j+s) p ε) (g : List ℕ) (N : ℕ) (hg : ∀ x ∈ g, x=s)
    (hn : n=g.sum+N) (b : 2*j+s < N) :
    |(n:ℝ)^p * (T n d g N j - B n d j) -
      (g.length:ℝ)*q (j+s) (exp (-center n d))| ≤ (g.length:ℝ)*ε := by sorry
theorem telescope_equal (n d j s p : ℕ) {ε : ℝ} (hs : 3 ≤ s) (he : s%2=0)
    (a : Band n d (j+s) p ε) (g : List ℕ) (hg : ∀ x ∈ g, x=s)
    (hn : n=g.sum+(2*j+2*s)) :
    |(n:ℝ)^p * (T n d (s::s::g) (2*j) j - B n d j) -
      ((g.length:ℝ)+2)*q (j+s) (exp (-center n d))| ≤ ((g.length:ℝ)+2)*ε := by sorry
theorem order_ge (r h : ℕ) : h ≤ order r h := by sorry
theorem large (r : ℕ) : Tendsto (order r) atTop atTop := by sorry
theorem normalize (h n p : ℕ) (hn : 0 < n) (hh : h ≤ n) (x Q ε : ℝ) (hε : 0 < ε)
    (a : |(n:ℝ)^(p+1)*x - (h:ℝ)*Q| ≤ (h:ℝ)*ε) :
    |(n:ℝ)^p*x - (h:ℝ)/n * Q| ≤ ε := by sorry
theorem main_error (r j p : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hj : j=0 ∨ j=r) (hp : j+(r+2)=2*(p+1)) (d : ℕ → ℕ) : Tendsto (fun h : ℕ => (order r h:ℝ)^p * (T (order r h) (d h) (copies r h) (2*r) j - B (order r h) (d h) j) - (h:ℝ)/order r h * q (j+(r+2)) (window r h (d h))) atTop (𝓝 0) := by sorry
theorem term_error (r j p : ℕ) (hp : 0 < j) (he : j=2*p) (d : ℕ → ℕ) (g : ℕ → List ℕ) (N : ℕ → ℕ) (v : ∀ᶠ h in atTop, (∀ i ∈ g h, 3 ≤ i) ∧ order r h=(g h).sum+N h ∧ 2*j ≤ N h) : Tendsto (fun h : ℕ => (order r h:ℝ)^p * T (order r h) (d h) (g h) (N h) j - q j (window r h (d h))) atTop (𝓝 0) := by sorry
theorem B_error (r j p : ℕ) (hp : 0 < j) (he : j=2*p) (d : ℕ → ℕ) : Tendsto (fun h : ℕ => (order r h:ℝ)^p * B (order r h) (d h) j - q j (window r h (d h))) atTop (𝓝 0) := by sorry
theorem fraction (r : ℕ) : Tendsto (fun h : ℕ => (h:ℝ)/order r h) atTop (𝓝 (1/MaxProfile.s r)) := by sorry
theorem weighted_error (r j : ℕ) (v : ℕ → ℝ) (hv : ∀ h, 0 ≤ v h) : Tendsto (fun h : ℕ => (h:ℝ)/order r h * q j (v h) - q j (v h)/MaxProfile.s r) atTop (𝓝 0) := by sorry
theorem first_error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ) : Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h false (d h) - profile r (window r h (d h))) atTop (𝓝 0) := by sorry
theorem second_error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ) : Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h true (d h) - profile r (window r h (d h))) atTop (𝓝 0) := by sorry
theorem day_limit (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ) (hw : Tendsto (fun h => window r h (d h)) atTop (𝓝 (u r))) : Tendsto (fun h => (order r h:ℝ)^r * (D r h true (d h)-D r h false (d h))) atTop (𝓝 (q (2*r) (u r) * (2*u r / MaxProfile.s r - 3))) := by sorry
theorem error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) (d : ℕ → ℕ) : Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h two (d h) - profile r (window r h (d h))) atTop (𝓝 0) := by sorry
theorem fixed_window (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) (x : ℝ) (hx : 0 < x) : Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h two (Diameter.deadline x (order r h))) atTop (𝓝 (profile r x)) := by sorry
theorem orders (r h : ℕ) (two : Bool) (hn : 3*r ≤ order r h) : (H r h two).sum=order r h ∧ (G r h two).sum=order r h := by sorry
theorem maxima (r : ℕ) (two : Bool) : ∃ d : ℕ → ℕ, ∀ᶠ h in atTop, peak r h two = D r h two (d h) ∧ ∀ j, D r h two j ≤ peak r h two := by sorry
theorem localization (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) (d : ℕ → ℕ) (hd : ∀ᶠ h in atTop, peak r h two = D r h two (d h) ∧ ∀ j, D r h two j ≤ peak r h two) : Tendsto (fun h => (order r h:ℝ)^(r/2)*peak r h two) atTop (𝓝 (L r)) ∧ Tendsto (fun h => window r h (d h)) atTop (𝓝 (u r)) := by sorry
theorem peak_limit (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) : Tendsto (fun h => (order r h:ℝ)^r * (peak r h true - peak r h false)) atTop (𝓝 (q (2*r) (u r) * (2*u r / MaxProfile.s r - 3))) := by sorry
theorem peak_strict (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) : ∀ᶠ h in atTop, peak r h true < peak r h false := by sorry
theorem reversal (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) : ∀ᶠ h in atTop, Diameter.R (H r h two) (G r h two) = peak r h two := by sorry
theorem reversal_strict (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) : ∀ᶠ h in atTop, Diameter.R (H r h true) (G r h true) < Diameter.R (H r h false) (G r h false) := by sorry
end Coupon.SubsetTie
namespace Coupon.Diameter
open Filter
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def pack (m n : ℕ) : List ℕ := (m + n%m) :: List.replicate (n/m-1) m
theorem pack_size (hm : 0 < m) (hn : m ≤ n) : m + n%m + (n/m-1)*m = n := by sorry
theorem pack_admits (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) (hp : evenOnly = true → Even m) : admits m evenOnly n (pack m n) := by sorry
theorem pack_deficit (hm : 0 < m) (hn : m ≤ n) : n ≤ (pack m n).count m * m + 2*m := by sorry
theorem pack_limit (hm : 0 < m) : Tendsto (fun n : ℕ => ((pack m n).count m : ℝ) / n) atTop (𝓝 (1 / (m:ℝ))) := by sorry
end Coupon.Diameter
namespace Coupon.Diameter
open DrawBridge OmissionLimit MaxProfile Real Filter ProbabilityBridge
open scoped Topology
def Uniform : Prop := ∀ (s : ℕ) {ε : ℝ}, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) →
    |(n:ℝ)^((s:ℝ)/2) * term n g s b d - q s (exp (-center n d))| < ε
def Bounded : Prop := ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), s ≤ a → a ≤ b → n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((s:ℝ)/2) * term n g a b d ≤ C
variable {m n : ℕ} {δ : ℝ}
theorem single (hu : Uniform) (hb : Bounded) (m : ℕ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), m ≤ a → a ≤ b →
      n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((m:ℝ)/2) * term n g a b d - (if a=m then q m (exp (-center n d)) else 0)| ≤ δ := by sorry
theorem head_error (a b : ℕ) (T Q : ℝ)
    (h : |T - (if a=m then Q else 0)| ≤ δ) :
    |factor a b * T -
      ((↑(if a=m then (if a=b then 2 else 1) else 0 : ℕ) : ℝ) * ((-1:ℝ)^m * Q))| ≤ 2*δ := by sorry
theorem merge_error (b d : ℕ) (xs : List ℕ) (hm : 3 ≤ m)
    (hx : ∀ i ∈ xs, m ≤ i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = b + xs.sum)
    (h : ∀ (a c : ℕ) (g : List ℕ), m ≤ a → a ≤ c → n = a+c+g.sum →
      (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((m:ℝ)/2) * term n g a c d - (if a=m then q m (exp (-center n d)) else 0)| ≤ δ) :
    |(n:ℝ)^((m:ℝ)/2) * comparison n [] d b xs -
      (multiplicity m b xs : ℝ) * ((-1:ℝ)^m * q m (exp (-center n d)))| ≤
        xs.length * (2*δ) := by sorry
theorem from_carrier (d : ℕ) (g : List ℕ) (p : 0 < n) (hg : g.sum = n) (h : ∀ x ∈ g, 0 < x) : ∃ b xs, g.Perm (b::xs) ∧ (∀ i ∈ xs, i ≤ b) ∧ probability g d - probability [n] d = comparison n [] d b xs := by sorry
theorem profile (hu : Uniform) (hb : Bounded) (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ), g.sum = n → (∀ x ∈ g, m ≤ x) →
      |(n:ℝ)^((m:ℝ)/2-1) * (probability g d - probability [n] d) -
        (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m (exp (-center n d))| < ε := by sorry
end Coupon.Diameter
namespace Coupon.Diameter
open Filter Real ProbabilityBridge OmissionLimit
open MaxProfile (q)
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
set_option bootstrap.genMatcherCode false in
def shortest (m n d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => (if a=m then DrawBridge.factor a b * DrawBridge.term n xs a b d else 0) +
      shortest m n d (a+b) xs
theorem omitted_bound (hm : 3 ≤ m) {C : ℝ} (hc : 0 < C) (d b : ℕ) (xs : List ℕ)
    (hx : ∀ i ∈ xs, m ≤ i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = b + xs.sum)
    (h : ∀ (a c : ℕ) (g : List ℕ), m+1 ≤ a → a ≤ c → n = a+c+g.sum →
      (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((↑(m+1):ℝ)/2) * DrawBridge.term n g a c d ≤ C) :
    |(n:ℝ)^((↑(m+1):ℝ)/2) * (DrawBridge.comparison n [] d b xs - shortest m n d b xs)| ≤
      xs.length * (2*C) := by sorry
theorem longer_rate (hm : 3 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ),
      g.sum = n → (∀ x ∈ g, m ≤ x) →
      ∃ b xs, g.Perm (b::xs) ∧ (∀ i ∈ xs, i ≤ b) ∧
        |(n:ℝ)^((m:ℝ)/2-1) *
          (probability g d - probability [n] d - shortest m n d b xs)| ≤
          K / (n:ℝ)^((1:ℝ)/2) := by sorry
theorem uniform_profile (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ), g.sum = n → (∀ x ∈ g, m ≤ x) →
      |(n:ℝ)^((m:ℝ)/2-1) * (probability g d - probability [n] d) -
        (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m (exp (-center n d))| < ε := by sorry
theorem pair_upper {g h : List ℕ} {v P Q : ℝ} {ε : ℝ} (hm : 0 < m) (hn : 0 < n) (hg : admits m evenOnly n g) (hh : admits m evenOnly n h) (hv : 0 ≤ v) (u : |P - (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m v| < ε) (w : |Q - (-1:ℝ)^m * ((h.count m : ℝ)/n) * q m v| < ε) : P - Q < q m (m/2) / m + 2*ε := by sorry
theorem upper (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, (evenOnly = true → Even n) → (n:ℝ)^((m:ℝ)/2-1) * D m evenOnly n < q m (m/2) / m + 2*ε := by sorry
theorem pair_lower {g h : List ℕ} (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) (hg : admits m evenOnly n g) (hh : admits m evenOnly n h) (d : ℕ) : |probability g d - probability h d| ≤ D m evenOnly n := by sorry
def witness (m n : ℕ) : ℝ := (n:ℝ)^((m:ℝ)/2-1) * |probability (pack m n) (deadline (m/2) n) - probability [n] (deadline (m/2) n)|
theorem witness_limit (hm : 3 ≤ m) : Tendsto (witness m) atTop (𝓝 (q m (m/2) / m)) := by sorry
variable {ι : Type*} {l : Filter ι} {order : ι → ℕ}
theorem diameter_limit (hm : 3 ≤ m) (hp : evenOnly = true → Even m) (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) : Tendsto (fun i => (order i:ℝ)^((m:ℝ)/2-1) * D m evenOnly (order i)) l (𝓝 (q m (m/2) / m)) := by sorry
theorem diameter_constant_pos (hm : 0 < m) : 0 < q m (m/2) / m := by sorry
theorem diameter_equivalent (hm : 3 ≤ m) (hp : evenOnly = true → Even m) (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) : Tendsto (fun i => D m evenOnly (order i) / (q m (m/2) / m * (order i:ℝ)^(1-(m:ℝ)/2))) l (𝓝 1) := by sorry
theorem consecutive (hm : 3 ≤ m) : Tendsto (fun n : ℕ => D m false n / (q m (m/2) / m * (n:ℝ)^(1-(m:ℝ)/2))) atTop (𝓝 1) := by sorry
theorem even_cycles (hm : 4 ≤ m) (hp : Even m) : Tendsto (fun k : ℕ => D m true (2*k) / (q m (m/2) / m * ((↑(2*k):ℝ))^(1-(m:ℝ)/2))) atTop (𝓝 1) := by sorry
theorem ratio_limit (hm : 3 ≤ m) (hp : evenOnly = true → Even m) (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) (b : ℕ) {L : ℝ} (hR : Tendsto (fun i => (order i:ℝ)^((b:ℝ)/2-1) * Rmax m evenOnly (order i)) l (𝓝 L)) : Tendsto (fun i => (order i:ℝ)^(((b:ℝ)-m)/2) * (Rmax m evenOnly (order i) / D m evenOnly (order i))) l (𝓝 (L / (q m (m/2) / m))) := by sorry
end Coupon.Diameter
namespace Coupon.Consecutive
open Real Filter DrawBridge Diameter ProbabilityBridge MaxProfile OmissionLimit
open scoped Topology
variable {g n d : ℕ} {ε : ℝ}
theorem common (G H : List ℕ) (h : H.count g ≤ G.count g) : ∃ shared xs ys, G.Perm (shared ++ xs) ∧ H.Perm (shared ++ ys) ∧ ys.count g = 0 := by sorry
def W (g n : ℕ) := (-1:ℝ)^(g+1)*(n:ℝ)^(((g+1:ℕ):ℝ)/2)
def main (_g n : ℕ) (c A Q : ℝ) := c * Q - Real.sqrt n * A
def repeatCount (g a b : ℕ) : ℕ := if a=g then (if a=b then 2 else 1) else 0
theorem sign_sq (g : ℕ) : (-1:ℝ)^g * (-1:ℝ)^g = 1 := by sorry
theorem first_sign (g : ℕ) (hn : 0 < n) : W g n * (-1:ℝ)^g = -Real.sqrt n * (n:ℝ)^((g:ℝ)/2) := by sorry
structure Bounds (g n d : ℕ) (ε : ℝ) : Prop where
  order : 0 < n
  positive : 0 < ε
  first : ∀ (b : ℕ) (x : List ℕ), g ≤ b → n = g+b+x.sum → (∀ i ∈ x, 3 ≤ i) →
    |(n:ℝ)^((g:ℝ)/2)*term n x g b d - q g (exp (-center n d))| ≤ ε
  next : ∀ (a b : ℕ) (x : List ℕ), g+1 ≤ a → a ≤ b → n = a+b+x.sum → (∀ i ∈ x, 3 ≤ i) →
    |(n:ℝ)^(((g+1:ℕ):ℝ)/2)*term n x a b d -
        (if a=g+1 then q (g+1) (exp (-center n d)) else 0)| ≤ ε
  small : q g (g/2) / Real.sqrt n ≤ ε
  small' : q (g+1) (((g+1:ℕ):ℝ)/2) / n ≤ ε
theorem one (hg : 3 ≤ g) (h : Bounds g n d ε)
    (a b : ℕ) (x : List ℕ) (ha : g ≤ a) (hab : a ≤ b) (size : n = a+b+x.sum)
    (hx : ∀ i ∈ x, 3 ≤ i) :
    ∃ A : ℝ, 0 ≤ A ∧
      |A - repeatCount g a b * q g (exp (-center n d))| ≤ repeatCount g a b * ε ∧
      |W g n * (factor a b * term n x a b d) -
        main g n (repeatCount (g+1) a b) A (q (g+1) (exp (-center n d)))| ≤ 2*ε := by sorry
theorem merges (hg : 3 ≤ g) (h : Bounds g n d ε)
    (sh : List ℕ) (b : ℕ) (xs : List ℕ)
    (hp : ∀ i ∈ sh, 3 ≤ i) (hx : ∀ i ∈ xs, g ≤ i) (hb : ∀ i ∈ xs, i ≤ b)
    (hn : n = sh.sum + (b+xs.sum)) :
    ∃ A : ℝ, 0 ≤ A ∧
      |A - DrawBridge.multiplicity g b xs * q g (exp (-center n d))| ≤ DrawBridge.multiplicity g b xs * ε ∧
      |W g n * comparison n sh d b xs -
        main g n (DrawBridge.multiplicity (g+1) b xs) A (q (g+1) (exp (-center n d)))| ≤
      xs.length * (2*ε) := by sorry
def reference (sh : List ℕ) (k d : ℕ) := probability (sh ++ if k = 0 then [] else [k]) d
theorem count_error (k b : ℕ) (xs : List ℕ) (hx : ∀ i ∈ xs, 0 < i) (hb : ∀ i ∈ xs, i ≤ b) : 0 ≤ ((b::xs).count k:ℝ) - DrawBridge.multiplicity k b xs ∧ ((b::xs).count k:ℝ) - DrawBridge.multiplicity k b xs ≤ 1 := by sorry
theorem side (hg : 3 ≤ g) (h : Bounds g n d ε) (sh xs : List ℕ)
    (hp : ∀ i ∈ sh, 3 ≤ i) (hx : ∀ i ∈ xs, g ≤ i) (hn : n = sh.sum + xs.sum) :
    ∃ A : ℝ, 0 ≤ A ∧ |A - xs.count g * q g (exp (-center n d))| ≤ xs.count g * ε ∧
      |W g n * (probability (sh ++ xs) d - reference sh xs.sum d) -
        main g n (xs.count (g+1)) A (q (g+1) (exp (-center n d)))| ≤
      n * (4*ε) := by sorry
theorem average {A Q : ℝ} {k : ℕ} (hp : 0 ≤ A) (hq : 0 ≤ Q) (he : 0 ≤ ε) (e : |A - k*Q| ≤ k*ε) : ∃ u : ℝ, 0 ≤ u ∧ |u-Q| ≤ ε ∧ A = (k:ℝ)*u := by sorry
theorem point (hg : 3 ≤ g) (h : Bounds g n d ε)
    (G H : List ℕ) (hG : admits g false n G) (hH : admits g false n H)
    (m : H.count g ≤ G.count g) :
    ∃ u : ℝ, 0 ≤ u ∧ |u - q g (exp (-center n d))| ≤ ε ∧
      |(-1:ℝ)^(g+1)*(n:ℝ)^(((g:ℝ)-1)/2)*(probability G d - probability H d) -
        (((G.count (g+1):ℝ)-H.count (g+1))/n * q (g+1) (exp (-center n d)) -
          ((G.count g:ℝ)-H.count g)/Real.sqrt n * u)| ≤ 8*ε := by sorry
theorem estimate (hg : 3 ≤ g) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G H : List ℕ,
      admits g false n G → admits g false n H → H.count g ≤ G.count g →
      ∀ d : ℕ, ∃ u : ℝ, 0 ≤ u ∧ |u - q g (exp (-center n d))| ≤ δ ∧
      |(-1:ℝ)^(g+1)*(n:ℝ)^(((g:ℝ)-1)/2)*(probability G d - probability H d) -
        (((G.count (g+1):ℝ)-H.count (g+1))/n * q (g+1) (exp (-center n d)) -
          ((G.count g:ℝ)-H.count g)/Real.sqrt n * u)| ≤ δ := by sorry
end Coupon.Consecutive
namespace Coupon.Strict
open Diameter ProbabilityBridge DrawBridge
variable {n r d : ℕ} {G H : List ℕ}
theorem term_positive (p : List ℕ) (a b : ℕ) (hp : ∀ i ∈ p, 0 < i) (ha : 0 < a) (hb : a ≤ b) (hn : n = a+b+p.sum) (hd : n ≤ d) : 0 < term n p a b d := by sorry
theorem compare_even (p x : List ℕ) (b : ℕ) (hp : ∀ i ∈ p, 0 < i) (hx : ∀ i ∈ x, 0 < i ∧ Even i) (hb : ∀ i ∈ x, i ≤ b) (hn : n = p.sum + (b+x.sum)) (d : ℕ) : 0 ≤ comparison n p d b x ∧ (n ≤ d → x ≠ [] → 0 < comparison n p d b x) := by sorry
theorem contract (p x : List ℕ) (hp : ∀ i ∈ p, 0 < i) (hx : ∀ i ∈ x, 0 < i ∧ Even i) (hne : x ≠ []) (d : ℕ) : probability (p++[x.sum]) d ≤ probability (p++x) d ∧ (p.sum+x.sum ≤ d → x ≠ [x.sum] → probability (p++[x.sum]) d < probability (p++x) d) := by sorry
theorem copies (q : ℕ) (hq : q ≤ G.count r) : ∃ x : List ℕ, G.Perm (List.replicate q r ++ x) := by sorry
theorem split_short (hr : 4 ≤ r) (he : r%2=0) (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r) : ∃ p l x : List ℕ, p = List.replicate (H.count r) r ∧ H.Perm (p++l) ∧ G.Perm ((p++[r])++x) ∧ x ≠ [] ∧ (∀ i ∈ p, i = r) ∧ (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧ n = p.sum+l.sum ∧ l.sum = r+x.sum ∧ l.count (r+2) = H.count (r+2) := by sorry
theorem optimal_shape (hr : 4 ≤ r) (he : r%2=0) (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r) (hd : n ≤ d) (best : ∀ U, admits r true n U → H.count r < U.count r → probability G d ≤ probability U d) : ∃ p l : List ℕ, p=List.replicate (H.count r) r ∧ H.Perm (p++l) ∧ G.Perm (p++[r,l.sum-r]) ∧ (∀ i ∈ p, i=r) ∧ (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧ n=p.sum+l.sum ∧ l.count (r+2)=H.count (r+2) ∧ ∀ t, probability H t - probability G t = probability (p++l) t - probability (p++[r,l.sum-r]) t := by sorry
theorem global_shape (hr : 4 ≤ r) (he : r%2=0) (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r) (hd : n ≤ d) (global : ∀ g h, admits r true n g → admits r true n h → h.count r < g.count r → P h g ≤ P H G) (peak : P H G = probability H d - probability G d) : ∃ p l : List ℕ, p=List.replicate (H.count r) r ∧ H.Perm (p++l) ∧ G.Perm (p++[r,l.sum-r]) ∧ (∀ i ∈ p, i=r) ∧ (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧ n=p.sum+l.sum ∧ l.count (r+2)=H.count (r+2) ∧ ∀ t, probability H t - probability G t = probability (p++l) t - probability (p++[r,l.sum-r]) t := by sorry
end Coupon.Strict
