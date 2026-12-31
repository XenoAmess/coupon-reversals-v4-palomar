module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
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
namespace Coupon.Diameter
open Filter
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def pack (m n : ℕ) : List ℕ := (m + n%m) :: List.replicate (n/m-1) m
end Coupon.Diameter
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
namespace Coupon.OmissionLimit
open Real Finset Filter
open scoped Classical Topology
def center (n d : ℕ) : ℝ := 2*(d:ℝ)/n-log n
def miss (n d k : ℕ) : ℝ := (1-((k:ℝ)/n))^d
def err (n d j : ℕ) : ℝ := 2*(2*(j:ℝ))^2 * (d:ℝ) / (n:ℝ)^2
end Coupon.OmissionLimit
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
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
end Coupon.Diameter
namespace Coupon.Diameter
open Filter Real ProbabilityBridge OmissionLimit
open MaxProfile (q)
open scoped Topology
variable {m n : ℕ} {evenOnly : Bool}
def shortest (m n d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => (if a=m then DrawBridge.factor a b * DrawBridge.term n xs a b d else 0) +
      shortest m n d (a+b) xs
def witness (m n : ℕ) : ℝ := (n:ℝ)^((m:ℝ)/2-1) * |probability (pack m n) (deadline (m/2) n) - probability [n] (deadline (m/2) n)|
variable {ι : Type*} {l : Filter ι} {order : ι → ℕ}
end Coupon.Diameter
namespace Coupon.Consecutive
open Real Filter DrawBridge Diameter ProbabilityBridge MaxProfile OmissionLimit
open scoped Topology
variable {g n d : ℕ} {ε : ℝ}
def W (g n : ℕ) := (-1:ℝ)^(g+1)*(n:ℝ)^(((g+1:ℕ):ℝ)/2)
def main (_g n : ℕ) (c A Q : ℝ) := c * Q - Real.sqrt n * A
def repeatCount (g a b : ℕ) : ℕ := if a=g then (if a=b then 2 else 1) else 0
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
def reference (sh : List ℕ) (k d : ℕ) := probability (sh ++ if k = 0 then [] else [k]) d
end Coupon.Consecutive
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {x y t z : ℝ}
def w (g : ℕ) (z : ℝ) : ℝ := z ^ g * exp (-(z ^ 2))
def A (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (t - z)) '' Ici 0)
def B (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (z - t)) '' Ici 0)
def W (g : ℕ) : ℝ := sSup (w g '' Ici 0)
theorem unique_balance (hg : 0 < g) : ∃! t, 0 < t ∧ A g t = B g t := by sorry
def tStar (g : ℕ) : ℝ := if h : 0 < g then (unique_balance h).exists.choose else 0
def K (g : ℕ) : ℝ := A g (tStar g) / (g+1 : ℝ)
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {a b z v : ℝ}
def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j:ℝ)/2) * exp (-x)
def profile (g : ℕ) (a b z : ℝ) : ℝ := w g z * (b*z-a)
def peak (g : ℕ) (a b : ℝ) : ℝ := sSup (profile g a b '' Ici 0)
def gap (g : ℕ) (a b : ℝ) : ℝ := min (peak g a b) (peak g (-a) (-b))
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {ι : Type*} {l : Filter ι} {a b t : ι → ℝ}
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {x y t z : ℝ}
def slope (g : ℕ) (t z : ℝ) : ℝ := g / z + 1 / (z-t) - 2*z
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {D : Type*} {a b δ P Q t : ℝ} {Z V : D → ℝ}
structure Sample (g : ℕ) (a b δ P Q : ℝ) (Z V : D → ℝ) : Prop where
  first : 0 ≤ a
  second : b ≤ 1 / (g+1 : ℝ)
  err : 0 ≤ δ
  point : ∀ d, 0 ≤ Z d
  zero : ∃ d, V d = 0
  high : IsGreatest (range V) P
  low : IsGreatest (range fun d => -V d) Q
  estimate : ∀ d, ∃ u : ℝ, 0 ≤ u ∧ |u - w g (Z d)| ≤ δ ∧
    |V d - (b * w (g+1) (Z d) - a * u)| ≤ δ
variable {ι : Type*} {l : Filter ι} {z v : ι → D → ℝ} {p m e x y : ι → ℝ}
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter Diameter ProbabilityBridge OmissionLimit
open scoped Topology
variable {g n : ℕ} {G H : List ℕ} {δ : ℝ}
def firstCount (g n : ℕ) (G H : List ℕ) : ℝ := ((G.count g : ℝ) - H.count g) / Real.sqrt n
def secondCount (g n : ℕ) (G H : List ℕ) : ℝ := ((G.count (g+1) : ℝ) - H.count (g+1)) / n
def scale (g n : ℕ) : ℝ := (n:ℝ)^(((g:ℝ)-1)/2)
def Z (n d : ℕ) : ℝ := Real.sqrt (exp (-center n d))
def V (g n : ℕ) (G H : List ℕ) (d : ℕ) : ℝ := (-1:ℝ)^(g+1) * scale g n * (probability G d - probability H d)
def topV (g n : ℕ) (G H : List ℕ) : ℝ := sSup (range (V g n G H))
def botV (g n : ℕ) (G H : List ℕ) : ℝ := sSup (range fun d => -V g n G H d)
theorem scale_nonneg (g n : ℕ) : 0 ≤ scale g n := by sorry
theorem cycle_count (G : List ℕ) (j : ℕ) : G.count j * j ≤ G.sum := by sorry
theorem second_le (g : ℕ) (hn : 0 < n) (hs : G.sum = n) (H : List ℕ) : secondCount g n G H ≤ 1 / (g+1 : ℝ) := by sorry
theorem rescaled_peak (g : ℕ) (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n) : IsGreatest (range (fun d => scale g n * (probability G d - probability H d))) (scale g n * P G H) := by sorry
theorem graph_peaks (g : ℕ) (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n) : IsGreatest (range (V g n G H)) (topV g n G H) ∧ IsGreatest (range fun d => -V g n G H d) (botV g n G H) ∧ min (topV g n G H) (botV g n G H) = scale g n * R G H := by sorry
theorem graph_sample (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n)
    (hm : H.count g ≤ G.count g) (hd : 0 < δ)
    (h : ∀ d, ∃ u : ℝ, 0 ≤ u ∧ |u - w g (Z n d)| ≤ δ ∧
      |V g n G H d - (secondCount g n G H * w (g+1) (Z n d) - firstCount g n G H * u)| ≤ δ) :
    Sample g (firstCount g n G H) (secondCount g n G H) δ
      (topV g n G H) (botV g n G H) (Z n) (V g n G H) := by sorry
theorem approximate_Z {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) (r : ℝ) (hr : 0 < r) : ∃ d : ι → ℕ, Tendsto (fun i => Z (n i) (d i)) l (𝓝 r) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Filter Diameter
open scoped Topology
def nearest (a : ℝ) (n : ℕ) := ⌊a * Real.sqrt n + 1/2⌋₊
theorem nearest_limit {a : ℝ} (ha : 0 ≤ a) : Tendsto (fun n : ℕ => (nearest a n : ℝ) / Real.sqrt n) atTop (𝓝 a) := by sorry
theorem remaining {a : ℝ} (ha : 0 ≤ a) (g : ℕ) : Tendsto (fun n : ℕ => ((n - nearest a n * g : ℕ) : ℝ) / n) atTop (𝓝 1) ∧ Tendsto (fun n : ℕ => n - nearest a n * g) atTop atTop := by sorry
theorem witness {g : ℕ} (hg : 3 ≤ g) : ∃ G H : ℕ → List ℕ, (∀ᶠ n in atTop, Diameter.admits g false n (G n) ∧ Diameter.admits g false n (H n) ∧ (H n).count g ≤ (G n).count g) ∧ Tendsto (fun n => (((G n).count g : ℝ) - (H n).count g) / Real.sqrt n) atTop (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto (fun n => (((G n).count (g+1) : ℝ) - (H n).count (g+1)) / n) atTop (𝓝 (1 / (g+1 : ℝ))) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter Diameter ProbabilityBridge OmissionLimit
open scoped Topology
variable {g n : ℕ} {G H : List ℕ} {δ : ℝ}
theorem all_samples (hg : 3 ≤ g) (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ G H : List ℕ, admits g false n G → admits g false n H → H.count g ≤ G.count g → Sample g (firstCount g n G H) (secondCount g n G H) δ (topV g n G H) (botV g n G H) (Z n) (V g n G H) := by sorry
theorem reversal_upper (hg : 3 ≤ g) {r : ℝ} (hr : K g < r) : ∀ᶠ n : ℕ in atTop, scale g n * Rmax g false n < r := by sorry
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {A₁ A₂ : ι → List ℕ}
theorem reversal_iff (hg : 3 ≤ g) (hn : Tendsto N l atTop) (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧ (A₂ i).count g ≤ (A₁ i).count g) : Tendsto (fun i => (N i : ℝ)^(((g:ℝ)-1)/2) * R (A₁ i) (A₂ i)) l (𝓝 (K g)) ↔ Tendsto (fun i => (((A₁ i).count g : ℝ) - (A₂ i).count g) / Real.sqrt (N i)) l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto (fun i => (((A₁ i).count (g+1) : ℝ) - (A₂ i).count (g+1)) / N i) l (𝓝 (1 / (g+1 : ℝ))) := by sorry
theorem reversal_limit (hg : 3 ≤ g) : Tendsto (fun n : ℕ => (n : ℝ)^(((g:ℝ)-1)/2) * Rmax g false n) atTop (𝓝 (K g)) := by sorry
theorem sequence_sample (hg : 3 ≤ g) (hn : Tendsto N l atTop) (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧ (A₂ i).count g ≤ (A₁ i).count g) : ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, Sample g (firstCount g (N i) (A₁ i) (A₂ i)) (secondCount g (N i) (A₁ i) (A₂ i)) (e i) (topV g (N i) (A₁ i) (A₂ i)) (botV g (N i) (A₁ i) (A₂ i)) (Z (N i)) (V g (N i) (A₁ i) (A₂ i)) := by sorry
theorem uniform_actual (hg : 3 ≤ g) (hn : Tendsto N l atTop) (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧ (A₂ i).count g ≤ (A₁ i).count g) {a b : ℝ} (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l (𝓝 a)) (hb : Tendsto (fun i => secondCount g (N i) (A₁ i) (A₂ i)) l (𝓝 b)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ d : ℕ, |V g (N i) (A₁ i) (A₂ i) d - (-a * q g (exp (-center (N i) d)) + b * q (g+1) (exp (-center (N i) d)))| < ε := by sorry
theorem actual_finite (hg : 3 ≤ g) (hn : Tendsto N l atTop) (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧ (A₂ i).count g ≤ (A₁ i).count g) {a b : ℝ} (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l (𝓝 a)) (hb : Tendsto (fun i => secondCount g (N i) (A₁ i) (A₂ i)) l (𝓝 b)) : Tendsto (fun i => topV g (N i) (A₁ i) (A₂ i)) l (𝓝 (peak g a b)) ∧ Tendsto (fun i => botV g (N i) (A₁ i) (A₂ i)) l (𝓝 (peak g (-a) (-b))) ∧ Tendsto (fun i => scale g (N i) * R (A₁ i) (A₂ i)) l (𝓝 (gap g a b)) := by sorry
theorem actual_escape (hg : 3 ≤ g) (hn : Tendsto N l atTop) (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧ (A₂ i).count g ≤ (A₁ i).count g) (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l atTop) : Tendsto (fun i => topV g (N i) (A₁ i) (A₂ i)) l (𝓝 0) ∧ Tendsto (fun i => scale g (N i) * R (A₁ i) (A₂ i)) l (𝓝 0) := by sorry
theorem reversal_equivalent (hg : 3 ≤ g) : Tendsto (fun n : ℕ => Rmax g false n / (K g * (n:ℝ)^((1-(g:ℝ))/2))) atTop (𝓝 1) := by sorry
theorem relative_constant_pos (hg : 3 ≤ g) : 0 < K g / (q g (g/2) / g) := by sorry
theorem relative_gap (hg : 3 ≤ g) : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/2) * (Rmax g false n / D g false n)) atTop (𝓝 (K g / (q g (g/2) / g))) := by sorry
theorem triangles : Tendsto (fun n : ℕ => (n:ℝ) * Rmax 3 false n) atTop (𝓝 (K 3)) := by sorry
theorem triangle_free : Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/2) * Rmax 4 false n) atTop (𝓝 (K 4)) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Numeric
open Real Set Impact.Balance MaxProfile
def poly (x : ℝ) : ℝ := 1 + (-x) + (-x)^2/2 + (-x)^3/6 + (-x)^4/24 + (-x)^5/120 + (-x)^6/720
theorem exp_box {x a b lo hi : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 32) (ha : 0 ≤ a) (h1 : a ≤ poly (x/32) - (x/32)^7 * (8/(5040*7))) (h2 : poly (x/32) + (x/32)^7 * (8/(5040*7)) ≤ b) (h3 : lo ≤ a^32) (h4 : b^32 ≤ hi) : lo ≤ exp (-x) ∧ exp (-x) ≤ hi := by sorry
theorem exp_left : 0.52960517 ≤ exp (-(0.79726^2)) ∧ exp (-(0.79726^2)) ≤ 0.52960518 := by sorry
theorem exp_right : 0.04110824 ≤ exp (-(1.78649^2)) ∧ exp (-(1.78649^2)) ≤ 0.04110825 := by sorry
theorem exp_even : 0.000628433 ≤ exp (-7.37228) ∧ exp (-7.37228) ≤ 0.000628435 := by sorry
theorem tangent {q : ℝ} (hq : 0 < q) (p : ℝ) : p ≤ q * exp ((p-q)/q) := by sorry
theorem upper {x z p q v : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hq : 0 < q) (hp : 0 ≤ p) (hv : (p-q)/q = v*(z-x)) (hs : (3/x + v - 2*x)^2 / 4 ≤ 0.00000001) : w 3 z * p ≤ w 3 x * q * 1.00000002 := by sorry
theorem left_upper {t : ℝ} (ht : 0.79726 < t) (hs : (3/0.79726 - 1/(t-0.79726) - 2*0.79726)^2/4 ≤ 0.00000001) : A 3 t ≤ 0.79726^3 * 0.52960518 * (t-0.79726) * 1.00000002 := by sorry
theorem right_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1.78649) (hs : (3/1.78649 + 1/(1.78649-t) - 2*1.78649)^2/4 ≤ 0.00000001) : B 3 t ≤ 1.78649^3 * 0.04110825 * (1.78649-t) * 1.00000002 := by sorry
theorem left_lower {t : ℝ} (ht : 0.79726 ≤ t) : 0.79726^3 * 0.52960517 * (t-0.79726) ≤ A 3 t := by sorry
theorem right_lower {t : ℝ} (ht : t ≤ 1.78649) : 1.78649^3 * 0.04110824 * (1.78649-t) ≤ B 3 t := by sorry
theorem t_three : 1.258425 < tStar 3 ∧ tStar 3 < 1.258435 := by sorry
theorem K_three : 0.030935 < K 3 ∧ K 3 < 0.030945 := by sorry
theorem u_four : 7.37228 < u 4 ∧ u 4 < 7.37229 := by sorry
theorem L_four : 0.0078115 < L 4 ∧ L 4 < 0.0078125 := by sorry
theorem rounded_example :
    let k := ⌊tStar 3 / 4 * Real.sqrt 120 + 1/2⌋₊
    k = 3 ∧ (120 - k*3)/4 - 1 = 26 ∧ 4 + (120 - k*3)%4 = 7 := by sorry
theorem example_lengths :
    let k := ⌊tStar 3 / 4 * Real.sqrt 120 + 1/2⌋₊
    let n := 120 - k*3
    (List.replicate k 3 ++ ((4 + n%4) :: List.replicate (n/4-1) 4)).Perm
      (List.replicate 3 3 ++ List.replicate 26 4 ++ [7]) := by sorry
end Coupon.Numeric
namespace Coupon.Decision
open Diameter ProbabilityBridge
variable {g h : List ℕ} {n m : ℕ} {evenOnly : Bool}
theorem P_range (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : 0 ≤ P g h ∧ P g h ≤ 1 := by sorry
theorem P_self (g : List ℕ) : P g g = 0 := by sorry
theorem R_self (g : List ℕ) : R g g = 0 := by sorry
theorem R_swap (g h : List ℕ) : R h g = R g h := by sorry
theorem R_range (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : 0 ≤ R g h ∧ R g h ≤ 1 := by sorry
theorem P_pos (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : 0 < P g h ↔ ∃ d, probability h d < probability g d := by sorry
theorem bound_zero {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 := by sorry
theorem P_zero (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : P g h = 0 ↔ ∀ d, probability g d ≤ probability h d := by sorry
def reverses (g h : List ℕ) : Prop := ∃ d e : ℕ, d < e ∧ ((probability g d < probability h d ∧ probability h e < probability g e) ∨ (probability h d < probability g d ∧ probability g e < probability h e))
theorem strict_reversal (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : 0 < R g h ↔ reverses g h := by sorry
theorem R_zero (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : R g h = 0 ↔ (∀ d, probability g d ≤ probability h d) ∨ (∀ d, probability h d ≤ probability g d) := by sorry
def loss (g h : List ℕ) (d : ℕ) : ℝ := max (probability g d) (probability h d) - probability g d
theorem loss_eq (g h : List ℕ) (d : ℕ) : loss g h d = max 0 (probability h d - probability g d) := by sorry
theorem worst_loss (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : IsGreatest (Set.range (loss h g)) (P g h) := by sorry
theorem minimax (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) : IsLeast {x : ℝ | ∃ b : Bool, IsGreatest (Set.range (if b then loss g h else loss h g)) x} (R g h) := by sorry
theorem class_range (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : 0 ≤ Rmax m evenOnly n ∧ Rmax m evenOnly n ≤ D m evenOnly n ∧ D m evenOnly n ≤ 1 := by sorry
theorem class_reversal (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) : 0 < Rmax m evenOnly n ↔ ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ reverses g h := by sorry
end Coupon.Decision
namespace Coupon.Decision
open Filter Real OmissionLimit
open scoped Topology
def location (x : ℝ) (n : ℕ) : ℝ := (log n - log x) * n / 2
def nearest (x : ℝ) (n : ℕ) : ℕ := ⌊location x n + 1/2⌋₊
theorem nearest_error {x : ℝ} {n : ℕ} (h : 0 ≤ location x n) :
    |(nearest x n:ℝ) - location x n| ≤ 1 / 2 := by sorry
theorem nearest_min (x : ℝ) (n d : ℕ) :
    |(nearest x n:ℝ) - location x n| ≤ |(d:ℝ) - location x n| := by sorry
theorem nearest_center_error (x : ℝ) : ∀ᶠ n : ℕ in atTop, |center n (nearest x n) - (-log x)| ≤ 1/(n:ℝ) := by sorry
theorem nearest_center (x : ℝ) : Tendsto (fun n => center n (nearest x n)) atTop (𝓝 (-log x)) := by sorry
theorem nearest_parameter (x : ℝ) (hx : 0 < x) : Tendsto (fun n => exp (-center n (nearest x n))) atTop (𝓝 x) := by sorry
end Coupon.Decision
namespace Coupon.EvenGap
open DrawBridge Diameter MaxProfile Real ProbabilityBridge OmissionLimit Filter
open scoped Topology
variable {r n d b : ℕ} {g h p xs ys : List ℕ}
theorem cut (a k : ℕ) (hk : k ≤ g.count a) : ∃ xs : List ℕ, g.Perm (List.replicate k a ++ xs) := by sorry
theorem shortest_exact (hr : 0 < r) (big : r < b + xs.sum) (hx : ∀ i ∈ b::xs, r ≤ i) (hb : ∀ i ∈ xs, i ≤ b) : DrawBridge.multiplicity r b xs = (b::xs).count r := by sorry
theorem split_pair (hr : 4 ≤ r) (hg : admits r true n g) (hh : admits r true n h) (hpg : g.Perm (p ++ xs)) (hph : h.Perm (p ++ ys)) (ne : ys ≠ []) : ∃ b c x y, xs.Perm (b::x) ∧ ys.Perm (c::y) ∧ (∀ i ∈ x, i ≤ b) ∧ (∀ i ∈ y, i ≤ c) ∧ n = p.sum + (b + x.sum) ∧ n = p.sum + (c + y.sum) ∧ ∀ d, probability h d - probability g d = comparison n p d c y - comparison n p d b x := by sorry
def good (r : ℕ) (xs : List ℕ) : Prop := ∀ i ∈ xs, r ≤ i ∧ Even i
theorem good_of_perm (hg : admits r true n g) (e : g.Perm (p ++ xs)) : good r xs := by sorry
theorem good_next (he : Even r) (hg : good r xs) (h : xs.count r = 0) : good (r+2) xs := by sorry
theorem good_pos (hr : 4 ≤ r) (hx : good r xs) : ∀ i ∈ xs, 3 ≤ i := by sorry
theorem len (hr : 4 ≤ r) (hx : good r xs) (hn : n = p.sum + (b + xs.sum)) : xs.length ≤ n := by sorry
variable {X A B Q e : ℝ}
def band (r n d : ℕ) (X A B Q e : ℝ) : Prop := ∀ (a b : ℕ) (z : List ℕ), r ≤ a → Even a → a ≤ b → n = a+b+z.sum → (∀ i ∈ z, 3 ≤ i) → (if a=r then A else 0) + (if a=r+2 then Q else 0) - e ≤ X * term n z a b d ∧ X * term n z a b d ≤ (if a=r then B else 0) + (if a=r+2 then Q else 0) + e
theorem weight (a b : ℕ) (ha : Even a) (he : 0 ≤ e) {T : ℝ}
    (h : (if a=r then A else 0) + (if a=r+2 then Q else 0) - e ≤ T ∧
      T ≤ (if a=r then B else 0) + (if a=r+2 then Q else 0) + e) :
    let k := fun i => (↑(if a=i then (if a=b then 2 else 1) else 0 : ℕ) : ℝ)
    k r * A + k (r+2) * Q - 2*e ≤ factor a b * T ∧
    factor a b * T ≤ k r * B + k (r+2) * Q + 2*e := by sorry
theorem sum_band (hr : 4 ≤ r) (he : 0 ≤ e) (H : band r n d X A B Q e) (hp : ∀ i ∈ p, 3 ≤ i) (hx : good r xs) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = p.sum + (b + xs.sum)) : (DrawBridge.multiplicity r b xs : ℝ) * A + (DrawBridge.multiplicity (r+2) b xs : ℝ) * Q - xs.length * (2*e) ≤ X * comparison n p d b xs ∧ X * comparison n p d b xs ≤ (DrawBridge.multiplicity r b xs : ℝ) * B + (DrawBridge.multiplicity (r+2) b xs : ℝ) * Q + xs.length * (2*e) := by sorry
theorem shift (r : ℕ) (hn : 0 < n) : (n:ℝ)^((↑(r+2) : ℝ)/2) = (n:ℝ)^((r:ℝ)/2) * n := by sorry
def base (n d : ℕ) := exp (-center n d)
def scale (r n : ℕ) := (n:ℝ)^((r:ℝ)/2)
theorem asymptotic_band (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r) {δ : ℝ} (hd : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ∀ d, band r n d (scale r n) (max (q r (base n d) - δ) 0) (q r (base n d) + δ) (q (r+2) (base n d) / n) (δ / n) := by sorry
theorem carrier_band (hr : 4 ≤ r) (he : 0 ≤ e) (hq : 0 ≤ Q) (H : band r n d X A B Q e) (hp : ∀ i ∈ p, 3 ≤ i) (hx : good r (b::xs)) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = p.sum + (b + xs.sum)) (big : r < b + xs.sum) : ((b::xs).count r : ℝ)*A + ((b::xs).count (r+2) : ℝ)*Q - (Q+2*n*e) ≤ X * comparison n p d b xs ∧ X * comparison n p d b xs ≤ ((b::xs).count r : ℝ)*B + ((b::xs).count (r+2) : ℝ)*Q + 2*n*e := by sorry
def delta (r : ℕ) (g h : List ℕ) : ℕ := g.count r - h.count r
def signedNext (r : ℕ) (g h : List ℕ) : ℝ := (h.count (r+2) : ℝ) - (g.count (r+2) : ℝ)
theorem oriented_band (hr : 4 ≤ r) (he : 0 ≤ e) (hq : 0 ≤ Q) (H : band r n d X A B Q e) (hg : admits r true n g) (hh : admits r true n h) (gt : h.count r < g.count r) : signedNext r g h * Q - (delta r g h : ℝ)*B - (Q+4*n*e) ≤ X * (probability h d - probability g d) ∧ X * (probability h d - probability g d) ≤ signedNext r g h * Q - (delta r g h : ℝ)*A + (Q+4*n*e) := by sorry
def value (r n d : ℕ) (g h : List ℕ) := scale r n * (probability h d - probability g d)
def model (r n d : ℕ) (g h : List ℕ) (k : ℕ) := (signedNext r g h / n) * q (r+2) (base n d) - (k:ℝ) * q r (base n d)
theorem two_counts (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ), admits r true n g → admits r true n h → h.count r < g.count r → value r n d g h ≤ model r n d g h (min (delta r g h) 2) + ε ∧ (delta r g h = 1 → model r n d g h 1 - ε ≤ value r n d g h) := by sorry
theorem envelope (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ), admits r true n g → admits r true n h → h.count r < g.count r → value r n d g h ≤ ((h.count (r+2):ℝ) / n) * q (r+2) (base n d) - q r (base n d) + ε := by sorry
theorem comparison_nonneg (hr : 4 ≤ r) (hx : good r xs) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = p.sum + (b + xs.sum)) : 0 ≤ comparison n p d b xs := by sorry
theorem cut_two (eq : g.count r = h.count r) (le : h.count (r+2) ≤ g.count (r+2)) : ∃ p u v : List ℕ, g.Perm (p ++ u) ∧ h.Perm (p ++ v) ∧ v.count r = 0 ∧ v.count (r+2) = 0 := by sorry
theorem equal_shortest (hb : Bounded) (hr : 4 ≤ r) (he : Even r) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ), admits r true n g → admits r true n h → g.count r = h.count r → h.count (r+2) ≤ g.count (r+2) → scale (r+2) n * (probability h d - probability g d) ≤ C := by sorry
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
variable {r n : ℕ} {g h : List ℕ}
theorem signed_bound (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ), admits r true n g → admits r true n h → h.count r < g.count r → value r n d g h ≤ model r n d g h (min (delta r g h) 2) + ε ∧ (delta r g h = 1 → model r n d g h 1 - ε ≤ value r n d g h) := by sorry
theorem fraction_next (hn : 0 < n) (hh : admits r true n h) : (h.count (r+2):ℝ) / n ≤ 1 / s r := by sorry
theorem positive_envelope (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ), admits r true n g → admits r true n h → h.count r < g.count r → value r n d g h ≤ ((h.count (r+2):ℝ) / n) * q (r+2) (base n d) - q r (base n d) + ε ∧ ((h.count (r+2):ℝ) / n) * q (r+2) (base n d) - q r (base n d) ≤ MaxProfile.profile r (base n d) := by sorry
theorem equal_peak (hr : 4 ≤ r) (he : Even r) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ), admits r true n g → admits r true n h → g.count r = h.count r → h.count (r+2) ≤ g.count (r+2) → scale (r+2) n * P h g ≤ C := by sorry
theorem equal_reversal (hr : 4 ≤ r) (he : Even r) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ), admits r true n g → admits r true n h → g.count r = h.count r → scale (r+2) n * R g h ≤ C := by sorry
theorem positive_peak (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ), admits r true n g → admits r true n h → h.count r < g.count r → scale r n * P h g ≤ L r + ε := by sorry
theorem reversal_upper (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ), admits r true n g → admits r true n h → scale r n * R g h ≤ L r + ε := by sorry
theorem max_upper (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, Even n → scale r n * Rmax r true n ≤ L r + ε := by sorry
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
theorem necessary (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r < (G i).count r) (hp : Tendsto (fun i => value r (m i) (d i) (G i) (H i)) atTop (𝓝 (L r))) : Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧ Tendsto (fun i => signedNext r (G i) (H i) / m i) atTop (𝓝 (1 / s r)) ∧ ∀ᶠ i in atTop, delta r (G i) (H i) = 1 := by sorry
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter OmissionLimit
open scoped Topology
variable {r : ℕ} {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
def near (r : ℕ) (m : ℕ → ℕ) (G H : ℕ → List ℕ) : Prop := (∀ᶠ i in atTop, (G i).count r = (H i).count r + 1) ∧ Tendsto (fun i => signedNext r (G i) (H i) / m i) atTop (𝓝 (1 / s r))
theorem value_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i)) (hc : near r m G H) {x : ℝ} (hx : 0 < x) : Tendsto (fun i => value r (m i) (deadline x (m i)) (G i) (H i)) atTop (𝓝 (MaxProfile.profile r x)) := by sorry
theorem opposite_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i)) (hc : near r m G H) : Tendsto (fun i => -value r (m i) (deadline ((r:ℝ)/2) (m i)) (G i) (H i)) atTop (𝓝 (q r ((r:ℝ)/2) * (1 - (r:ℝ) / (2 * s r)))) := by sorry
theorem sufficient (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i)) (hc : near r m G H) : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r)) := by sorry
theorem positive_eventually (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r ≤ (G i).count r) (hp : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r))) : ∀ᶠ i in atTop, (H i).count r < (G i).count r := by sorry
theorem peak_of_near (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r ≤ (G i).count r) (hp : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r))) : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r)) := by sorry
theorem deadline_parameters (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r < (G i).count r) (hp : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r))) (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) : near r m G H ∧ Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧ ∀ᶠ i in atTop, m i ≤ d i := by sorry
theorem near_of_peak (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hg : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r < (G i).count r) (ht : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r))) : near r m G H := by sorry
theorem opposite_strict (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r < (G i).count r) (hp : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r))) : ∀ᶠ i in atTop, P (H i) (G i) < P (G i) (H i) := by sorry
theorem near_iff (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r ≤ (G i).count r) : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r)) ↔ near r m G H := by sorry
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
variable {r n : ℕ} {g h : List ℕ}
def U (r n : ℕ) := sSup {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧ h.count r < g.count r ∧ x = P h g}
def first (r n : ℕ) := [r,n-r]
theorem witness (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n) : admits r true n (first r n) ∧ admits r true n (pack (r+2) n) ∧ (first r n).count r = (pack (r+2) n).count r + 1 ∧ signedNext r (first r n) (pack (r+2) n) = ((pack (r+2) n).count (r+2) : ℝ) := by sorry
theorem U_greatest (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n) : IsGreatest {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧ h.count r < g.count r ∧ x = P h g} (U r n) := by sorry
theorem global_of_U (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n) (hit : U r n = P h g) : ∀ a b, admits r true n a → admits r true n b → b.count r < a.count r → P b a ≤ P h g := by sorry
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
theorem witness_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => scale r (m i) * R (first r (m i)) (pack (r+2) (m i))) atTop (𝓝 (L r)) := by sorry
theorem U_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => scale r (m i) * U r (m i)) atTop (𝓝 (L r)) := by sorry
theorem reversal_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => scale r (m i) * Rmax r true (m i)) atTop (𝓝 (L r)) := by sorry
theorem reversal_equivalent (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => Rmax r true (m i) / (L r * (m i:ℝ)^(-((r:ℝ)/2)))) atTop (𝓝 1) := by sorry
theorem U_pair (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r < (G i).count r ∧ U r (m i) = P (H i) (G i)) : ∀ᶠ i in atTop, P (H i) (G i) < P (G i) (H i) ∧ U r (m i) = R (G i) (H i) := by sorry
theorem U_eq_Rmax (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : ∀ᶠ i in atTop, U r (m i) = Rmax r true (m i) := by sorry
theorem Rmax_parameters (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧ (H i).count r ≤ (G i).count r ∧ Rmax r true (m i) = R (G i) (H i)) (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) : near r m G H ∧ Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧ ∀ᶠ i in atTop, m i ≤ d i ∧ (H i).count r < (G i).count r ∧ P (H i) (G i) < P (G i) (H i) ∧ U r (m i) = P (H i) (G i) := by sorry
theorem two_lengths (hh : admits r true n h) : h.count r * r + h.count (r+2) * (r+2) ≤ n := by sorry
theorem fraction_limits (hr : 4 ≤ r) (hm : Tendsto m atTop atTop) (hh : ∀ᶠ i in atTop, admits r true (m i) (H i)) (hc : near r m G H) : Tendsto (fun i => ((H i).count (r+2):ℝ) / m i) atTop (𝓝 (1 / s r)) ∧ Tendsto (fun i => ((H i).count r:ℝ) / m i) atTop (𝓝 0) := by sorry
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Filter
open scoped Topology
variable {r : ℕ} {m : ℕ → ℕ}
theorem ratio_constant_pos (hr : 4 ≤ r) : 0 < L r / (q r ((r:ℝ)/2) / r) := by sorry
theorem even_ratio_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => (m i:ℝ) * (Rmax r true (m i) / D r true (m i))) atTop (𝓝 (L r / (q r ((r:ℝ)/2) / r))) := by sorry
theorem even_ratio_equivalent (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i)) : Tendsto (fun i => (Rmax r true (m i) / D r true (m i)) / ((L r / (q r ((r:ℝ)/2) / r)) / m i)) atTop (𝓝 1) := by sorry
theorem bipartite_reversal : Tendsto (fun k : ℕ => ((↑(2*k):ℝ)^2) * Rmax 4 true (2*k)) atTop (𝓝 (L 4)) := by sorry
theorem bipartite_ratio : Tendsto (fun k : ℕ => (↑(2*k):ℝ) * (Rmax 4 true (2*k) / D 4 true (2*k))) atTop (𝓝 (L 4 / (q 4 2 / 4))) := by sorry
end Coupon.EvenGap
