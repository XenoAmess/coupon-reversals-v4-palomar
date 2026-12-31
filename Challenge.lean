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
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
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
theorem transfer (y : R) (a b : Nat) : cycle y (a+1) * cycle y (b+1) + y * cycle y a * cycle y b = cycle y (a+b+2) + y * cycle y (a+b) := by sorry
theorem merge (y : R) (a r : Nat) : cycle y a * cycle y (a+r) - cycle y (a+(a+r)) = (-y)^a * cycle y r := by sorry
def corrections (y : R) (b : Nat) : List Nat → R
  | [] => 0
  | a :: xs => (-y)^a * cycle y (b-a) * coverProduct y xs + corrections y (a+b) xs
theorem telescope (y : R) (b : Nat) (xs : List Nat) (h : ∀ a ∈ xs, a ≤ b) : coverProduct y (b :: xs) - cycle y (b + xs.sum) = corrections y b xs := by sorry
theorem compareResiduals (y : R) (shared : List Nat) (b c : Nat) (xs zs : List Nat) (hb : ∀ a ∈ xs, a ≤ b) (hc : ∀ a ∈ zs, a ≤ c) (size : b+xs.sum = c+zs.sum) : coverProduct y shared * coverProduct y (b :: xs) - coverProduct y shared * coverProduct y (c :: zs) = coverProduct y shared * (corrections y b xs - corrections y c zs) := by sorry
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
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) : 0 ≤ w - log (1+w) ∧ w - log (1+w) ≤ w^2/2 := by sorry
theorem f_error {w : ℝ} (hw : 0 ≤ w) :
    |f w - 2*w| ≤ 2*w^2 := by sorry
theorem adjacent_error {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℕ) :
    |f (x^j) - f (x^(j+1)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
variable {u v x : ℝ}
theorem even_factor (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) : u^(2*i) + v^(2*i) = u^(2*i) * (1+x^i) := by sorry
theorem even_pos (hu : 0 < u) (v : ℝ) (i : ℕ) : 0 < u^(2*i) + v^(2*i) := by sorry
theorem even_log (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) : log (u^(2*i) + v^(2*i)) = (2:ℝ)*i*log u + log (1+x^i) := by sorry
theorem pos_A (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (A j) := by sorry
theorem pos_B (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (B j) := by sorry
theorem triple_log (hu : 0 < u) (hx : x = (v/u)^2) (a b c : ℕ) : log (F u v [2*a,2*b,2*c]) = 2*((a:ℝ)+b+c)*log u + log (1+x^a) + log (1+x^b) + log (1+x^c) := by sorry
theorem slot_identity (hu : 0 < u) (hx : x = (v/u)^2) (j : ℕ) : log (F u v (A j) / F u v (B j)) = f (x^j) - f (x^(j+1)) := by sorry
theorem slot_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1) (j : ℕ) :
    |log (F u v (A j) / F u v (B j)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
theorem legal_append {G H : List ℕ} {h : ℕ} (p : Legal h G) (q : Legal h H) : Legal h (G ++ H) := by sorry
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
theorem legal_copies {G : List ℕ} {h : ℕ} (p : Legal h G) (n : ℕ) : Legal h (copies G n) := by sorry
theorem sizes_copies (G : List ℕ) (n : ℕ) : (copies G n).sum = G.sum * n ∧ (copies G n).length = G.length * n := by sorry
theorem F_append (u v : ℝ) (G H : List ℕ) : F u v (G ++ H) = F u v G * F u v H := by sorry
theorem F_copies (u v : ℝ) (G : List ℕ) (n : ℕ) : F u v (copies G n) = (F u v G)^n := by sorry
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ := (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ := (univ.image fun s => a s i).max' (univ_nonempty.image _)
theorem between (s : σ) (i : ℕ) : low a i ≤ a s i ∧ a s i ≤ high a i := by sorry
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
theorem counts (s : σ) (i : ℕ) : nA a s i + nB a s i = width a i := by sorry
theorem cast_count {p q : ℤ} (h : q ≤ p) : ((p-q).toNat : ℝ) = (p : ℝ) - q := by sorry
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ := copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
theorem slots_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (i : ℕ) : Legal h (slots a K s i) := by sorry
theorem slots_sizes (K : ℕ) (s : σ) (i : ℕ) : (slots a K s i).sum = (8*(K+i)+4) * width a i ∧ (slots a K s i).length = 3 * width a i := by sorry
theorem slots_F (K : ℕ) (s : σ) (i : ℕ) : F u v (slots a K s i) = (F u v (A (K+i)))^(nA a s i) * (F u v (B (K+i)))^(nB a s i) := by sorry
theorem slots_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) : 0 < F u v (slots a K s i) := by sorry
theorem slots_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) : log (F u v (slots a K s i)) = ((a s i : ℝ) - low a i) * log (F u v (A (K+i))) + ((high a i : ℝ) - a s i) * log (F u v (B (K+i))) := by sorry
theorem slots_diff (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (i : ℕ) : log (F u v (slots a K s i)) - log (F u v (slots a K l i)) = ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by sorry
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
theorem graph_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (m : ℕ) : Legal h (graph a K s m) := by sorry
theorem graph_sizes (K : ℕ) (s : σ) (m : ℕ) : (graph a K s m).sum = ∑ i ∈ range m, (8*(K+i)+4) * width a i ∧ (graph a K s m).length = 3 * ∑ i ∈ range m, width a i := by sorry
theorem graph_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (m : ℕ) : 0 < F u v (graph a K s m) := by sorry
theorem graph_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (m : ℕ) : log (F u v (graph a K s m) / F u v (graph a K l m)) = ∑ i ∈ range m, ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by sorry
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
theorem graph_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1)
    (K : ℕ) (s l : σ) (m : ℕ) :
    |log (F u v (graph a K s m) / F u v (graph a K l m)) -
      2*(1-x)*x^K*(poly a s m x - poly a l m x)| ≤ 4*x^(2*K) * distance a s l m := by sorry
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
theorem root_bounds {y : ℝ} (hy : 0 < y) : 0 < U y ∧ V y < 0 ∧ 0 < X y ∧ X y < 1 := by sorry
theorem root_relations {y : ℝ} (hy : 0 < y) : U y + V y = y ∧ U y * V y = -y ∧ y = (1 - √(X y))^2 / √(X y) := by sorry
theorem lemma5 (K h r : ℕ) (hk : h ≤ K) :
    ∃ G : σ → List ℕ, (∀ s, Legal h (G s) ∧
      (G s).sum = ∑ i ∈ range (r+1), (8*(K+i)+4) * width a i ∧
      (G s).length = 3 * ∑ i ∈ range (r+1), width a i) ∧
    ∀ y : ℝ, 0 < y → ∀ s l : σ,
      |log (F (U y) (V y) (G s) / F (U y) (V y) (G l)) -
        2*(1-X y)*X y^K*(poly a s (r+1) (X y) - poly a l (r+1) (X y))| ≤
          4*X y^(2*K) * distance a s l (r+1) := by sorry
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
theorem transfer_step (y : ℝ) (n : ℕ) (b c : Bool) : transfer y (n+2) b c = y * (transfer y (n+1) b c + transfer y n b c) := by sorry
theorem trace_step (y : ℝ) (n : ℕ) : trace y (n+2) = y * (trace y (n+1) + trace y n) := by sorry
theorem trace_roots {y : ℝ} (hy : 0 < y) (n : ℕ) : trace y n = U y^n + V y^n := by sorry
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem words_mem (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by sorry
theorem words_nodup (n : ℕ) : (words n).Nodup := by sorry
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) : valid l r w = true ↔ ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by sorry
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) : (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by sorry
theorem cyclic_iff (w : List Bool) : cyclic w = true ↔ ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by sorry
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ := if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ := ((words n).map (weight y b c)).sum
theorem weight_false (y : ℝ) (b c : Bool) : weight y b c ∘ (false :: ·) = fun w => y * weight y false c w := by sorry
theorem weight_true (y : ℝ) (b c : Bool) : weight y b c ∘ (true :: ·) = fun w => (if b then 0 else 1) * weight y true c w := by sorry
theorem interval_step (y : ℝ) (n : ℕ) (b c : Bool) : interval y (n+1) b c = y * interval y n false c + (if b then 0 else 1) * interval y n true c := by sorry
theorem transfer_interval (y : ℝ) (n : ℕ) (b c : Bool) : transfer y (n+1) b c = (if c then 1 else y) * interval y n b c := by sorry
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ := if cyclic w then y^(w.count false) else 0
theorem cycle_sum (y : ℝ) (n : ℕ) : cycle y (n+1) = ((words (n+1)).map (cyclicWeight y)).sum := by sorry
theorem cycle_trace (y : ℝ) (n : ℕ) : cycle y n = trace y n := by sorry
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
theorem cover_eq_F {y : ℝ} (hy : 0 < y) (G : List ℕ) : coverProduct y G = F (U y) (V y) G := by sorry
theorem switch {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let y := exp t - 1
    let x := X y
    let D := log (coverProduct y (A j) / coverProduct y (B j))
    (A j).sum = 8*j+4 ∧ (B j).sum = 8*j+4 ∧
    (A j).length = 3 ∧ (B j).length = 3 ∧
    D = f (x^j) - f (x^(j+1)) ∧ |D - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) := ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
omit [Nonempty σ] in
theorem eval_padded (z : σ → List ℤ) (s : σ) (x : ℝ) : evalList (z s) x = poly (coeff z) s (columns z) x := by sorry
theorem lemma5_lists (z : σ → List ℤ) (K h : ℕ) (hmin : 2 ≤ h) (hk : h ≤ K) :
    ∃ G : σ → List ℕ,
    (∀ s, (∀ j ∈ G s, 2*h ≤ j ∧ j % 2 = 0 ∧ 4 ≤ j) ∧
      (G s).sum = ∑ i ∈ range (columns z), (8*(K+i)+4) * width (coeff z) i ∧
      (G s).length = 3 * ∑ i ∈ range (columns z), width (coeff z) i) ∧
    ∀ t : ℝ, 0 < t →
      let y := exp t - 1
      let x := X y
      (∀ s, 0 < coverProduct y (G s)) ∧
      ∀ s l : σ,
       |log (coverProduct y (G s) / coverProduct y (G l)) -
         2*(1-x)*x^K*(evalList (z s) x - evalList (z l) x)| ≤
           4*x^(2*K) * ∑ i ∈ range (columns z), |(coeff z s i : ℝ) - coeff z l i| := by sorry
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
theorem pos_base (hy : 0 ≤ y) : 0 < mom P 0 y := by sorry
theorem mom_nonneg (j : ℕ) (hy : 0 ≤ y) : 0 ≤ mom P j y := by sorry
theorem mom_deriv (j : ℕ) (hy : 0 < y) : HasDerivAt (mom P j) (mom P (j+1) y / y) y := by sorry
theorem variance (hy : 0 < y) : 0 ≤ mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by sorry
theorem degree_deriv (hy : 0 < y) : ∃ D, HasDerivAt (degreeMean P) D y ∧ 0 ≤ D := by sorry
theorem degree_bounds (hy : 0 ≤ y) : (P.m:ℝ) ≤ degreeMean P y ∧ degreeMean P y ≤ (P.m:ℝ) + P.r := by sorry
theorem pos_y (ht : 0 < t) : 0 < exp t - 1 := by sorry
theorem packet_bounds (ht : 0 < t) : t ≤ packet t ∧ packet t ≤ exp t := by sorry
theorem packet_deriv (ht : 0 < t) : ∃ D, HasDerivAt packet D t ∧ 0 < D := by sorry
theorem mean_deriv (ht : 0 < t) : ∃ D, HasDerivAt (mean P) D t ∧ 0 < D := by sorry
theorem mean_strict : StrictMonoOn (mean P) (Ioi (0:ℝ)) := by sorry
theorem mean_bounds (ht : 0 < t) : (P.m:ℝ) * packet t ≤ mean P t ∧ mean P t ≤ ((P.m:ℝ)+P.r) * packet t := by sorry
theorem mean_ge (ht : 0 < t) : t ≤ mean P t := by sorry
theorem degree_zero : degreeMean P 0 = (P.m:ℝ) := by sorry
theorem degree_cont : ContinuousAt (degreeMean P) 0 := by sorry
theorem mean_small {u : ℝ} (hu : (P.m:ℝ) < u) : ∃ t, 0 < t ∧ mean P t < u := by sorry
theorem mean_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! t, 0 < t ∧ mean P t = u := by sorry
theorem Q_deriv (hy : 0 < y) : HasDerivAt (Q P) (Q P y * degreeMean P y / y) y := by sorry
theorem psi_deriv (z : ℝ) : HasDerivAt (psi P) (mean P (exp z)) z := by sorry
theorem psi_second_pos (z : ℝ) : 0 < deriv (deriv (psi P)) z := by sorry
theorem saddle_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! z, deriv (psi P) z = u := by sorry
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
theorem factor_pos (ht : 0 < t) : 0 < factor t := by sorry
theorem factor_mono (h₀ : 0 < t₀) (ht : t₀ ≤ t) : factor t₀ ≤ factor t := by sorry
theorem packet_exact (ht : 0 < t) : HasDerivAt packet (factor t * (exp t / (exp t - 1))^2) t := by sorry
theorem packet_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) : factor t₀ ≤ deriv packet t := by sorry
variable (P : Data)
theorem mean_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) : (P.m : ℝ) * factor t₀ ≤ deriv (mean P) t := by sorry
theorem psi_lower (z : ℝ) (h₀ : 0 < t₀) (ht : t₀ ≤ exp z) : (P.m : ℝ) * exp z * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) z := by sorry
theorem variance_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) : (P.m : ℝ) * t * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) (log t) := by sorry
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
theorem nonzero (p : Polynomial ℕ) (h : 0 < p.eval 0) : p ≠ 0 := by sorry
theorem pair_shape (j : ℕ) : (pair j).1.natDegree = j ∧ (pair j).2.natDegree = j ∧ (pair j).1.eval 0 = 2 ∧ 0 < (pair j).2.eval 0 := by sorry
theorem cycle_formula (j : ℕ) (y : ℝ) : LogSwitch.cycle y (2*j) = y^j * ev (pair j).1 y ∧ LogSwitch.cycle y (2*j+1) = y^(j+1) * ev (pair j).2 y := by sorry
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
theorem factors_shape (g : List ℕ) (hg : even g) : g.sum % 2 = 0 ∧ (factors g).natDegree = g.sum / 2 ∧ (factors g).eval 0 = 2 ^ g.length ∧ ∀ y : ℝ, LogSwitch.coverProduct y g = y^(g.sum/2) * ev (factors g) y := by sorry
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
theorem data (l : ℕ) (g : List ℕ) (hg : even g) (hn : 0 < 2*l + g.sum) : ∃ P : SaddleReal.Data, P.m=l+g.sum/2 ∧ P.r=g.sum/2 ∧ (∀ y, SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g) ∧ SaddleReal.psi P = field l g := by sorry
theorem real_axis (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l+g.sum=n) : (∀ α : ℝ, 1/2 < α → ∃! z, deriv (field l g) z = n*α) ∧ (∀ z, 0 < deriv (deriv (field l g)) z) ∧ StrictMono (deriv (field l g)) ∧ ∀ z, (n:ℝ)/2 * SaddleReal.packet (exp z) ≤ deriv (field l g) z ∧ deriv (field l g) z ≤ ((n:ℝ)-l) * SaddleReal.packet (exp z) := by sorry
theorem root_cap (y : ℝ) (hy : 0 < y) : LogSwitch.U y ≤ √y * exp (√y) := by sorry
theorem single_cap (t : ℝ) (ht : 0 < t) (j : ℕ) : 2*t^j ≤ LogSwitch.cycle (exp t-1) (2*j) ∧ LogSwitch.cycle (exp t-1) (2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√(exp t-1))) := by sorry
def remTerm (t : ℝ) := t+2*√(exp t-1)
theorem mono_low (l : ℕ) (t : ℝ) (ht : 0 < t) : t^l ≤ (exp t-1)^l ∧ (exp t-1)^l ≤ t^l*exp ((l:ℝ)*remTerm t) := by sorry
theorem global_cap (l : ℕ) (g : List ℕ) (hg : even g) (t : ℝ) (ht : 0 < t) :
    let m := l + g.sum/2
    let A := (2:ℝ)^g.length * t^m
    let B := (exp t-1)^l * LogSwitch.coverProduct (exp t-1) g
    A ≤ B ∧ B ≤ A * exp ((m:ℝ)*remTerm t) := by sorry
theorem field_cap (l : ℕ) (g : List ℕ) (hg : even g) (z : ℝ) :
    let m := ((l+g.sum/2:ℕ):ℝ)
    let s := g.length * log 2 + m*z
    s ≤ field l g z ∧ field l g z ≤ s + m * remTerm (exp z) := by sorry
theorem upper_mean (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l+g.sum=n) (z : ℝ) : deriv (field l g) z ≤ (n:ℝ)/2 * (1+remTerm (exp z * exp 1)) := by sorry
theorem uniformly_positive {a : ℝ} (ha : 1/2 < a) : ∃ u : ℝ, 0 < u ∧ ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l+g.sum=n → ∀ z : ℝ, n*a ≤ deriv (field l g) z → u ≤ exp z := by sorry
theorem packet_linear {t : ℝ} (ht : 0 < t) : SaddleReal.packet t ≤ 1+t := by sorry
theorem compare_t (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l+g.sum=n) {z α : ℝ} (hz : deriv (field l g) z = n*α) : α ≤ 1+exp z ∧ exp z ≤ 2*α := by sorry
theorem real_uniform {a : ℝ} (ha : 1/2 < a) : ∃ c v : ℝ, 0 < c ∧ 0 < v ∧ ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l+g.sum=n → ∀ α : ℝ, a ≤ α → (∃! z, deriv (field l g) z = n*α) ∧ ∀ z : ℝ, deriv (field l g) z = n*α → c*(1+α) ≤ exp z ∧ exp z ≤ 2*α ∧ v*n*(1+α) ≤ deriv (deriv (field l g)) z := by sorry
end Coupon.SaddleFamily
namespace Coupon.WordSeries
open Finset Real
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
theorem diff_coord (f : ℕ → ℝ) (k a : ℕ) : diff (k+1) (fun b => (b:ℝ)*f b) a = (a:ℝ) * diff (k+1) f a + (k+1 : ℝ) * diff k f (a+1) := by sorry
theorem diff_one (k a : ℕ) : diff k (fun _ => 1) a = if k = 0 then 1 else 0 := by sorry
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
theorem diff_pow (d k : ℕ) : diff k (fun b => (b:ℝ)^d) 0 = (k.factorial : ℝ) * (stirling d k : ℝ) := by sorry
theorem diff_hasSum (k a : ℕ) (t : ℝ) : HasSum (fun d : ℕ => diff k (fun b => (b:ℝ)^d) a * t^d / d.factorial) (exp ((a:ℝ)*t) * (exp t - 1)^k) := by sorry
theorem onto_hasSum (k : ℕ) (t : ℝ) : HasSum (fun d : ℕ => (k.factorial:ℝ) * (stirling d k : ℝ) * t^d / d.factorial) ((exp t - 1)^k) := by sorry
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop := ∀ d, W d = ((List.range (r+1)).map (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) := ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
theorem law_real (law : CountLaw n r m W) (d : ℕ) : (W d:ℝ) = ∑ j ∈ range (r+1), (m j:ℝ) * (n-j).factorial * stirling d (n-j) := by sorry
theorem count_hasSum (law : CountLaw n r m W) (t : ℝ) : HasSum (fun d : ℕ => (W d:ℝ) * t^d / d.factorial) (Q n r m (exp t - 1)) := by sorry
theorem probability_hasSum (hn : 0 < n) (law : CountLaw n r m W) (t : ℝ) : HasSum (fun d : ℕ => (n:ℝ)^d * probability n W d * t^d / d.factorial) (Q n r m (exp t - 1)) := by sorry
def atom (p : ℝ) (A M : List ℕ) : ℝ := (A.map fun i => if i ∈ M then 1-p else p).prod
theorem atom_formula (p : ℝ) (A M : List ℕ) (hm : A.filter (fun i => decide (i ∈ M)) = M) : atom p A M = p^(A.length-M.length) * (1-p)^M.length := by sorry
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) := (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) := (L.filter fun M => decide (M.length = j)).length
theorem hist_cons (L : List (List ℕ)) (M : List ℕ) (j : ℕ) : (hist (M::L) j : ℝ) = (if M.length = j then 1 else 0) + (hist L j : ℝ) := by sorry
theorem by_size (L : List (List ℕ)) (w : ℕ → ℝ) (bound : ∀ M ∈ L, M.length ≤ r) : (L.map fun M => w M.length).sum = ∑ j ∈ range (r+1), (hist L j:ℝ) * w j := by sorry
theorem group_atoms (A : List ℕ) (L : List (List ℕ)) (p : ℝ) (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M) (bound : ∀ M ∈ L, M.length ≤ r) : event p A L = ∑ j ∈ range (r+1), (hist L j:ℝ) * (p^(A.length-j) * (1-p)^j) := by sorry
theorem cutoff_length (L : List (List ℕ)) (cut : ∀ j, r < j → hist L j = 0) (M : List ℕ) (hM : M ∈ L) : M.length ≤ r := by sorry
theorem exp_atom (t : ℝ) (j : ℕ) (hj : j ≤ n) : (1-exp (-t))^(n-j) * (1-(1-exp (-t)))^j = exp (-(n:ℝ)*t) * (exp t - 1)^(n-j) := by sorry
theorem keep_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1-exp (-t) ∧ 1-exp (-t) ≤ 1 := by sorry
theorem event_formula (A : List ℕ) (L : List (List ℕ)) (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M) (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0) (hr : r ≤ A.length) (t : ℝ) : event (1-exp (-t)) A L = exp (-(A.length:ℝ)*t) * Q A.length r m (exp t - 1) := by sorry
theorem Q_by_support (n : ℕ) (L : List (List ℕ)) (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0) (y : ℝ) : Q n r m y = (L.map fun M => y^(n-M.length)).sum := by sorry
theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A M : List ℕ) : 0 ≤ atom p A M := by sorry
theorem event_total (sets : List ℕ → List (List ℕ)) (base : sets [] = [[]]) (step : ∀ x A, sets (x::A) = sets A ++ (sets A).map (x :: ·)) (sub : ∀ A M, M ∈ sets A → M.Sublist A) (A : List ℕ) (ha : A.Nodup) (p : ℝ) : event p A (sets A) = 1 := by sorry
end Coupon.WordSeries
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ := if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
theorem poisson_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ poisson t d := by sorry
theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by sorry
theorem positive_condition (ht : 0 < t) (d : ℕ) : 0 < 1 - poisson t 0 ∧ positivePoisson t d = if d = 0 then 0 else poisson t d / (1 - poisson t 0) := by sorry
theorem positive_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ positivePoisson t d := by sorry
theorem positive_pgf (t s : ℝ) : HasSum (fun d => positivePoisson t d * s^d) ((exp (t*s) - 1) / (exp t - 1)) := by sorry
theorem positive_sum (ht : 0 < t) : HasSum (positivePoisson t) 1 := by sorry
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
theorem convolution_nonneg (ht : 0 < t) (k d : ℕ) : 0 ≤ convolution t k d := by sorry
theorem convolution_pgf (t s : ℝ) (k : ℕ) : HasSum (fun d => convolution t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by sorry
theorem convolution_sum (ht : 0 < t) (k : ℕ) : HasSum (convolution t k) 1 := by sorry
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
theorem B_pos (ht : 0 < t) : 0 < B P t := by sorry
theorem Q_expansion (y : ℝ) : Q P y = ∑ i ∈ range (P.r+1), P.a i * y^(P.m+i) := by sorry
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
theorem weight_nonneg (ht : 0 < t) (i : ℕ) (hi : i ∈ range (P.r+1)) : 0 ≤ weight P t i := by sorry
theorem weight_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i = 1 := by sorry
theorem exponent_mean (ht : 0 < t) : ∑ i ∈ range (P.r+1), ((P.m+i:ℕ):ℝ) * weight P t i = degreeMean P (exp t - 1) := by sorry
def mass (t : ℝ) (d : ℕ) := ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
theorem mass_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ mass P t d := by sorry
theorem mixture_pgf (ht : 0 < t) (s : ℝ) : HasSum (fun d => mass P t d * s^d) (B P (t*s) / B P t) := by sorry
theorem mass_sum (ht : 0 < t) : HasSum (mass P t) 1 := by sorry
def coefficient (d : ℕ) : ℝ := ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) * (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
theorem B_series (x : ℝ) : HasSum (fun d => coefficient P d * x^d) (B P x) := by sorry
theorem scalar_series {a : ℕ → ℝ} {f : ℝ → ℝ} (hs : ∀ x, HasSum (fun d => a d * x^d) (f x)) : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by sorry
theorem coefficient_taylor (d : ℕ) : coefficient P d = iteratedDeriv d (B P) 0 / d.factorial := by sorry
theorem mass_coefficient (ht : 0 < t) (d : ℕ) : mass P t d = t^d * coefficient P d / B P t := by sorry
theorem sum_integral {v : ℕ → ℝ} (hv : Integrable v Measure.count) : (∫ d, v d ∂Measure.count) = ∑' d, v d := by sorry
theorem tilt_deriv {p : ℕ → ℝ} {g : ℝ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (z : ℝ) : HasSum (fun d : ℕ => p d * d * exp ((d:ℝ)*z)) (deriv g z) := by sorry
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
theorem G_zero (t : ℝ) : G P t 0 = 1 := by sorry
theorem G_sum (ht : 0 < t) (x : ℝ) : HasSum (fun d : ℕ => mass P t d * exp ((d:ℝ)*x)) (G P t x) := by sorry
theorem G_deriv (t x : ℝ) : HasDerivAt (G P t) (G P t x * deriv (psi P) (log t+x)) x := by sorry
theorem psi_twice (x : ℝ) : DifferentiableAt ℝ (deriv (psi P)) x := by sorry
theorem G_first (t : ℝ) : deriv (G P t) 0 = deriv (psi P) (log t) := by sorry
theorem G_second (t : ℝ) : deriv (deriv (G P t)) 0 = deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t) := by sorry
theorem tilt_moments {p : ℕ → ℝ} {g : ℝ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (h₀ : g 0 = 1) : HasSum (fun d : ℕ => p d * d) (deriv g 0) ∧ HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) ∧ HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv g 0)^2) (deriv (deriv g) 0 - (deriv g 0)^2) := by sorry
theorem mean_variance (ht : 0 < t) : HasSum (fun d : ℕ => mass P t d * d) (deriv (psi P) (log t)) ∧ HasSum (fun d : ℕ => mass P t d * (d:ℝ)^2) (deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t)) ∧ HasSum (fun d : ℕ => mass P t d * ((d:ℝ) - deriv (psi P) (log t))^2) (deriv (deriv (psi P)) (log t)) := by sorry
theorem taylor_distribution (z : ℝ) :
    let p (d : ℕ) := exp z ^ d * (iteratedDeriv d (B P) 0 / d.factorial) / B P (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (psi P) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (psi P) z)^2) (deriv (deriv (psi P)) z) := by sorry
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) := (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
theorem family_moments (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    (hn : 0 < 2*l + g.sum) (z : ℝ) :
    let p (d : ℕ) := exp z ^ d *
      (iteratedDeriv d (familyB l g) 0 / d.factorial) / familyB l g (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (SaddleFamily.field l g) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (SaddleFamily.field l g) z)^2)
      (deriv (deriv (SaddleFamily.field l g)) z) := by sorry
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) := ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
theorem joint_nonneg (ht : 0 < t) {k : ℕ} (v : Fin k → ℕ) : 0 ≤ joint t v := by sorry
theorem joint_zero (t : ℝ) {k : ℕ} (v : Fin k → ℕ) (i : Fin k) (hi : v i = 0) : joint t v = 0 := by sorry
theorem pair_sum {ι κ : Type} {p : ι → ℝ} {q : κ → ℝ} {a b : ℝ} (hp : HasSum p a) (hq : HasSum q b) : HasSum (fun x : ι × κ => p x.1 * q x.2) (a*b) := by sorry
theorem tuple_sum {p : ℕ → ℝ} {a : ℝ} (hp : HasSum p a) (k : ℕ) : HasSum (fun v : Fin k → ℕ => ∏ i, p (v i)) (a^k) := by sorry
theorem joint_sum (ht : 0 < t) (k : ℕ) : HasSum (fun v : Fin k → ℕ => joint t v) 1 := by sorry
theorem joint_pgf (t s : ℝ) (k : ℕ) : HasSum (fun v : Fin k → ℕ => joint t v * s^(total v)) (((exp (t*s)-1)/(exp t-1))^k) := by sorry
def totalMass (t : ℝ) (k d : ℕ) := ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
theorem totalMass_pgf (t s : ℝ) (k : ℕ) : HasSum (fun d => totalMass t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by sorry
theorem convolution_joint (t : ℝ) (k d : ℕ) : convolution t k d = ∑' v : ((@total k) ⁻¹' {d}), ∏ i, positivePoisson t (v.val i) := by sorry
theorem mixture_joint (ht : 0 < t) (d : ℕ) : t^d * (iteratedDeriv d (B P) 0 / d.factorial) / B P t = ∑ i ∈ range (P.r+1), weight P t i * ∑' v : ((@total (P.m+i)) ⁻¹' {d}), ∏ j, positivePoisson t (v.val j) := by sorry
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) := mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
theorem packetVariance_deriv (ht : 0 < t) : HasDerivAt packet (packetVariance t / t) t := by sorry
theorem degreeVariance_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (degreeMean P) (degreeVariance P y / y) y := by sorry
theorem sum_index (ht : 0 < t) (k : ℕ) : ∑ i ∈ range (P.r+1), (i:ℝ)^k * weight P t i = mom P k (exp t - 1) / mom P 0 (exp t - 1) := by sorry
theorem degree_variance_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 = degreeVariance P (exp t-1) := by sorry
theorem total_variance (ht : 0 < t) : deriv (deriv (psi P)) (log t) = packetVariance t * degreeMean P (exp t - 1) + (packet t)^2 * degreeVariance P (exp t - 1) := by sorry
theorem conditional_moments (ht : 0 < t) {k : ℕ} (hk : 0 < k) : HasSum (fun d : ℕ => convolution t k d * d) (k * packet t) ∧ HasSum (fun d : ℕ => convolution t k d * ((d:ℝ) - k * packet t)^2) (k * packetVariance t) := by sorry
theorem positive_moments (ht : 0 < t) : HasSum (fun d : ℕ => positivePoisson t d * d) (packet t) ∧ HasSum (fun d : ℕ => positivePoisson t d * ((d:ℝ) - packet t)^2) (packetVariance t) := by sorry
theorem packetVariance_pos (ht : 0 < t) : 0 < packetVariance t := by sorry
theorem variance_lower (ht : 0 < t) : (P.m : ℝ) * packetVariance t ≤ deriv (deriv (psi P)) (log t) := by sorry
theorem family_bounds (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) : (n:ℝ)/2 * (t / (1-exp (-t))) ≤ deriv (SaddleFamily.field l g) (log t) ∧ deriv (SaddleFamily.field l g) (log t) ≤ ((n:ℝ)-l) * (t / (1-exp (-t))) ∧ (n:ℝ)/2 * packetVariance t ≤ deriv (deriv (SaddleFamily.field l g)) (log t) := by sorry
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
theorem shift (μ : ℝ) (n : ℕ) : ((n:ℝ)+1) * poisson μ (n+1) = μ*poisson μ n := by sorry
theorem first (μ : ℝ) : HasSum (fun k : ℕ => (k:ℝ)*poisson μ k) μ := by sorry
theorem pair (μ : ℝ) : HasSum (fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) (μ^2) := by sorry
theorem variance (μ : ℝ) : HasSum (fun k : ℕ => ((k:ℝ)-μ)^2*poisson μ k) μ := by sorry
theorem lower (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : μ+r ≤ d) : a - μ / r^2 ≤ p d := by sorry
theorem upper (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : d+r ≤ μ) : p d ≤ a + μ / r^2 := by sorry
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
open PoissonTransfer (shift first variance)
theorem segment (s : Finset ℕ) (p : ℕ → ℝ) : HasSum (fun k => if k ∈ s then p k else 0) (∑ k ∈ s, p k) := by sorry
theorem mode {d : ℕ} (hd : 0 < d) (k : ℕ) : poisson d k ≤ poisson d d := by sorry
def window (d : ℕ) := (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
theorem window_mem {d k : ℕ} (hd : 0 < d) : k ∈ window d ↔ |(k:ℝ)-d| ≤ 2*√(d:ℝ) := by sorry
theorem concentration {d : ℕ} (hd : 0 < d) : (3:ℝ)/4 ≤ ∑ k ∈ window d, poisson d k := by sorry
theorem truncation {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L) : 1 ≤ (∑ k ∈ Icc 1 L, poisson t k) + exp (-t) + t/L := by sorry
theorem half_exp {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L) (h₀ : 10 ≤ exp t) (h₁ : 5*t ≤ 2*L) : exp t / 2 ≤ ∑ k ∈ Icc 1 L, t^k/k.factorial := by sorry
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
theorem numeric (B : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < cut n ∧ 0 < n ∧ ∀ N : ℕ, n ≤ 2*N → N ≤ n → 0 < rate n N B ∧ 10 ≤ exp (rate n N B) ∧ 5*rate n N B ≤ 2*cut n ∧ (log n+B)/2-3/2 ≤ rate n N B := by sorry
theorem tail (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      let v := rate n N B
      let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
      exp v/2 ≤ S ∧ n ≤ 4*exp (3-B)*S^2 := by sorry
end Coupon.TailWindow
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
theorem fac_eq (i : ℕ) : fac i = i.factorial := by sorry
theorem cast_sum (f : ℕ → ℕ) (L : ℕ) : (sumTo L f : ℝ) = ∑ k ∈ Icc 1 L, (f k : ℝ) := by sorry
theorem scaled {i L N : ℕ} (h : i ≤ L) (p : 0 < N) (z : ℕ) : (scaledTerm L N z i : ℝ) = (fac L * (N : ℝ)^L) * (((z : ℝ)/N)^i/i.factorial) := by sorry
theorem scale_sum {N : ℕ} (p : 0 < N) (L z : ℕ) : (sumTo L (scaledTerm L N z) : ℝ) = (fac L * (N:ℝ)^L) * ∑ i ∈ Icc 1 L, ((z:ℝ)/N)^i/i.factorial := by sorry
variable {α : Type} [DecidableEq α]
theorem square (A : List α) (clauses : List (List α)) (p : 0 < A.length)
    {d₀ d : ℕ} (hd : d₀ ≤ d) (L : ℕ) :
    let z := d₀-2*L-A.length
    let S := ∑ i ∈ Icc 1 L, ((z:ℝ)/A.length)^i/i.factorial
    S^2 * (count A (covers clauses) d : ℝ) ≤
      count (extend (extend A)) (required (required (covers clauses))) d := by sorry
theorem uniform (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ (A : List α) (clauses : List (List α)), n ≤ 2*A.length → A.length ≤ n → ∀ d : ℕ, start n B ≤ d → (n : ℝ) * count A (covers clauses) d ≤ 4*exp (3-B)*count (extend (extend A)) (required (required (covers clauses))) d := by sorry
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
theorem map_words (f : α → ℕ) (A : List α) (d : ℕ) : (words A d).map (List.map f) = Words.words (A.map f) d := by sorry
theorem count_onto (A : List α) (ha : A.Nodup) (p : List α → Bool) (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ) (hf : Function.Injective f) (d : ℕ) : (count A p d : ℤ) = onto d A.length := by sorry
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
theorem inj_codeLetter {f : α → ℕ} (h : Function.Injective f) : Function.Injective (codeLetter f) := by sorry
def singletons (A : List ℕ) := A.map fun i => [i]
theorem singles (A w : List ℕ) : covers (singletons A) w = true ↔ A ⊆ w := by sorry
theorem doubles (A : List ℕ) (w : List (Option (Option ℕ))) : required (required (covers (singletons A))) w = true ↔ extend (extend A) ⊆ w := by sorry
theorem transfer (d k : ℕ) : onto d k = ((k.factorial * WordSeries.stirling d k : ℕ) : ℤ) := by sorry
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
theorem cast_count (A : List α) (ha : A.Nodup) (p : List α → Bool) (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ) (hf : Function.Injective f) (d : ℕ) : (count A p d : ℝ) = weight d A.length := by sorry
theorem uniform (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ 2*k → k ≤ n → ∀ d : ℕ, start n B ≤ d → (n:ℝ)*weight d k ≤ 4*exp (3-B)*weight d (k+2) := by sorry
theorem egf (k : ℕ) (t : ℝ) : HasSum (fun d : ℕ => weight d k * t^d / d.factorial) ((exp t - 1)^k) := by sorry
end Coupon.TailOnto
namespace Coupon.ExactInterpolation
open Real Complex
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ := iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ := 1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t * Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ := deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
theorem kernel_periodic (P : ℂ → ℂ) (d : ℕ) (t : ℝ) : Function.Periodic (kernel P d t) (2 * π) := by sorry
theorem kernel_integral (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ) {t : ℝ} (ht : 0 < t) : (∫ θ : ℝ in -π..π, kernel P d t θ) = (2 * (π : ℂ) * I / d.factorial) * iteratedDeriv d P 0 := by sorry
theorem kernel_phase (B P : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < t) (hb : B t ≠ 0) (θ : ℝ) : P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t * Complex.exp (-(d : ℂ) * ((θ : ℂ) * I)) = ((t : ℂ)^d / (I * B t)) * kernel P d t θ := by sorry
theorem extract (B P : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) : IB B P n α t = (t : ℂ)^d * coeff P d / B t := by sorry
theorem ratio (B P : ℂ → ℂ) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P) (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) (hc : coeff B d ≠ 0) : IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ := psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
theorem self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ) {α t b c : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (eb : B t = b) (ec : coeff B d = c) : IB B B n α t = ((t^d * c / b : ℝ) : ℂ) ∧ 0 < (IB B B n α t).re := by sorry
theorem log_identity (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ) {α z b c : ℝ} (hd : (n : ℝ) * α = d) (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b) (ec : coeff B d = c) : LB B n α z = Real.log c := by sorry
theorem interpolation (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b c : ℝ} (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b)
    (ec : coeff B d = c) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    LB B n α z = Real.log c ∧ IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
theorem coeff_of_self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ) {α t b a : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : 0 < b) (ha : 0 < a) (eb : B t = b) (ea : IB B B n α t = a) : coeff B d = ((a*b/t^d : ℝ) : ℂ) ∧ 0 < a*b/t^d := by sorry
theorem interpolation_from_integral (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b a : ℝ} (hb : 0 < b) (ha : 0 < a) (eb : B (Real.exp z) = b)
    (ea : IB B B n ((d : ℝ)/n) (Real.exp z) = a) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    0 < (coeff B d).re ∧ (coeff B d).im = 0 ∧
      LB B n α z = Real.log (coeff B d).re ∧
      IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
end Coupon.ExactInterpolation
namespace Coupon.SeriesCoefficient
open ExactInterpolation
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
theorem restrict_iterated (hP : Differentiable ℂ P) (hf : ∀ x : ℝ, P x = (f x:ℂ)) (d : ℕ) (x : ℝ) : iteratedDeriv d P (x:ℂ) = ((iteratedDeriv d f x:ℝ):ℂ) := by sorry
theorem taylor {a : ℕ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d => a d * x^d) (f x)) (d : ℕ) : iteratedDeriv d f 0 / d.factorial = a d := by sorry
theorem coeff_of_extension (hP : Differentiable ℂ P) (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (f t)) (hf : ∀ t : ℝ, P t = (f t:ℂ)) (d : ℕ) : coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by sorry
theorem coeff_of_series (hP : Differentiable ℂ P) (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (P t).re) (hi : ∀ t : ℝ, (P t).im = 0) (d : ℕ) : coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by sorry
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
theorem of_real (hP : Differentiable ℂ P) (hs : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (f t)) (hf : ∀ t : ℝ, P t = (f t:ℂ)) : Represents P n p := by sorry
theorem prob_coeff (hp : Represents P n p) (d : ℕ) : coeff P d = (((n:ℝ)^d * p d / d.factorial : ℝ) : ℂ) := by sorry
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
theorem scale_pos (hn : 0 < n) (d : ℕ) : 0 < scale n d := by sorry
theorem coeff_re (hp : Represents P n p) (d : ℕ) : (coeff P d).re = scale n d * p d := by sorry
theorem coeff_real (hp : Represents P n p) (d : ℕ) : coeff P d = ((coeff P d).re:ℂ) := by sorry
theorem recover (hn : 0 < n) (hp : Represents P n p) (d : ℕ) : (coeff P d).re / scale n d = p d := by sorry
theorem positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) : 0 < (coeff P d).re ↔ 0 < p d := by sorry
theorem rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) : (coeff P d).re < (coeff Q d).re ↔ p d < q d := by sorry
theorem tie_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) : coeff P d = coeff Q d ↔ p d = q d := by sorry
theorem ratio_real (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) : (coeff P d).re / (coeff Q d).re = p d / q d := by sorry
theorem ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) : coeff P d / coeff Q d = ((p d / q d:ℝ):ℂ) := by sorry
theorem exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) (ha : 0 < p d) (hb : 0 < q d) : Real.exp (Real.log (coeff P d).re - Real.log (coeff Q d).re) = p d / q d := by sorry
theorem axis (hp : Represents P n p) (t : ℝ) : P t = ((P t).re:ℂ) := by sorry
theorem integral_value (hn : 0 < n) (hp : Represents P n p) (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) : IB B P n ((d:ℝ)/n) t = (((t^d * scale n d / b) * p d : ℝ):ℂ) := by sorry
theorem integral_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) : (IB B P n ((d:ℝ)/n) t).re < (IB B Q n ((d:ℝ)/n) t).re ↔ p d < q d := by sorry
theorem integral_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) : IB B P n ((d:ℝ)/n) t / IB B Q n ((d:ℝ)/n) t = ((p d / q d : ℝ):ℂ) := by sorry
theorem self_positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) {t : ℝ} (ht : 0 < t) (hb : 0 < (P t).re) : 0 < (IB P P n ((d:ℝ)/n) t).re ↔ 0 < p d := by sorry
theorem log_probability (hn : 0 < n) (hp : Represents P n p) (d : ℕ) (z : ℝ) (hP : 0 < (P (Real.exp z)).re) (ha : 0 < p d) : LB P n ((d:ℝ)/n) z = Real.log (scale n d) + Real.log (p d) := by sorry
theorem log_gap (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re) (ha : 0 < p d) (hb : 0 < q d) : LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y = Real.log (p d) - Real.log (q d) := by sorry
theorem log_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re) (ha : 0 < p d) (hb : 0 < q d) : LB P n ((d:ℝ)/n) x < LB Q n ((d:ℝ)/n) y ↔ p d < q d := by sorry
theorem log_exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re) (ha : 0 < p d) (hb : 0 < q d) : Real.exp (LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y) = p d / q d := by sorry
theorem exp_threshold_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re) (ha : 0 < p d) (hb : 0 < q d) (r : ℝ) : r < LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y ↔ Real.exp r * q d < p d := by sorry
theorem comparison_from_integrals (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (hI : 0 < (IB P P n ((d:ℝ)/n) (Real.exp x)).re)
    (hJ : 0 < (IB Q Q n ((d:ℝ)/n) (Real.exp y)).re) :
    let α := (d:ℝ)/n
    0 < p d ∧ 0 < q d ∧
    (LB P n α x < LB Q n α y ↔ p d < q d) ∧
    Real.exp (LB P n α x - LB Q n α y) = p d / q d ∧
    ∀ r : ℝ, r < LB P n α x - LB Q n α y ↔ Real.exp r * q d < p d := by sorry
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
theorem lift_tr (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ) (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V (k+2)) : a*tr U r j ≤ b*tr V r (j+2) := by sorry
theorem lift_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ) (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V (k+2)) : a*prod U g j ≤ b*prod V g (j+2) := by sorry
theorem tr_pos (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → 0 < W k) : 0 < tr W r j := by sorry
theorem prod_pos (W : ℕ → ℝ) (g : List ℕ) (j : ℕ) (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → 0 < W k) : 0 < prod W g j := by sorry
theorem rest_sum (g : List ℕ) (r : ℕ) : (rest g r).sum = r + g.sum := by sorry
theorem stirling_pos {d k : ℕ} (p : 0 < k) (h : k ≤ d) : 0 < WordSeries.stirling d k := by sorry
theorem positive (g : List ℕ) (j r d : ℕ) (p : 0 < 2*j+r+g.sum) (hd : 2*j+r+g.sum ≤ d) : 0 < K g j r d := by sorry
theorem step (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r → 0 < W k) : tr W r (j+1) ≤ tr W (r+1) j ∨ r = 0 := by sorry
theorem insert_four (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r+4 → 0 < W k) : (if r = 0 then W (j+4) else tr W r (j+4)) ≤ tr W (r+4) j := by sorry
theorem compare (g : List ℕ) (j r d : ℕ) (hd : 2*j+(r+4)+g.sum ≤ d) : K g (j+4) r d ≤ K g j (r+4) d := by sorry
theorem uniform (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (j r d : ℕ), n = 2*j+(r+4)+g.sum → start n B ≤ d → 0 < K g j (r+4) d ∧ 0 < K g (j+2) r d ∧ K g (j+2) r d / K g j (r+4) d ≤ 4*exp (3-B)/n := by sorry
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
def egf (W : ℕ → ℝ) (t v : ℝ) := HasSum (fun d : ℕ => W d * t^d / d.factorial) v
theorem add {U V : ℕ → ℝ} {t u v : ℝ} (a : egf U t u) (b : egf V t v) : egf (fun d => U d + V d) t (u+v) := by sorry
theorem trace_series (W : ℕ → ℕ → ℝ) (t y f : ℝ) (h : ∀ j, egf (fun d => W d j) t (y^j*f)) (r j : ℕ) : egf (fun d => tr (W d) r j) t (y^j*(Coupon.cycle y r*f)) := by sorry
theorem prod_series (g : List ℕ) (t : ℝ) (j : ℕ) : egf (fun d => prod (weight d) g j) t ((exp t-1)^j*coverProduct (exp t-1) g) := by sorry
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
theorem series (g : List ℕ) (j r : ℕ) (t : ℝ) : egf (K g j r) t (Bfun g j r t) := by sorry
def kernel (g : List ℕ) (j r d : ℕ) := (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
theorem coefficient (g : List ℕ) (j r d : ℕ) : kernel g j r d = K g j r d := by sorry
theorem kernel_pos (g : List ℕ) (m j d : ℕ) (hp : 0 < m+g.sum) (hj : 2*j ≤ m) (hd : m+g.sum ≤ d) : 0 < kernel g j (m-2*j) d := by sorry
theorem ratio (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m j d : ℕ), n = m+g.sum → 2*(j+2) ≤ m → start n B ≤ d → 0 < kernel g j (m-2*j) d ∧ 0 < kernel g (j+2) (m-2*(j+2)) d ∧ kernel g (j+2) (m-2*(j+2)) d / kernel g j (m-2*j) d ≤ 4*exp (3-B)/n := by sorry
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
theorem factorial_eq (k : ℕ) : GraphVariation.factorial k = k.factorial := by sorry
theorem stirling_eq (d k : ℕ) : GraphVariation.stirling d k = WordSeries.stirling d k := by sorry
theorem count_law (g : List ℕ) (hg : admissible g) : CountLaw g.sum (g.sum/2) (GraphVariation.m g) (successes g) := by sorry
theorem graph_series (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) : HasSum (fun d : ℕ => (g.sum:ℝ)^d * ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial) (Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1)) := by sorry
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
theorem good_mem (g M : List ℕ) : M ∈ good g ↔ M.Sublist (List.range g.sum) ∧ Words.matching (left g) (right g) M := by sorry
theorem good_nodup (g : List ℕ) : (good g).Nodup := by sorry
theorem hist_good (g : List ℕ) (j : ℕ) : hist (good g) j = GraphVariation.m g j := by sorry
theorem full_event (g : List ℕ) (p : ℝ) : event p (List.range g.sum) (Words.subsets (List.range g.sum)) = 1 := by sorry
theorem graph_retention (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    let p := 1-exp (-t)
    0 ≤ p ∧ p ≤ 1 ∧
    event p (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1) := by sorry
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by sorry
open scoped Classical in
theorem wt_mask (g : List ℕ) (y : ℝ) (M : List ℕ) (hm : M ∈ Words.subsets (List.range g.sum)) : wt g y (Words.mask (List.range g.sum) M) = (if Words.covered (left g) (right g) (Words.seen (Words.complement (List.range g.sum) M)) then y^(g.sum-M.length) else 0) := by sorry
theorem Q_masks (g : List ℕ) (hg : admissible g) (y : ℝ) : Q g.sum (g.sum/2) (GraphVariation.m g) y = ((CycleCount.words g.sum).map (wt g y)).sum := by sorry
theorem same_valid (a b : Bool) (w : List Bool) : CycleCount.valid a b w = LogSwitch.valid a b w := by sorry
theorem same_cyclic (w : List Bool) : CycleCount.cyclic w = LogSwitch.cyclic w := by sorry
theorem same_words (n : ℕ) : CycleCount.words n = LogSwitch.words n := by sorry
theorem wt_append (g : List ℕ) (y : ℝ) (u v : List Bool) : wt (u.length::g) y (u++v) = LogSwitch.cyclicWeight y u * wt g y v := by sorry
theorem map_block (b : Bool) (P R : List (List Bool)) : block (P.map (b :: ·)) R = (block P R).map (b :: ·) := by sorry
theorem words_block (n m : ℕ) : CycleCount.words (n+m) = block (CycleCount.words n) (CycleCount.words m) := by sorry
theorem block_sum (g : List ℕ) (y : ℝ) (n : ℕ) (P R : List (List Bool)) (size : ∀ u ∈ P, u.length = n) : ((block P R).map (wt (n::g) y)).sum = (P.map (LogSwitch.cyclicWeight y)).sum * (R.map (wt g y)).sum := by sorry
theorem masks_product (g : List ℕ) (hg : admissible g) (y : ℝ) : ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by sorry
theorem Q_product (g : List ℕ) (hg : admissible g) (y : ℝ) : Q g.sum (g.sum/2) (GraphVariation.m g) y = LogSwitch.coverProduct y g := by sorry
theorem union_product (g h : List ℕ) (hg : admissible g) (hh : admissible h) (y : ℝ) : Q (g++h).sum ((g++h).sum/2) (GraphVariation.m (g++h)) y = Q g.sum (g.sum/2) (GraphVariation.m g) y * Q h.sum (h.sum/2) (GraphVariation.m h) y := by sorry
theorem graph_series_product (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) : HasSum (fun d : ℕ => (g.sum:ℝ)^d * ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial) (LogSwitch.coverProduct (exp t - 1) g) := by sorry
theorem graph_retention_product (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) : event (1-exp (-t)) (List.range g.sum) (good g) = exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t - 1) g := by sorry
end Coupon.WordBridgeTest
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
theorem law (g : List ℕ) : CountLaw g.sum g.sum (GraphVariation.m g) (successes g) := by sorry
theorem cutoff (g : List ℕ) (j : ℕ) (h : g.sum < j) : GraphVariation.m g j = 0 := by sorry
theorem all_masks (g : List ℕ) (y : ℝ) : Q g.sum g.sum (GraphVariation.m g) y = ((CycleCount.words g.sum).map (wt g y)).sum := by sorry
theorem all_product (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (y : ℝ) : ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by sorry
theorem same_cycle (y : ℝ) (r : ℕ) : LogSwitch.cycle y r = Coupon.cycle y r := by sorry
theorem same_product (g : List ℕ) (y : ℝ) : LogSwitch.coverProduct y g = Coupon.coverProduct y g := by sorry
theorem series (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (t : ℝ) : egf (fun d => (successes g d : ℝ)) t (Coupon.coverProduct (exp t - 1) g) := by sorry
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
theorem block_length (g : List ℕ) (j r : ℕ) : (blocks g j r).sum = j + (r + g.sum) := by sorry
theorem block_pos {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r : ℕ) : ∀ i ∈ blocks g j r, 0 < i := by sorry
theorem required (y : ℝ) (g : List ℕ) (j : ℕ) : Coupon.coverProduct y (List.replicate j 1 ++ g) = y^j * Coupon.coverProduct y g := by sorry
theorem block_product (g : List ℕ) (j r : ℕ) (t : ℝ) : Coupon.coverProduct (exp t-1) (blocks g j r) = Bfun g j r t := by sorry
theorem count_kernel {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r d : ℕ) : kernel g j r d = (successes (blocks g j r) d : ℝ) := by sorry
def clauses (g : List ℕ) := (List.finRange g.sum).map fun v => [left g v, right g v]
theorem cover (g w : List ℕ) : Deletion.covers (clauses g) w = true ↔ Words.covered (left g) (right g) (Words.seen w) := by sorry
theorem words (A : List ℕ) (d : ℕ) : Deletion.words A d = Words.words A d := by sorry
theorem count_eq (g : List ℕ) (d : ℕ) : Deletion.count (List.range g.sum) (Deletion.covers (clauses g)) d = successes g d := by sorry
theorem deletion {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r s : ℕ) :
    let N := j+(r+g.sum)
    ((s-N:ℕ):ℝ) * kernel g j r s ≤ s*(N:ℝ)*kernel g j r (s-1) := by sorry
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
theorem split (n : ℕ) (g : List ℕ) (P : ℕ → Prop) : hits (n::g) P ↔ (∀ i : ℕ, i < n → P i ∨ P ((i+1)%n)) ∧ hits g (fun i => P (n+i)) := by sorry
theorem one (g : List ℕ) (P : ℕ → Prop) : hits (1::g) P ↔ P 0 ∧ hits g (fun i => P (i+1)) := by sorry
theorem two (g : List ℕ) (P : ℕ → Prop) : hits (2::g) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2)) := by sorry
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
theorem range (n : ℕ) : (Deletion.extend (Deletion.extend (List.range n))).map renumber = List.range (n+2) := by sorry
theorem required_pair (g : List ℕ) (w : List (Option (Option ℕ))) : Deletion.required (Deletion.required (Deletion.covers (clauses g))) w = true ↔ hits (1::1::g) (Words.seen (w.map renumber)) := by sorry
theorem pair_count (g : List ℕ) (d : ℕ) : Deletion.count (Deletion.extend (Deletion.extend (List.range g.sum))) (Deletion.required (Deletion.required (Deletion.covers (clauses g)))) d = successes (1::1::g) d := by sorry
theorem block_square (g : List ℕ) (hp : 0 < g.sum) {D d : ℕ} (hd : D ≤ d) (L : ℕ) :
    let z := D-2*L-g.sum
    let S := ∑ i ∈ Finset.Icc 1 L, ((z:ℝ)/g.sum)^i/i.factorial
    S^2*(successes g d : ℝ) ≤ successes (1::1::g) d := by sorry
theorem square {g : List ℕ} (hg : ∀ i ∈ g, 0 < i)
    (j r d D L : ℕ) (hd : D ≤ d) (hn : 2*j+(r+4)+g.sum ≤ d) :
    let N := j+2+(r+g.sum)
    let v := ((D-2*L-N : ℕ):ℝ)/N
    let S := ∑ i ∈ Finset.Icc 1 L, v^i/i.factorial
    S^2 * kernel g (j+2) r d ≤ kernel g j (r+4) d := by sorry
end Coupon.TailWords
namespace Coupon.SmallProbability
open Real LogSwitch Unions
theorem log_step (x : ℝ) (hx : 0 < x) : 1 ≤ (x + 1/2) * (log (x+1) - log x) := by sorry
theorem factorial_bound (n : ℕ) (hn : 0 < n) : log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2) * log n - n := by sorry
theorem poisson_mass (n : ℕ) (hn : 0 < n) : exp (-1) / √(n:ℝ) ≤ exp (-(n:ℝ)) * (n:ℝ)^n / n.factorial := by sorry
theorem power_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) (hj : 1 ≤ j) : a^j+b^j ≤ (a+b)^j := by sorry
theorem pair_cap (g : List ℕ) (hg : admissible g) (a b : ℝ) : 0 ≤ F a b g ∧ F a b g ≤ (a^2+b^2)^(g.sum/2) := by sorry
theorem signed_counts : DrawExample.diff 83 = -4096 * (Nat.factorial 83 : ℤ) ∧ DrawExample.diff 84 = 58060800 * (Nat.factorial 83 : ℤ) := by sorry
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) : exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by sorry
theorem single (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) (t : ℝ) (ht : 0 < t) (hh : (g.sum:ℝ)*t=d) : exp (-(d:ℝ)) * (d:ℝ)^d / d.factorial * prob g d ≤ (1-exp (-2*t))^(g.sum/2) := by sorry
theorem compact_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) (hd : 0 < d) (b : ℝ) (hdn : (d:ℝ) ≤ b * g.sum) : exp (-1) / √(d:ℝ) * prob g d ≤ exp (-(exp (-2*b)/2) * g.sum) := by sorry
theorem exponential (b : ℝ) (hb : 0 < b) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g : List ℕ, admissible g → 0 < g.sum → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ b * g.sum → prob g d ≤ C * exp (-c * g.sum) := by sorry
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
def probability (g : List ℕ) (d : ℕ) := (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) := iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
theorem counting (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) : coefficient g d = scale g.sum d * probability g d := by sorry
theorem bridge (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) {P : ℂ → ℂ} (hP : Differentiable ℂ P) (he : ∀ t : ℝ, P t = (LogSwitch.coverProduct (exp t-1) g:ℂ)) : Represents P g.sum (probability g) := by sorry
theorem exponential_comparison {g h : List ℕ} (hg : admissible g) (hh : admissible h) (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (r : ℝ) : exp r * coefficient h d < coefficient g d ↔ exp r * probability h d < probability g d := by sorry
theorem coefficient_pos {g : List ℕ} (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) : 0 < coefficient g d ↔ 0 < probability g d := by sorry
theorem log_ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h) (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) : exp (log (coefficient g d) - log (coefficient h d)) = probability g d / probability h d := by sorry
theorem gap {g h : List ℕ} (hg : admissible g) (hh : admissible h) (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) (r : ℝ) : r ≤ log (coefficient g d) - log (coefficient h d) ↔ exp r * probability h d ≤ probability g d := by sorry
end Coupon.ProbabilityBridge
namespace Coupon.DrawBridge
open Unions TailWords TailKernel Real
theorem append_product (x : ℝ) (g h : List ℕ) : coverProduct x (g ++ h) = coverProduct x g * coverProduct x h := by sorry
theorem egf_sub {f g : ℕ → ℝ} {t u v : ℝ} (hf : egf f t u) (hg : egf g t v) : egf (fun d => f d - g d) t (u-v) := by sorry
theorem egf_mul {f : ℕ → ℝ} {t u : ℝ} (k : ℝ) (hf : egf f t u) : egf (fun d => k*f d) t (k*u) := by sorry
theorem egf_equal {f g : ℕ → ℝ} {F : ℝ → ℝ} (hf : ∀ t, egf f t (F t)) (hg : ∀ t, egf g t (F t)) (d : ℕ) : f d = g d := by sorry
def factor (a b : ℕ) : ℝ := (-1:ℝ)^a * (if a=b then 2 else 1)
def counts (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * (successes (blocks (shared ++ xs) a (b-a)) d : ℝ) +
    counts shared d (a+b) xs
theorem block_egf (shared xs : List ℕ) (a b : ℕ) (h : a ≤ b) (hg : ∀ i ∈ shared ++ xs, 0 < i) (t : ℝ) : egf (fun d => factor a b * (successes (blocks (shared ++ xs) a (b-a)) d : ℝ)) t (coverProduct (exp t-1) shared * (-(exp t-1))^a * Coupon.cycle (exp t-1) (b-a) * coverProduct (exp t-1) xs) := by sorry
theorem corrections_egf (shared : List ℕ) (b : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a ≤ b) (hp : ∀ i ∈ shared, 0 < i) (hx : ∀ i ∈ xs, 0 < i) (t : ℝ) : egf (fun d => counts shared d b xs) t (coverProduct (exp t-1) shared * Impact.corrections (exp t-1) b xs) := by sorry
theorem signed_counts (shared : List ℕ) (b c : ℕ) (xs zs : List ℕ) (hp : ∀ i ∈ shared, 0 < i) (hx : ∀ i ∈ b::xs, 0 < i) (hz : ∀ i ∈ c::zs, 0 < i) (hb : ∀ i ∈ xs, i ≤ b) (hc : ∀ i ∈ zs, i ≤ c) (he : b+xs.sum = c+zs.sum) (d : ℕ) : (successes (shared ++ b::xs) d : ℝ) - successes (shared ++ c::zs) d = counts shared d b xs - counts shared d c zs := by sorry
theorem reduced_size (g : List ℕ) (a b n : ℕ) (h : a ≤ b) (hn : n = a+b+g.sum) : (blocks g a (b-a)).sum = n-a := by sorry
def term (n : ℕ) (g : List ℕ) (a b d : ℕ) : ℝ := (1 - (a:ℝ)/n)^d * ProbabilityBridge.probability (blocks g a (b-a)) d
theorem term_eq_word_count (g : List ℕ) (a b n d : ℕ) (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) : term n g a b d = (successes (blocks g a (b-a)) d : ℝ) / (n:ℝ)^d := by sorry
theorem term_eq_coefficient (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) : term n g a b d = kernel g a (b-a) d / (n:ℝ)^d := by sorry
def comparison (n : ℕ) (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * term n (shared ++ xs) a b d + comparison n shared d (a+b) xs
theorem comparison_eq (n : ℕ) (shared : List ℕ) (d b : ℕ) (xs : List ℕ) (hx : ∀ i ∈ xs, 0 < i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = shared.sum + (b+xs.sum)) : comparison n shared d b xs = counts shared d b xs / (n:ℝ)^d := by sorry
theorem signed_probabilities (n : ℕ) (shared : List ℕ) (b c : ℕ) (xs zs : List ℕ) (hp : ∀ i ∈ shared, 0 < i) (hx : ∀ i ∈ b::xs, 0 < i) (hz : ∀ i ∈ c::zs, 0 < i) (hb : ∀ i ∈ xs, i ≤ b) (hc : ∀ i ∈ zs, i ≤ c) (hn : n = shared.sum + (b+xs.sum)) (hm : n = shared.sum + (c+zs.sum)) (d : ℕ) : ProbabilityBridge.probability (shared ++ b::xs) d - ProbabilityBridge.probability (shared ++ c::zs) d = comparison n shared d b xs - comparison n shared d c zs := by sorry
theorem stirling_cut {d k : ℕ} (h : d < k) : WordSeries.stirling d k = 0 := by sorry
theorem trace_cut (W : ℕ → ℝ) (r j d : ℕ) (hW : ∀ i, d < i → W i = 0) (hd : 2*d < 2*j+r) : TailTrace.tr W r j = 0 := by sorry
theorem product_cut (g : List ℕ) (j d : ℕ) (hd : 2*d < 2*j+g.sum) : TailTrace.prod (TailOnto.weight d) g j = 0 := by sorry
theorem term_cut (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) (hd : 2*d < n) : term n g a b d = 0 := by sorry
theorem term_nonneg (g : List ℕ) (a b n d : ℕ) (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) : 0 ≤ term n g a b d := by sorry
def multiplicity (k b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => (if a=k then (if a=b then 2 else 1) else 0) + multiplicity k (a+b) xs
theorem strict_carrier (k b : ℕ) (xs : List ℕ) (h : ∀ i ∈ xs, i < b) : multiplicity k b xs = xs.count k := by sorry
theorem multiplicity_bound (k b : ℕ) (xs : List ℕ) (hp : ∀ i ∈ xs, 0 < i) (h : ∀ i ∈ xs, i ≤ b) : multiplicity k b xs ≤ (b::xs).count k ∧ (b::xs).count k ≤ multiplicity k b xs + 1 := by sorry
theorem simple_successors (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (i : ℕ) (hi : i < g.sum) : following g i ≠ i ∧ following g (following g i) ≠ i := by sorry
theorem packet_model (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) : (∀ v : Fin g.sum, left g v ≠ right g v) ∧ (∀ x < g.sum, ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v) ∧ (∀ x < g.sum, ∀ y < g.sum, (∀ v, incident g x v ↔ incident g y v) → x = y) := by sorry
theorem mandatory (g : List ℕ) (a r : ℕ) (P : ℕ → Prop) : hits (blocks g a r) P ↔ (∀ i < a, P i) ∧ hits (TailTrace.rest g r) (fun i => P (i+a)) := by sorry
theorem auxiliary (g : List ℕ) (P : ℕ → Prop) : (hits (TailTrace.rest g 0) P ↔ hits g P) ∧ (hits (TailTrace.rest g 1) P ↔ P 0 ∧ hits g (fun i => P (i+1))) ∧ (hits (TailTrace.rest g 2) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2))) := by sorry
theorem carrier (g : List ℕ) (hne : g ≠ []) : ∃ b xs, g.Perm (b::xs) ∧ ∀ i ∈ xs, i ≤ b := by sorry
theorem product_perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) : coverProduct y g = coverProduct y h := by sorry
theorem probability_perm {g h : List ℕ} (hg : ∀ i ∈ g, 0 < i) (e : g.Perm h) (d : ℕ) : ProbabilityBridge.probability g d = ProbabilityBridge.probability h d := by sorry
theorem residual_pair (shared g h : List ℕ) (hp : ∀ i ∈ shared, 0 < i) (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i) (ne : g ≠ []) (eq : g.sum = h.sum) : ∃ b c xs zs, g.Perm (b::xs) ∧ h.Perm (c::zs) ∧ (∀ i ∈ xs, i ≤ b) ∧ (∀ i ∈ zs, i ≤ c) ∧ ∀ d : ℕ, ProbabilityBridge.probability (shared ++ g) d - ProbabilityBridge.probability (shared ++ h) d = comparison (shared.sum+g.sum) shared d b xs - comparison (shared.sum+g.sum) shared d c zs := by sorry
end Coupon.DrawBridge
namespace Coupon.Hit
open Coupon.Words
def allHit (G : List (List Nat)) (P : Nat → Prop) : Prop := ∀ g ∈ G, ∃ y ∈ g, P y
theorem size_flatten (G : List (List Nat)) (l : Nat) (hl : ∀ g ∈ G, g.length = l) : G.flatten.length = G.length * l := by sorry
theorem remove_hit {G : List (List Nat)} {x : Nat} (h : G.flatten.Nodup) (hx : x ∈ G.flatten) : ∃ R : List (List Nat), R ⊆ G ∧ R.flatten.Sublist G.flatten ∧ x ∉ R.flatten ∧ R.length + 1 = G.length := by sorry
theorem mono {α : Type} (L : List α) {P Q : α → Prop} (h : ∀ w ∈ L, P w → Q w) : count L P ≤ count L Q := by sorry
theorem prefix_bound {G R : List (List Nat)} {x : Nat} (W : List (List Nat)) (hs : R ⊆ G) (hx : x ∉ R.flatten) : count (W.map (x :: ·)) (fun w => allHit G (seen w)) ≤ count W (fun w => allHit R (seen w)) := by sorry
theorem sum_blocks {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A) (W : List (List Nat)) (P : List Nat → Prop) (scale base extra : Nat) (bound : ∀ x, count (W.map (x :: ·)) P * scale ≤ base + if x ∈ S then extra else 0) : count (A.flatMap (fun x => W.map (x :: ·))) P * scale ≤ A.length * base + S.length * extra := by sorry
theorem tangent (x y k : Nat) : x^(k+1) + (k+1)*y*x^k ≤ (x+y)^(k+1) := by sorry
def oneHit (N l d : Nat) := N^d - (N-l)^d
theorem split_count (N l d : Nat) : oneHit N l d + (N-l)^d = N^d := by sorry
theorem one_step {N l : Nat} (hl : l ≤ N) (d : Nat) : oneHit N l (d+1) = N * oneHit N l d + l * (N-l)^d := by sorry
theorem raise_step {N l : Nat} (hl : l ≤ N) (d k c : Nat) (bound : c * (N^d)^(k+1) ≤ N * (oneHit N l d ^ (k+1) * N^d) + (k+1)*l * (oneHit N l d ^ k * N^d * (N-l)^d)) : c * (N^(d+1))^(k+1) ≤ oneHit N l (d+1) ^ (k+1) * N^(d+1) := by sorry
theorem fewer_step (N l d k c : Nat) (bound : c * (N^d)^k ≤ oneHit N l d ^ k * N^d) : c * (N^d)^(k+1) ≤ oneHit N l d ^ (k+1) * N^d + oneHit N l d ^ k * N^d * (N-l)^d := by sorry
theorem product_bound {A : List Nat} (ha : A.Nodup) {l : Nat} (hl : l ≤ A.length) (d : Nat) (G : List (List Nat)) (hs : G.flatten.Nodup) (sub : G.flatten ⊆ A) (size : ∀ g ∈ G, g.length = l) : successes A (allHit G) d * (A.length^d)^G.length ≤ oneHit A.length l d ^ G.length * A.length^d := by sorry
theorem pair_bound {A : List Nat} (ha : A.Nodup) (hn : 2 ≤ A.length) (d : Nat) (G : List (List Nat)) (hs : G.flatten.Nodup) (sub : G.flatten ⊆ A) (size : ∀ g ∈ G, g.length = 2) (ok : (Nat → Prop) → Prop) (impliesHit : ∀ P, ok P → allHit G P) : successes A ok d * (A.length^d)^G.length ≤ (A.length^d - (A.length-2)^d)^G.length * A.length^d := by sorry
def chunks (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | 1 => []
  | n+2 => [start,start+1] :: chunks (start+2) n
theorem chunk_length (n start : Nat) : (chunks start n).length = n/2 := by sorry
theorem chunk_pair (n start : Nat) (p : List Nat) (hp : p ∈ chunks start n) : ∃ i, i+1 < n ∧ p = [start+i, start+(i+1)] := by sorry
theorem chunk_range (n start x : Nat) (h : x ∈ (chunks start n).flatten) : start ≤ x ∧ x < start + n := by sorry
theorem chunk_nodup (n start : Nat) : (chunks start n).flatten.Nodup := by sorry
def selected (start : Nat) : List Nat → List (List Nat)
  | [] => []
  | n::g => chunks start n ++ selected (start+n) g
theorem selected_range (start : Nat) (g : List Nat) (x : Nat) (hx : x ∈ (selected start g).flatten) : start ≤ x ∧ x < start + g.sum := by sorry
theorem selected_nodup (start : Nat) (g : List Nat) : (selected start g).flatten.Nodup := by sorry
theorem selected_pair (g : List Nat) (start : Nat) (p : List Nat) (hp : p ∈ selected start g) : ∃ i, i < g.sum ∧ p = [start+i, start + Unions.following g i] := by sorry
theorem many (g : List Nat) (start : Nat) : g.sum ≤ 3 * (selected start g).length + g.count 1 := by sorry
theorem cycle_bound (g : List Nat) (hn : 2 ≤ g.sum) (d : Nat) : Unions.successes g d * (g.sum^d)^(selected 0 g).length ≤ (g.sum^d - (g.sum-2)^d)^(selected 0 g).length * g.sum^d := by sorry
def residual (g : List Nat) (a r : Nat) := List.replicate a 1 ++ if r = 0 then g else r :: g
theorem residual_sum (g : List Nat) (a r : Nat) : (residual g a r).sum = a + r + g.sum := by sorry
theorem residual_singletons (g : List Nat) (hg : ∀ i ∈ g, 3 ≤ i) (a r : Nat) : (residual g a r).count 1 ≤ a+1 := by sorry
theorem kernel_bound (g : List Nat) (hg : ∀ i ∈ g, 3 ≤ i) (a r d n : Nat) (size : n = 2*a + r + g.sum) (hn : 15 ≤ n) (ha : 6*a ≤ n) : ∃ k, n ≤ 5*k ∧ Unions.successes (residual g a r) d * ((n-a)^d)^k ≤ ((n-a)^d - (n-a-2)^d)^k * (n-a)^d := by sorry
end Coupon.Hit
namespace Coupon.Impact.Peak
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
theorem square_four (y : R) : cycle y 4 * cycle y 4 - cycle y 8 = 2 * y^4 := by sorry
theorem tie_difference (y P : R) (r : Nat) : (cycle y 4 ^ 2 * P - cycle y 4 ^ 3 * cycle y (8+r)) - (cycle y 8 * P - cycle y 4 * cycle y (16+r)) = 2 * y^4 * (P - cycle y 4 * cycle y (8+r)) - y^8 * cycle y 4 * cycle y r := by sorry
theorem small_remainder (xs : List Nat) (h : ∀ a ∈ xs, 8 ≤ a) (hb : xs.sum ≤ 8) : xs = [] ∨ xs = [8] := by sorry
theorem six_budget (k r x h : Nat) (xs : List Nat) (hr : r = 0 ∨ r = 4 ∨ r = 8) (large : ∀ a ∈ xs, 8 ≤ a) (size : 4*x + 6*h + xs.sum = 6*k + r) : h ≤ k ∧ (h = k → (r = 0 ∧ x = 0 ∧ xs = []) ∨ (r = 4 ∧ x = 1 ∧ xs = []) ∨ (r = 8 ∧ ((x = 2 ∧ xs = []) ∨ (x = 0 ∧ xs = [8])))) ∧ (h < k → 1 + 4*x + xs.sum ≤ 15*(k-h)) := by sorry
theorem six_priority (k h M B C v w baseline : Nat) (fewer : h < k) (budget : 1+M ≤ 15*(k-h)) (dominates : 24*C < B) (upper : v + baseline ≤ h*B + (1+M)*C) (lower : k*B ≤ w + baseline + 9*C) : v < w := by sorry
end Coupon.Impact.Peak
namespace Coupon.Impact.Girth
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
theorem even_power (y : R) (r : Nat) (he : r % 2 = 0) : (-y)^r = y^r := by sorry
theorem square_even (y : R) (r : Nat) (he : r % 2 = 0) : cycle y r * cycle y r - cycle y (2*r) = 2 * y^r := by sorry
theorem tie_difference (y P : R) (r b : Nat) (he : r % 2 = 0) : (cycle y r ^ 2 * P - cycle y r ^ 3 * cycle y (2*r+b)) - (cycle y (2*r) * P - cycle y r * cycle y (4*r+b)) = 2 * y^r * (P - cycle y r * cycle y (2*r+b)) - y^(2*r) * cycle y r * cycle y b := by sorry
theorem small_remainder (r : Nat) (hr : 0 < r) (xs : List Nat) (h : ∀ a ∈ xs, r ≤ a) (hb : xs.sum ≤ 2*r) : xs = [] ∨ xs = [xs.sum] ∨ (xs.sum = 2*r ∧ xs = [r,r]) := by sorry
theorem packing (r k a h : Nat) (hr : 4 ≤ r) (ha : a ≤ 2*r) (hne : a ≠ r+2) (xs : List Nat) (large : ∀ x ∈ xs, r ≤ x) (size : (r+2)*h + xs.sum = (r+2)*k + a) : h ≤ k ∧ (h = k → (a = 0 ∧ xs = []) ∨ (r ≤ a ∧ xs = [a]) ∨ (a = 2*r ∧ xs = [r,r])) ∧ (h < k → 1 + xs.sum ≤ (3*r+3)*(k-h)) := by sorry
theorem priority (r k h M B C v w baseline : Nat) (fewer : h < k) (budget : 1+M ≤ (3*r+3)*(k-h)) (dominates : (5*r+4)*C < B) (upper : v + baseline ≤ h*B + (1+M)*C) (lower : k*B ≤ w + baseline + (2*r+1)*C) : v < w := by sorry
theorem representative (r n : Nat) (he : r % 2 = 0) (hr : 4 ≤ r) (en : n % 2 = 0) (hn : r+2 ≤ n) : ∃ k a : Nat, n = (r+2)*k + a ∧ a % 2 = 0 ∧ (a = 0 ∨ a = r ∨ (r+4 ≤ a ∧ a ≤ 2*r)) := by sorry
open Std
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem tie_coefficient (r s u q : R) (hr : 0 < r) (hs : 0 < s) (hu : s < u) (hq : 0 < q) (root : 2*u^2 - 3*s*u + r*s = 0) : 2*u < 3*s ∧ q*(2*u-3*s) < 0 := by sorry
theorem opposite_larger (r s u m q : R) (hs : 0 < s) (hr : r < s) (hu : 2*u < 3*s) (hq : 0 < q) (peak : q ≤ m) : 2*q*(u-s) < m*(2*s-r) := by sorry
theorem peak_sandwich (D₀ D₂ : Nat → R) (d₀ d₂ : Nat) (h₀ : ∀ d, D₀ d ≤ D₀ d₀) (h₂ : ∀ d, D₂ d ≤ D₂ d₂) : D₂ d₀ - D₀ d₀ ≤ D₂ d₂ - D₀ d₀ ∧ D₂ d₂ - D₀ d₀ ≤ D₂ d₂ - D₀ d₂ := by sorry
end Coupon.Impact.Girth
