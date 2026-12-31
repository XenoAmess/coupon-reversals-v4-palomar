module
public import Std
@[expose] public section
namespace Coupon
open Lean.Grind
variable {R : Type} [CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) : cycle y r = u^r + v^r := by sorry
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) : v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) = y^(j+j)*cycle y r := by sorry
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) : u^(j+j)*v^(j+j) = y^(j+j) := by sorry
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
theorem sum_append (w : Nat × Nat → R) (ps qs : List (Nat × Nat)) : termSum w (ps ++ qs) = termSum w ps + termSum w qs := by sorry
theorem term_map (w : Nat × Nat → R) (f : Nat × Nat → Nat × Nat) (s : R) (h : ∀ p, w (f p) = s*w p) (ps : List (Nat × Nat)) : termSum w (ps.map f) = s * termSum w ps := by sorry
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
theorem expand (y u v : R) (a : u+v = y) (b : u*v = -y) (rs : List Nat) : coverProduct y rs = termSum (fun (i,j) => u^i * v^j) (pairs rs) := by sorry
end Coupon
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) := heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
theorem mem_words (A : List α) (s : Nat) (w : List α) : w ∈ words A s ↔ w.length = s ∧ w ⊆ A := by sorry
theorem block_nodup {P : List α} {W : List (List α)} (hp : P.Nodup) (hw : W.Nodup) : (block P W).Nodup := by sorry
theorem words_nodup {A : List α} (h : A.Nodup) (s : Nat) : (words A s).Nodup := by sorry
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat := (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop := ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
theorem cuts_length (w : List α) : (cuts w).length = w.length := by sorry
theorem saved (ok : List α → Bool) (h : SupportOnly ok) (w : List α) (good : ok w) : ∃ R : List α, R.Nodup ∧ R ⊆ w ∧ w.length ≤ R.length + (cuts w).countP ok := by sorry
def sameSupport [DecidableEq α] (w v : List α) : Bool := w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
theorem sameSupport_iff [DecidableEq α] (w v : List α) : sameSupport w v = true ↔ ∀ a, a ∈ w ↔ a ∈ v := by sorry
theorem preserving [DecidableEq α] (w A : List α) (sub : w ⊆ A) : w.length - A.length ≤ (cuts w).countP (sameSupport w) := by sorry
theorem saved_total (ok : List α → Bool) (k : Nat) (W : List (List α)) (h : ∀ w ∈ W, ok w → k ≤ (cuts w).countP ok) : k * W.countP ok ≤ (W.flatMap cuts).countP ok := by sorry
theorem head_split (a : α) (ok : List α → Bool) (W : List (List α)) : ((W.map (List.cons a)).flatMap cuts).countP ok = W.countP ok + (W.flatMap cuts).countP (ok ∘ List.cons a) := by sorry
theorem reinsertion (A : List α) (ok : List α → Bool) (s : Nat) : ((words A s).flatMap cuts).countP ok = s * A.length * count A ok (s-1) := by sorry
theorem deletion (A : List α) (ok : List α → Bool) (h : SupportOnly ok) (s : Nat) : (s - A.length) * count A ok s ≤ s * A.length * count A ok (s-1) := by sorry
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool := clauses.all fun C => C.any fun a => w.contains a
theorem covers_iff [DecidableEq α] (clauses : List (List α)) (w : List α) : covers clauses w = true ↔ ∀ C ∈ clauses, ∃ a ∈ C, a ∈ w := by sorry
theorem covers_support [DecidableEq α] (clauses : List (List α)) : SupportOnly (covers clauses) := by sorry
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
theorem falling_split (d a b : Nat) : falling d (a+b) = falling d a * falling (d-a) b := by sorry
theorem falling_factorial {k d : Nat} (h : k ≤ d) : falling d k * falling (d-k) (d-k) = falling d d := by sorry
theorem deletion_product (A : List α) (ok : List α → Bool) (h : SupportOnly ok) (d r : Nat) : falling (d - A.length) r * count A ok d ≤ falling d r * A.length ^ r * count A ok (d-r) := by sorry
theorem power_lower {z d r : Nat} (h : z ≤ d-r) : z^r ≤ falling d r := by sorry
theorem deletion_power (A : List α) (ok : List α → Bool) (h : SupportOnly ok) {d₀ d L r : Nat} (hd : d₀ ≤ d) (hr : r ≤ 2*L) : (d₀ - 2*L - A.length)^r * count A ok d ≤ falling d r * A.length ^ r * count A ok (d-r) := by sorry
theorem cover_deletion [DecidableEq α] (A : List α) (clauses : List (List α)) (s : Nat) : (s - A.length) * count A (covers clauses) s ≤ s * A.length * count A (covers clauses) (s-1) := by sorry
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
theorem sum_mono (L : Nat) (f g : Nat → Nat) (h : ∀ i, 1 ≤ i → i ≤ L → f i ≤ g i) : sumTo L f ≤ sumTo L g := by sorry
theorem mul_sum (a L : Nat) (f : Nat → Nat) : a * sumTo L f = sumTo L (fun i => a * f i) := by sorry
theorem sum_mul (L : Nat) (f : Nat → Nat) (a : Nat) : sumTo L f * a = sumTo L (fun i => f i * a) := by sorry
def scaledTerm (L N z i : Nat) : Nat := falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat := falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
theorem insert_bound (A : List α) (ok : List α → Bool) (h : SupportOnly ok) {d₀ d L a b : Nat} (hd : d₀ ≤ d) (ha : a ≤ L) (hb : b ≤ L) : scaledTerm L A.length (d₀-2*L-A.length) a * scaledTerm L A.length (d₀-2*L-A.length) b * count A ok d ≤ A.length^(2*L) * insertTerm L d (count A ok) a b := by sorry
theorem truncated_square (A : List α) (ok : List α → Bool) (h : SupportOnly ok) {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) : (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤ A.length^(2*L) * sumTo L (fun a => sumTo L (insertTerm L d (count A ok) a)) := by sorry
def extend (A : List α) : List (Option α) := none :: A.map some
theorem extend_nodup {A : List α} (h : A.Nodup) : (extend A).Nodup := by sorry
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
theorem fac_succ (i : Nat) : fac (i+1) = (i+1) * fac i := by sorry
theorem quotient_factor {i L : Nat} (h : i ≤ L) : falling L (L-i) * fac i = fac L := by sorry
theorem scaled_factor {i L : Nat} (h : i ≤ L) (N z : Nat) : scaledTerm L N z i * fac i = fac L * N^(L-i) * z^i := by sorry
theorem falling_zero {n k : Nat} (h : n < k) : falling n k = 0 := by sorry
theorem falling_head (n k : Nat) : (k+1) * falling n k + falling n (k+1) = falling (n+1) (k+1) := by sorry
theorem marked_fresh (A : List α) (ok : List α → Bool) (n k : Nat) : fac k * count (extend A) (exactly k ok) n = falling n k * count A ok (n-k) := by sorry
theorem marked_pair (A : List α) (ok : List α → Bool) (d a b : Nat) : fac a * fac b * count (extend (extend A)) (exactly a (exactly b ok)) d = falling d (a+b) * count A ok (d-(a+b)) := by sorry
theorem insert_eq (A : List α) (ok : List α → Bool) (d : Nat) {L a b : Nat} (ha : a ≤ L) (hb : b ≤ L) : insertTerm L d (count A ok) a b = (fac L)^2 * count (extend (extend A)) (exactly a (exactly b ok)) d := by sorry
theorem sum_add (L : Nat) (f g : Nat → Nat) : sumTo L (fun i => f i + g i) = sumTo L f + sumTo L g := by sorry
theorem single_point (L k : Nat) (t : Bool) : sumTo L (fun i => if k = i ∧ t then 1 else 0) = if 0 < k ∧ k ≤ L ∧ t then 1 else 0 := by sorry
theorem count_truncated (W : List (List (Option α))) (ok : List α → Bool) (L : Nat) : sumTo L (fun i => W.countP (exactly i ok)) ≤ W.countP (required ok) := by sorry
theorem count_exact (W : List (List (Option α))) (a : Nat) (ok : List α → Bool) : W.countP (exactly a ok) = ((W.filter (fun w => multiplicity w == a)).map strip).countP ok := by sorry
theorem pair_truncated (W : List (List (Option (Option α)))) (ok : List α → Bool) (L : Nat) : sumTo L (fun a => sumTo L (fun b => W.countP (exactly a (exactly b ok)))) ≤ W.countP (required (required ok)) := by sorry
theorem two_required (A : List α) (ok : List α → Bool) (h : SupportOnly ok) {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) : (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤ (fac L * A.length^L)^2 * count (extend (extend A)) (required (required ok)) d := by sorry
theorem mem_strip (w : List (Option α)) (a : α) : a ∈ strip w ↔ some a ∈ w := by sorry
theorem fresh_present (w : List (Option α)) : 0 < multiplicity w ↔ none ∈ w := by sorry
theorem required_pair_iff [DecidableEq α] (clauses : List (List α)) (w : List (Option (Option α))) : required (required (covers clauses)) w = true ↔ none ∈ w ∧ some none ∈ w ∧ ∀ C ∈ clauses, ∃ a ∈ C, some (some a) ∈ w := by sorry
theorem fac_pos (n : Nat) : 0 < fac n := by sorry
theorem scale_pos {N : Nat} (hn : 0 < N) (L : Nat) : 0 < (fac L * N^L)^2 := by sorry
theorem cover_two_required [DecidableEq α] (A : List α) (clauses : List (List α)) {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) : (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A (covers clauses) d ≤ (fac L * A.length^L)^2 * count (extend (extend A)) (required (required (covers clauses))) d := by sorry
end Coupon.Deletion
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
theorem opposite {s : Bool} {x : Int} (h : Sign s x) : ¬ Sign (!s) x := by sorry
def Local (f g : Nat → Int) := ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
theorem pull {f g : Nat → Int} (h : Local f g) (r : Nat) (s : Bool) (lo : Nat) (avoid : ∀ j, lo = j+1 → ¬ Sign s (f j)) (a : Alt g r s lo) : Alt f r s lo := by sorry
def step (b : Nat → Int) (i : Nat) : Int := (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int := if i < d then output b i else row b d (i-d)
theorem witness (i : Nat) (b : Nat → Int) (s : Bool) (h : Sign s (step b i)) : Sign s (b i) ∨ Sign s (b (i+1)) := by sorry
theorem frontier_local (b : Nat → Int) (d : Nat) : Local (frontier b d) (frontier b (d+1)) := by sorry
theorem frontier_bound (b : Nat → Int) (d r : Nat) (s : Bool) (a : Alt (frontier b d) r s 0) : Alt b r s 0 := by sorry
theorem finite_prefix {f : Nat → Int} {r lo : Nat} {s : Bool} (a : Alt f r s lo) : ∃ d, ∀ g : Nat → Int, (∀ i, i < d → g i = f i) → Alt g r s lo := by sorry
theorem variation (b : Nat → Int) (r : Nat) (s : Bool) (a : Alt (output b) r s 0) : Alt b r s 0 := by sorry
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int := (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
theorem support (d k : Nat) (h : d < k) : onto d k = 0 := by sorry
theorem adjoint (a b : Nat → Int) (n : Nat) : dot a (step b) n = dot (advance a) b n + (n:Int) * a (n-1) * b n := by sorry
theorem shift (b : Nat → Int) (d : Nat) : row b (d+1) = row (step b) d := by sorry
theorem fibres (b : Nat → Int) (d : Nat) : output b d = dot (onto d) b (d+1) := by sorry
theorem variation_fibres (b : Nat → Int) (r : Nat) (s : Bool) (h : Alt (fun d => dot (onto d) b (d+1)) r s 0) : Alt b r s 0 := by sorry
end Coupon
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
theorem mem_words (A w : List Nat) (d : Nat) : w ∈ words A d ↔ w.length = d ∧ w ⊆ A := by sorry
theorem length_words (A : List Nat) (d : Nat) : (words A d).length = A.length ^ d := by sorry
theorem nodup_prefix (x : Nat) {W : List (List Nat)} (h : W.Nodup) : (W.map (x :: ·)).Nodup := by sorry
theorem nodup_blocks {A : List Nat} {W : List (List Nat)} (ha : A.Nodup) (hw : W.Nodup) : (A.flatMap (fun x => W.map (x :: ·))).Nodup := by sorry
theorem nodup_words {A : List Nat} (ha : A.Nodup) (d : Nat) : (words A d).Nodup := by sorry
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
theorem total_congr {α : Type} (L : List α) {f g : α → Int} (h : ∀ x ∈ L, f x = g x) : total L f = total L g := by sorry
theorem total_zero {α : Type} (L : List α) : total L (fun _ => 0) = 0 := by sorry
theorem total_add {α : Type} (L : List α) (f g : α → Int) : total L (fun x => f x + g x) = total L f + total L g := by sorry
theorem total_mul {α : Type} (L : List α) (c : Int) (f : α → Int) : total L (fun x => c * f x) = c * total L f := by sorry
theorem total_swap {α β : Type} (L : List α) (R : List β) (f : α → β → Int) : total L (fun x => total R (f x)) = total R (fun y => total L (fun x => f x y)) := by sorry
theorem total_blocks (A : List Nat) (W : List (List Nat)) (f : List Nat → Int) : total (A.flatMap (fun x => W.map (x :: ·))) f = total A (fun x => total W (fun w => f (x :: w))) := by sorry
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
theorem flag_true {P : Prop} (h : P) : flag P = 1 := by sorry
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by sorry
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
theorem count_eq {α : Type} (L : List α) (p : α → Prop) : (count L p : Int) = total L (fun x => flag (p x)) := by sorry
theorem total_letters {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A) (c : Int) : total A (fun x => if x ∈ S then c else 0) = (S.length : Int) * c := by sorry
theorem flag_prefix {S : List Nat} (hs : S.Nodup) (w : List Nat) (x : Nat) : flag (seen (x :: w) = seen S) = if x ∈ S then flag (seen w = seen S) + flag (seen w = seen (S.erase x)) else 0 := by sorry
theorem total_prefix {S : List Nat} (hs : S.Nodup) (W : List (List Nat)) (x : Nat) : total W (fun w => flag (seen (x :: w) = seen S)) = if x ∈ S then total W (fun w => flag (seen w = seen S)) + total W (fun w => flag (seen w = seen (S.erase x))) else 0 := by sorry
theorem total_onto {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A) (d : Nat) : total (words A d) (fun w => flag (seen w = seen S)) = onto d S.length := by sorry
theorem exact_support {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A) (d : Nat) : (count (words A d) (fun w => seen w = seen S) : Int) = onto d S.length := by sorry
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
theorem mem_subsets (A S : List Nat) : S ∈ subsets A ↔ S.Sublist A := by sorry
theorem nodup_subsets {A : List Nat} (ha : A.Nodup) : (subsets A).Nodup := by sorry
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
theorem picked_mem (A w : List Nat) : picked A w ∈ subsets A := by sorry
theorem seen_picked {A w : List Nat} (sub : w ⊆ A) : seen (picked A w) = seen w := by sorry
theorem picked_sublist {A S : List Nat} (ha : A.Nodup) (hs : S.Sublist A) : picked A S = S := by sorry
theorem support_unique {A S w : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) (hw : w ⊆ A) : seen w = seen S ↔ picked A w = S := by sorry
theorem total_at {α : Type} {L : List α} (hn : L.Nodup) (a : α) (ha : a ∈ L) (f : α → Int) : total L (fun x => flag (a = x) * f x) = f a := by sorry
theorem by_support {A : List Nat} (ha : A.Nodup) (d : Nat) (f : (Nat → Prop) → Int) : total (words A d) (fun w => f (seen w)) = total (subsets A) (fun S => onto d S.length * f (seen S)) := by sorry
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat := count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat := count (subsets A) (fun S => S.length = k ∧ ok (seen S))
theorem dot_total {α : Type} (a : Nat → Int) (L : List α) (f : α → Nat → Int) (n : Nat) : dot a (fun k => total L (fun x => f x k)) n = total L (fun x => dot a (f x) n) := by sorry
theorem dot_single (a : Nat → Int) (k n : Nat) (c : Int) : dot a (fun i => if i = k then c else 0) n = if k < n then a k * c else 0 := by sorry
theorem dot_indicator (d k : Nat) (p : Prop) : dot (onto d) (fun i => flag (k = i ∧ p)) (d+1) = onto d k * flag p := by sorry
theorem success_dot {A : List Nat} (ha : A.Nodup) (ok : (Nat → Prop) → Prop) (d : Nat) : (successes A ok d : Int) = dot (onto d) (fun k => (feasible A ok k : Int)) (d+1) := by sorry
theorem dot_sub (a b c : Nat → Int) (n : Nat) : dot a (fun i => b i - c i) n = dot a b n - dot a c n := by sorry
theorem variation_words {A B : List Nat} (ha : A.Nodup) (hb : B.Nodup) (okA okB : (Nat → Prop) → Prop) (r : Nat) (s : Bool) (h : Alt (fun d => (successes A okA d : Int) - successes B okB d) r s 0) : Alt (fun k => (feasible A okA k : Int) - feasible B okB k) r s 0 := by sorry
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
theorem mem_complement (A S : List Nat) (x : Nat) : x ∈ complement A S ↔ x ∈ A ∧ x ∉ S := by sorry
theorem complement_mem (A S : List Nat) : complement A S ∈ subsets A := by sorry
theorem complement_twice {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) : complement A (complement A S) = S := by sorry
theorem length_complement {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) : (complement A S).length + S.length = A.length := by sorry
theorem total_complements {A : List Nat} (ha : A.Nodup) (f : List Nat → Int) : total (subsets A) f = total (subsets A) (fun S => f (complement A S)) := by sorry
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop := ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop := ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat := count (subsets A) (fun M => M.length = j ∧ matching a b M)
theorem covered_complement {V : Type} {A : List Nat} {a b : V → Nat} (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (M : List Nat) : covered a b (seen (complement A M)) ↔ matching a b M := by sorry
theorem feasible_matchings {V : Type} {A : List Nat} {a b : V → Nat} (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (k : Nat) : feasible A (covered a b) k = if k ≤ A.length then matchings A a b (A.length-k) else 0 := by sorry
theorem dot_flag (a : Nat → Int) (n k : Nat) (hk : k ≤ n) (p : Prop) : dot a (fun i => flag (k = i ∧ p)) (n+1) = a k * flag p := by sorry
theorem matching_formula {V : Type} {A : List Nat} {a b : V → Nat} (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (d : Nat) : (successes A (covered a b) d : Int) = dot (fun j => onto d (A.length-j)) (fun j => (matchings A a b j : Int)) (A.length+1) := by sorry
end Coupon.Words
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
theorem geometry : G.sum = 164 ∧ H.sum = 164 ∧ G.length = 11 ∧ H.length = 11 ∧ (G ++ H).all (fun r => r % 2 == 0 && 4 ≤ r) = true := by sorry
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
theorem initial : List.zipWith sign (matching G) (matching H) = List.replicate 4 0 ++ List.replicate 68 1 ++ List.replicate 7 (-1) ++ [1,1,-1,0] := by sorry
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) := draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
theorem signs : List.zipWith sign (counts G) (counts H) = List.replicate 83 0 ++ [-1,1,1,1] ++ List.replicate 10 (-1) ++ [1] := by sorry
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int := (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
theorem four_witnesses : output coeffDiff 83 < 0 ∧ 0 < output coeffDiff 84 ∧ output coeffDiff 87 < 0 ∧ 0 < output coeffDiff 97 := by sorry
def pattern (i : Nat) (x : Int) := (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧ (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
theorem all_indices (i : Nat) : pattern i (coeffDiff i) := by sorry
theorem block (s : Bool) (i : Nat) (h : Sign s (coeffDiff i)) : (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨ (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by sorry
theorem no_five (s : Bool) : ¬ Alt (output coeffDiff) 5 s 0 := by sorry
theorem exact_alternation : Alt (output coeffDiff) 4 false 0 ∧ (∀ s, ¬ Alt (output coeffDiff) 5 s 0) := by sorry
theorem exact_prefix : ∀ d : Fin 98, (if output coeffDiff d.val < 0 then (-1:Int) else if 0 < output coeffDiff d.val then 1 else 0) = (if d.val < 83 then 0 else if d.val = 83 then -1 else if d.val < 87 then 1 else if d.val < 97 then -1 else 1) := by sorry
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem mem_words (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by sorry
theorem words_nodup (n : Nat) : (words n).Nodup := by sorry
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) : valid l r w = true ↔ ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by sorry
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) : (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by sorry
theorem cyclic_iff (w : List Bool) : cyclic w = true ↔ ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by sorry
def count (l r : Bool) (n k : Nat) : Nat := (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat := (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) := (words n).filter fun w => cyclic w && (w.count true == k)
theorem mem_matchings (n k : Nat) (w : List Bool) : w ∈ matchings n k ↔ w.length = n ∧ w.count true = k ∧ ∀ i, i < n → ¬ (w[i]? = some true ∧ w[(i+1) % n]? = some true) := by sorry
theorem matchings_nodup (n k : Nat) : (matchings n k).Nodup := by sorry
theorem coeff_card (n k : Nat) : coeff n k = (matchings n k).length := by sorry
theorem count_forced (r : Bool) (n k : Nat) : count true r (n+1) k = count false r n k := by sorry
theorem count_step (r : Bool) (n k : Nat) : count false r (n+1) (k+1) = count false r n (k+1) + count true r n k := by sorry
theorem count_zero_step (r : Bool) (n : Nat) : count false r (n+1) 0 = count false r n 0 := by sorry
theorem coeff_step (n k : Nat) : coeff (n+1) (k+1) = count false false n (k+1) + count true true n k := by sorry
theorem coeff_zero_step (n : Nat) : coeff (n+1) 0 = count false false n 0 := by sorry
theorem count_right_forced (l : Bool) (n k : Nat) : count l true (n+1) k = count l false n k := by sorry
def path (n k : Nat) := count false false n k
theorem path_zero (n : Nat) : path n 0 = 1 := by sorry
theorem path_rec (n k : Nat) : path (n+2) (k+1) = path (n+1) (k+1) + path n k := by sorry
theorem coeff_zero (n : Nat) : coeff n 0 = 1 := by sorry
theorem coeff_paths (n k : Nat) : coeff (n+3) (k+1) = path (n+2) (k+1) + path n k := by sorry
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
theorem binom_step (n k : Nat) : binom (n+1) (k+1) = binom n (k+1) + binom n k := by sorry
theorem binom_large (n k : Nat) (h : n < k) : binom n k = 0 := by sorry
theorem binom_mul (n k : Nat) : (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by sorry
theorem path_closed (n k : Nat) : path n k = binom (n+1-k) k := by sorry
theorem coeff_binom (n k : Nat) : coeff (n+3) (k+1) = binom (n+3-(k+1)) (k+1) + binom (n+1-k) k := by sorry
theorem coeff_mul (n k : Nat) (hn : 3 ≤ n) (hk : k < n) : (n-k) * coeff n k = n * binom (n-k) k := by sorry
theorem coeff_closed (n k : Nat) (hn : 3 ≤ n) (hk : k < n) : coeff n k = n * binom (n-k) k / (n-k) := by sorry
theorem coeff_large (n k : Nat) (hn : 3 ≤ n) (hk : n < 2*k) : coeff n k = 0 := by sorry
theorem path_empty (k : Nat) : path 0 (k+1) = 0 := by sorry
theorem coeff_one (k : Nat) : coeff 1 (k+1) = 0 := by sorry
theorem coeff_two (k : Nat) : coeff 2 (k+1) = 2 * path 0 k := by sorry
theorem coeff_rec (n k : Nat) : coeff (n+3) (k+1) = coeff (n+2) (k+1) + coeff (n+1) k := by sorry
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
theorem plus_entry (p q : List Nat) (i : Nat) : entry (Example.plus p q) i = entry p i + entry q i := by sorry
theorem ring_zero (n : Nat) : entry (Example.ring (n+1)) 0 = 1 := by sorry
theorem ring_entry (n k : Nat) : entry (Example.ring (n+1)) k = coeff (n+1) k := by sorry
theorem ring_card (n k : Nat) (hn : 0 < n) : (Example.ring n)[k]?.getD 0 = (matchings n k).length := by sorry
end Coupon.CycleCount
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
theorem mask_length (A S : List Nat) : (mask A S).length = A.length := by sorry
theorem mask_index (A S : List Nat) (i : Nat) : (mask A S)[i]? = some true ↔ ∃ x, A[i]? = some x ∧ x ∈ S := by sorry
theorem mask_size (A S : List Nat) (ha : A.Nodup) (hs : S.Sublist A) : (A.map fun x => decide (x ∈ S)).count true = S.length := by sorry
theorem mask_insert {A : List Nat} {x : Nat} (h : x ∉ A) (S : List Nat) : mask (x :: A) (x :: S) = true :: mask A S := by sorry
theorem mask_skip {A : List Nat} {x : Nat} (h : x ∉ A) {S : List Nat} (hs : S ∈ subsets A) : mask (x :: A) S = false :: mask A S := by sorry
theorem masks_enum (A : List Nat) (ha : A.Nodup) : (subsets A).map (mask A) = CycleCount.words A.length := by sorry
theorem count_map {α β : Type} (L : List α) (f : α → β) (p : β → Prop) : count L (fun x => p (f x)) = count (L.map f) p := by sorry
theorem mask_count (A : List Nat) (ha : A.Nodup) (p : List Bool → Prop) : count (subsets A) (fun S => p (A.map fun x => decide (x ∈ S))) = count (CycleCount.words A.length) p := by sorry
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
theorem ok_length (g : List Nat) (w : List Bool) (h : ok g w) : w.length = g.sum := by sorry
def block (P Q : List (List Bool)) := P.flatMap (fun u => Q.map (u ++ ·))
theorem block_length (P Q : List (List Bool)) : (block P Q).length = P.length * Q.length := by sorry
theorem block_nodup (P Q : List (List Bool)) (hp : P.Nodup) (hq : Q.Nodup) (n : Nat) (hn : ∀ u ∈ P, u.length = n) : (block P Q).Nodup := by sorry
theorem mem_block (n k : Nat) (Q : List (List Bool)) (w : List Bool) : w ∈ block (matchings n k) Q ↔ n ≤ w.length ∧ cyclic (w.take n) = true ∧ (w.take n).count true = k ∧ w.drop n ∈ Q := by sorry
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
theorem mem_split (n : Nat) (g : List Nat) (R : Nat → List (List Bool)) (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j) (j k : Nat) (w : List Bool) : w ∈ split n R j k ↔ ok (n::g) w ∧ w.count true = j+k ∧ j ≤ (w.drop n).count true := by sorry
theorem split_nodup (n : Nat) (g : List Nat) (R : Nat → List (List Bool)) (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j) (hd : ∀ j, (R j).Nodup) (j k : Nat) : (split n R j k).Nodup := by sorry
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
theorem mem_masks (g : List Nat) (k : Nat) (w : List Bool) : w ∈ masks g k ↔ ok g w ∧ w.count true = k := by sorry
theorem masks_nodup (g : List Nat) (k : Nat) : (masks g k).Nodup := by sorry
theorem scale_entry (p : List Nat) (x k : Nat) : entry (p.map (· * x)) k = entry p k * x := by sorry
theorem times_zero (p q : List Nat) : entry (Example.times p q) 0 = entry p 0 * entry q 0 := by sorry
theorem times_step (p q : List Nat) (k : Nat) : entry (Example.times p q) (k+1) = entry p (k+1) * entry q 0 + entry (Example.times p q.tail) k := by sorry
theorem drop_zero (q : List Nat) (j : Nat) : entry (q.drop j) 0 = entry q j := by sorry
theorem tail_drop (q : List Nat) (j : Nat) : (q.drop j).tail = q.drop (j+1) := by sorry
theorem split_length (n : Nat) (hn : 0 < n) (R : Nat → List (List Bool)) (q : List Nat) (h : ∀ j, entry q j = (R j).length) (j k : Nat) : entry (Example.times (Example.ring n) (q.drop j)) k = (split n R j k).length := by sorry
theorem matching_card (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) : entry (Example.matching g) k = (masks g k).length := by sorry
theorem plus_length (p q : List Nat) : (Example.plus p q).length = max p.length q.length := by sorry
theorem times_length (p q : List Nat) (hp : 0 < p.length) (hq : 0 < q.length) : (Example.times p q).length + 1 = p.length + q.length := by sorry
theorem ring_length (n : Nat) : (Example.ring n).length = n/2 + 1 := by sorry
theorem matching_length (g : List Nat) (hg : ∀ n ∈ g, n % 2 = 0) : (Example.matching g).length = g.sum/2 + 1 := by sorry
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
theorem positive (g : List Nat) (hg : admissible g) : ∀ n ∈ g, 0 < n := by sorry
theorem even_sum (g : List Nat) (hg : admissible g) : g.sum % 2 = 0 := by sorry
theorem half_length (g : List Nat) (hg : admissible g) : (Example.matching g).length = g.sum/2 + 1 := by sorry
theorem matching_cutoff (g : List Nat) (hg : admissible g) (k : Nat) (hk : g.sum/2 < k) : entry (Example.matching g) k = 0 := by sorry
theorem masks_cutoff (g : List Nat) (hg : admissible g) (k : Nat) (hk : g.sum/2 < k) : masks g k = [] := by sorry
def supports (g : List Nat) : List Nat := List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
theorem supports_length (g : List Nat) (hg : admissible g) : (supports g).length = g.sum + 1 := by sorry
theorem supports_entry (g : List Nat) (hg : admissible g) (j : Nat) : entry (supports g) j = if j ≤ g.sum then entry (Example.matching g) (g.sum-j) else 0 := by sorry
theorem supports_card (g : List Nat) (hg : admissible g) (j : Nat) : (supports g)[j]?.getD 0 = if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by sorry
theorem prefix_card (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) : ((supports g).take d)[j]?.getD 0 = if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by sorry
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by sorry
theorem following_tail (n : Nat) (g : List Nat) (i : Nat) : following (n::g) (n+i) = n + following g i := by sorry
theorem first_cycle (n : Nat) (g : List Nat) (w : List Bool) (hn : n ≤ w.length) : cyclic (w.take n) = true ↔ ∀ i, i < n → ¬ (w[i]? = some true ∧ w[following (n::g) i]? = some true) := by sorry
theorem ok_iff (g : List Nat) (w : List Bool) (hw : w.length = g.sum) : ok g w ↔ ∀ i, i < g.sum → ¬ (w[i]? = some true ∧ w[following g i]? = some true) := by sorry
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
theorem left_mem (g : List Nat) (v : Fin g.sum) : left g v ∈ List.range g.sum := by sorry
theorem right_mem (g : List Nat) (v : Fin g.sum) : right g v ∈ List.range g.sum := by sorry
theorem mask_range (n : Nat) (S : List Nat) (i : Nat) (hi : i < n) : (Words.mask (List.range n) S)[i]? = some true ↔ i ∈ S := by sorry
theorem mask_ok (g S : List Nat) : ok g (Words.mask (List.range g.sum) S) ↔ Words.matching (left g) (right g) S := by sorry
theorem masks_count (g : List Nat) (k : Nat) : Words.count (words g.sum) (fun w => ok g w ∧ w.count true = k) = (masks g k).length := by sorry
theorem subset_masks (g : List Nat) (k : Nat) : Words.matchings (List.range g.sum) (left g) (right g) k = (masks g k).length := by sorry
theorem matching_entry (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) : (Example.matching g)[k]?.getD 0 = Words.matchings (List.range g.sum) (left g) (right g) k := by sorry
theorem support_feasible (g : List Nat) (hg : admissible g) (j : Nat) : (supports g)[j]?.getD 0 = Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by sorry
theorem prefix_feasible (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) : ((supports g).take d)[j]?.getD 0 = Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by sorry
noncomputable def successes (g : List Nat) (d : Nat) : Nat := Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
theorem successes_dot (g : List Nat) (hg : admissible g) (d : Nat) : (successes g d : Int) = dot (onto d) (fun j => ((supports g)[j]?.getD 0 : Int)) (d+1) := by sorry
theorem following_head (n : Nat) (g : List Nat) (i : Nat) (hi : i < n) : following (n::g) i = if i+1 = n then 0 else i+1 := by sorry
theorem following_preimage (g : List Nat) (j : Nat) (hj : j < g.sum) : ∃ i, i < g.sum ∧ following g i = j ∧ ∀ k, k < g.sum → following g k = j → k = i := by sorry
theorem following_distinct (g : List Nat) (hg : admissible g) (i : Nat) (hi : i < g.sum) : following g i ≠ i ∧ following g (following g i) ≠ i := by sorry
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop := left g v = x ∨ right g v = x
theorem two_labels (g : List Nat) (hg : admissible g) (v : Fin g.sum) : left g v ≠ right g v := by sorry
theorem two_vertices (g : List Nat) (hg : admissible g) (x : Nat) (hx : x < g.sum) : ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v := by sorry
theorem distinct_packets (g : List Nat) (hg : admissible g) (x y : Nat) (hx : x < g.sum) (hy : y < g.sum) (h : ∀ v, incident g x v ↔ incident g y v) : x = y := by sorry
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
theorem geometry_both : admissible G ∧ admissible H ∧ G.sum = 164 ∧ H.sum = 164 ∧ G.length = 11 ∧ H.length = 11 := by sorry
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
theorem equal_space (d : Nat) : List.range G.sum = alphabet ∧ List.range H.sum = alphabet ∧ (Words.words alphabet d).Nodup ∧ (Words.words alphabet d).length = 164^d ∧ 0 < 164^d := by sorry
theorem base_supports (g : List Nat) (hg : g.sum = 164) : base g = supports g := by sorry
theorem real_output (d : Nat) : diff d = output coeffDiff d := by sorry
theorem real_witnesses : diff 83 < 0 ∧ 0 < diff 84 ∧ diff 87 < 0 ∧ 0 < diff 97 := by sorry
theorem real_alternation : Alt diff 4 false 0 ∧ (∀ s, ¬ Alt diff 5 s 0) := by sorry
theorem real_prefix (d : Nat) (hd : d < 98) : (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) = (if d < 83 then 0 else if d = 83 then -1 else if d < 87 then 1 else if d < 97 then -1 else 1) := by sorry
theorem onto_nonneg (d i : Nat) : 0 ≤ onto d i := by sorry
theorem onto_pos (d i : Nat) (hi : 0 < i) (hd : i ≤ d) : 0 < onto d i := by sorry
theorem dot_scaled (a b : Nat → Int) (m : Int) (n : Nat) : dot a (fun i => m * b i) n = m * dot a b n := by sorry
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int := m * b i - (if i = 83 then 1 else 0)
theorem lower_output (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) : output (lower b m) d = m * output b d - onto d 83 := by sorry
theorem lower_pattern (b : Nat → Int) (hb : ∀ i, pattern i (b i)) (m : Int) (hm : 0 < m) (i : Nat) : pattern i (lower b m i) := by sorry
theorem pattern_sign {s : Bool} {i : Nat} {x : Int} (p : pattern i x) (h : Sign s x) : (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨ (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by sorry
theorem pattern_bound (b : Nat → Int) (hb : ∀ i, pattern i (b i)) : ¬ Alt (output b) 5 false 0 := by sorry
theorem lower_pos (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) (hm : onto d 83 < m) (h : 0 < output b d) : 0 < output (lower b m) d := by sorry
theorem lower_neg (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) (hm : 0 < m) (h : output b d ≤ 0) : output (lower b m) d < 0 := by sorry
theorem tail_positive (b : Nat → Int) (hb : ∀ i, pattern i (b i)) (hw : output b 83 < 0 ∧ 0 < output b 84 ∧ output b 87 < 0 ∧ 0 < output b 97) (d : Nat) (hd : 97 ≤ d) : 0 < output b d := by sorry
theorem real_tail (d : Nat) (hd : 97 ≤ d) : 0 < diff d := by sorry
theorem real_sign (d : Nat) : (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) = (if d < 83 then 0 else if d = 83 then -1 else if d < 87 then 1 else if d < 97 then -1 else 1) := by sorry
theorem read_sign (d : Nat) (x : Int) (h : (if x < 0 then (-1:Int) else if 0 < x then 1 else 0) = (if d < 83 then 0 else if d = 83 then -1 else if d < 87 then 1 else if d < 97 then -1 else 1)) : (x = 0 ↔ d < 83) ∧ (x < 0 ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧ (0 < x ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by sorry
theorem counts_order (d : Nat) : (successes G d = successes H d ↔ d < 83) ∧ (successes G d < successes H d ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧ (successes H d < successes G d ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by sorry
theorem probability_order (d : Nat) :
    let Dg := (Words.words (List.range G.sum) d).length
    let Dh := (Words.words (List.range H.sum) d).length
    Dg = 164^d ∧ Dh = 164^d ∧ 0 < Dg ∧ 0 < Dh ∧
    (successes G d * Dh = successes H d * Dg ↔ d < 83) ∧
    (successes G d * Dh < successes H d * Dg ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d * Dg < successes G d * Dh ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by sorry
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat := Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int := (successes g d : Int) - successes h d
theorem cutoff (g : List Nat) (hg : admissible g) (j : Nat) (hj : g.sum/2 < j) : m g j = 0 := by sorry
theorem dot_truncate (a b : Nat → Int) (lo hi : Nat) (hle : lo ≤ hi) (hz : ∀ i, lo ≤ i → b i = 0) : dot a b hi = dot a b lo := by sorry
theorem half_formula (g : List Nat) (hg : admissible g) (d : Nat) : (successes g d : Int) = dot (fun j => onto d (g.sum-j)) (fun j => (m g j : Int)) (g.sum/2+1) := by sorry
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
theorem onto_stirling (d i : Nat) : onto d i = ((factorial i * stirling d i : Nat) : Int) := by sorry
theorem dot_as_sum (a b : Nat → Nat) (n : Nat) : dot (fun i => (a i : Int)) (fun i => (b i : Int)) n = (((List.range n).map (fun i => b i * a i)).sum : Nat) := by sorry
theorem count_formula (g : List Nat) (hg : admissible g) (d : Nat) : successes g d = ((List.range (g.sum/2+1)).map (fun j => m g j * factorial (g.sum-j) * stirling d (g.sum-j))).sum := by sorry
def reversedDiff (g h : List Nat) (i : Nat) : Int := ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
theorem output_diff (g h : List Nat) (hg : admissible g) (hh : admissible h) : drawDiff g h = output (reversedDiff g h) := by sorry
theorem reversed_entry (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (i : Nat) : reversedDiff g h i = if i ≤ g.sum then matchDiff g h (g.sum-i) else 0 := by sorry
theorem alt_weaken {f : Nat → Int} {r u v : Nat} {s : Bool} (huv : u ≤ v) (a : Alt f r s v) : Alt f r s u := by sorry
theorem sign_ne {x : Int} {s : Bool} (h : Sign s x) : x ≠ 0 := by sorry
theorem reverse_acc {a b : Nat → Int} {n : Nat} (h : ∀ i, a i = if i ≤ n then b (n-i) else 0) (r t lo : Nat) (s : Bool) (x : Alt a r s lo) (y : Alt b t (!s) (n+1-lo)) : ∃ z, Alt b (r+t) z 0 := by sorry
theorem variation_counts (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (r : Nat) (s : Bool) (a : Alt (drawDiff g h) r s 0) : ∃ z, Alt (matchDiff g h) r z 0 := by sorry
theorem matchDiff_cutoff (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (i : Nat) (hi : g.sum/2 < i) : matchDiff g h i = 0 := by sorry
theorem alt_span {f : Nat → Int} {k n : Nat} (hb : ∀ i, f i ≠ 0 → k ≤ i ∧ i ≤ n) (r lo : Nat) (s : Bool) (a : Alt f (r+1) s lo) : max k lo + r ≤ n := by sorry
theorem discrepancy_interval (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i) (i : Nat) (hi : matchDiff g h i ≠ 0) : k ≤ i ∧ i ≤ g.sum/2 := by sorry
theorem initial_agreement (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i) (r : Nat) (s : Bool) (a : Alt (drawDiff g h) (r+1) s 0) : k+r ≤ g.sum/2 := by sorry
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
theorem space (g : List Nat) (d : Nat) : (Words.words (List.range g.sum) d).Nodup ∧ denominator g d = g.sum^d := by sorry
theorem positive_space (g : List Nat) (hn : 0 < g.sum) (d : Nat) : 0 < denominator g d := by sorry
noncomputable def cross (g h : List Nat) (d : Nat) : Int := ((successes g d * denominator h d : Nat) : Int) - ((successes h d * denominator g d : Nat) : Int)
theorem cross_eq (g h : List Nat) (he : g.sum = h.sum) (d : Nat) : cross g h d = drawDiff g h d * (denominator g d : Int) := by sorry
theorem cross_sign (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (s : Bool) (d : Nat) : Sign s (cross g h d) ↔ Sign s (drawDiff g h d) := by sorry
theorem cross_alt (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) (s : Bool) (lo : Nat) : Alt (cross g h) r s lo ↔ Alt (drawDiff g h) r s lo := by sorry
theorem variation_probabilities (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) (s : Bool) (a : Alt (cross g h) r s 0) : ∃ z, Alt (matchDiff g h) r z 0 := by sorry
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop := atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
theorem count_unique (f : Nat → Int) (r q : Nat) (hr : changeCount f r) (hq : changeCount f q) : r = q := by sorry
theorem count_exists (f : Nat → Int) (n : Nat) (hb : ∀ r, atLeast f r → r ≤ n) : ∃ r, changeCount f r := by sorry
theorem match_bound (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i) (r : Nat) (hr : atLeast (matchDiff g h) r) : r ≤ g.sum/2-k := by sorry
theorem changes_transfer (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (r : Nat) (hr : atLeast (drawDiff g h) r) : atLeast (matchDiff g h) r := by sorry
theorem variation_bound (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) : ∃ r q, changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2 := by sorry
theorem cross_count (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) : changeCount (cross g h) r ↔ changeCount (drawDiff g h) r := by sorry
theorem probability_bound (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (hn : 0 < g.sum) : ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2 := by sorry
theorem first_discrepancy (g h : List Nat) (hg : admissible g) (hh : admissible h) (he : g.sum = h.sum) (hn : 0 < g.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i) (hk : m g k ≠ m h k) : k ≤ g.sum/2 ∧ ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2-k ∧ r ≤ g.sum/2-k := by sorry
end Coupon.GraphVariation
