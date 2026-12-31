module
public import Std
@[expose] public section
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
namespace Coupon.Example120
open Unions
def ontoCount : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * (ontoCount d (k+1) + ontoCount d k)
theorem ontoCount_eq (d k : Nat) : (ontoCount d k : Int) = onto d k := by sorry
def weighted (p : List Nat) (n d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => weighted p n d j + ontoCount d (n-j) * p[j]?.getD 0
theorem weighted_eq (p : List Nat) (n d k : Nat) : (weighted p n d k : Int) = dot (fun j => onto d (n-j)) (fun j => (p[j]?.getD 0 : Int)) k := by sorry
def count (g : List Nat) (d : Nat) : Nat := weighted (Example.matching g) g.sum d (g.sum+1)
theorem successes_eq (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (d : Nat) : successes g d = count g d := by sorry
def G : List Nat := List.replicate 3 3 ++ List.replicate 26 4 ++ [7]
def H : List Nat := [120]
theorem geometry : G.sum = 120 ∧ H.sum = 120 ∧ (∀ n ∈ G, 3 ≤ n) ∧ (∀ n ∈ H, 3 ≤ n) := by sorry
theorem sample_space (d : Nat) : List.range G.sum = List.range 120 ∧ List.range H.sum = List.range 120 ∧ (Words.words (List.range 120) d).Nodup ∧ (Words.words (List.range 120) d).length = 120^d ∧ 0 < 120^d := by sorry
def g218 : Nat := 93149358045564965802114864010713963393299164155086986235657257052951551029425624813663193542839823129764207007847405124628468206297678779828358072864435730894894761977199386830367938450105288069952089867390549348526578802715349572045542782110300751007341099256962092692593878387855274769931701884915794186987714148135139181395491987164767505580548337848069802620081905482326790340240175603242365901113751802470986257862353035159121428480000000000000000
def h218 : Nat := 92877196859968395680644527191965664106333609798469222599753525186290417828825286930260478530068254985452845399466455442690471098829563556110809227408191644153340008727477147561939035191656180994978715447643038512720359753662464350368484512578446572316306644875159244809375501266483153449627967491462304180153539038334752975072030613443958242229154802631986962727100784622285091910223563904158396774445212028472338353152227262161380966400000000000000000
def g314 : Nat := 40376093216653537441784886038763501577205027353852910148593227343107944231451532320931658434419344014097388652903030199882087004218974911814654391102612456853848142535231174190050979947432941954537144006762931556037777498426857882466865264237574398584118058629898171914450993135939022062318008708733609404134535223268424384472501686500669347213019083921551070055614705136648255618141219426520368671702871041319584839297230220797724409963523345877613618140259654373888654833612145960576353249473501363256472965286617120433534295029619803255797972866678741897788339672263102539007245748344022792744367002723215754442150296071947715765862400000000000000000
def h314 : Nat := 40392662821663075766829579120837194991022234556740618682915474837041033517521578450721561355377512121321702067060414361159732514609393997407430478702149702618152079539030086561612303914057480875276579066800338832023753944445196854216875782320513714954255156129442970755050401586710137494072513842750034632167234075390206418436075754954403058219543180464936758952530770651768247685279691099349527600779871666911912853339812475964025621376470065068518258699652772751326830258347638722616864693298815572864226040303962791585023893039389003367179238960023124907309599881776617869763683405433160189508706801588178677109308850038444728076206080000000000000000
theorem counts_218 : successes G 218 = g218 ∧ successes H 218 = h218 := by sorry
theorem counts_314 : successes G 314 = g314 ∧ successes H 314 = h314 := by sorry
def rounded (num : Int) (den : Nat) (q : Int) : Prop := 0 < den ∧ (2*q-1)*(den : Int) < 20000000*num ∧ 20000000*num < (2*q+1)*(den : Int)
theorem unique_rounding {num : Int} {den : Nat} {a b : Int} (ha : rounded num den a) (hb : rounded num den b) : a = b := by sorry
def space (g : List Nat) (d : Nat) := (Words.words (List.range g.sum) d).length
theorem common_space (d : Nat) : space G d = 120^d ∧ space H d = 120^d := by sorry
theorem display_218 : rounded (successes G 218) (space G 218) 510115 ∧ rounded (successes H 218) (space H 218) 508625 ∧ rounded ((successes G 218 : Int) - successes H 218) (space G 218) 1490 ∧ successes H 218 * space G 218 < successes G 218 * space H 218 := by sorry
theorem display_314 : rounded (successes G 314) (space G 314) 5536216 ∧ rounded (successes H 314) (space H 314) 5538488 ∧ rounded ((successes G 314 : Int) - successes H 314) (space G 314) (-2272) ∧ successes G 314 * space H 314 < successes H 314 * space G 314 := by sorry
end Coupon.Example120
namespace Coupon.CensusGap
open Unions CycleCount
abbrev Vector := Nat → Nat
def coeffs (n : Nat) (g : List Nat) (i : Nat) := if n-i > n/2 then 0 else if i ≤ n then (Example.matching g)[n-i]?.getD 0 else 0
def tick (u : Vector) : Vector
  | 0 => u 1
  | j+1 => (j+1)*u (j+1) + (j+2)*u (j+2)
def load : Nat → Vector → Vector
  | 0, u => u
  | d+1, u => load d (tick u)
def tight (n B K : Nat) (u v : Vector) := (List.range (n+1)).all (fun i => decide (K*u i < B*binom n i) || decide (K*u i < K*v i + B*binom n i))
def probe (n K : Nat) (strict : Bool) : Nat → Nat → Vector → Vector → Bool
  | 0, B, u, v => tight n B K u v
  | k+1, B, u, v =>
    tight n B K u v ||
    ((if strict then decide (K*u 0 < K*v 0 + B) else decide (K*u 0 ≤ K*v 0 + B)) &&
     probe n K strict k (B*n) (tick u) (tick v))
def parts : Nat → Nat → Nat → List (List Nat)
  | 0, n, _ => if n = 0 then [[]] else []
  | k+1, n, r => if n = 0 then [[]] else if r ≤ n then
      parts k n (r+2) ++ (parts k (n-r) r).map (r :: ·) else []
def floorRow (n : Nat) : List (List Nat) → Vector
  | [] => fun _ => 0
  | [g] => coeffs n g
  | g::h::gs => fun i => min (coeffs n g i) (floorRow n (h::gs) i)
def rivals (a b u : List Nat) (vs : List (List Nat)) := if u = a then vs.filter (fun v => v != b) else vs
def against (n B K : Nat) (a b u : List Nat) (vs : List (List Nat)) : Bool :=
  let rs := rivals a b u vs
  rs.isEmpty || probe n K true n B (coeffs n u) (floorRow n rs)
def sweep (n B K : Nat) (a b : List Nat) : List (List Nat) → Bool
  | [] => true
  | u::us => against n B K a b u us && sweep n B K a b us
def test (n r B K : Nat) (a b : List Nat) (d e : Nat) : Bool := decide (K*load d (coeffs n a) 0 = K*load d (coeffs n b) 0 + B*n^d) && decide (K*load e (coeffs n b) 0 > K*load e (coeffs n a) 0 + B*n^e) && probe n K false n B (coeffs n a) (coeffs n b) && sweep n B K a b (parts n n r)
theorem tick_eq (u : Vector) (j : Nat) : tick u j = j*u j + (j+1)*u (j+1) := by sorry
theorem load_eq (u : Vector) (d j : Nat) : (load d u j : Int) = row (fun i => (u i : Int)) d j := by sorry
theorem words_eq {n : Nat} {g : List Nat} (h : admissible g) (e : g.sum = n) (d : Nat) : successes g d = load d (coeffs n g) 0 := by sorry
theorem binom_tick (n i : Nat) : i*binom n i + (i+1)*binom n (i+1) = n*binom n i := by sorry
def ZeroAfter (n : Nat) (u : Vector) := ∀ i, n < i → u i = 0
theorem zero_coeffs (n : Nat) (g : List Nat) : ZeroAfter n (coeffs n g) := by sorry
theorem zero_tick {n : Nat} {u : Vector} (h : ZeroAfter n u) : ZeroAfter n (tick u) := by sorry
theorem tight_iff (n B K : Nat) (u v : Vector) : tight n B K u v = true ↔ ∀ i, i ≤ n → K*u i < K*v i + B*binom n i := by sorry
theorem tight_tick {n B K : Nat} {u v : Vector} (hn : 0 < n) (hu : ZeroAfter n u) (hv : ZeroAfter n v) (h : tight n B K u v = true) : tight n (B*n) K (tick u) (tick v) = true := by sorry
theorem tight_all {n B K : Nat} {u v : Vector} (hn : 0 < n) (hu : ZeroAfter n u) (hv : ZeroAfter n v) (h : tight n B K u v = true) (d : Nat) : K*load d u 0 < K*load d v 0 + B*n^d := by sorry
def compareAt (strict : Bool) (x y : Nat) := if strict then x < y else x ≤ y
theorem probe_all {n B K k : Nat} {u v : Vector} {strict : Bool} (hn : 0 < n) (hu : ZeroAfter n u) (hv : ZeroAfter n v) (h : probe n K strict k B u v = true) (d : Nat) : compareAt strict (K*load d u 0) (K*load d v 0 + B*n^d) := by sorry
def TypeAt (n r : Nat) (g : List Nat) := g.sum = n ∧ g.Pairwise (· ≤ ·) ∧ ∀ i ∈ g, r ≤ i ∧ i%2 = 0
theorem valid {n r : Nat} {g : List Nat} (hr : 4 ≤ r) (h : TypeAt n r g) : admissible g := by sorry
theorem complete {n r k : Nat} {g : List Nat} (hr : 4 ≤ r) (he : r%2 = 0) (h : TypeAt n r g) (hk : n ≤ r+k-1) : g ∈ parts k n r := by sorry
theorem floor_le {g : List Nat} {gs : List (List Nat)} (h : g ∈ gs) (n i : Nat) : floorRow n gs i ≤ coeffs n g i := by sorry
def smaller (n B K : Nat) (u v : List Nat) := ∀ d, K*load d (coeffs n u) 0 < K*load d (coeffs n v) 0 + B*n^d
theorem load_mono {u v : Vector} (h : ∀ i, u i ≤ v i) (d i : Nat) : load d u i ≤ load d v i := by sorry
theorem against_sound {n B K : Nat} {a b u v : List Nat} {vs : List (List Nat)} (hn : 0 < n) (hm : v ∈ vs) (h : against n B K a b u vs = true) : (u = a ∧ v = b) ∨ smaller n B K u v := by sorry
theorem sweep_sound {n B K : Nat} {a b u v : List Nat} {gs : List (List Nat)} (hn : 0 < n) (hB : 0 < B) (hu : u ∈ gs) (hv : v ∈ gs) (h : sweep n B K a b gs = true) : (u = a ∧ v = b) ∨ (v = a ∧ u = b) ∨ smaller n B K u v ∨ smaller n B K v u := by sorry
def reaches (n B K : Nat) (u v : List Nat) : Prop := ∃ d, K*successes v d + B*n^d ≤ K*successes u d
def optimum (n r B K : Nat) (a b : List Nat) (d e : Nat) : Prop := 0 < n ∧ 0 < B ∧ 0 < K ∧ TypeAt n r a ∧ TypeAt n r b ∧ K*successes a d = K*successes b d + B*n^d ∧ (∀ t, K*successes a t ≤ K*successes b t + B*n^t) ∧ K*successes b e > K*successes a e + B*n^e ∧ ∀ u v, TypeAt n r u → TypeAt n r v → (reaches n B K u v ∧ reaches n B K v u ↔ (u = a ∧ v = b) ∨ (v = a ∧ u = b))
theorem not_reached {n r B K : Nat} {u v : List Nat} (hr : 4 ≤ r) (hu : TypeAt n r u) (hv : TypeAt n r v) (h : smaller n B K u v) : ¬ reaches n B K u v := by sorry
theorem certify {n r B K d e : Nat} {a b : List Nat} (hn : 0 < n) (hr : 4 ≤ r) (he : r%2 = 0) (hB : 0 < B) (hK : 0 < K) (ha : TypeAt n r a) (hb : TypeAt n r b) (h : test n r B K a b d e = true) : optimum n r B K a b d e := by sorry
end Coupon.CensusGap
namespace Coupon.CensusGap
theorem case18_4 : optimum 18 4 875 43046721 [6,6,6] [4,14] 10 12 := by sorry
theorem case20_4 : optimum 20 4 6237 1600000000 [6,6,8] [4,16] 11 13 := by sorry
theorem case22_4 : optimum 22 4 53255475 12553713506884 [4,6,6,6] [4,4,14] 13 15 := by sorry
theorem case24_4 : optimum 24 4 49228904725 6086724572676096 [6,6,6,6] [4,20] 16 18 := by sorry
theorem case26_4 : optimum 26 4 6074058375 3937376385699289 [6,6,6,8] [4,22] 16 19 := by sorry
theorem case28_4 : optimum 28 4 4663411190348625 1951446190677196537856 [4,6,6,6,6] [4,4,20] 19 21 := by sorry
theorem case30_4 : optimum 30 4 22322718444297271 5254726684570312500000 [6,6,6,6,6] [4,26] 22 25 := by sorry
theorem case32_4 : optimum 32 4 165398613538674714573375 158456325028528675187087900672 [6,6,6,6,8] [4,28] 23 25 := by sorry
theorem case34_4 : optimum 34 4 1132945195692448361543945625 738640308780595504504264958855296 [4,6,6,6,6,6] [4,4,26] 26 29 := by sorry
theorem case36_8 : optimum 36 8 29517167054375 139898339823276578045952 [12,12,12] [10,26] 21 35 := by sorry
end Coupon.CensusGap
namespace Coupon.CensusGap
theorem case36_4 : optimum 36 4 348002283166951340648060965625 131556197504030608828636002678472704 [6,6,6,6,6,6] [4,32] 29 33 := by sorry
theorem case38_4 : optimum 38 4 489247874532469165358252710828125 653733564339966482566763844519877264384 [6,6,6,6,6,8] [4,34] 29 33 := by sorry
theorem case40_4 : optimum 40 4 3220133862304625061616708671771058071 2814749767106560000000000000000000000000000 [4,6,6,6,6,6,6] [4,4,32] 33 36 := by sorry
end Coupon.CensusGap
namespace Coupon.CensusGap
def A42 : List Nat := [6,6,6,6,6,6,6]
def B42 : List Nat := [4,38]
def num42 := 290349331420361431684449810060719753125
def den42 := 160982210602192570997911967406525055433957376
theorem rows42 : sweep 42 num42 den42 A42 B42 (parts 42 42 4) = true := by sorry
theorem peak42 : probe 42 den42 false 42 num42 (coeffs 42 A42) (coeffs 42 B42) = true := by sorry
theorem case42_4 : optimum 42 4 290349331420361431684449810060719753125 160982210602192570997911967406525055433957376 [6,6,6,6,6,6,6] [4,38] 36 41 := by sorry
end Coupon.CensusGap
namespace Coupon.CensusGap
open Unions
theorem restriction {α : Type} (L : List α) (p q : α → Prop) : Words.count L p ≤ Words.count L (fun x => q x ∧ p x) + Words.count L (fun x => ¬ q x) := by sorry
theorem union_bound {α β : Type} (L : List α) (S : List β) (p : β → α → Prop) (m : Nat) (h : ∀ s, Words.count L (fun x => ¬ p s x) ≤ m) : L.length ≤ Words.count L (fun x => ∀ s ∈ S, p s x) + S.length*m := by sorry
theorem avoid_pair {A : List Nat} (ha : A.Nodup) {x y : Nat} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (d : Nat) : Words.count (Words.words A d) (fun w => ¬ (x ∈ w ∨ y ∈ w)) = (A.length-2)^d := by sorry
theorem cover_lower {g : List Nat} (hg : admissible g) (d : Nat) : g.sum^d ≤ successes g d + g.sum*(g.sum-2)^d := by sorry
theorem cover_upper (g : List Nat) (d : Nat) : successes g d ≤ g.sum^d := by sorry
theorem late_gap {g h : List Nat} {n B K D d : Nat} (hg : g.sum = n) (hh : h.sum = n) (ha : admissible h) (hn : 0 < n) (hD : K*(n*(n-2)^D) < B*n^D) (hd : D ≤ d) : K*successes g d < K*successes h d + B*n^d := by sorry
end Coupon.CensusGap
