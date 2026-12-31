module
public import Std
@[expose] public section
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
theorem opposite {s : Bool} {x : Int} (h : Sign s x) : ¬ Sign (!s) x := by
  cases s <;> simp [Sign] at * <;> omega
def Local (f g : Nat → Int) :=
  ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
theorem pull {f g : Nat → Int} (h : Local f g) (r : Nat) (s : Bool) (lo : Nat)
    (avoid : ∀ j, lo = j+1 → ¬ Sign s (f j)) (a : Alt g r s lo) :
    Alt f r s lo := by
  induction r generalizing s lo with
  | zero => trivial
  | succ r ih =>
    obtain ⟨i, hi, si, tail⟩ := a
    obtain ⟨j, ji, ij, sj⟩ := h i s si
    have lj : lo ≤ j := by
      by_cases hj : lo = j+1
      · exact False.elim (avoid j hj sj)
      · omega
    refine ⟨j, lj, sj, ih (!s) (j+1) ?_ ?_⟩
    · intro k eq
      have e : k = j := by omega
      rw [e]
      exact opposite sj
    · cases r with
      | zero => trivial
      | succ r =>
        obtain ⟨k, hk, u, v⟩ := tail
        exact ⟨k, by omega, u, v⟩
def step (b : Nat → Int) (i : Nat) : Int :=
  (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int :=
  if i < d then output b i else row b d (i-d)
theorem witness (i : Nat) (b : Nat → Int) (s : Bool) (h : Sign s (step b i)) :
    Sign s (b i) ∨ Sign s (b (i+1)) := by
  have k : (0:Int) ≤ i := by omega
  have l : (0:Int) ≤ ((i:Int)+1) := by omega
  apply Classical.byContradiction
  intro hn
  cases s <;> simp [Sign, step] at h hn ⊢
  · have x := Int.mul_nonneg k hn.1
    have y := Int.mul_nonneg l hn.2
    omega
  · have x := Int.mul_nonpos_of_nonneg_of_nonpos k hn.1
    have y := Int.mul_nonpos_of_nonneg_of_nonpos l hn.2
    omega
theorem frontier_local (b : Nat → Int) (d : Nat) :
    Local (frontier b d) (frontier b (d+1)) := by
  intro i s h
  by_cases e : i ≤ d
  · refine ⟨i, Nat.le_refl _, by omega, ?_⟩
    by_cases lt : i < d
    · simpa [frontier, lt, show i < d+1 by omega] using h
    · have u : i = d := by omega
      subst i
      simpa [frontier, output] using h
  · let j := i-(d+1)
    have hi : i = d+1+j := by omega
    have hs : Sign s (step (row b d) j) := by
      simpa [frontier, row, j, show ¬ i < d+1 by omega] using h
    rcases witness j (row b d) s hs with a | a
    · exact ⟨d+j, by omega, by omega, by simpa [frontier, show ¬ d+j < d by omega] using a⟩
    · exact ⟨d+(j+1), by omega, by omega, by simpa [frontier, show ¬ d+(j+1) < d by omega] using a⟩
theorem frontier_bound (b : Nat → Int) (d r : Nat) (s : Bool)
    (a : Alt (frontier b d) r s 0) : Alt b r s 0 := by
  induction d with
  | zero =>
    have e : frontier b 0 = b := by funext i; simp [frontier, row]
    rwa [e] at a
  | succ d ih => exact ih (pull (frontier_local b d) r s 0 (by intros; omega) a)
theorem finite_prefix {f : Nat → Int} {r lo : Nat} {s : Bool} (a : Alt f r s lo) :
    ∃ d, ∀ g : Nat → Int, (∀ i, i < d → g i = f i) → Alt g r s lo := by
  induction r generalizing lo s with
  | zero => exact ⟨0, fun _ _ => trivial⟩
  | succ r ih =>
    obtain ⟨i, hi, si, t⟩ := a
    obtain ⟨d, hd⟩ := ih t
    refine ⟨d+i+1, fun g e => ⟨i, hi, ?_, hd g (fun j h => e j (by omega))⟩⟩
    rwa [e i (by omega)]
theorem variation (b : Nat → Int) (r : Nat) (s : Bool)
    (a : Alt (output b) r s 0) : Alt b r s 0 := by
  obtain ⟨d, hd⟩ := finite_prefix a
  exact frontier_bound b d r s (hd _ (by intro i h; simp [frontier, h]))
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int :=
  (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
theorem support (d k : Nat) (h : d < k) : onto d k = 0 := by
  induction d generalizing k with
  | zero => simp [onto, show k ≠ 0 by omega]
  | succ d ih =>
    simp [onto, advance, ih k (by omega), ih (k-1) (by omega)]
theorem adjoint (a b : Nat → Int) (n : Nat) :
    dot a (step b) n =
    dot (advance a) b n + (n:Int) * a (n-1) * b n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, ih]
    simp only [step, advance, Nat.add_sub_cancel]
    grind only
theorem shift (b : Nat → Int) (d : Nat) :
    row b (d+1) = row (step b) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg step ih
theorem fibres (b : Nat → Int) (d : Nat) :
    output b d = dot (onto d) b (d+1) := by
  induction d generalizing b with
  | zero => simp [output, row, dot, onto]
  | succ d ih =>
    change row b (d+1) 0 = _
    rw [shift]
    change output (step b) d = _
    rw [ih, adjoint]
    conv => rhs; rw [dot, onto]
    simp only [advance, support d (d+1) (by omega)]
    grind only
theorem variation_fibres (b : Nat → Int) (r : Nat) (s : Bool)
    (h : Alt (fun d => dot (onto d) b (d+1)) r s 0) : Alt b r s 0 := by
  apply variation b r s
  rwa [show output b = fun d => dot (onto d) b (d+1) from funext (fibres b)]
end Coupon
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
theorem mem_words (A w : List Nat) (d : Nat) :
    w ∈ words A d ↔ w.length = d ∧ w ⊆ A := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons x w =>
      simp [words, List.mem_flatMap, ih, List.cons_subset]
      grind
theorem length_words (A : List Nat) (d : Nat) :
    (words A d).length = A.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [show (fun _ : Nat => A.length ^ d) = Function.const Nat (A.length ^ d) by rfl,
      List.map_const, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]
theorem nodup_prefix (x : Nat) {W : List (List Nat)} (h : W.Nodup) :
    (W.map (x :: ·)).Nodup := by
  simpa [List.Nodup, List.pairwise_map, Ne] using h
theorem nodup_blocks {A : List Nat} {W : List (List Nat)} (ha : A.Nodup) (hw : W.Nodup) :
    (A.flatMap (fun x => W.map (x :: ·))).Nodup := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_prefix x hw, ih hn, ?_⟩
    intro u hu v hv h
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact hx ((List.cons.inj h).1.symm ▸ hy)
theorem nodup_words {A : List Nat} (ha : A.Nodup) (d : Nat) : (words A d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih => exact nodup_blocks ha ih
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
theorem total_congr {α : Type} (L : List α) {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)
theorem total_zero {α : Type} (L : List α) : total L (fun _ => 0) = 0 := by
  induction L <;> simp_all [total]
theorem total_add {α : Type} (L : List α) (f g : α → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega
theorem total_mul {α : Type} (L : List α) (c : Int) (f : α → Int) :
    total L (fun x => c * f x) = c * total L f := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]
theorem total_swap {α β : Type} (L : List α) (R : List β) (f : α → β → Int) :
    total L (fun x => total R (f x)) = total R (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp [total_zero, show ∀ g : α → Int, total [] g = 0 by intro g; rfl]
  | cons x L ih =>
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    simp only [eq]
    rw [total_add, ih]
theorem total_blocks (A : List Nat) (W : List (List Nat)) (f : List Nat → Int) :
    total (A.flatMap (fun x => W.map (x :: ·))) f =
      total A (fun x => total W (fun w => f (x :: w))) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons] at *
    rw [ih]
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
theorem count_eq {α : Type} (L : List α) (p : α → Prop) :
    (count L p : Int) = total L (fun x => flag (p x)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;>
      simp [count, flag, total, h] at *
    all_goals omega
theorem total_letters {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (c : Int) : total A (fun x => if x ∈ S then c else 0) = (S.length : Int) * c := by
  let T := A.filter (fun x => decide (x ∈ S))
  have ht : T.Nodup := ha.sublist List.filter_sublist
  have hperm : T.Perm S := (List.perm_ext_iff_of_nodup ht hs).mpr (by
    intro x
    simp [T]
    exact fun hx => sub hx)
  have hlen : count A (fun x => x ∈ S) = S.length := by
    classical
    have eq : count A (fun x => x ∈ S) = T.length := by
      unfold count T
      congr 1
      apply List.filter_congr
      intro x _
      simp
    exact eq.trans hperm.length_eq
  rw [← hlen, count_eq, Int.mul_comm, ← total_mul]
  apply total_congr
  intro x _
  by_cases h : x ∈ S <;> simp [flag, h]
theorem flag_prefix {S : List Nat} (hs : S.Nodup) (w : List Nat) (x : Nat) :
    flag (seen (x :: w) = seen S) =
      if x ∈ S then flag (seen w = seen S) + flag (seen w = seen (S.erase x))
      else 0 := by
  have test (a b : List Nat) : seen a = seen b ↔ ∀ y, y ∈ a ↔ y ∈ b := by
    constructor
    · intro e y
      exact Iff.of_eq (congrFun e y)
    · intro e
      exact funext fun y => propext (e y)
  have key : seen (x :: w) = seen S ↔
      x ∈ S ∧ (seen w = seen S ∨ seen w = seen (S.erase x)) := by
    simp only [test, List.mem_cons, hs.mem_erase_iff]
    by_cases hx : x ∈ w <;> grind
  have disj : seen w = seen S → seen w = seen (S.erase x) → x ∉ S := by
    intro a b h
    exact hs.not_mem_erase (((test _ _).mp (a.symm.trans b) x).mp h)
  by_cases h : x ∈ S
  · by_cases a : seen w = seen S
    · simp [key, h, a, flag_false (show seen S ≠ seen (S.erase x) from
        fun b => disj a (a.trans b) h), flag_true]
    · simp [key, h, a, flag_false]
  · simp [key, h, flag_false]
theorem total_prefix {S : List Nat} (hs : S.Nodup) (W : List (List Nat)) (x : Nat) :
    total W (fun w => flag (seen (x :: w) = seen S)) =
      if x ∈ S then total W (fun w => flag (seen w = seen S)) +
        total W (fun w => flag (seen w = seen (S.erase x))) else 0 := by
  by_cases h : x ∈ S
  · rw [ite_eq_left h, ← total_add]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_left h]
  · rw [ite_eq_right h, ← total_zero W]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_right h]
theorem total_onto {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) : total (words A d) (fun w => flag (seen w = seen S)) = onto d S.length := by
  induction d generalizing S with
  | zero =>
    cases S with
    | nil => simp [words, total, flag, onto]
    | cons x S =>
      have h : seen [] ≠ seen (x :: S) := by
        intro e
        have t := congrFun e x
        simp [seen] at t
      simp [words, total, flag_false h, onto]
  | succ d ih =>
    rw [words, total_blocks, onto, advance, ← total_letters ha hs sub]
    apply total_congr
    intro x _
    rw [total_prefix hs]
    by_cases h : x ∈ S
    · rw [ite_eq_left h, ite_eq_left h, ih hs sub, ih (hs.erase x) (List.erase_subset.trans sub),
        List.length_erase_of_mem h]
    · rw [ite_eq_right h, ite_eq_right h]
theorem exact_support {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) :
    (count (words A d) (fun w => seen w = seen S) : Int) = onto d S.length := by
  rw [count_eq, total_onto ha hs sub]
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
theorem mem_subsets (A S : List Nat) : S ∈ subsets A ↔ S.Sublist A := by
  induction A generalizing S with
  | nil => simp [subsets]
  | cons x A ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind
theorem nodup_subsets {A : List Nat} (ha : A.Nodup) : (subsets A).Nodup := by
  induction A with
  | nil => simp [subsets]
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.nodup_append]
    refine ⟨ih hn, nodup_prefix x (ih hn), ?_⟩
    intro u hu v hv h
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp hv
    subst u
    exact hx (((mem_subsets A _).mp hu).subset List.mem_cons_self)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
theorem picked_mem (A w : List Nat) : picked A w ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem seen_picked {A w : List Nat} (sub : w ⊆ A) : seen (picked A w) = seen w := by
  funext x
  apply propext
  simp [seen, picked]
  exact fun h => sub h
theorem picked_sublist {A S : List Nat} (ha : A.Nodup) (hs : S.Sublist A) :
    picked A S = S := by
  induction A generalizing S with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rcases List.sublist_cons_iff.mp hs with h | ⟨T, rfl, h⟩
    · have e : x ∉ S := fun hm => hx (h.subset hm)
      simpa [picked, e] using ih hn h
    · have e : picked A (x :: T) = picked A T := by
        apply List.filter_congr
        intro y hy
        have ne : y ≠ x := by intro eq; exact hx (eq ▸ hy)
        simp [ne]
      change ((x :: A).filter (fun y => decide (y ∈ x :: T))) = _
      rw [List.filter_cons, ite_eq_left (by simp)]
      exact congrArg (x :: ·) (e.trans (ih hn h))
theorem support_unique {A S w : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A)
    (hw : w ⊆ A) : seen w = seen S ↔ picked A w = S := by
  constructor
  · intro e
    have he : picked A w = picked A S := by
      apply List.filter_congr
      intro x _
      have h : x ∈ w ↔ x ∈ S := Iff.of_eq (congrFun e x)
      simp [h]
    exact he.trans (picked_sublist ha ((mem_subsets A S).mp hs))
  · intro h
    rw [← h, seen_picked hw]
theorem total_at {α : Type} {L : List α} (hn : L.Nodup) (a : α) (ha : a ∈ L) (f : α → Int) :
    total L (fun x => flag (a = x) * f x) = f a := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hn
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    rw [eq]
    rcases List.mem_cons.mp ha with rfl | hm
    · have z : total L (fun y => flag (a = y) * f y) = 0 := by
        rw [← total_zero L]
        apply total_congr
        intro y hy
        have ne : a ≠ y := fun e => hx (e ▸ hy)
        simp [flag_false ne]
      rw [z, flag_true rfl, Int.one_mul, Int.add_zero]
    · have ne : a ≠ x := fun e => hx (e ▸ hm)
      rw [ih hL hm, flag_false ne, Int.zero_mul, Int.zero_add]
theorem by_support {A : List Nat} (ha : A.Nodup) (d : Nat) (f : (Nat → Prop) → Int) :
    total (words A d) (fun w => f (seen w)) =
      total (subsets A) (fun S => onto d S.length * f (seen S)) := by
  let term := fun w S => flag (seen w = seen S) * f (seen S)
  calc
    _ = total (words A d) (fun w => total (subsets A) (term w)) := by
      apply total_congr
      intro w hw
      have sub := ((mem_words A w d).mp hw).2
      have e := total_at (nodup_subsets ha) (picked A w) (picked_mem A w)
        (fun S => f (seen S))
      rw [seen_picked sub] at e
      rw [← e]
      apply total_congr
      intro S hs
      simp only [term, support_unique ha hs sub]
    _ = total (subsets A) (fun S => total (words A d) (fun w => term w S)) :=
      total_swap _ _ term
    _ = _ := by
      apply total_congr
      intro S hs
      have sub := (mem_subsets A S).mp hs
      rw [← total_onto ha (ha.sublist sub) sub.subset, Int.mul_comm, ← total_mul]
      apply total_congr
      intro w _
      exact Int.mul_comm _ _
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat :=
  count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat :=
  count (subsets A) (fun S => S.length = k ∧ ok (seen S))
theorem dot_total {α : Type} (a : Nat → Int) (L : List α) (f : α → Nat → Int) (n : Nat) :
    dot a (fun k => total L (fun x => f x k)) n = total L (fun x => dot a (f x) n) := by
  induction n with
  | zero => simp [dot, total_zero]
  | succ n ih =>
    simp only [dot, total_add, total_mul, ih]
theorem dot_single (a : Nat → Int) (k n : Nat) (c : Int) :
    dot a (fun i => if i = k then c else 0) n = if k < n then a k * c else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih]
    by_cases h : n = k
    · subst n
      simp
    · rw [ite_eq_right h, Int.mul_zero, Int.add_zero]
      simp only [show k < n+1 ↔ k < n by omega]
theorem dot_indicator (d k : Nat) (p : Prop) :
    dot (onto d) (fun i => flag (k = i ∧ p)) (d+1) = onto d k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single]
  by_cases h : k < d+1
  · exact ite_eq_left h
  · simp [h, Coupon.support d k (by omega)]
theorem success_dot {A : List Nat} (ha : A.Nodup) (ok : (Nat → Prop) → Prop) (d : Nat) :
    (successes A ok d : Int) = dot (onto d) (fun k => (feasible A ok k : Int)) (d+1) := by
  unfold successes feasible
  rw [count_eq, by_support ha d (fun s => flag (ok s))]
  simp only [count_eq]
  rw [dot_total (onto d) (subsets A)
    (fun S k => flag (S.length = k ∧ ok (seen S))) (d+1)]
  simp only [dot_indicator]
theorem dot_sub (a b c : Nat → Int) (n : Nat) :
    dot a (fun i => b i - c i) n = dot a b n - dot a c n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, dot, ih, Int.mul_sub]
    omega
theorem variation_words {A B : List Nat} (ha : A.Nodup) (hb : B.Nodup)
    (okA okB : (Nat → Prop) → Prop) (r : Nat) (s : Bool)
    (h : Alt (fun d => (successes A okA d : Int) - successes B okB d) r s 0) :
    Alt (fun k => (feasible A okA k : Int) - feasible B okB k) r s 0 := by
  apply variation_fibres
  simpa only [dot_sub, success_dot ha, success_dot hb] using h
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
theorem mem_complement (A S : List Nat) (x : Nat) :
    x ∈ complement A S ↔ x ∈ A ∧ x ∉ S := by
  simp [complement]
theorem complement_mem (A S : List Nat) : complement A S ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem complement_twice {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    complement A (complement A S) = S := by
  have h : complement A (complement A S) = picked A S := by
    apply List.filter_congr
    intro x hx
    simp [mem_complement, hx]
  exact h.trans (picked_sublist ha ((mem_subsets A S).mp hs))
theorem length_complement {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    (complement A S).length + S.length = A.length := by
  have h (L : List Nat) : (complement L S).length + (picked L S).length = L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;>
        simp [complement, picked, hx] at * <;> omega
  simpa only [picked_sublist ha ((mem_subsets A S).mp hs)] using h A
theorem total_complements {A : List Nat} (ha : A.Nodup) (f : List Nat → Int) :
    total (subsets A) f = total (subsets A) (fun S => f (complement A S)) := by
  have hn := nodup_subsets ha
  let t := fun S M => flag (complement A M = S) * f S
  calc
    _ = total (subsets A) (fun S => total (subsets A) (t S)) := by
      apply total_congr
      intro S hs
      have eq := total_at hn (complement A S) (complement_mem A S) (fun _ => f S)
      rw [← eq]
      apply total_congr
      intro M hm
      have h : complement A M = S ↔ complement A S = M := by
        constructor <;> intro e
        · rw [← e, complement_twice ha hm]
        · rw [← e, complement_twice ha hs]
      simp only [t, h]
    _ = total (subsets A) (fun M => total (subsets A) (fun S => t S M)) :=
      total_swap _ _ t
    _ = _ := by
      apply total_congr
      intro M _
      exact total_at hn _ (complement_mem A M) f
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop :=
  ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop :=
  ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat :=
  count (subsets A) (fun M => M.length = j ∧ matching a b M)
theorem covered_complement {V : Type} {A : List Nat} {a b : V → Nat}
    (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (M : List Nat) :
    covered a b (seen (complement A M)) ↔ matching a b M := by
  simp only [covered, seen, mem_complement, ha, hb, true_and, matching]
  constructor
  · intro h v hn
    exact (h v).elim (fun x => x hn.1) (fun x => x hn.2)
  · intro h v
    by_cases hx : a v ∈ M
    · exact Or.inr fun hy => h v ⟨hx, hy⟩
    · exact Or.inl hx
theorem feasible_matchings {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (k : Nat) :
    feasible A (covered a b) k =
      if k ≤ A.length then matchings A a b (A.length-k) else 0 := by
  apply Int.ofNat_inj.mp
  unfold feasible matchings
  rw [count_eq, total_complements hn]
  by_cases h : k ≤ A.length
  · rw [ite_eq_left h, count_eq]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    have he : (complement A M).length = k ↔ M.length = A.length-k := by omega
    simp only [he, covered_complement ha hb]
  · rw [ite_eq_right h, Int.natCast_zero, ← total_zero (subsets A)]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    exact flag_false (by intro ht; omega)
theorem dot_flag (a : Nat → Int) (n k : Nat) (hk : k ≤ n) (p : Prop) :
    dot a (fun i => flag (k = i ∧ p)) (n+1) = a k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single, ite_eq_left (show k < n+1 by omega)]
theorem matching_formula {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (d : Nat) :
    (successes A (covered a b) d : Int) =
      dot (fun j => onto d (A.length-j)) (fun j => (matchings A a b j : Int)) (A.length+1) := by
  unfold successes matchings
  rw [count_eq, by_support hn d (fun P => flag (covered a b P)), total_complements hn]
  simp only [count_eq]
  rw [dot_total (fun j => onto d (A.length-j)) (subsets A)
    (fun M j => flag (M.length = j ∧ matching a b M)) (A.length+1)]
  apply total_congr
  intro M hm
  have hl := length_complement hn hm
  have he : (complement A M).length = A.length - M.length := by omega
  rw [covered_complement ha hb, he, dot_flag _ _ _ (by omega)]
end Coupon.Words
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
theorem geometry :
    G.sum = 164 ∧ H.sum = 164 ∧ G.length = 11 ∧ H.length = 11 ∧
    (G ++ H).all (fun r => r % 2 == 0 && 4 ≤ r) = true := by decide +kernel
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
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem initial :
    List.zipWith sign (matching G) (matching H) =
    List.replicate 4 0 ++ List.replicate 68 1 ++ List.replicate 7 (-1) ++ [1,1,-1,0] := by
  decide +kernel
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) :=
  draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
theorem signs :
    List.zipWith sign (counts G) (counts H) =
    List.replicate 83 0 ++ [-1,1,1,1] ++ List.replicate 10 (-1) ++ [1] := by
  decide +kernel
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem mem_words (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · simp
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) :
    valid l r w = true ↔
      ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by
  induction w generalizing l with
  | nil => cases l <;> cases r <;> simp [valid]
  | cons b w ih =>
    rw [valid, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hw⟩ i hi
      cases i with
      | zero => cases l <;> cases b <;> simp_all
      | succ i =>
        simp only [List.getElem?_cons_succ, List.cons_append]
        exact hw i (Nat.le_of_succ_le_succ hi)
    · intro h
      constructor
      · have h0 := h 0 (Nat.zero_le _)
        cases l <;> cases b <;> simp_all
      · intro i hi
        exact h (i+1) (Nat.succ_le_succ hi)
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) :
    (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by
  rw [List.length_cons] at hi ⊢
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
    rfl
  · rw [show i = w.length by omega, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, Nat.mod_self]
    rfl
theorem cyclic_iff (w : List Bool) :
    cyclic w = true ↔
      ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by
  cases w with
  | nil => simp [cyclic]
  | cons b w =>
    rw [cyclic, valid_iff]
    constructor
    · intro h i hi
      rw [← next_bit b w i hi]
      exact h i (Nat.le_of_lt_succ hi)
    · intro h i hi
      rw [next_bit b w i (Nat.lt_succ_of_le hi)]
      exact h i (Nat.lt_succ_of_le hi)
def count (l r : Bool) (n k : Nat) : Nat :=
  (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat :=
  (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) :=
  (words n).filter fun w => cyclic w && (w.count true == k)
theorem mem_matchings (n k : Nat) (w : List Bool) :
    w ∈ matchings n k ↔ w.length = n ∧ w.count true = k ∧
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[(i+1) % n]? = some true) := by
  simp only [matchings, List.mem_filter, mem_words, Bool.and_eq_true, beq_iff_eq, cyclic_iff]
  constructor
  · rintro ⟨rfl, h, e⟩
    exact ⟨rfl, e, h⟩
  · rintro ⟨rfl, e, h⟩
    exact ⟨rfl, h, e⟩
theorem matchings_nodup (n k : Nat) : (matchings n k).Nodup :=
  (words_nodup n).filter _
theorem coeff_card (n k : Nat) : coeff n k = (matchings n k).length :=
  List.countP_eq_length_filter
theorem count_forced (r : Bool) (n k : Nat) :
    count true r (n+1) k = count false r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_step (r : Bool) (n k : Nat) :
    count false r (n+1) (k+1) = count false r n (k+1) + count true r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_zero_step (r : Bool) (n : Nat) :
    count false r (n+1) 0 = count false r n 0 := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem coeff_step (n k : Nat) :
    coeff (n+1) (k+1) = count false false n (k+1) + count true true n k := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem coeff_zero_step (n : Nat) : coeff (n+1) 0 = count false false n 0 := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem count_right_forced (l : Bool) (n k : Nat) :
    count l true (n+1) k = count l false n k := by
  induction n generalizing l k with
  | zero => cases l <;> cases k <;> simp [count, words, valid]
  | succ n ih =>
    cases l with
    | true => rw [count_forced, count_forced, ih]
    | false =>
      cases k with
      | zero => rw [count_zero_step true, count_zero_step false, ih]
      | succ k => rw [count_step true, count_step false, ih, ih]
def path (n k : Nat) := count false false n k
theorem path_zero (n : Nat) : path n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (count_zero_step false n).trans ih
theorem path_rec (n k : Nat) :
    path (n+2) (k+1) = path (n+1) (k+1) + path n k := by
  unfold path
  rw [count_step, count_forced]
theorem coeff_zero (n : Nat) : coeff n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact (coeff_zero_step n).trans (path_zero n)
theorem coeff_paths (n k : Nat) :
    coeff (n+3) (k+1) = path (n+2) (k+1) + path n k := by
  rw [coeff_step, count_forced, count_right_forced]
  rfl
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
theorem binom_step (n k : Nat) : binom (n+1) (k+1) = binom n (k+1) + binom n k := by
  rfl
theorem binom_large (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih _ (by omega), ih _ (by omega)]
theorem binom_mul (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have hi := ih 0
      rw [binom_step (n+1) 0]
      simp only [show ∀ i, binom i 0 = 1 by intro i; rw [binom], Nat.mul_one] at hi ⊢
      omega
    | succ k =>
      have h₁ := ih (k+1)
      have h₂ := ih k
      rw [binom_step (n+1) (k+1)]
      rw [Nat.mul_add, h₁, Nat.succ_mul (k+1), h₂, Nat.succ_mul (n+1)]
      rw [← Nat.add_assoc, ← Nat.mul_add, ← binom_step]
theorem path_closed (n k : Nat) : path n k = binom (n+1-k) k := by
  match n, k with
  | _, 0 => exact path_zero _
  | 0, k+1 =>
    rw [show 0 + 1 - (k + 1) = 0 by omega]
    simp [path, count, words, binom]
  | 1, 1 => rfl
  | 1, k+2 =>
    rw [show 1 + 1 - (k + 2) = 0 by omega]
    simp [path, count, words, binom]
  | n+2, k+1 =>
    rw [path_rec, path_closed (n+1), path_closed n]
    by_cases h : k ≤ n+1
    · rw [show n+2+1-(k+1) = n+1-k+1 by omega,
          show n+1+1-(k+1) = n+1-k by omega, binom_step (n+1-k)]
    · rw [binom_large _ (k+1) (by omega), binom_large _ k (by omega),
          binom_large _ (k+1) (by omega)]
theorem coeff_binom (n k : Nat) :
    coeff (n+3) (k+1) = binom (n+3-(k+1)) (k+1) + binom (n+1-k) k := by
  rw [coeff_paths, path_closed, path_closed]
theorem coeff_mul (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    (n-k) * coeff n k = n * binom (n-k) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => rw [coeff_zero, Nat.sub_zero, binom]
  | succ k =>
    have h := binom_mul (m+1-k) k
    rw [coeff_binom, show m+3-(k+1) = m+1-k+1 by omega, Nat.mul_add, ← h,
        ← Nat.add_mul, show m+1-k+1+(k+1) = m+3 by omega]
theorem coeff_closed (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    coeff n k = n * binom (n-k) k / (n-k) := by
  rw [← coeff_mul n k hn hk, Nat.mul_div_cancel_left _ (by omega)]
theorem coeff_large (n k : Nat) (hn : 3 ≤ n) (hk : n < 2*k) : coeff n k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => omega
  | succ k =>
    rw [coeff_binom, binom_large _ (k+1) (by omega), binom_large _ k (by omega)]
theorem path_empty (k : Nat) : path 0 (k+1) = 0 := by
  simp [path, count, words]
theorem coeff_one (k : Nat) : coeff 1 (k+1) = 0 := by
  simp [coeff, words, cyclic, valid]
theorem coeff_two (k : Nat) : coeff 2 (k+1) = 2 * path 0 k := by
  rw [coeff_step, count_forced, count_step]
  change path 0 (k+1) + _ + _ = _
  rw [path_empty, Nat.zero_add, Nat.two_mul]
  simp [path, count, words, valid]
theorem coeff_rec (n k : Nat) :
    coeff (n+3) (k+1) = coeff (n+2) (k+1) + coeff (n+1) k := by
  rw [coeff_paths, path_rec]
  match n, k with
  | 0, k =>
    rw [coeff_two]
    cases k with
    | zero => rfl
    | succ k =>
      rw [coeff_one, path_empty]
      have h : path 1 (k+2) = 0 := by simp [path, count, words, valid]
      rw [h]
  | n+1, 0 => rw [coeff_paths, coeff_zero, path_zero, path_zero]
  | 1, k+1 =>
    rw [coeff_paths, coeff_two, path_empty]
    have h : path 1 (k+1) = path 0 k := by
      unfold path
      rw [count_step]
      change path 0 (k+1) + _ = _
      rw [path_empty, Nat.zero_add]
      simp [count, words, valid]
    rw [h]
    simp only [Nat.reduceAdd]
    omega
  | n+2, k+1 =>
    rw [coeff_paths, coeff_paths, path_rec n k]
    rw [show n+2+1 = n+1+2 by omega]
    omega
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
theorem plus_entry (p q : List Nat) (i : Nat) :
    entry (Example.plus p q) i = entry p i + entry q i := by
  induction p generalizing q i with
  | nil => simp [Example.plus, entry]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus, entry]
    | cons y q => cases i with
      | zero => rfl
      | succ i => exact ih q i
theorem ring_zero (n : Nat) : entry (Example.ring (n+1)) 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Example.ring, plus_entry, ih]
    rfl
theorem ring_entry (n k : Nat) : entry (Example.ring (n+1)) k = coeff (n+1) k := by
  match n, k with
  | n, 0 => rw [ring_zero, coeff_zero]
  | 0, k+1 => rw [coeff_one]; rfl
  | 1, 1 => rfl
  | 1, k+2 => rw [coeff_two, path_empty]; rfl
  | n+2, k+1 =>
    rw [Example.ring, plus_entry, coeff_rec, ring_entry (n+1)]
    exact congrArg (_ + ·) (ring_entry n k)
theorem ring_card (n k : Nat) (hn : 0 < n) :
    (Example.ring n)[k]?.getD 0 = (matchings n k).length := by
  cases n with
  | zero => omega
  | succ n => exact (ring_entry n k).trans (coeff_card _ _)
end Coupon.CycleCount
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
theorem mask_length (A S : List Nat) : (mask A S).length = A.length := by
  simp [mask]
theorem mask_index (A S : List Nat) (i : Nat) :
    (mask A S)[i]? = some true ↔ ∃ x, A[i]? = some x ∧ x ∈ S := by
  simp [mask, List.getElem?_map]
theorem mask_size (A S : List Nat) (ha : A.Nodup) (hs : S.Sublist A) :
    (A.map fun x => decide (x ∈ S)).count true = S.length := by
  have h (L : List Nat) :
      (L.map fun x => decide (x ∈ S)).count true = (picked L S).length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;> simp [picked, hx] at * <;> omega
  rw [h A, picked_sublist ha hs]
theorem mask_insert {A : List Nat} {x : Nat} (h : x ∉ A) (S : List Nat) :
    mask (x :: A) (x :: S) = true :: mask A S := by
  have e : mask A (x :: S) = mask A S := by
    apply List.map_congr_left
    intro y hy
    have ne : y ≠ x := by intro eq; exact h (eq ▸ hy)
    simp [ne]
  change (decide (x ∈ x :: S) :: mask A (x :: S)) = _
  simp [e]
theorem mask_skip {A : List Nat} {x : Nat} (h : x ∉ A) {S : List Nat}
    (hs : S ∈ subsets A) : mask (x :: A) S = false :: mask A S := by
  have hn : x ∉ S := fun hx => h (((mem_subsets A S).mp hs).subset hx)
  simp [mask, hn]
theorem masks_enum (A : List Nat) (ha : A.Nodup) :
    (subsets A).map (mask A) = CycleCount.words A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.map_append, List.length_cons, CycleCount.words, ← ih hn]
    congr 1
    · rw [List.map_map]
      exact List.map_congr_left fun _ hs => mask_skip hx hs
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun S _ => mask_insert hx S
theorem count_map {α β : Type} (L : List α) (f : α → β) (p : β → Prop) :
    count L (fun x => p (f x)) = count (L.map f) p := by
  apply Int.ofNat_inj.mp
  rw [count_eq, count_eq]
  simp [total, Function.comp_def]
theorem mask_count (A : List Nat) (ha : A.Nodup) (p : List Bool → Prop) :
    count (subsets A) (fun S => p (A.map fun x => decide (x ∈ S))) =
      count (CycleCount.words A.length) p := by
  rw [← masks_enum A ha, ← count_map]
  rfl
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
theorem ok_length (g : List Nat) (w : List Bool) (h : ok g w) : w.length = g.sum := by
  induction g generalizing w with
  | nil => simp [ok] at h; simp [h]
  | cons n g ih =>
    obtain ⟨hle, _, htail⟩ := h
    have he := ih _ htail
    rw [List.length_drop] at he
    rw [List.sum_cons]
    omega
def block (P Q : List (List Bool)) :=
  P.flatMap (fun u => Q.map (u ++ ·))
theorem block_length (P Q : List (List Bool)) :
    (block P Q).length = P.length * Q.length := by
  unfold block
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [show (fun _ : List Bool => Q.length) = Function.const _ Q.length by rfl,
      List.map_const, List.sum_replicate_nat]
theorem block_nodup (P Q : List (List Bool)) (hp : P.Nodup) (hq : Q.Nodup)
    (n : Nat) (hn : ∀ u ∈ P, u.length = n) : (block P Q).Nodup := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    obtain ⟨hu, hp⟩ := List.nodup_cons.mp hp
    have hu' := hn u List.mem_cons_self
    have hP : ∀ v ∈ P, v.length = n := fun v hv => hn v (List.mem_cons_of_mem _ hv)
    change ((Q.map (u ++ ·)) ++ block P Q).Nodup
    rw [List.nodup_append]
    refine ⟨?_, ih hp hP, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hq.imp fun h e => h (List.append_cancel_left e)
    · intro a ha b hb he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      have e := congrArg (List.take n) he
      rw [← hu', List.take_left, hu', ← hP _ hv, List.take_left] at e
      exact hu (e.symm ▸ hv)
theorem mem_block (n k : Nat) (Q : List (List Bool)) (w : List Bool) :
    w ∈ block (matchings n k) Q ↔
      n ≤ w.length ∧ cyclic (w.take n) = true ∧
      (w.take n).count true = k ∧ w.drop n ∈ Q := by
  have hm (u : List Bool) :
      u ∈ matchings n k ↔ u.length = n ∧ cyclic u = true ∧ u.count true = k := by
    simp [matchings, mem_words]
  constructor
  · intro hw
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨rfl, hc, he⟩ := (hm u).mp hu
    simp [hc, he, hv]
  · rintro ⟨hle, hc, he, hq⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.take n, (hm _).mpr ⟨List.length_take_of_le hle, hc, he⟩, ?_⟩
    exact List.mem_map.mpr ⟨w.drop n, hq, List.take_append_drop _ _⟩
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
theorem mem_split (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j)
    (j k : Nat) (w : List Bool) :
    w ∈ split n R j k ↔
      ok (n::g) w ∧ w.count true = j+k ∧ j ≤ (w.drop n).count true := by
  have hw : (w.take n).count true + (w.drop n).count true = w.count true := by
    rw [← List.count_append, List.take_append_drop]
  induction k generalizing j with
  | zero =>
    rw [split, mem_block, hr, ok]
    grind only
  | succ k ih =>
    rw [split, List.mem_append, mem_block, hr]
    simp only [ih (j+1), ok]
    grind only
theorem split_nodup (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j) (hd : ∀ j, (R j).Nodup)
    (j k : Nat) : (split n R j k).Nodup := by
  have hb (a b : Nat) := block_nodup _ _ (matchings_nodup n a) (hd b) n
    (fun u hu => ((mem_matchings n a u).mp hu).1)
  induction k generalizing j with
  | zero => exact hb 0 j
  | succ k ih =>
    rw [split, List.nodup_append]
    refine ⟨hb _ _, ih _, ?_⟩
    rintro x hx y hy rfl
    have h₁ := ((hr j _).mp ((mem_block _ _ _ _).mp hx).2.2.2).2
    have h₂ := ((mem_split n g R hr _ _ _).mp hy).2.2
    omega
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
theorem mem_masks (g : List Nat) (k : Nat) (w : List Bool) :
    w ∈ masks g k ↔ ok g w ∧ w.count true = k := by
  induction g generalizing k w with
  | nil => cases k <;> cases w <;> simp [masks, ok]
  | cons n g ih => simp [masks, mem_split n g _ ih]
theorem masks_nodup (g : List Nat) (k : Nat) : (masks g k).Nodup := by
  induction g generalizing k with
  | nil => cases k <;> simp [masks]
  | cons n g ih => exact split_nodup n g _ (mem_masks g) ih _ _
theorem scale_entry (p : List Nat) (x k : Nat) :
    entry (p.map (· * x)) k = entry p k * x := by
  unfold entry
  rw [List.getElem?_map]
  cases p[k]? <;> simp
theorem times_zero (p q : List Nat) :
    entry (Example.times p q) 0 = entry p 0 * entry q 0 := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem times_step (p q : List Nat) (k : Nat) :
    entry (Example.times p q) (k+1) =
      entry p (k+1) * entry q 0 + entry (Example.times p q.tail) k := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem drop_zero (q : List Nat) (j : Nat) : entry (q.drop j) 0 = entry q j := by
  simp [entry]
theorem tail_drop (q : List Nat) (j : Nat) : (q.drop j).tail = q.drop (j+1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_tail, List.getElem?_drop, List.getElem?_drop,
      show j+(i+1) = j+1+i by omega]
theorem split_length (n : Nat) (hn : 0 < n)
    (R : Nat → List (List Bool)) (q : List Nat)
    (h : ∀ j, entry q j = (R j).length) (j k : Nat) :
    entry (Example.times (Example.ring n) (q.drop j)) k = (split n R j k).length := by
  have he (i : Nat) : entry (Example.ring n) i = (matchings n i).length := ring_card n i hn
  induction k generalizing j with
  | zero => rw [times_zero, drop_zero, h, he, split, block_length]
  | succ k ih =>
    rw [times_step, tail_drop, drop_zero, he, h, ih, split, List.length_append, block_length]
theorem matching_card (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    entry (Example.matching g) k = (masks g k).length := by
  induction g generalizing k with
  | nil => cases k <;> rfl
  | cons n g ih =>
    have hg' : ∀ m ∈ g, 0 < m := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    exact split_length n (hg n List.mem_cons_self) _ _ (ih hg') 0 k
theorem plus_length (p q : List Nat) :
    (Example.plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Example.plus]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus]
    | cons y q =>
      rw [Example.plus, List.length_cons, ih, List.length_cons, List.length_cons]
      omega
theorem times_length (p q : List Nat) (hp : 0 < p.length) (hq : 0 < q.length) :
    (Example.times p q).length + 1 = p.length + q.length := by
  induction q with
  | nil => simp at hq
  | cons y q ih =>
    rw [Example.times, plus_length, List.length_map, List.length_cons, List.length_cons]
    cases q with
    | nil => simp [Example.times]; omega
    | cons z q => have h := ih (by simp); omega
theorem ring_length (n : Nat) : (Example.ring n).length = n/2 + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [Example.ring, plus_length, List.length_cons, ring_length (n+1), ring_length n]
    omega
theorem matching_length (g : List Nat) (hg : ∀ n ∈ g, n % 2 = 0) :
    (Example.matching g).length = g.sum/2 + 1 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := hg n List.mem_cons_self
    have h := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    have hm := ring_length n
    have ht := times_length (Example.ring n) (Example.matching g) (by omega) (by omega)
    rw [Example.matching, List.sum_cons]
    omega
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
theorem positive (g : List Nat) (hg : admissible g) : ∀ n ∈ g, 0 < n := by
  intro n hn
  have h := (hg n hn).2
  omega
theorem even_sum (g : List Nat) (hg : admissible g) : g.sum % 2 = 0 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := (hg n List.mem_cons_self).1
    have ht := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons]
    omega
theorem half_length (g : List Nat) (hg : admissible g) :
    (Example.matching g).length = g.sum/2 + 1 :=
  matching_length g (fun n hn => (hg n hn).1)
theorem matching_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : entry (Example.matching g) k = 0 := by
  have h := half_length g hg
  unfold entry
  rw [List.getElem?_eq_none (by omega)]
  rfl
theorem masks_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : masks g k = [] := by
  have h := matching_cutoff g hg k hk
  rw [matching_card g (positive _ hg)] at h
  exact List.length_eq_zero_iff.mp h
def supports (g : List Nat) : List Nat :=
  List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
theorem supports_length (g : List Nat) (hg : admissible g) :
    (supports g).length = g.sum + 1 := by
  have he := even_sum g hg
  rw [supports, List.length_append, List.length_replicate, List.length_reverse, half_length g hg]
  omega
theorem supports_entry (g : List Nat) (hg : admissible g) (j : Nat) :
    entry (supports g) j =
      if j ≤ g.sum then entry (Example.matching g) (g.sum-j) else 0 := by
  have he := even_sum g hg
  have hm := half_length g hg
  by_cases hu : j ≤ g.sum
  · rw [ite_eq_left hu]
    by_cases hl : j < g.sum/2
    · rw [matching_cutoff _ hg _ (by omega), entry, supports,
          List.getElem?_append_left (by simp [hl]), List.getElem?_replicate, ite_eq_left hl]
      rfl
    · rw [entry, supports, List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_reverse' (j := g.sum-j) (by omega)]
      rfl
  · have hs := supports_length g hg
    rw [ite_eq_right hu, entry, List.getElem?_eq_none (by omega)]
    rfl
theorem supports_card (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [← matching_card g (positive _ hg)]
  exact supports_entry g hg j
theorem prefix_card (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [List.getElem?_take, ite_eq_left hj, supports_card g hg]
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    rw [List.sum_cons] at hi ⊢
    rw [following]
    by_cases h : i < n
    · rw [ite_eq_left h]
      have hm := Nat.mod_lt (i+1) (show 0 < n by omega)
      omega
    · rw [ite_eq_right h]
      exact Nat.add_lt_add_left (ih (i-n) (by omega)) _
theorem following_tail (n : Nat) (g : List Nat) (i : Nat) :
    following (n::g) (n+i) = n + following g i := by
  rw [following, ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem first_cycle (n : Nat) (g : List Nat) (w : List Bool) (hn : n ≤ w.length) :
    cyclic (w.take n) = true ↔
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[following (n::g) i]? = some true) := by
  rw [cyclic_iff, List.length_take_of_le hn]
  have ht (i : Nat) (hi : i < n) :
      (w.take n)[i]? = w[i]? ∧
      (w.take n)[(i+1)%n]? = w[following (n::g) i]? := by
    rw [List.getElem?_take, ite_eq_left hi, List.getElem?_take,
        ite_eq_left (Nat.mod_lt (i+1) (show 0 < n by omega)), following, ite_eq_left hi]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h i hi
    rw [← (ht i hi).1, ← (ht i hi).2]
    exact h i hi
  · intro h i hi
    rw [(ht i hi).1, (ht i hi).2]
    exact h i hi
theorem ok_iff (g : List Nat) (w : List Bool) (hw : w.length = g.sum) :
    ok g w ↔ ∀ i, i < g.sum → ¬ (w[i]? = some true ∧ w[following g i]? = some true) := by
  induction g generalizing w with
  | nil => simp [ok, List.length_eq_zero_iff.mp (show w.length = 0 from hw)]
  | cons n g ih =>
    rw [List.sum_cons] at hw
    have hn : n ≤ w.length := by omega
    have hd : (w.drop n).length = g.sum := by rw [List.length_drop]; omega
    rw [ok, first_cycle n g w hn, ih _ hd, List.sum_cons]
    simp only [List.getElem?_drop]
    constructor
    · rintro ⟨_, h₁, h₂⟩ i hi
      by_cases h : i < n
      · exact h₁ i h
      · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
        rw [following_tail]
        exact h₂ j (by omega)
    · intro h
      refine ⟨hn, fun i hi => h i (by omega), ?_⟩
      intro i hi
      rw [← following_tail]
      exact h (n+i) (by omega)
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
theorem left_mem (g : List Nat) (v : Fin g.sum) : left g v ∈ List.range g.sum :=
  List.mem_range.mpr v.isLt
theorem right_mem (g : List Nat) (v : Fin g.sum) : right g v ∈ List.range g.sum :=
  List.mem_range.mpr (following_lt g v.val v.isLt)
theorem mask_range (n : Nat) (S : List Nat) (i : Nat) (hi : i < n) :
    (Words.mask (List.range n) S)[i]? = some true ↔ i ∈ S := by
  simp [Words.mask_index, List.getElem?_range hi]
theorem mask_ok (g S : List Nat) :
    ok g (Words.mask (List.range g.sum) S) ↔ Words.matching (left g) (right g) S := by
  rw [ok_iff _ _ (by simp [Words.mask_length])]
  constructor
  · intro h v
    have hv := h v.val v.isLt
    rw [mask_range _ _ _ v.isLt, mask_range _ _ _ (following_lt g _ v.isLt)] at hv
    exact hv
  · intro h i hi
    rw [mask_range _ _ _ hi, mask_range _ _ _ (following_lt g _ hi)]
    exact h ⟨i, hi⟩
theorem masks_count (g : List Nat) (k : Nat) :
    Words.count (words g.sum) (fun w => ok g w ∧ w.count true = k) = (masks g k).length := by
  classical
  unfold Words.count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((words_nodup g.sum).filter _) (masks_nodup g k)).mpr
  intro w
  simp only [List.mem_filter, mem_words, decide_eq_true_eq, mem_masks]
  exact ⟨fun h => h.2, fun h => ⟨ok_length g w h.1, h⟩⟩
theorem subset_masks (g : List Nat) (k : Nat) :
    Words.matchings (List.range g.sum) (left g) (right g) k = (masks g k).length := by
  let A := List.range g.sum
  have ha : A.Nodup := List.nodup_range
  let p := fun w : List Bool => ok g w ∧ w.count true = k
  calc
    _ = Words.count (Words.subsets A) (fun S => p (Words.mask A S)) := by
      unfold Words.matchings Words.count
      apply congrArg List.length
      apply List.filter_congr
      intro S hS
      have hs : S.Sublist A := (Words.mem_subsets A S).mp hS
      have hw : (Words.mask A S).count true = S.length := Words.mask_size A S ha hs
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, p, hw, A, mask_ok, and_comm]
    _ = Words.count (words A.length) p := Words.mask_count A ha p
    _ = _ := by rw [show A.length = g.sum from List.length_range]; exact masks_count g k
theorem matching_entry (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    (Example.matching g)[k]?.getD 0 =
      Words.matchings (List.range g.sum) (left g) (right g) k := by
  rw [subset_masks]
  exact matching_card g hg k
theorem support_feasible (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [supports_card g hg, Words.feasible_matchings List.nodup_range (left_mem g) (right_mem g),
      List.length_range, subset_masks]
theorem prefix_feasible (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [List.getElem?_take, ite_eq_left hj, support_feasible g hg]
noncomputable def successes (g : List Nat) (d : Nat) : Nat :=
  Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
theorem successes_dot (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (onto d) (fun j => ((supports g)[j]?.getD 0 : Int)) (d+1) := by
  simp only [successes, Words.success_dot List.nodup_range, support_feasible g hg]
theorem following_head (n : Nat) (g : List Nat) (i : Nat) (hi : i < n) :
    following (n::g) i = if i+1 = n then 0 else i+1 := by
  rw [following, ite_eq_left hi]
  by_cases h : i+1 = n
  · rw [ite_eq_left h, h, Nat.mod_self]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
theorem following_preimage (g : List Nat) (j : Nat) (hj : j < g.sum) :
    ∃ i, i < g.sum ∧ following g i = j ∧
      ∀ k, k < g.sum → following g k = j → k = i := by
  induction g generalizing j with
  | nil => simp at hj
  | cons n g ih =>
    rw [List.sum_cons] at hj ⊢
    by_cases h : j < n
    · let i := if j = 0 then n-1 else j-1
      have hi : i < n := by unfold i; split <;> omega
      refine ⟨i, by omega, ?_, ?_⟩
      · rw [following_head _ _ _ hi]
        unfold i
        split <;> split <;> omega
      · intro k hk he
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at he
          unfold i
          split at he <;> split <;> omega
        · rw [following, ite_eq_right hl] at he
          omega
    · obtain ⟨i, hi, he, hu⟩ := ih (j-n) (by omega)
      refine ⟨n+i, by omega, ?_, ?_⟩
      · rw [following_tail, he]
        omega
      · intro k hk hk'
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at hk'
          split at hk' <;> omega
        · rw [following, ite_eq_right hl] at hk'
          have hki := hu (k-n) (by omega) (by omega)
          omega
theorem following_distinct (g : List Nat) (hg : admissible g) (i : Nat) (hi : i < g.sum) :
    following g i ≠ i ∧ following g (following g i) ≠ i := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have hn := (hg n List.mem_cons_self).2
    have ht : admissible g := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · have hh : following (n::g) i < n := by
        rw [following_head _ _ _ h]
        split <;> omega
      rw [following_head _ _ _ hh, following_head _ _ _ h]
      split <;> split <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
      obtain ⟨h₁, h₂⟩ := ih ht j (by omega)
      rw [following_tail, following_tail]
      omega
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop :=
  left g v = x ∨ right g v = x
theorem two_labels (g : List Nat) (hg : admissible g) (v : Fin g.sum) :
    left g v ≠ right g v := Ne.symm (following_distinct g hg _ v.isLt).1
theorem two_vertices (g : List Nat) (hg : admissible g) (x : Nat) (hx : x < g.sum) :
    ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v := by
  obtain ⟨i, hi, he, hu⟩ := following_preimage _ _ hx
  refine ⟨⟨x, hx⟩, ⟨i, hi⟩, ?_, ?_⟩
  · intro h
    exact (following_distinct g hg i hi).1 (he.trans (congrArg Fin.val h))
  · intro w
    constructor
    · rintro (h|h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (hu _ w.isLt h))
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr he
theorem distinct_packets (g : List Nat) (hg : admissible g) (x y : Nat)
    (hx : x < g.sum) (hy : y < g.sum) (h : ∀ v, incident g x v ↔ incident g y v) :
    x = y := by
  apply Classical.byContradiction
  intro hne
  have hxy : following g x = y :=
    ((h ⟨x, hx⟩).mp (Or.inl rfl)).resolve_left hne
  have hyx : following g y = x :=
    ((h ⟨y, hy⟩).mpr (Or.inl rfl)).resolve_left (Ne.symm hne)
  exact (following_distinct g hg x hx).2 (by rw [hxy, hyx])
end Coupon.Unions
namespace Coupon.Example120
open Unions
def ontoCount : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * (ontoCount d (k+1) + ontoCount d k)
theorem ontoCount_eq (d k : Nat) : (ontoCount d k : Int) = onto d k := by
  induction d generalizing k with
  | zero => cases k <;> simp [ontoCount, onto]
  | succ d ih =>
    cases k <;> simp [ontoCount, onto, advance, ih]
def weighted (p : List Nat) (n d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => weighted p n d j + ontoCount d (n-j) * p[j]?.getD 0
theorem weighted_eq (p : List Nat) (n d k : Nat) :
    (weighted p n d k : Int) =
      dot (fun j => onto d (n-j)) (fun j => (p[j]?.getD 0 : Int)) k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [weighted, dot, Int.natCast_add, Int.natCast_mul, ih, ontoCount_eq]
def count (g : List Nat) (d : Nat) : Nat :=
  weighted (Example.matching g) g.sum d (g.sum+1)
theorem successes_eq (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (d : Nat) :
    successes g d = count g d := by
  apply Int.ofNat_inj.mp
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range, count, weighted_eq]
  simp only [matching_entry g hg]
def G : List Nat := List.replicate 3 3 ++ List.replicate 26 4 ++ [7]
def H : List Nat := [120]
theorem geometry :
    G.sum = 120 ∧ H.sum = 120 ∧ (∀ n ∈ G, 3 ≤ n) ∧ (∀ n ∈ H, 3 ≤ n) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro n hn
    simp [G] at hn
    omega
  · simp [H]
theorem sample_space (d : Nat) :
    List.range G.sum = List.range 120 ∧ List.range H.sum = List.range 120 ∧
    (Words.words (List.range 120) d).Nodup ∧
    (Words.words (List.range 120) d).length = 120^d ∧ 0 < 120^d := by
  rw [geometry.1, geometry.2.1, Words.length_words, List.length_range]
  exact ⟨rfl, rfl, Words.nodup_words List.nodup_range _, rfl, Nat.pow_pos (by decide)⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def g218 : Nat :=
  93149358045564965802114864010713963393299164155086986235657257052951551029425624813663193542839823129764207007847405124628468206297678779828358072864435730894894761977199386830367938450105288069952089867390549348526578802715349572045542782110300751007341099256962092692593878387855274769931701884915794186987714148135139181395491987164767505580548337848069802620081905482326790340240175603242365901113751802470986257862353035159121428480000000000000000
def h218 : Nat :=
  92877196859968395680644527191965664106333609798469222599753525186290417828825286930260478530068254985452845399466455442690471098829563556110809227408191644153340008727477147561939035191656180994978715447643038512720359753662464350368484512578446572316306644875159244809375501266483153449627967491462304180153539038334752975072030613443958242229154802631986962727100784622285091910223563904158396774445212028472338353152227262161380966400000000000000000
def g314 : Nat :=
  40376093216653537441784886038763501577205027353852910148593227343107944231451532320931658434419344014097388652903030199882087004218974911814654391102612456853848142535231174190050979947432941954537144006762931556037777498426857882466865264237574398584118058629898171914450993135939022062318008708733609404134535223268424384472501686500669347213019083921551070055614705136648255618141219426520368671702871041319584839297230220797724409963523345877613618140259654373888654833612145960576353249473501363256472965286617120433534295029619803255797972866678741897788339672263102539007245748344022792744367002723215754442150296071947715765862400000000000000000
def h314 : Nat :=
  40392662821663075766829579120837194991022234556740618682915474837041033517521578450721561355377512121321702067060414361159732514609393997407430478702149702618152079539030086561612303914057480875276579066800338832023753944445196854216875782320513714954255156129442970755050401586710137494072513842750034632167234075390206418436075754954403058219543180464936758952530770651768247685279691099349527600779871666911912853339812475964025621376470065068518258699652772751326830258347638722616864693298815572864226040303962791585023893039389003367179238960023124907309599881776617869763683405433160189508706801588178677109308850038444728076206080000000000000000
theorem counts_218 : successes G 218 = g218 ∧ successes H 218 = h218 := by
  rw [successes_eq G (fun n hn => Nat.lt_of_lt_of_le (by decide) (geometry.2.2.1 n hn)),
      successes_eq H (fun n hn => Nat.lt_of_lt_of_le (by decide) (geometry.2.2.2 n hn))]
  decide +kernel
theorem counts_314 : successes G 314 = g314 ∧ successes H 314 = h314 := by
  rw [successes_eq G (fun n hn => Nat.lt_of_lt_of_le (by decide) (geometry.2.2.1 n hn)),
      successes_eq H (fun n hn => Nat.lt_of_lt_of_le (by decide) (geometry.2.2.2 n hn))]
  decide +kernel
def rounded (num : Int) (den : Nat) (q : Int) : Prop :=
  0 < den ∧
  (2*q-1)*(den : Int) < 20000000*num ∧ 20000000*num < (2*q+1)*(den : Int)
theorem unique_rounding {num : Int} {den : Nat} {a b : Int}
    (ha : rounded num den a) (hb : rounded num den b) : a = b := by
  have cmp {x y : Int} (hx : rounded num den x) (hy : rounded num den y) : y ≤ x := by
    have h := Int.lt_trans hy.2.1 hx.2.2
    apply Int.le_of_not_gt
    intro hxy
    exact (Int.not_le.mpr h) (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  exact Int.le_antisymm (cmp hb ha) (cmp ha hb)
def space (g : List Nat) (d : Nat) := (Words.words (List.range g.sum) d).length
theorem common_space (d : Nat) : space G d = 120^d ∧ space H d = 120^d := by
  unfold space
  rw [(sample_space d).1, (sample_space d).2.1, (sample_space d).2.2.2.1]
  exact ⟨rfl, rfl⟩
theorem display_218 :
    rounded (successes G 218) (space G 218) 510115 ∧
    rounded (successes H 218) (space H 218) 508625 ∧
    rounded ((successes G 218 : Int) - successes H 218) (space G 218) 1490 ∧
    successes H 218 * space G 218 < successes G 218 * space H 218 := by
  rw [counts_218.1, counts_218.2, (common_space 218).1, (common_space 218).2]
  unfold rounded
  decide +kernel
theorem display_314 :
    rounded (successes G 314) (space G 314) 5536216 ∧
    rounded (successes H 314) (space H 314) 5538488 ∧
    rounded ((successes G 314 : Int) - successes H 314) (space G 314) (-2272) ∧
    successes G 314 * space H 314 < successes H 314 * space G 314 := by
  rw [counts_314.1, counts_314.2, (common_space 314).1, (common_space 314).2]
  unfold rounded
  decide +kernel
end Coupon.Example120
namespace Coupon.CensusGap
open Unions CycleCount
abbrev Vector := Nat → Nat
def coeffs (n : Nat) (g : List Nat) (i : Nat) :=
  if n-i > n/2 then 0 else if i ≤ n then (Example.matching g)[n-i]?.getD 0 else 0
def tick (u : Vector) : Vector
  | 0 => u 1
  | j+1 => (j+1)*u (j+1) + (j+2)*u (j+2)
def load : Nat → Vector → Vector
  | 0, u => u
  | d+1, u => load d (tick u)
def tight (n B K : Nat) (u v : Vector) :=
  (List.range (n+1)).all (fun i =>
    decide (K*u i < B*binom n i) || decide (K*u i < K*v i + B*binom n i))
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
def rivals (a b u : List Nat) (vs : List (List Nat)) :=
  if u = a then vs.filter (fun v => v != b) else vs
def against (n B K : Nat) (a b u : List Nat) (vs : List (List Nat)) : Bool :=
  let rs := rivals a b u vs
  rs.isEmpty || probe n K true n B (coeffs n u) (floorRow n rs)
def sweep (n B K : Nat) (a b : List Nat) : List (List Nat) → Bool
  | [] => true
  | u::us => against n B K a b u us && sweep n B K a b us
def test (n r B K : Nat) (a b : List Nat) (d e : Nat) : Bool :=
  decide (K*load d (coeffs n a) 0 = K*load d (coeffs n b) 0 + B*n^d) &&
  decide (K*load e (coeffs n b) 0 > K*load e (coeffs n a) 0 + B*n^e) &&
  probe n K false n B (coeffs n a) (coeffs n b) &&
  sweep n B K a b (parts n n r)
theorem tick_eq (u : Vector) (j : Nat) : tick u j = j*u j + (j+1)*u (j+1) := by
  cases j <;> simp [tick]
theorem load_eq (u : Vector) (d j : Nat) :
    (load d u j : Int) = row (fun i => (u i : Int)) d j := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [load, ih, shift]
    have h : (fun i => (tick u i : Int)) = step (fun i => (u i : Int)) := by
      funext i
      simp [tick_eq, step]
    rw [h]
theorem words_eq {n : Nat} {g : List Nat} (h : admissible g) (e : g.sum = n) (d : Nat) :
    successes g d = load d (coeffs n g) 0 := by
  subst n
  apply Int.ofNat_inj.mp
  rw [successes_dot g h, load_eq]
  conv => lhs; rw [← fibres]
  unfold output
  have he : (fun j => (((supports g)[j]?.getD 0 : Nat) : Int)) =
      (fun j => (coeffs g.sum g j : Int)) := by
    funext i
    rw [supports_card g h, coeffs, ← matching_card g (positive g h)]
    by_cases e : g.sum-i > g.sum/2
    · rw [ite_eq_left e, matching_cutoff g h _ e]
      simp
    · rw [ite_eq_right e]
      rfl
  rw [he]
theorem binom_tick (n i : Nat) :
    i*binom n i + (i+1)*binom n (i+1) = n*binom n i := by
  cases n with
  | zero =>
    cases i <;> simp [binom]
  | succ n =>
    rw [binom_mul n i]
    cases i with
    | zero => simp [binom]
    | succ i =>
      rw [binom_mul n i, binom_step n i, Nat.mul_add, Nat.add_comm]
def ZeroAfter (n : Nat) (u : Vector) := ∀ i, n < i → u i = 0
theorem zero_coeffs (n : Nat) (g : List Nat) : ZeroAfter n (coeffs n g) := by
  intro i hi
  simp [coeffs, show ¬ i ≤ n by omega]
theorem zero_tick {n : Nat} {u : Vector} (h : ZeroAfter n u) : ZeroAfter n (tick u) := by
  intro i hi
  simp [tick_eq, h i hi, h (i+1) (by omega)]
theorem tight_iff (n B K : Nat) (u v : Vector) :
    tight n B K u v = true ↔ ∀ i, i ≤ n → K*u i < K*v i + B*binom n i := by
  simp only [tight, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h i hi
    have := h i hi
    omega
  · exact fun h i hi => Or.inr (h i hi)
theorem tight_tick {n B K : Nat} {u v : Vector} (hn : 0 < n)
    (hu : ZeroAfter n u) (hv : ZeroAfter n v) (h : tight n B K u v = true) :
    tight n (B*n) K (tick u) (tick v) = true := by
  rw [tight_iff] at h ⊢
  intro i hi
  have hsum : i*(K*u i)+(i+1)*(K*u (i+1)) <
      i*(K*v i + B*binom n i)+(i+1)*(K*v (i+1) + B*binom n (i+1)) := by
    by_cases e : i = n
    · subst i
      apply Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h n hi) hn)
      simp [hu _ (by omega : n < n+1), hv _ (by omega : n < n+1)]
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (h i hi)))
        (Nat.mul_lt_mul_of_pos_left (h (i+1) (by omega)) (by omega))
  have aux := congrArg (B * ·) (binom_tick n i)
  rw [tick_eq, tick_eq]
  grind only
theorem tight_all {n B K : Nat} {u v : Vector} (hn : 0 < n)
    (hu : ZeroAfter n u) (hv : ZeroAfter n v) (h : tight n B K u v = true) (d : Nat) :
    K*load d u 0 < K*load d v 0 + B*n^d := by
  induction d generalizing B u v with
  | zero =>
    simpa [load, binom] using (tight_iff _ _ _ _ _).mp h 0 (Nat.zero_le _)
  | succ d ih =>
    rw [load, load, Nat.pow_succ', ← Nat.mul_assoc]
    exact ih (zero_tick hu) (zero_tick hv) (tight_tick hn hu hv h)
def compareAt (strict : Bool) (x y : Nat) := if strict then x < y else x ≤ y
theorem probe_all {n B K k : Nat} {u v : Vector} {strict : Bool} (hn : 0 < n)
    (hu : ZeroAfter n u) (hv : ZeroAfter n v)
    (h : probe n K strict k B u v = true) (d : Nat) :
    compareAt strict (K*load d u 0) (K*load d v 0 + B*n^d) := by
  induction k generalizing B u v d with
  | zero =>
    rw [probe] at h
    have he := tight_all hn hu hv h d
    exact by unfold compareAt; split <;> omega
  | succ k ih =>
    rw [probe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h|⟨h₀,h⟩
    · have he := tight_all hn hu hv h d
      exact by unfold compareAt; split <;> omega
    cases d with
    | zero => cases strict <;> simpa [load, compareAt] using h₀
    | succ d =>
      rw [load, load, Nat.pow_succ', ← Nat.mul_assoc]
      exact ih (zero_tick hu) (zero_tick hv) h d
def TypeAt (n r : Nat) (g : List Nat) :=
  g.sum = n ∧ g.Pairwise (· ≤ ·) ∧ ∀ i ∈ g, r ≤ i ∧ i%2 = 0
theorem valid {n r : Nat} {g : List Nat} (hr : 4 ≤ r) (h : TypeAt n r g) :
    admissible g :=
  fun i hi => ⟨(h.2.2 i hi).2, Nat.le_trans hr (h.2.2 i hi).1⟩
theorem complete {n r k : Nat} {g : List Nat} (hr : 4 ≤ r) (he : r%2 = 0)
    (h : TypeAt n r g) (hk : n ≤ r+k-1) : g ∈ parts k n r := by
  induction k generalizing n r g with
  | zero =>
    rcases h with ⟨e,_,v⟩
    cases g with
    | nil => simp [parts, ← e]
    | cons x xs =>
      have := (v x List.mem_cons_self).1
      rw [List.sum_cons] at e
      omega
  | succ k ih =>
    cases g with
    | nil =>
      have hn : n = 0 := h.1.symm
      simp [parts, hn]
    | cons x xs =>
      have hx := h.2.2 x List.mem_cons_self
      have hn := h.1
      rw [List.sum_cons] at hn
      rw [parts, ite_eq_right (by omega : n ≠ 0), ite_eq_left (by omega : r ≤ n),
          List.mem_append]
      by_cases eq : x = r
      · subst x
        right
        apply List.mem_map.mpr
        refine ⟨xs, ih hr he ⟨by omega, (List.pairwise_cons.mp h.2.1).2, ?_⟩ (by omega), rfl⟩
        exact fun i hi => h.2.2 i (List.mem_cons_of_mem _ hi)
      · left
        refine ih (by omega) (by omega) ⟨h.1, h.2.1, ?_⟩ (by omega)
        intro i hi
        have hxi : x ≤ i := by
          rcases List.mem_cons.mp hi with e|e
          · omega
          exact (List.pairwise_cons.mp h.2.1).1 i e
        exact ⟨by omega, (h.2.2 i hi).2⟩
theorem floor_le {g : List Nat} {gs : List (List Nat)} (h : g ∈ gs) (n i : Nat) :
    floorRow n gs i ≤ coeffs n g i := by
  induction gs with
  | nil => simp at h
  | cons a gs ih =>
    cases gs with
    | nil =>
      have e := List.mem_singleton.mp h
      rw [e, floorRow]
      exact Nat.le_refl _
    | cons b gs =>
      rw [floorRow]
      rcases List.mem_cons.mp h with rfl|hm
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hm)
def smaller (n B K : Nat) (u v : List Nat) :=
  ∀ d, K*load d (coeffs n u) 0 < K*load d (coeffs n v) 0 + B*n^d
theorem load_mono {u v : Vector} (h : ∀ i, u i ≤ v i) (d i : Nat) :
    load d u i ≤ load d v i := by
  induction d generalizing u v with
  | zero => exact h i
  | succ d ih =>
    rw [load, load]
    apply ih
    intro j
    rw [tick_eq, tick_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (Nat.mul_le_mul_left _ (h _))
theorem against_sound {n B K : Nat} {a b u v : List Nat} {vs : List (List Nat)}
    (hn : 0 < n) (hm : v ∈ vs) (h : against n B K a b u vs = true) :
    (u = a ∧ v = b) ∨ smaller n B K u v := by
  by_cases eq : u = a ∧ v = b
  · exact Or.inl eq
  right
  have hm' : v ∈ rivals a b u vs := by
    unfold rivals
    split
    · rename_i e
      exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr (fun hv => eq ⟨e,hv⟩)⟩
    · exact hm
  have hz : ZeroAfter n (floorRow n (rivals a b u vs)) := by
    intro i hi
    have le := floor_le hm' n i
    rw [zero_coeffs n v i hi] at le
    exact Nat.eq_zero_of_le_zero le
  simp only [against, Bool.or_eq_true] at h
  rcases h with h|h
  · have he := List.isEmpty_iff.mp h
    rw [he] at hm'
    contradiction
  intro d
  have hl : K*load d (coeffs n u) 0 < K*load d (floorRow n (rivals a b u vs)) 0 + B*n^d :=
    probe_all hn (zero_coeffs n u) hz h d
  exact Nat.lt_of_lt_of_le hl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (load_mono (floor_le hm' n) d 0)) _)
theorem sweep_sound {n B K : Nat} {a b u v : List Nat} {gs : List (List Nat)}
    (hn : 0 < n) (hB : 0 < B) (hu : u ∈ gs) (hv : v ∈ gs)
    (h : sweep n B K a b gs = true) :
    (u = a ∧ v = b) ∨ (v = a ∧ u = b) ∨ smaller n B K u v ∨ smaller n B K v u := by
  induction gs with
  | nil => simp at hu
  | cons w gs ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with eu|mu <;> rcases List.mem_cons.mp hv with ev|mv
    · subst u v
      exact Or.inr (.inr (.inl fun d => Nat.lt_add_of_pos_right (Nat.mul_pos hB (Nat.pow_pos hn))))
    · subst w
      rcases against_sound hn mv h.1 with e|s
      · exact Or.inl e
      · exact Or.inr (.inr (.inl s))
    · subst w
      rcases against_sound hn mu h.1 with e|s
      · exact Or.inr (.inl e)
      · exact Or.inr (.inr (.inr s))
    · exact ih mu mv h.2
def reaches (n B K : Nat) (u v : List Nat) : Prop :=
  ∃ d, K*successes v d + B*n^d ≤ K*successes u d
def optimum (n r B K : Nat) (a b : List Nat) (d e : Nat) : Prop :=
  0 < n ∧ 0 < B ∧ 0 < K ∧ TypeAt n r a ∧ TypeAt n r b ∧
  K*successes a d = K*successes b d + B*n^d ∧
  (∀ t, K*successes a t ≤ K*successes b t + B*n^t) ∧
  K*successes b e > K*successes a e + B*n^e ∧
  ∀ u v, TypeAt n r u → TypeAt n r v →
    (reaches n B K u v ∧ reaches n B K v u ↔ (u = a ∧ v = b) ∨ (v = a ∧ u = b))
theorem not_reached {n r B K : Nat} {u v : List Nat}
    (hr : 4 ≤ r) (hu : TypeAt n r u) (hv : TypeAt n r v) (h : smaller n B K u v) :
    ¬ reaches n B K u v := by
  rintro ⟨d,hd⟩
  rw [words_eq (valid hr hu) hu.1, words_eq (valid hr hv) hv.1] at hd
  exact Nat.not_le_of_lt (h d) hd
theorem certify {n r B K d e : Nat} {a b : List Nat}
    (hn : 0 < n) (hr : 4 ≤ r) (he : r%2 = 0) (hB : 0 < B) (hK : 0 < K)
    (ha : TypeAt n r a) (hb : TypeAt n r b)
    (h : test n r B K a b d e = true) : optimum n r B K a b d e := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,he'⟩,hp⟩,hs⟩ := h
  have wa := words_eq (valid hr ha) ha.1
  have wb := words_eq (valid hr hb) hb.1
  rw [← wa, ← wb] at hd he'
  refine ⟨hn, hB, hK, ha, hb, hd, ?_, he', ?_⟩
  · intro t
    rw [wa, wb]
    exact probe_all hn (zero_coeffs n a) (zero_coeffs n b) hp t
  · intro u v hu hv
    constructor
    · rintro ⟨uv,vu⟩
      rcases sweep_sound hn hB (complete hr he hu (by omega : n ≤ r+n-1))
          (complete hr he hv (by omega : n ≤ r+n-1)) hs with eq|eq|ub|vb
      · exact Or.inl eq
      · exact Or.inr eq
      · exact False.elim (not_reached hr hu hv ub uv)
      · exact False.elim (not_reached hr hv hu vb vu)
    · have ab : reaches n B K a b := ⟨d, Nat.le_of_eq hd.symm⟩
      have ba : reaches n B K b a := ⟨e, Nat.le_of_lt he'⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨ab,ba⟩
      · exact ⟨ba,ab⟩
end Coupon.CensusGap
namespace Coupon.CensusGap
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem case18_4 :
    optimum 18 4 875 43046721 [6,6,6] [4,14] 10 12 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case20_4 :
    optimum 20 4 6237 1600000000 [6,6,8] [4,16] 11 13 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case22_4 :
    optimum 22 4 53255475 12553713506884 [4,6,6,6] [4,4,14] 13 15 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case24_4 :
    optimum 24 4 49228904725 6086724572676096 [6,6,6,6] [4,20] 16 18 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case26_4 :
    optimum 26 4 6074058375 3937376385699289 [6,6,6,8] [4,22] 16 19 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case28_4 :
    optimum 28 4 4663411190348625 1951446190677196537856 [4,6,6,6,6] [4,4,20] 19 21 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case30_4 :
    optimum 30 4 22322718444297271 5254726684570312500000 [6,6,6,6,6] [4,26] 22 25 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case32_4 :
    optimum 32 4 165398613538674714573375 158456325028528675187087900672 [6,6,6,6,8] [4,28] 23 25 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case34_4 :
    optimum 34 4 1132945195692448361543945625 738640308780595504504264958855296 [4,6,6,6,6,6] [4,4,26] 26 29 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case36_8 :
    optimum 36 8 29517167054375 139898339823276578045952 [12,12,12] [10,26] 21 35 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
end Coupon.CensusGap
namespace Coupon.CensusGap
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem case36_4 :
    optimum 36 4 348002283166951340648060965625 131556197504030608828636002678472704 [6,6,6,6,6,6] [4,32] 29 33 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case38_4 :
    optimum 38 4 489247874532469165358252710828125 653733564339966482566763844519877264384 [6,6,6,6,6,8] [4,34] 29 33 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
theorem case40_4 :
    optimum 40 4 3220133862304625061616708671771058071 2814749767106560000000000000000000000000000 [4,6,6,6,6,6,6] [4,4,32] 33 36 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · decide +kernel
end Coupon.CensusGap
namespace Coupon.CensusGap
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def A42 : List Nat := [6,6,6,6,6,6,6]
def B42 : List Nat := [4,38]
def num42 := 290349331420361431684449810060719753125
def den42 := 160982210602192570997911967406525055433957376
theorem rows42 :
    sweep 42 num42 den42 A42 B42 (parts 42 42 4) = true := by decide +kernel
theorem peak42 :
    probe 42 den42 false 42 num42 (coeffs 42 A42) (coeffs 42 B42) = true := by
  decide +kernel
theorem case42_4 :
    optimum 42 4 290349331420361431684449810060719753125 160982210602192570997911967406525055433957376 [6,6,6,6,6,6,6] [4,38] 36 41 := by
  apply certify (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [TypeAt, List.pairwise_cons]
  · simp [TypeAt, List.pairwise_cons]
  · simp only [test, Bool.and_eq_true]
    exact ⟨⟨⟨by decide +kernel, by decide +kernel⟩, peak42⟩, rows42⟩
end Coupon.CensusGap
namespace Coupon.CensusGap
open Unions
theorem restriction {α : Type} (L : List α) (p q : α → Prop) :
    Words.count L p ≤ Words.count L (fun x => q x ∧ p x) + Words.count L (fun x => ¬ q x) := by
  classical
  induction L with
  | nil => simp [Words.count]
  | cons x L ih =>
    by_cases hp : p x <;> by_cases hq : q x <;> simp [Words.count, hp, hq] at ih ⊢ <;> omega
theorem union_bound {α β : Type} (L : List α) (S : List β) (p : β → α → Prop) (m : Nat)
    (h : ∀ s, Words.count L (fun x => ¬ p s x) ≤ m) :
    L.length ≤ Words.count L (fun x => ∀ s ∈ S, p s x) + S.length*m := by
  induction S with
  | nil =>
    have hf : L.filter (fun _ => true) = L := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [Words.count, hf]
  | cons s S ih =>
    have h₁ := restriction L (fun x => ∀ i ∈ S, p i x) (p s)
    have h₂ := h s
    simp only [List.forall_mem_cons, List.length_cons, Nat.succ_mul]
    omega
theorem avoid_pair {A : List Nat} (ha : A.Nodup) {x y : Nat}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (d : Nat) :
    Words.count (Words.words A d) (fun w => ¬ (x ∈ w ∨ y ∈ w)) = (A.length-2)^d := by
  classical
  let S := Words.picked A [x,y]
  have hs : S.Nodup := ha.sublist List.filter_sublist
  have hp : S.Perm [x,y] := by
    apply (List.perm_ext_iff_of_nodup hs (by simp [hne])).mpr
    intro z
    simp [S, Words.picked]
    grind
  let U := Words.complement A S
  have hu : U.Nodup := ha.sublist List.filter_sublist
  have hl : U.length = A.length-2 := by
    have h : U.length + S.length = A.length := Words.length_complement ha (Words.picked_mem A _)
    rw [hp.length_eq] at h
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hm (z : Nat) : z ∈ U ↔ z ∈ A ∧ z ≠ x ∧ z ≠ y := by
    simp [U, Words.mem_complement, hp.mem_iff]
  rw [← hl, ← Words.length_words]
  unfold Words.count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((Words.nodup_words ha d).filter _) (Words.nodup_words hu d)).mpr
  intro w
  simp only [List.mem_filter, Words.mem_words, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hw,sub⟩,hp⟩
    refine ⟨hw, fun z hz => (hm z).mpr ⟨sub hz, ?_, ?_⟩⟩
    · rintro rfl
      exact hp (.inl hz)
    · rintro rfl
      exact hp (.inr hz)
  · rintro ⟨hw,sub⟩
    refine ⟨⟨hw, fun z hz => ((hm z).mp (sub hz)).1⟩, ?_⟩
    rintro (hx|hy)
    · exact ((hm x).mp (sub hx)).2.1 rfl
    · exact ((hm y).mp (sub hy)).2.2 rfl
theorem cover_lower {g : List Nat} (hg : admissible g) (d : Nat) :
    g.sum^d ≤ successes g d + g.sum*(g.sum-2)^d := by
  have h := union_bound (Words.words (List.range g.sum) d) (List.finRange g.sum)
    (fun v w => left g v ∈ w ∨ right g v ∈ w) ((g.sum-2)^d) (by
      intro v
      rw [avoid_pair List.nodup_range (left_mem g v) (right_mem g v) (two_labels g hg v),
          List.length_range]
      exact Nat.le_refl _)
  simpa [List.mem_finRange, Words.length_words, successes, Words.successes, Words.covered, Words.seen] using h
theorem cover_upper (g : List Nat) (d : Nat) : successes g d ≤ g.sum^d := by
  unfold successes Words.successes Words.count
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [Words.length_words, List.length_range]; exact Nat.le_refl _)
theorem late_gap {g h : List Nat} {n B K D d : Nat} (hg : g.sum = n) (hh : h.sum = n)
    (ha : admissible h) (hn : 0 < n) (hD : K*(n*(n-2)^D) < B*n^D) (hd : D ≤ d) :
    K*successes g d < K*successes h d + B*n^d := by
  have tail : K*(n*(n-2)^d) < B*n^d := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hd
    have h₁ := Nat.mul_lt_mul_of_pos_right hD (show 0 < n^i from Nat.pow_pos hn)
    have h₂ := Nat.mul_le_mul_left (K*(n*(n-2)^D))
      (Nat.pow_le_pow_left (show n-2 ≤ n by omega) i)
    rw [Nat.pow_add, Nat.pow_add]
    simpa only [Nat.mul_assoc] using Nat.lt_of_le_of_lt h₂ h₁
  have l := cover_lower ha d
  have u := cover_upper g d
  rw [hh] at l
  rw [hg] at u
  have z := Nat.mul_le_mul_left K (Nat.le_trans u l)
  rw [Nat.mul_add] at z
  omega
end Coupon.CensusGap
