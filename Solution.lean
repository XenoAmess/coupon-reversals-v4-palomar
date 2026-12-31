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
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) :
    cycle y r = u^r + v^r := by
  induction r using Nat.strongRecOn with
  | ind r hyp =>
    match r with
    | 0 => simp only [cycle, Semiring.pow_zero]; grind only
    | 1 => simp only [cycle, Semiring.pow_one]; exact a.symm
    | n+2 =>
      rw [cycle, hyp n (by omega), hyp (n+1) (by omega)]
      have hu : u*u = y*(u+1) := by grind only
      have hv : v*v = y*(v+1) := by grind only
      simp only [Semiring.pow_succ]
      grind only
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by
  have key : u^(j+j)*v^(j+j) = y^(j+j) := by
    rw [← CommSemiring.mul_pow, b]
    have neg : (-y)^j * (-y)^j = y^j * y^j := by
      rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, show -y * -y = y*y by grind only]
    rw [Semiring.pow_add, Semiring.pow_add, neg]
  rw [trace y u v a b r, Semiring.pow_add u r, Semiring.pow_add v r, ← key]
  grind only
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by
  rw [← CommSemiring.mul_pow, b, Semiring.pow_add, Semiring.pow_add,
      ← CommSemiring.mul_pow, ← CommSemiring.mul_pow, show -y * -y = y*y by grind only]
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
theorem sum_append (w : Nat × Nat → R) (ps qs : List (Nat × Nat)) :
    termSum w (ps ++ qs) = termSum w ps + termSum w qs := by
  induction ps with
  | nil => simp only [List.nil_append, termSum]; grind only
  | cons p ps ih => rw [List.cons_append, termSum, termSum, ih]; grind only
theorem term_map (w : Nat × Nat → R) (f : Nat × Nat → Nat × Nat)
    (s : R) (h : ∀ p, w (f p) = s*w p) (ps : List (Nat × Nat)) :
    termSum w (ps.map f) = s * termSum w ps := by
  induction ps with
  | nil => simp only [List.map_nil, termSum]; grind only
  | cons p ps ih => rw [List.map_cons, termSum, h, ih, termSum]; grind only
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
theorem expand (y u v : R) (a : u+v = y) (b : u*v = -y) (rs : List Nat) :
    coverProduct y rs = termSum (fun (i,j) => u^i * v^j) (pairs rs) := by
  induction rs with
  | nil => simp only [coverProduct, pairs, termSum, Semiring.pow_zero]; grind only
  | cons r rs ih =>
    rw [coverProduct, trace y u v a b r, ih, pairs, sum_append]
    rw [term_map _ _ (u^r) (by intro p; cases p; simp only [Semiring.pow_add]; grind only)]
    rw [term_map _ _ (v^r) (by intro p; cases p; simp only [Semiring.pow_add]; grind only)]
    grind only
end Coupon
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) :=
  heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
theorem mem_words (A : List α) (s : Nat) (w : List α) :
    w ∈ words A s ↔ w.length = s ∧ w ⊆ A := by
  induction s generalizing w with
  | zero => cases w <;> simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words, block]
    | cons x w =>
      simp [words, block, ih, List.cons_subset]
      grind
theorem block_nodup {P : List α} {W : List (List α)}
    (hp : P.Nodup) (hw : W.Nodup) : (block P W).Nodup := by
  induction P with
  | nil => simp [block]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hp
    change (W.map (List.cons x) ++ block xs W).Nodup
    refine List.nodup_append.mpr ⟨?_, ih hxs, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact hw.imp (by simp)
    · intro a ha b hb he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, t⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp t
      cases he
      exact hx hy
theorem words_nodup {A : List α} (h : A.Nodup) (s : Nat) : (words A s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih => exact block_nodup h ih
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat :=
  (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop :=
  ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
theorem cuts_length (w : List α) : (cuts w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [cuts, ih]
theorem saved (ok : List α → Bool) (h : SupportOnly ok) (w : List α) (good : ok w) :
    ∃ R : List α, R.Nodup ∧ R ⊆ w ∧ w.length ≤ R.length + (cuts w).countP ok := by
  induction w generalizing ok with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
    have fixed : SupportOnly (ok ∘ List.cons a) := by
      intro u v huv
      apply h
      intro b
      simp only [List.mem_cons, huv b]
    obtain ⟨R, hr, sub, bound⟩ := ih _ fixed good
    rw [cuts, List.countP_cons, List.countP_map, List.length_cons]
    by_cases ha : a ∈ w
    · have gw : ok w = true := by
        rw [h w (a :: w) (by intro b; simp only [List.mem_cons]; grind)]
        exact good
      refine ⟨R, hr, List.subset_cons_of_subset a sub, ?_⟩
      rw [ite_eq_left gw]
      omega
    · have ar : a ∉ R := fun hm => ha (sub hm)
      exact ⟨a :: R, List.nodup_cons.mpr ⟨ar, hr⟩, List.cons_subset_cons a sub,
        by rw [List.length_cons]; omega⟩
def sameSupport [DecidableEq α] (w v : List α) : Bool :=
  w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
theorem sameSupport_iff [DecidableEq α] (w v : List α) :
    sameSupport w v = true ↔ ∀ a, a ∈ w ↔ a ∈ v := by
  simp only [sameSupport, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨f,g⟩ a => ⟨f a, g a⟩, fun h => ⟨fun a => (h a).mp, fun a => (h a).mpr⟩⟩
theorem preserving [DecidableEq α] (w A : List α) (sub : w ⊆ A) :
    w.length - A.length ≤ (cuts w).countP (sameSupport w) := by
  have stable : SupportOnly (sameSupport w) := by
    intro u v h
    rw [Bool.eq_iff_iff, sameSupport_iff, sameSupport_iff]
    simp only [h]
  obtain ⟨R, hr, rw', bound⟩ := saved (sameSupport w) stable w
    ((sameSupport_iff w w).mpr (fun _ => Iff.rfl))
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
theorem saved_total (ok : List α → Bool) (k : Nat) (W : List (List α))
    (h : ∀ w ∈ W, ok w → k ≤ (cuts w).countP ok) :
    k * W.countP ok ≤ (W.flatMap cuts).countP ok := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have rest := ih (fun v hv => h v (by simp [hv]))
    rw [List.countP_cons, List.flatMap_cons, List.countP_append, Nat.mul_add]
    split
    · next hw => have := h w (by simp) hw; rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; omega
theorem head_split (a : α) (ok : List α → Bool) (W : List (List α)) :
    ((W.map (List.cons a)).flatMap cuts).countP ok =
      W.countP ok + (W.flatMap cuts).countP (ok ∘ List.cons a) := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.flatMap_cons, List.countP_append, cuts,
      List.countP_cons, List.countP_map, ih]
    omega
theorem reinsertion (A : List α) (ok : List α → Bool) (s : Nat) :
    ((words A s).flatMap cuts).countP ok = s * A.length * count A ok (s-1) := by
  induction s generalizing ok with
  | zero => simp [words, cuts]
  | succ s ih =>
    have blocks (P : List α) :
        ((block P (words A s)).flatMap cuts).countP ok =
        P.length * count A ok s +
          s * A.length * (block P (words A (s-1))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        unfold block at *
        simp only [List.flatMap_cons, List.flatMap_append, List.countP_append,
          head_split, List.countP_map, ih, ip, List.length_cons]
        unfold count
        grind only
    rw [words, blocks, Nat.succ_sub_one]
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.succ_sub_one]
      change A.length * count A ok (s+1) + (s+1) * A.length * count A ok (s+1) = _
      grind only
theorem deletion (A : List α) (ok : List α → Bool) (h : SupportOnly ok) (s : Nat) :
    (s - A.length) * count A ok s ≤ s * A.length * count A ok (s-1) := by
  rw [← reinsertion]
  apply saved_total
  intro w hw good
  obtain ⟨len, sub⟩ := (mem_words A s w).mp hw
  obtain ⟨R, hr, rw', bound⟩ := saved ok h w good
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool :=
  clauses.all fun C => C.any fun a => w.contains a
theorem covers_iff [DecidableEq α] (clauses : List (List α)) (w : List α) :
    covers clauses w = true ↔ ∀ C ∈ clauses, ∃ a ∈ C, a ∈ w := by
  simp [covers, List.all_eq_true, List.any_eq_true]
theorem covers_support [DecidableEq α] (clauses : List (List α)) :
    SupportOnly (covers clauses) := by
  intro u v h
  rw [Bool.eq_iff_iff, covers_iff, covers_iff]
  simp only [h]
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
theorem falling_split (d a b : Nat) :
    falling d (a+b) = falling d a * falling (d-a) b := by
  induction a generalizing d with
  | zero => simp [falling]
  | succ a ih =>
    rw [Nat.succ_add, falling, ih, falling, Nat.mul_assoc]
    rw [show d-1-a = d-(a+1) by omega]
theorem falling_factorial {k d : Nat} (h : k ≤ d) :
    falling d k * falling (d-k) (d-k) = falling d d := by
  rw [← falling_split, Nat.add_sub_of_le h]
theorem deletion_product (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    (d r : Nat) :
    falling (d - A.length) r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [falling, falling, Nat.pow_succ]
    have hstep := deletion A ok h d
    have hprod := ih (d-1)
    rw [show d - 1 - A.length = d - A.length - 1 by omega,
      show d-1-r = d-(r+1) by omega] at hprod
    calc
      _ = falling (d - A.length - 1) r * ((d - A.length) * count A ok d) := by ac_rfl
      _ ≤ falling (d - A.length - 1) r * (d * A.length * count A ok (d-1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = d * A.length * (falling (d - A.length - 1) r * count A ok (d-1)) := by ac_rfl
      _ ≤ d * A.length * (falling (d-1) r * A.length ^ r * count A ok (d-(r+1))) :=
        Nat.mul_le_mul_left _ hprod
      _ = _ := by ac_rfl
theorem power_lower {z d r : Nat} (h : z ≤ d-r) : z^r ≤ falling d r := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm, falling]
    exact Nat.mul_le_mul (by omega) (ih (by omega))
theorem deletion_power (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L r : Nat} (hd : d₀ ≤ d) (hr : r ≤ 2*L) :
    (d₀ - 2*L - A.length)^r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  apply Nat.le_trans _ (deletion_product A ok h d r)
  exact Nat.mul_le_mul_right _ (power_lower (by omega))
theorem cover_deletion [DecidableEq α] (A : List α) (clauses : List (List α))
    (s : Nat) :
    (s - A.length) * count A (covers clauses) s ≤
      s * A.length * count A (covers clauses) (s-1) :=
  deletion A _ (covers_support clauses) s
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
theorem sum_mono (L : Nat) (f g : Nat → Nat)
    (h : ∀ i, 1 ≤ i → i ≤ L → f i ≤ g i) :
    sumTo L f ≤ sumTo L g := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    exact Nat.add_le_add (ih (fun i hi hi' => h i hi (by omega)))
      (h (L+1) (by omega) (Nat.le_refl _))
theorem mul_sum (a L : Nat) (f : Nat → Nat) :
    a * sumTo L f = sumTo L (fun i => a * f i) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.mul_add, ih]; rfl
theorem sum_mul (L : Nat) (f : Nat → Nat) (a : Nat) :
    sumTo L f * a = sumTo L (fun i => f i * a) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.add_mul, ih]; rfl
def scaledTerm (L N z i : Nat) : Nat :=
  falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat :=
  falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
theorem insert_bound (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L a b : Nat} (hd : d₀ ≤ d) (ha : a ≤ L) (hb : b ≤ L) :
    scaledTerm L A.length (d₀-2*L-A.length) a *
      scaledTerm L A.length (d₀-2*L-A.length) b * count A ok d ≤
      A.length^(2*L) * insertTerm L d (count A ok) a b := by
  have step := deletion_power A ok h hd (L := L) (r := a+b) (by omega)
  have powers : A.length^(L-a) * A.length^(L-b) * A.length^(a+b) = A.length^(2*L) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show L-a+(L-b)+(a+b) = 2*L by omega]
  unfold scaledTerm insertTerm
  let t := falling L (L-a) * falling L (L-b) * A.length^(L-a) * A.length^(L-b)
  calc
    _ = t * ((d₀-2*L-A.length)^(a+b) * count A ok d) := by
      unfold t
      rw [Nat.pow_add]
      ac_rfl
    _ ≤ t * (falling d (a+b) * A.length^(a+b) * count A ok (d-(a+b))) :=
      Nat.mul_le_mul_left _ step
    _ = _ := by unfold t; rw [← powers]; ac_rfl
theorem truncated_square (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      A.length^(2*L) * sumTo L (fun a => sumTo L (insertTerm L d (count A ok) a)) := by
  rw [Nat.pow_two, sum_mul, sum_mul, mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum, sum_mul, mul_sum]
  apply sum_mono
  intro b _ hb
  exact insert_bound A ok h hd ha hb
def extend (A : List α) : List (Option α) := none :: A.map some
theorem extend_nodup {A : List α} (h : A.Nodup) : (extend A).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (by simp)
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool :=
  (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool :=
  decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
theorem fac_succ (i : Nat) : fac (i+1) = (i+1) * fac i := by
  simp [fac, falling]
theorem quotient_factor {i L : Nat} (h : i ≤ L) :
    falling L (L-i) * fac i = fac L := by
  have e := falling_factorial (Nat.sub_le L i)
  rw [Nat.sub_sub_self h] at e
  exact e
theorem scaled_factor {i L : Nat} (h : i ≤ L) (N z : Nat) :
    scaledTerm L N z i * fac i = fac L * N^(L-i) * z^i := by
  unfold scaledTerm
  rw [← quotient_factor h]
  ac_rfl
theorem falling_zero {n k : Nat} (h : n < k) : falling n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [falling]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega), Nat.mul_zero]
theorem falling_head (n k : Nat) :
    (k+1) * falling n k + falling n (k+1) = falling (n+1) (k+1) := by
  rw [falling_split n k 1]
  simp only [falling, Nat.succ_sub_one, Nat.mul_one]
  by_cases h : k ≤ n
  · rw [Nat.mul_comm (falling n k), ← Nat.add_mul, show k+1+(n-k) = n+1 by omega]
  · rw [falling_zero (show n < k by omega)]
    simp
theorem marked_fresh (A : List α) (ok : List α → Bool) (n k : Nat) :
    fac k * count (extend A) (exactly k ok) n =
      falling n k * count A ok (n-k) := by
  induction n generalizing k ok with
  | zero =>
    cases k with
    | zero => simp [count, words, exactly, strip, multiplicity, fac, falling]
    | succ k => simp [count, words, exactly, multiplicity, falling]
  | succ n ih =>
    have old (P : List α) (j : Nat) :
        fac j * (block (P.map some) (words (extend A) n)).countP (exactly j ok) =
        falling n j * (block P (words A (n-j))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        have t := ih (ok ∘ List.cons a) j
        change fac j * ((words (extend A) n).map (List.cons (some a)) ++
          block (P.map some) (words (extend A) n)).countP (exactly j ok) = _
        rw [List.countP_append, Nat.mul_add, ip, List.countP_map]
        change fac j * count (extend A) (exactly j (ok ∘ List.cons a)) n + _ =
          falling n j * ((words A (n-j)).map (List.cons a) ++
            block P (words A (n-j))).countP ok
        rw [t, List.countP_append, List.countP_map, Nat.mul_add]
        rfl
    change fac k * ((words (extend A) n).map (List.cons none) ++
      block (A.map some) (words (extend A) n)).countP (exactly k ok) = _
    rw [List.countP_append, Nat.mul_add, old, List.countP_map]
    cases k with
    | zero =>
      have e : exactly 0 ok ∘ List.cons none = fun _ => false := by
        funext w
        simp [exactly, multiplicity]
      rw [e, List.countP_false]
      simp [Function.const, falling, count, words]
    | succ k =>
      have e : exactly (k+1) ok ∘ List.cons none = exactly k ok := by
        funext w
        simp [exactly, multiplicity, strip]
      rw [e, fac_succ, Nat.mul_assoc, ← count, ih, Nat.succ_sub_succ_eq_sub, ← falling_head]
      change _ + falling n (k+1) * count A ok (n-(k+1)+1) = _
      by_cases h : k+1 ≤ n
      · rw [show n-(k+1)+1 = n-k by omega, ← Nat.mul_assoc, ← Nat.add_mul]
      · rw [falling_zero (by omega : n < k+1)]
        simp [Nat.mul_assoc]
theorem marked_pair (A : List α) (ok : List α → Bool) (d a b : Nat) :
    fac a * fac b * count (extend (extend A)) (exactly a (exactly b ok)) d =
      falling d (a+b) * count A ok (d-(a+b)) := by
  rw [Nat.mul_comm (fac a), Nat.mul_assoc, marked_fresh, Nat.mul_left_comm,
    marked_fresh, falling_split, Nat.sub_sub, Nat.mul_assoc]
theorem insert_eq (A : List α) (ok : List α → Bool) (d : Nat)
    {L a b : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    insertTerm L d (count A ok) a b =
      (fac L)^2 * count (extend (extend A)) (exactly a (exactly b ok)) d := by
  unfold insertTerm
  rw [Nat.mul_assoc, ← marked_pair]
  calc
    _ = (falling L (L-a) * fac a) * (falling L (L-b) * fac b) *
        count (extend (extend A)) (exactly a (exactly b ok)) d := by ac_rfl
    _ = _ := by rw [quotient_factor ha, quotient_factor hb, Nat.pow_two]
theorem sum_add (L : Nat) (f g : Nat → Nat) :
    sumTo L (fun i => f i + g i) = sumTo L f + sumTo L g := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => simp only [sumTo, ih]; omega
theorem single_point (L k : Nat) (t : Bool) :
    sumTo L (fun i => if k = i ∧ t then 1 else 0) =
      if 0 < k ∧ k ≤ L ∧ t then 1 else 0 := by
  induction L with
  | zero => rw [sumTo]; grind
  | succ L ih =>
    rw [sumTo, ih]
    grind
theorem count_truncated (W : List (List (Option α))) (ok : List α → Bool) (L : Nat) :
    sumTo L (fun i => W.countP (exactly i ok)) ≤ W.countP (required ok) := by
  induction W with
  | nil => induction L <;> simp_all [sumTo]
  | cons w W ih =>
    have e (i : Nat) : (w :: W).countP (exactly i ok) =
        W.countP (exactly i ok) + if multiplicity w = i ∧ ok (strip w) then 1 else 0 := by
      rw [List.countP_cons]
      simp [exactly]
    simp only [e]
    rw [sum_add, single_point, List.countP_cons]
    apply Nat.add_le_add ih
    simp only [required, Bool.and_eq_true, decide_eq_true_eq]
    grind
theorem count_exact (W : List (List (Option α))) (a : Nat) (ok : List α → Bool) :
    W.countP (exactly a ok) =
      ((W.filter (fun w => multiplicity w == a)).map strip).countP ok := by
  rw [List.countP_map, List.countP_filter]
  simp only [Bool.and_comm]
  rfl
theorem pair_truncated (W : List (List (Option (Option α)))) (ok : List α → Bool)
    (L : Nat) :
    sumTo L (fun a => sumTo L (fun b => W.countP (exactly a (exactly b ok)))) ≤
      W.countP (required (required ok)) := by
  apply Nat.le_trans _ (count_truncated W (required ok) L)
  apply sum_mono
  intro a _ _
  simp only [count_exact W a]
  exact count_truncated _ ok L
theorem two_required (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      (fac L * A.length^L)^2 * count (extend (extend A)) (required (required ok)) d := by
  apply Nat.le_trans (truncated_square A ok h hd L)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L 2, Nat.mul_comm (fac L ^ 2), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pair_truncated (words (extend (extend A)) d) ok L))
  rw [mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum]
  apply sum_mono
  intro b _ hb
  exact Nat.le_of_eq (insert_eq A ok d ha hb)
theorem mem_strip (w : List (Option α)) (a : α) : a ∈ strip w ↔ some a ∈ w := by
  induction w with
  | nil => simp [strip]
  | cons x w ih => cases x <;> simp [strip, ih]
theorem fresh_present (w : List (Option α)) : 0 < multiplicity w ↔ none ∈ w := by
  induction w with
  | nil => simp [multiplicity]
  | cons x w ih => cases x <;> simp [multiplicity, ih]
theorem required_pair_iff [DecidableEq α] (clauses : List (List α))
    (w : List (Option (Option α))) :
    required (required (covers clauses)) w = true ↔
      none ∈ w ∧ some none ∈ w ∧ ∀ C ∈ clauses, ∃ a ∈ C, some (some a) ∈ w := by
  simp only [required, Bool.and_eq_true, decide_eq_true_eq, fresh_present, covers_iff, mem_strip]
theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [fac_succ]
    exact Nat.mul_pos (Nat.succ_pos n) ih
theorem scale_pos {N : Nat} (hn : 0 < N) (L : Nat) : 0 < (fac L * N^L)^2 :=
  Nat.pow_pos (Nat.mul_pos (fac_pos L) (Nat.pow_pos hn))
theorem cover_two_required [DecidableEq α] (A : List α) (clauses : List (List α))
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A (covers clauses) d ≤
      (fac L * A.length^L)^2 *
        count (extend (extend A)) (required (required (covers clauses))) d :=
  two_required A _ (covers_support clauses) hd L
end Coupon.Deletion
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
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int :=
  (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
theorem four_witnesses :
    output coeffDiff 83 < 0 ∧ 0 < output coeffDiff 84 ∧
    output coeffDiff 87 < 0 ∧ 0 < output coeffDiff 97 := by
  decide +kernel
def pattern (i : Nat) (x : Int) :=
  (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧
  (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
theorem all_indices (i : Nat) : pattern i (coeffDiff i) := by
  by_cases l : i < 165
  · have h : ∀ j : Fin 165, pattern j.val (coeffDiff j.val) := by decide +kernel
    exact h ⟨i,l⟩
  · have g : (base G).length = 165 := by decide +kernel
    have h : (base H).length = 165 := by decide +kernel
    have hg : (base G)[i]? = none := List.getElem?_eq_none (by omega)
    have hh : (base H)[i]? = none := List.getElem?_eq_none (by omega)
    simp [pattern, coeffDiff, atIndex, hg, hh]
theorem block (s : Bool) (i : Nat) (h : Sign s (coeffDiff i)) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by
  have p := all_indices i
  cases s
  · exact Or.inl ⟨rfl, p.1 h⟩
  · exact Or.inr ⟨rfl, p.2 h⟩
theorem no_five (s : Bool) : ¬ Alt (output coeffDiff) 5 s 0 := by
  intro h
  obtain ⟨i, _, hi, j, ij, hj, k, jk, hk, l, kl, hl, m, lm, hm, _⟩ :=
    variation coeffDiff 5 s h
  have a := block _ i hi
  have b := block _ j hj
  have c := block _ k hk
  have d := block _ l hl
  have e := block _ m hm
  cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, or_false, false_or] at a b c d e <;> omega
theorem exact_alternation :
    Alt (output coeffDiff) 4 false 0 ∧
    (∀ s, ¬ Alt (output coeffDiff) 5 s 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_witnesses
  exact ⟨⟨83, by decide, h₁, 84, by decide, h₂, 87, by decide, h₃, 97, by decide, h₄,
      trivial⟩, no_five⟩
theorem exact_prefix :
    ∀ d : Fin 98,
      (if output coeffDiff d.val < 0 then (-1:Int)
       else if 0 < output coeffDiff d.val then 1 else 0) =
      (if d.val < 83 then 0 else if d.val = 83 then -1
       else if d.val < 87 then 1 else if d.val < 97 then -1 else 1) := by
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
namespace Coupon.DrawExample
open Example Unions
theorem geometry_both :
    admissible G ∧ admissible H ∧ G.sum = 164 ∧ H.sum = 164 ∧
    G.length = 11 ∧ H.length = 11 := by
  obtain ⟨hg, hh, lg, lh, he⟩ := geometry
  have h : admissible (G ++ H) := by
    intro n hn
    have hn' := List.all_eq_true.mp he n hn
    simpa using hn'
  exact ⟨fun n hn => h n (List.mem_append_left _ hn),
    fun n hn => h n (List.mem_append_right _ hn), hg, hh, lg, lh⟩
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
theorem equal_space (d : Nat) :
    List.range G.sum = alphabet ∧ List.range H.sum = alphabet ∧
    (Words.words alphabet d).Nodup ∧ (Words.words alphabet d).length = 164^d ∧
    0 < 164^d := by
  obtain ⟨_, _, hg, hh, _, _⟩ := geometry_both
  unfold alphabet
  rw [hg, hh, Words.length_words, List.length_range]
  exact ⟨rfl, rfl, Words.nodup_words List.nodup_range _, rfl, Nat.pow_pos (by decide)⟩
theorem base_supports (g : List Nat) (hg : g.sum = 164) :
    base g = supports g := by rw [base, supports, hg]
theorem real_output (d : Nat) : diff d = output coeffDiff d := by
  obtain ⟨ag, ah, hg, hh, _, _⟩ := geometry_both
  rw [diff, successes_dot G ag, successes_dot H ah, fibres, ← Words.dot_sub]
  rw [← base_supports G hg, ← base_supports H hh]
  rfl
theorem real_witnesses :
    diff 83 < 0 ∧ 0 < diff 84 ∧ diff 87 < 0 ∧ 0 < diff 97 := by
  simp only [real_output]
  exact four_witnesses
theorem real_alternation :
    Alt diff 4 false 0 ∧ (∀ s, ¬ Alt diff 5 s 0) := by
  rw [show diff = output coeffDiff from funext real_output]
  exact exact_alternation
theorem real_prefix (d : Nat) (hd : d < 98) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  rw [real_output]
  exact exact_prefix ⟨d, hd⟩
theorem onto_nonneg (d i : Nat) : 0 ≤ onto d i := by
  induction d generalizing i with
  | zero => simp only [onto]; split <;> omega
  | succ d ih =>
    rw [onto, advance]
    exact Int.mul_nonneg (by omega) (Int.add_nonneg (ih i) (ih _))
theorem onto_pos (d i : Nat) (hi : 0 < i) (hd : i ≤ d) : 0 < onto d i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [onto, advance]
    apply Int.mul_pos (by omega)
    by_cases h : i ≤ d
    · exact Int.add_pos_of_pos_of_nonneg (ih i hi h) (onto_nonneg _ _)
    · apply Int.add_pos_of_nonneg_of_pos (onto_nonneg _ _)
      cases d with
      | zero =>
        rw [show i-1 = 0 by omega]
        decide
      | succ d => exact ih _ (by omega) (by omega)
theorem dot_scaled (a b : Nat → Int) (m : Int) (n : Nat) :
    dot a (fun i => m * b i) n = m * dot a b n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, dot, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a n) m, Int.mul_assoc]
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int :=
  m * b i - (if i = 83 then 1 else 0)
theorem lower_output (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) :
    output (lower b m) d = m * output b d - onto d 83 := by
  rw [fibres, fibres, lower_as_sub, Words.dot_sub, dot_scaled,
      Words.dot_single, ite_eq_left (by omega), Int.mul_one]
  where
    lower_as_sub : lower b m =
        fun i => m * b i - (if i = 83 then 1 else 0) := rfl
theorem lower_pattern (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (m : Int) (hm : 0 < m) (i : Nat) : pattern i (lower b m i) := by
  obtain ⟨hn, hp⟩ := hb i
  constructor
  · intro h
    by_cases hi : i = 83
    · exact Or.inl hi
    · rw [lower, ite_eq_right hi, Int.sub_zero] at h
      apply hn
      exact Int.lt_of_not_ge (fun he => (Int.not_le.mpr h)
        (Int.mul_nonneg (Int.le_of_lt hm) he))
  · intro h
    apply hp
    apply Int.lt_of_not_ge
    intro he
    have h' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) he
    rw [lower] at h
    split at h <;> omega
theorem pattern_sign {s : Bool} {i : Nat} {x : Int} (p : pattern i x) (h : Sign s x) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by
  cases s
  · exact Or.inl ⟨rfl, p.1 h⟩
  · exact Or.inr ⟨rfl, p.2 h⟩
theorem pattern_bound (b : Nat → Int) (hb : ∀ i, pattern i (b i)) :
    ¬ Alt (output b) 5 false 0 := by
  intro h
  obtain ⟨i, _, hi, j, ij, hj, k, jk, hk, l, kl, hl, m, lm, hm, _⟩ := variation _ _ _ h
  have a := pattern_sign (hb i) hi
  have c := pattern_sign (hb j) hj
  have d := pattern_sign (hb k) hk
  have e := pattern_sign (hb l) hl
  have f := pattern_sign (hb m) hm
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, or_false, false_or] at a c d e f
  omega
theorem lower_pos (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : onto d 83 < m) (h : 0 < output b d) : 0 < output (lower b m) d := by
  rw [lower_output b m d hd]
  have ho := onto_nonneg d 83
  have hx := Int.mul_le_mul_of_nonneg_left (show 1 ≤ output b d by omega)
    (show 0 ≤ m by omega)
  rw [Int.mul_one] at hx
  omega
theorem lower_neg (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : 0 < m) (h : output b d ≤ 0) : output (lower b m) d < 0 := by
  rw [lower_output b m d hd]
  have ho := onto_pos d 83 (by decide) hd
  have hx := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) h
  omega
theorem tail_positive (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (hw : output b 83 < 0 ∧ 0 < output b 84 ∧ output b 87 < 0 ∧ 0 < output b 97)
    (d : Nat) (hd : 97 ≤ d) : 0 < output b d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
  by_cases he : d = 97
  · exact he.symm ▸ h₄
  apply Int.lt_of_not_ge
  intro hn
  let m := onto 84 83 + onto 97 83 + 1
  have hm : 0 < m ∧ onto 84 83 < m ∧ onto 97 83 < m := by
    have h₅ := onto_nonneg 84 83
    have h₆ := onto_nonneg 97 83
    unfold m
    omega
  apply pattern_bound _ (lower_pattern b hb m hm.1)
  exact ⟨83, by decide, lower_neg b m 83 (by decide) hm.1 (Int.le_of_lt h₁),
    84, by decide, lower_pos b m 84 (by decide) hm.2.1 h₂,
    87, by decide, lower_neg b m 87 (by decide) hm.1 (Int.le_of_lt h₃),
    97, by decide, lower_pos b m 97 (by decide) hm.2.2 h₄,
    d, by omega, lower_neg b m d (by omega) hm.1 hn, trivial⟩
theorem real_tail (d : Nat) (hd : 97 ≤ d) : 0 < diff d := by
  rw [real_output]
  exact tail_positive coeffDiff all_indices four_witnesses d hd
theorem real_sign (d : Nat) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  by_cases h : d < 98
  · exact real_prefix d h
  · have hp := real_tail d (by omega)
    rw [ite_eq_right (by omega), ite_eq_left hp, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem read_sign (d : Nat) (x : Int)
    (h : (if x < 0 then (-1:Int) else if 0 < x then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1)) :
    (x = 0 ↔ d < 83) ∧
    (x < 0 ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (0 < x ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  split at h <;> repeat' first | omega | split at h
theorem counts_order (d : Nat) :
    (successes G d = successes H d ↔ d < 83) ∧
    (successes G d < successes H d ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d < successes G d ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  have h := read_sign d _ (real_sign d)
  unfold diff at h
  omega
theorem probability_order (d : Nat) :
    let Dg := (Words.words (List.range G.sum) d).length
    let Dh := (Words.words (List.range H.sum) d).length
    Dg = 164^d ∧ Dh = 164^d ∧ 0 < Dg ∧ 0 < Dh ∧
    (successes G d * Dh = successes H d * Dg ↔ d < 83) ∧
    (successes G d * Dh < successes H d * Dg ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d * Dg < successes G d * Dh ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  obtain ⟨hg, hh, _, hlen, hpos⟩ := equal_space d
  dsimp only
  rw [hg, hh, hlen]
  refine ⟨rfl, rfl, hpos, hpos, ?_⟩
  rw [Nat.mul_right_cancel_iff hpos, Nat.mul_lt_mul_right hpos, Nat.mul_lt_mul_right hpos]
  exact counts_order d
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat :=
  Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int :=
  (successes g d : Int) - successes h d
theorem cutoff (g : List Nat) (hg : admissible g) (j : Nat) (hj : g.sum/2 < j) :
    m g j = 0 := by
  unfold m
  rw [← matching_entry g (positive g hg)]
  exact matching_cutoff g hg j hj
theorem dot_truncate (a b : Nat → Int) (lo hi : Nat) (hle : lo ≤ hi)
    (hz : ∀ i, lo ≤ i → b i = 0) : dot a b hi = dot a b lo := by
  induction hi with
  | zero => rw [show lo = 0 by omega]
  | succ hi ih =>
    by_cases h : lo = hi+1
    · rw [h]
    · rw [dot, hz hi (by omega), Int.mul_zero, Int.add_zero, ih (by omega)]
theorem half_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (fun j => onto d (g.sum-j)) (fun j => (m g j : Int)) (g.sum/2+1) := by
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  apply dot_truncate _ (fun j => (m g j : Int)) _ _ (by omega)
  intro j hj
  rw [cutoff g hg j (by omega)]
  rfl
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
theorem onto_stirling (d i : Nat) : onto d i = ((factorial i * stirling d i : Nat) : Int) := by
  induction d generalizing i with
  | zero => cases i <;> simp [onto, stirling, factorial]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases i with
    | zero => simp [stirling]
    | succ i =>
      rw [Nat.add_sub_cancel, stirling, factorial]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind only
theorem dot_as_sum (a b : Nat → Nat) (n : Nat) :
    dot (fun i => (a i : Int)) (fun i => (b i : Int)) n =
      (((List.range n).map (fun i => b i * a i)).sum : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Int.natCast_add, Int.natCast_mul, Int.mul_comm (a n : Int)]
theorem count_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    successes g d =
      ((List.range (g.sum/2+1)).map
        (fun j => m g j * factorial (g.sum-j) * stirling d (g.sum-j))).sum := by
  apply Int.ofNat_inj.mp
  rw [half_formula g hg]
  simp only [onto_stirling, Nat.mul_assoc]
  exact dot_as_sum (fun j => factorial (g.sum-j) * stirling d (g.sum-j)) (m g) _
def reversedDiff (g h : List Nat) (i : Nat) : Int :=
  ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
theorem output_diff (g h : List Nat) (hg : admissible g) (hh : admissible h) :
    drawDiff g h = output (reversedDiff g h) := by
  funext d
  rw [drawDiff, successes_dot g hg, successes_dot h hh, fibres, ← Words.dot_sub]
  rfl
theorem reversed_entry (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) :
    reversedDiff g h i = if i ≤ g.sum then matchDiff g h (g.sum-i) else 0 := by
  rw [reversedDiff, supports_card g hg, supports_card h hh, ← he, matchDiff, m, m,
      subset_masks, subset_masks]
  split <;> simp
theorem alt_weaken {f : Nat → Int} {r u v : Nat} {s : Bool}
    (huv : u ≤ v) (a : Alt f r s v) : Alt f r s u := by
  cases r with
  | zero => trivial
  | succ r =>
    obtain ⟨i, hi, h, tail⟩ := a
    exact ⟨i, Nat.le_trans huv hi, h, tail⟩
theorem sign_ne {x : Int} {s : Bool} (h : Sign s x) : x ≠ 0 := by
  cases s <;> simp [Sign] at h <;> omega
theorem reverse_acc {a b : Nat → Int} {n : Nat}
    (h : ∀ i, a i = if i ≤ n then b (n-i) else 0)
    (r t lo : Nat) (s : Bool) (x : Alt a r s lo) (y : Alt b t (!s) (n+1-lo)) :
    ∃ z, Alt b (r+t) z 0 := by
  induction r generalizing t lo s with
  | zero => rw [Nat.zero_add]; exact ⟨!s, alt_weaken (Nat.zero_le _) y⟩
  | succ r ih =>
    obtain ⟨i, hi, hs, rest⟩ := x
    have hn : i ≤ n := by
      apply Nat.le_of_not_gt
      intro e
      exact sign_ne hs ((h i).trans (ite_eq_right (by omega)))
    rw [h i, ite_eq_left hn] at hs
    have acc : Alt b (t+1) (!(!s)) (n+1-(i+1)) := by
      rw [Bool.not_not]
      exact ⟨n-i, by omega, hs, alt_weaken (by omega) y⟩
    rw [show r+1+t = r+(t+1) by omega]
    exact ih _ _ _ rest acc
theorem variation_counts (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (s : Bool) (a : Alt (drawDiff g h) r s 0) :
    ∃ z, Alt (matchDiff g h) r z 0 := by
  rw [output_diff g h hg hh] at a
  have v := variation _ _ _ a
  exact reverse_acc (reversed_entry g h hg hh he) r 0 0 s v trivial
theorem matchDiff_cutoff (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) (hi : g.sum/2 < i) :
    matchDiff g h i = 0 := by
  rw [matchDiff, cutoff g hg _ hi, cutoff h hh _ (by omega), Int.sub_self]
theorem alt_span {f : Nat → Int} {k n : Nat}
    (hb : ∀ i, f i ≠ 0 → k ≤ i ∧ i ≤ n) (r lo : Nat) (s : Bool)
    (a : Alt f (r+1) s lo) : max k lo + r ≤ n := by
  induction r generalizing lo s with
  | zero =>
    obtain ⟨i, hi, hs, _⟩ := a
    have h := hb i (sign_ne hs)
    omega
  | succ r ih =>
    obtain ⟨i, hi, hs, tail⟩ := a
    have h := hb i (sign_ne hs)
    have t := ih _ _ tail
    omega
theorem discrepancy_interval (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (i : Nat) (hi : matchDiff g h i ≠ 0) : k ≤ i ∧ i ≤ g.sum/2 := by
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    exact hi (by rw [matchDiff, ha i hlt, Int.sub_self])
  · exact Nat.le_of_not_gt fun hlt => hi (matchDiff_cutoff g h hg hh he i hlt)
theorem initial_agreement (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (s : Bool) (a : Alt (drawDiff g h) (r+1) s 0) : k+r ≤ g.sum/2 := by
  obtain ⟨z, hz⟩ := variation_counts g h hg hh he _ s a
  have ht := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ hz
  omega
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
theorem space (g : List Nat) (d : Nat) :
    (Words.words (List.range g.sum) d).Nodup ∧ denominator g d = g.sum^d := by
  refine ⟨Words.nodup_words List.nodup_range _, ?_⟩
  rw [denominator, Words.length_words, List.length_range]
theorem positive_space (g : List Nat) (hn : 0 < g.sum) (d : Nat) :
    0 < denominator g d := by rw [(space g d).2]; exact Nat.pow_pos hn
noncomputable def cross (g h : List Nat) (d : Nat) : Int :=
  ((successes g d * denominator h d : Nat) : Int) -
  ((successes h d * denominator g d : Nat) : Int)
theorem cross_eq (g h : List Nat) (he : g.sum = h.sum) (d : Nat) :
    cross g h d = drawDiff g h d * (denominator g d : Int) := by
  have hd : denominator h d = denominator g d := by
    rw [(space h d).2, (space g d).2, he]
  rw [cross, hd, Int.natCast_mul, Int.natCast_mul, drawDiff, Int.sub_mul]
theorem cross_sign (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (s : Bool) (d : Nat) : Sign s (cross g h d) ↔ Sign s (drawDiff g h d) := by
  have hx := positive_space g hn d
  have hp : (0 : Int) < (denominator g d : Int) := by omega
  rw [cross_eq g h he]
  cases s
  · change drawDiff g h d * _ < 0 ↔ drawDiff g h d < 0
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := drawDiff g h d) (c := 0) hp)
  · change 0 < drawDiff g h d * _ ↔ 0 < drawDiff g h d
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := 0) (c := drawDiff g h d) hp)
theorem cross_alt (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (r : Nat) (s : Bool) (lo : Nat) :
    Alt (cross g h) r s lo ↔ Alt (drawDiff g h) r s lo := by
  induction r generalizing lo s with
  | zero => rfl
  | succ r ih => simp only [Alt, cross_sign g h he hn, ih]
theorem variation_probabilities (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) (s : Bool)
    (a : Alt (cross g h) r s 0) : ∃ z, Alt (matchDiff g h) r z 0 :=
  variation_counts g h hg hh he r s ((cross_alt g h he hn _ _ _).mp a)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop :=
  atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
theorem count_unique (f : Nat → Int) (r q : Nat)
    (hr : changeCount f r) (hq : changeCount f q) : r = q :=
  Nat.le_antisymm (hq.2 r hr.1) (hr.2 q hq.1)
theorem count_exists (f : Nat → Int) (n : Nat) (hb : ∀ r, atLeast f r → r ≤ n) :
    ∃ r, changeCount f r := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl, hb⟩
  | succ n ih =>
    by_cases h : atLeast f (n+1)
    · exact ⟨n+1, h, hb⟩
    · apply ih
      intro r hr
      have hl := hb _ hr
      have he : r ≠ n+1 := by intro he; exact h (he ▸ hr)
      omega
theorem match_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (hr : atLeast (matchDiff g h) r) : r ≤ g.sum/2-k := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Nat.zero_le _
  have h₂ := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ h₁
  omega
theorem changes_transfer (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (hr : atLeast (drawDiff g h) r) :
    atLeast (matchDiff g h) r := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Or.inl rfl
  · exact Or.inr (variation_counts g h hg hh he _ s h₁)
theorem variation_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) :
    ∃ r q, changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧
      r ≤ q ∧ q ≤ g.sum/2 := by
  have hb : ∀ q, atLeast (matchDiff g h) q → q ≤ g.sum/2 :=
    match_bound g h hg hh he 0 (fun i hi => by omega)
  obtain ⟨q, hq⟩ := count_exists _ _ hb
  have hd (r : Nat) (hr : atLeast (drawDiff g h) r) : r ≤ q :=
    hq.2 r (changes_transfer g h hg hh he r hr)
  obtain ⟨r, hr⟩ := count_exists _ _ hd
  exact ⟨r, q, hr, hq, hd _ hr.1, hb _ hq.1⟩
theorem cross_count (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) :
    changeCount (cross g h) r ↔ changeCount (drawDiff g h) r := by
  simp only [changeCount, atLeast, cross_alt g h he hn]
theorem probability_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) :
    ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2 := by
  obtain ⟨r, q, hr, hq, hle, hb⟩ := variation_bound g h hg hh he
  exact ⟨r, q, (cross_count g h he hn _).mpr hr, hr, hq, hle, hb⟩
theorem first_discrepancy (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (k : Nat)
    (ha : ∀ i, i < k → m g i = m h i) (hk : m g k ≠ m h k) :
    k ≤ g.sum/2 ∧ ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2-k ∧ r ≤ g.sum/2-k := by
  have hne : matchDiff g h k ≠ 0 := by unfold matchDiff; omega
  have hle := (discrepancy_interval g h hg hh he k ha k hne).2
  obtain ⟨r, q, hc, hr, hq, hrq, _⟩ := probability_bound g h hg hh he hn
  have hb := match_bound g h hg hh he k ha q hq.1
  exact ⟨hle, r, q, hc, hr, hq, hrq, hb, Nat.le_trans hrq hb⟩
end Coupon.GraphVariation
