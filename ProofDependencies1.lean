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
namespace Coupon
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) :
    cycle y r = u^r + v^r := by
  induction r using Nat.strongRecOn with
  | ind r hyp =>
    match r with
    | 0 => simp only [cycle, Lean.Grind.Semiring.pow_zero]; grind only
    | 1 => simp only [cycle, Lean.Grind.Semiring.pow_one]; exact a.symm
    | n+2 =>
      rw [cycle, hyp n (by omega), hyp (n+1) (by omega)]
      have hu : u*u = y*(u+1) := by grind only
      have hv : v*v = y*(v+1) := by grind only
      simp only [Lean.Grind.Semiring.pow_succ]
      grind only
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by
  have key : u^(j+j)*v^(j+j) = y^(j+j) := by
    rw [← Lean.Grind.CommSemiring.mul_pow, b]
    have neg : (-y)^j * (-y)^j = y^j * y^j := by
      rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
    rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, neg]
  rw [trace y u v a b r, Lean.Grind.Semiring.pow_add u r, Lean.Grind.Semiring.pow_add v r, ← key]
  grind only
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by
  rw [← Lean.Grind.CommSemiring.mul_pow, b, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
      ← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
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
  | nil => simp only [coverProduct, pairs, termSum, Lean.Grind.Semiring.pow_zero]; grind only
  | cons r rs ih =>
    rw [coverProduct, trace y u v a b r, ih, pairs, sum_append]
    rw [term_map _ _ (u^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    rw [term_map _ _ (v^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    grind only
end Coupon
namespace Coupon.Impact
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
theorem transfer (y : R) (a b : Nat) :
    cycle y (a+1) * cycle y (b+1) + y * cycle y a * cycle y b =
      cycle y (a+b+2) + y * cycle y (a+b) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_add, cycle]
    grind only
  | succ a ih =>
    have h := ih (b+1)
    rw [show a+1+b = a+(b+1) by omega]
    have step (k : Nat) : cycle y (k+2) = y * (cycle y (k+1) + cycle y k) := by
      rw [cycle]
    rw [step a]
    rw [step b] at h
    grind only
theorem merge (y : R) (a r : Nat) :
    cycle y a * cycle y (a+r) - cycle y (a+(a+r)) = (-y)^a * cycle y r := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, cycle, Lean.Grind.Semiring.pow_zero]
    grind only
  | succ a ih =>
    have h := transfer y a (a+r)
    rw [show a+1+(a+1+r) = a+(a+r)+2 by omega,
        show a+1+r = a+r+1 by omega, Lean.Grind.Semiring.pow_succ]
    grind only
def corrections (y : R) (b : Nat) : List Nat → R
  | [] => 0
  | a :: xs => (-y)^a * cycle y (b-a) * coverProduct y xs + corrections y (a+b) xs
theorem telescope (y : R) (b : Nat) (xs : List Nat) (h : ∀ a ∈ xs, a ≤ b) :
    coverProduct y (b :: xs) - cycle y (b + xs.sum) = corrections y b xs := by
  induction xs generalizing b with
  | nil =>
    simp only [coverProduct, List.sum_nil, Nat.add_zero, corrections]
    grind only
  | cons a xs ih =>
    have ha : a ≤ b := h a (by simp)
    have hh : ∀ x ∈ xs, x ≤ a+b := by
      intro x hx
      have := h x (by simp [hx])
      omega
    have m := merge y a (b-a)
    rw [Nat.add_sub_of_le ha] at m
    have recstep := ih (a+b) hh
    rw [coverProduct] at recstep
    rw [coverProduct, coverProduct, List.sum_cons, corrections,
        show b+(a+xs.sum) = a+b+xs.sum by omega]
    grind only
theorem compareResiduals (y : R) (shared : List Nat) (b c : Nat) (xs zs : List Nat)
    (hb : ∀ a ∈ xs, a ≤ b) (hc : ∀ a ∈ zs, a ≤ c) (size : b+xs.sum = c+zs.sum) :
    coverProduct y shared * coverProduct y (b :: xs) -
      coverProduct y shared * coverProduct y (c :: zs) =
      coverProduct y shared * (corrections y b xs - corrections y c zs) := by
  rw [← telescope y b xs hb, ← telescope y c zs hc, size]
  grind only
end Coupon.Impact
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
namespace Coupon.LogSwitch
open Real Finset
noncomputable section
def F (u v : ℝ) (G : List ℕ) : ℝ :=
  (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w - log (1+w) ∧ w - log (1+w) ≤ w^2/2 := by
  have p : 0 < 2+w := by linarith
  have pos : 0 < 1+w := by linarith
  have low : 0 ≤ w/(2+w) := div_nonneg hw p.le
  have high : w/(2+w) < 1 := (div_lt_one p).mpr (by linarith)
  have e : (1+w/(2+w))/(1-w/(2+w)) = 1+w := by
    rw [div_eq_iff (by linarith : 1-w/(2+w) ≠ 0)]
    field_simp
    ring
  have s := Real.sum_range_le_log_div low high 1
  rw [e] at s
  simp at s
  have t : w - w^2/2 ≤ 2 * (w/(2+w)) := by
    rw [← mul_div_assoc, le_div_iff₀ p]
    nlinarith [show 0 ≤ w^3 by positivity]
  constructor
  · linarith [Real.log_le_sub_one_of_pos pos]
  · linarith
theorem f_error {w : ℝ} (hw : 0 ≤ w) :
    |f w - 2*w| ≤ 2*w^2 := by
  obtain ⟨e₁,e₂⟩ := log_remainder hw
  have t := (log_remainder (sq_nonneg w)).1
  have q := Real.log_nonneg (show 1 ≤ 1+w^2 by linarith [sq_nonneg w])
  unfold f
  rw [abs_le]
  constructor <;> linarith [sq_nonneg w]
theorem adjacent_error {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℕ) :
    |f (x^j) - f (x^(j+1)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have e (k : ℕ) : |f (x^k) - 2*x^k| ≤ 2*x^(2*k) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    exact f_error (pow_nonneg hx.le k)
  have a := abs_le.mp (e j)
  have b := abs_le.mp (e (j+1))
  have c : x^(2*(j+1)) ≤ x^(2*j) := pow_le_pow_of_le_one hx.le hx'.le (by omega)
  rw [abs_le]
  rw [pow_succ x j] at b ⊢
  constructor <;> linarith
variable {u v x : ℝ}
theorem even_factor (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    u^(2*i) + v^(2*i) = u^(2*i) * (1+x^i) := by
  rw [hx, ← pow_mul, div_pow]
  field_simp
theorem even_pos (hu : 0 < u) (v : ℝ) (i : ℕ) :
    0 < u^(2*i) + v^(2*i) := by
  rw [even_factor hu (rfl : (v/u)^2 = _)]
  positivity
theorem even_log (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    log (u^(2*i) + v^(2*i)) = (2:ℝ)*i*log u + log (1+x^i) := by
  have x0 : 0 ≤ x := hx.symm ▸ sq_nonneg (v/u)
  rw [even_factor hu hx, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  rfl
theorem pos_A (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (A j) := by
  simp only [F, A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem pos_B (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (B j) := by
  simp only [F, B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem triple_log (hu : 0 < u) (hx : x = (v/u)^2) (a b c : ℕ) :
    log (F u v [2*a,2*b,2*c]) =
      2*((a:ℝ)+b+c)*log u + log (1+x^a) + log (1+x^b) + log (1+x^c) := by
  simp only [F, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Real.log_mul (even_pos hu v a).ne' (mul_pos (even_pos hu v b) (even_pos hu v c)).ne',
      Real.log_mul (even_pos hu v b).ne' (even_pos hu v c).ne',
      even_log hu hx a, even_log hu hx b, even_log hu hx c]
  ring
theorem slot_identity (hu : 0 < u) (hx : x = (v/u)^2) (j : ℕ) :
    log (F u v (A j) / F u v (B j)) = f (x^j) - f (x^(j+1)) := by
  rw [Real.log_div (pos_A hu v j).ne' (pos_B hu v j).ne']
  unfold A B f
  rw [triple_log hu hx, triple_log hu hx, Nat.mul_comm 2 (j+1), Nat.mul_comm 2 j,
    pow_mul x (j+1) 2, pow_mul x j 2]
  push_cast
  ring
theorem slot_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1) (j : ℕ) :
    |log (F u v (A j) / F u v (B j)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  rw [slot_identity hu hx]
  exact adjacent_error hp hl j
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
theorem legal_append {G H : List ℕ} {h : ℕ} (p : Legal h G) (q : Legal h H) :
    Legal h (G ++ H) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact p j hj
  · exact q j hj
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
theorem legal_copies {G : List ℕ} {h : ℕ} (p : Legal h G) (n : ℕ) :
    Legal h (copies G n) := by
  induction n with
  | zero => simp [copies, Legal]
  | succ n ih => exact legal_append ih p
theorem sizes_copies (G : List ℕ) (n : ℕ) :
    (copies G n).sum = G.sum * n ∧ (copies G n).length = G.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih.1, ih.2, Nat.mul_succ]
theorem F_append (u v : ℝ) (G H : List ℕ) :
    F u v (G ++ H) = F u v G * F u v H := by
  simp [F]
theorem F_copies (u v : ℝ) (G : List ℕ) (n : ℕ) :
    F u v (copies G n) = (F u v G)^n := by
  induction n with
  | zero => simp [copies, F]
  | succ n ih => rw [copies, F_append, ih, pow_succ]
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).max' (univ_nonempty.image _)
theorem between (s : σ) (i : ℕ) : low a i ≤ a s i ∧ a s i ≤ high a i := by
  have m : a s i ∈ (univ.image fun t => a t i) := mem_image.mpr ⟨s, mem_univ s, rfl⟩
  exact ⟨min'_le _ _ m, le_max' _ _ m⟩
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
theorem counts (s : σ) (i : ℕ) : nA a s i + nB a s i = width a i := by
  have := between a s i
  unfold nA nB width
  omega
theorem cast_count {p q : ℤ} (h : q ≤ p) :
    ((p-q).toNat : ℝ) = (p : ℝ) - q := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ :=
  copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
theorem slots_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (i : ℕ) :
    Legal h (slots a K s i) := by
  apply legal_append <;> apply legal_copies
  · simp [Legal, A]
    omega
  · simp [Legal, B]
    omega
theorem slots_sizes (K : ℕ) (s : σ) (i : ℕ) :
    (slots a K s i).sum = (8*(K+i)+4) * width a i ∧
    (slots a K s i).length = 3 * width a i := by
  have eA : (A (K+i)).sum = 8*(K+i)+4 := by simp [A]; omega
  have eB : (B (K+i)).sum = 8*(K+i)+4 := by simp [B]; omega
  unfold slots
  rw [List.sum_append, List.length_append, (sizes_copies _ _).1, (sizes_copies _ _).1,
    (sizes_copies _ _).2, (sizes_copies _ _).2, eA, eB, ← counts a s i, Nat.mul_add (8*(K+i)+4),
    Nat.mul_add 3]
  exact ⟨rfl,rfl⟩
theorem slots_F (K : ℕ) (s : σ) (i : ℕ) :
    F u v (slots a K s i) =
      (F u v (A (K+i)))^(nA a s i) * (F u v (B (K+i)))^(nB a s i) := by
  rw [slots, F_append, F_copies, F_copies]
theorem slots_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    0 < F u v (slots a K s i) := by
  rw [slots_F]
  exact mul_pos (pow_pos (pos_A hu v _) _) (pow_pos (pos_B hu v _) _)
theorem slots_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    log (F u v (slots a K s i)) =
      ((a s i : ℝ) - low a i) * log (F u v (A (K+i))) +
      ((high a i : ℝ) - a s i) * log (F u v (B (K+i))) := by
  rw [slots_F, Real.log_mul (pow_pos (pos_A hu v _) _).ne' (pow_pos (pos_B hu v _) _).ne',
    Real.log_pow, Real.log_pow, nA, nB, cast_count (between a s i).1, cast_count (between a s i).2]
theorem slots_diff (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (i : ℕ) :
    log (F u v (slots a K s i)) - log (F u v (slots a K l i)) =
      ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [slots_log a hu, slots_log a hu, Real.log_div (pos_A hu v _).ne' (pos_B hu v _).ne']
  ring
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
theorem graph_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (m : ℕ) :
    Legal h (graph a K s m) := by
  induction m with
  | zero => simp [Legal, graph]
  | succ m ih => exact legal_append ih (slots_legal a hk s m)
theorem graph_sizes (K : ℕ) (s : σ) (m : ℕ) :
    (graph a K s m).sum = ∑ i ∈ range m, (8*(K+i)+4) * width a i ∧
    (graph a K s m).length = 3 * ∑ i ∈ range m, width a i := by
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, List.sum_append, List.length_append, ih.1, ih.2, (slots_sizes a K s m).1,
      (slots_sizes a K s m).2, sum_range_succ, sum_range_succ, Nat.mul_add 3]
    exact ⟨rfl,rfl⟩
theorem graph_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (m : ℕ) :
    0 < F u v (graph a K s m) := by
  induction m with
  | zero => simp [graph, F]
  | succ m ih =>
    rw [graph, F_append]
    exact mul_pos ih (slots_pos a hu v K s m)
theorem graph_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (m : ℕ) :
    log (F u v (graph a K s m) / F u v (graph a K l m)) =
      ∑ i ∈ range m, ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [Real.log_div (graph_pos a hu v K s m).ne' (graph_pos a hu v K l m).ne']
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, graph, F_append, F_append,
      Real.log_mul (graph_pos a hu v K s m).ne' (slots_pos a hu v K s m).ne',
      Real.log_mul (graph_pos a hu v K l m).ne' (slots_pos a hu v K l m).ne',
      sum_range_succ, ← ih, ← slots_diff a hu v K s l m]
    ring
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
theorem graph_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1)
    (K : ℕ) (s l : σ) (m : ℕ) :
    |log (F u v (graph a K s m) / F u v (graph a K l m)) -
      2*(1-x)*x^K*(poly a s m x - poly a l m x)| ≤ 4*x^(2*K) * distance a s l m := by
  unfold poly distance
  rw [graph_log a hu, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have cmp : x^(2*(K+i)) ≤ x^(2*K) := pow_le_pow_of_le_one hp.le hl.le (by omega)
  have d := slot_error hu hx hp hl (K+i)
  rw [pow_add x K i] at d
  have e := mul_le_mul_of_nonneg_left
    (d.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))) (abs_nonneg ((a s i : ℝ) - a l i))
  rw [← abs_mul, mul_comm |(a s i : ℝ) - a l i|] at e
  convert e using 2
  ring
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
theorem root_bounds {y : ℝ} (hy : 0 < y) :
    0 < U y ∧ V y < 0 ∧ 0 < X y ∧ X y < 1 := by
  have h : y < √(y^2 + 4*y) := by
    have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
    nlinarith [Real.sqrt_nonneg (y^2 + 4*y)]
  have p : 0 < U y := by unfold U; linarith
  have q : V y < 0 := by unfold V; linarith
  have r : -U y < V y := by unfold U V; linarith
  have neg := div_neg_of_neg_of_pos q p
  have low : -1 < V y / U y := (lt_div_iff₀ p).mpr (by linarith)
  have high := sq_lt_sq' low (show V y / U y < 1 by linarith)
  rw [one_pow] at high
  exact ⟨p,q,sq_pos_of_ne_zero neg.ne,high⟩
theorem root_relations {y : ℝ} (hy : 0 < y) :
    U y + V y = y ∧ U y * V y = -y ∧ y = (1 - √(X y))^2 / √(X y) := by
  have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
  have sum : U y + V y = y := by unfold U V; ring
  have prod : U y * V y = -y := by unfold U V; nlinarith
  obtain ⟨p,q,_⟩ := root_bounds hy
  refine ⟨sum,prod,?_⟩
  rw [X, Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos q p)]
  have z : V y ≠ 0 := q.ne
  field_simp
  nlinarith [congrArg (fun t : ℝ => t^2) sum, congrArg (fun t : ℝ => t*y) prod]
theorem lemma5 (K h r : ℕ) (hk : h ≤ K) :
    ∃ G : σ → List ℕ, (∀ s, Legal h (G s) ∧
      (G s).sum = ∑ i ∈ range (r+1), (8*(K+i)+4) * width a i ∧
      (G s).length = 3 * ∑ i ∈ range (r+1), width a i) ∧
    ∀ y : ℝ, 0 < y → ∀ s l : σ,
      |log (F (U y) (V y) (G s) / F (U y) (V y) (G l)) -
        2*(1-X y)*X y^K*(poly a s (r+1) (X y) - poly a l (r+1) (X y))| ≤
          4*X y^(2*K) * distance a s l (r+1) := by
  refine ⟨fun s => graph a K s (r+1), fun s =>
    ⟨graph_legal a hk s _, graph_sizes a K s _⟩, ?_⟩
  intro y hy s l
  obtain ⟨p,_,hp,hl⟩ := root_bounds hy
  exact graph_error a p (show X y = (V y / U y)^2 from rfl) hp hl K s l _
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
theorem transfer_step (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+2) b c = y * (transfer y (n+1) b c + transfer y n b c) := by
  cases b <;> simp [transfer]
  ring
theorem trace_step (y : ℝ) (n : ℕ) :
    trace y (n+2) = y * (trace y (n+1) + trace y n) := by
  unfold trace
  rw [transfer_step, transfer_step]
  ring
theorem trace_roots {y : ℝ} (hy : 0 < y) (n : ℕ) :
    trace y n = U y^n + V y^n := by
  obtain ⟨sum,prod,_⟩ := root_relations hy
  have e₁ : U y^2 = y*U y+y := by
    nlinarith [congrArg (fun t : ℝ => t * U y) sum]
  have e₂ : V y^2 = y*V y+y := by
    nlinarith [congrArg (fun t : ℝ => t * V y) sum]
  induction n using Nat.twoStepInduction with
  | zero => simp [trace, transfer]
  | one => simp [trace, transfer, sum]
  | more n ih₁ ih₂ =>
    rw [trace_step, ih₂, ih₁, pow_add (U y) n 2, pow_add (V y) n 2, e₁, e₂,
      pow_succ (U y) n, pow_succ (V y) n]
    ring
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem words_mem (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : ℕ) : (words n).Nodup := by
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
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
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
        cases l <;> cases b <;> simp at h0 ⊢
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
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ :=
  if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ :=
  ((words n).map (weight y b c)).sum
theorem weight_false (y : ℝ) (b c : Bool) :
    weight y b c ∘ (false :: ·) = fun w => y * weight y false c w := by
  funext w
  cases h : valid false c w <;> simp [weight, valid, h, pow_succ, mul_comm]
theorem weight_true (y : ℝ) (b c : Bool) :
    weight y b c ∘ (true :: ·) = fun w => (if b then 0 else 1) * weight y true c w := by
  funext w
  cases b <;> simp [weight, valid]
theorem interval_step (y : ℝ) (n : ℕ) (b c : Bool) :
    interval y (n+1) b c =
      y * interval y n false c + (if b then 0 else 1) * interval y n true c := by
  unfold interval
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    weight_false, weight_true, List.sum_map_mul_left, List.sum_map_mul_left]
theorem transfer_interval (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+1) b c = (if c then 1 else y) * interval y n b c := by
  induction n generalizing b with
  | zero => cases b <;> cases c <;> simp [transfer, interval, words, weight, valid]
  | succ n ih =>
    rw [transfer, interval_step, ih, ih]
    ring
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ :=
  if cyclic w then y^(w.count false) else 0
theorem cycle_sum (y : ℝ) (n : ℕ) :
    cycle y (n+1) = ((words (n+1)).map (cyclicWeight y)).sum := by
  have a : cyclicWeight y ∘ (false :: ·) = fun w => y * weight y false false w := by
    funext w
    cases h : valid false false w <;> simp [cyclicWeight,cyclic,weight,h,pow_succ,mul_comm]
  have b : cyclicWeight y ∘ (true :: ·) = weight y true true := by
    funext w
    simp [cyclicWeight,cyclic,weight]
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    a, b, List.sum_map_mul_left, cycle, interval, interval]
theorem cycle_trace (y : ℝ) (n : ℕ) : cycle y n = trace y n := by
  cases n with
  | zero => norm_num [cycle, trace, transfer]
  | succ n => simp [cycle, trace, transfer_interval]
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
theorem cover_eq_F {y : ℝ} (hy : 0 < y) (G : List ℕ) :
    coverProduct y G = F (U y) (V y) G := by
  have c : cycle y = fun n => U y^n + V y^n := by
    funext n
    rw [cycle_trace, trace_roots hy]
  rw [coverProduct, c, F]
theorem switch {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let y := exp t - 1
    let x := X y
    let D := log (coverProduct y (A j) / coverProduct y (B j))
    (A j).sum = 8*j+4 ∧ (B j).sum = 8*j+4 ∧
    (A j).length = 3 ∧ (B j).length = 3 ∧
    D = f (x^j) - f (x^(j+1)) ∧ |D - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  obtain ⟨u0,_,x0,x1⟩ := root_bounds p
  dsimp only
  rw [cover_eq_F p, cover_eq_F p]
  exact ⟨by simp [A]; omega, by simp [B]; omega, rfl, rfl,
    slot_identity u0 rfl j, slot_error u0 rfl x0 x1 j⟩
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) :=
  ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
omit [Nonempty σ] in
theorem eval_padded (z : σ → List ℤ) (s : σ) (x : ℝ) :
    evalList (z s) x = poly (coeff z) s (columns z) x := by
  unfold evalList poly coeff
  have len : (z s).length ≤ columns z := le_sup (f := fun j => (z j).length) (mem_univ s)
  refine sum_subset (range_mono len) ?_
  intro i _ h
  simp [List.getElem?_eq_none (show (z s).length ≤ i by simpa using h)]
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
           4*x^(2*K) * ∑ i ∈ range (columns z), |(coeff z s i : ℝ) - coeff z l i| := by
  refine ⟨fun s => graph (coeff z) K s (columns z), ?_, ?_⟩
  · intro s
    refine ⟨?_,graph_sizes _ _ _ _⟩
    intro j hj
    obtain ⟨lo,even⟩ := graph_legal (coeff z) hk s (columns z) j hj
    exact ⟨lo,even,by omega⟩
  · intro t ht
    have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    obtain ⟨u0,_,x0,x1⟩ := root_bounds p
    dsimp only
    constructor
    · intro s
      rw [cover_eq_F p]
      exact graph_pos _ u0 _ _ _ _
    · intro s l
      rw [cover_eq_F p, cover_eq_F p, eval_padded z s, eval_padded z l]
      exact graph_error (coeff z) u0 rfl x0 x1 K s l _
end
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
noncomputable def mom (P : Data) (j : ℕ) (y : ℝ) :=
  ∑ i ∈ Finset.range (P.r+1), (i:ℝ)^j * P.a i * y^i
noncomputable def degreeMean (P : Data) (y : ℝ) :=
  (P.m:ℝ) + mom P 1 y / mom P 0 y
noncomputable def packet (t : ℝ) := t * exp t / (exp t - 1)
noncomputable def mean (P : Data) (t : ℝ) :=
  packet t * degreeMean P (exp t - 1)
noncomputable def Q (P : Data) (y : ℝ) := y^P.m * mom P 0 y
noncomputable def psi (P : Data) (z : ℝ) := log (Q P (exp (exp z) - 1))
variable (P : Data) {y t : ℝ}
theorem pos_base (hy : 0 ≤ y) : 0 < mom P 0 y := by
  apply Finset.sum_pos'
  · intro i hi
    have h := P.an i (by simpa using Finset.mem_range.mp hi)
    positivity
  · exact ⟨0, by simp, by simpa using P.a0⟩
theorem mom_nonneg (j : ℕ) (hy : 0 ≤ y) : 0 ≤ mom P j y := by
  apply Finset.sum_nonneg
  intro i hi
  have h := P.an i (by simpa using Finset.mem_range.mp hi)
  positivity
theorem mom_deriv (j : ℕ) (hy : 0 < y) :
    HasDerivAt (mom P j) (mom P (j+1) y / y) y := by
  unfold mom
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have he : (i:ℝ)^(j+1) * P.a i * y^i * y⁻¹ =
      (i:ℝ)^j * P.a i * ((i:ℝ) * y^(i-1)) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ, pow_succ y, Nat.add_sub_cancel]
      field_simp
  rw [he]
  exact (hasDerivAt_pow i y).const_mul _
theorem variance (hy : 0 < y) :
    0 ≤ mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
  let u := mom P 1 y / mom P 0 y
  have h : 0 ≤ mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y := by
    unfold mom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    have ha := P.an i (by simpa using Finset.mem_range.mp hi)
    convert mul_nonneg (sq_nonneg ((i:ℝ)-u)) (mul_nonneg ha (pow_nonneg hy.le i)) using 1
    ring
  have h0 := pos_base P hy.le
  have e : (mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y) * mom P 0 y =
      mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
    unfold u
    field_simp
    ring
  rw [← e]
  exact mul_nonneg h h0.le
theorem degree_deriv (hy : 0 < y) :
    ∃ D, HasDerivAt (degreeMean P) D y ∧ 0 ≤ D := by
  have h0 := pos_base P hy.le
  refine ⟨_, ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) h0.ne').const_add (P.m:ℝ), ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have h : 0 ≤ (mom P 2 y * mom P 0 y - (mom P 1 y)^2) / y :=
    div_nonneg (variance P hy) hy.le
  convert h using 1
  ring
theorem degree_bounds (hy : 0 ≤ y) :
    (P.m:ℝ) ≤ degreeMean P y ∧ degreeMean P y ≤ (P.m:ℝ) + P.r := by
  have h0 := pos_base P hy
  unfold degreeMean
  refine ⟨le_add_of_nonneg_right (div_nonneg (mom_nonneg P 1 hy) h0.le),
    add_le_add_right ?_ _⟩
  rw [div_le_iff₀ h0]
  unfold mom
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have le : i ≤ P.r := by simpa using Finset.mem_range.mp hi
  have hr : (i:ℝ) ≤ (P.r:ℝ) := by exact_mod_cast le
  simpa only [pow_one, pow_zero, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hr (mul_nonneg (P.an i le) (pow_nonneg hy i))
theorem pos_y (ht : 0 < t) : 0 < exp t - 1 := by linarith [Real.add_one_le_exp t]
theorem packet_bounds (ht : 0 < t) : t ≤ packet t ∧ packet t ≤ exp t := by
  have hy := pos_y ht
  unfold packet
  rw [le_div_iff₀ hy, div_le_iff₀ hy]
  exact ⟨by linarith, by nlinarith [Real.add_one_le_exp t, exp_pos t]⟩
theorem packet_deriv (ht : 0 < t) :
    ∃ D, HasDerivAt packet D t ∧ 0 < D := by
  have hy := pos_y ht
  refine ⟨_, ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne', ?_⟩
  apply div_pos _ (sq_pos_of_pos hy)
  have he := mul_pos (exp_pos t) (sub_pos.mpr (Real.add_one_lt_exp ht.ne'))
  linarith
theorem mean_deriv (ht : 0 < t) : ∃ D, HasDerivAt (mean P) D t ∧ 0 < D := by
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y ht)
  obtain ⟨p, hp, hp'⟩ := packet_deriv ht
  have hg : 0 < degreeMean P (exp t - 1) :=
    lt_of_lt_of_le (by exact_mod_cast P.mpos) (degree_bounds P (pos_y ht).le).1
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  refine ⟨_, hp.fun_mul der, ?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hg)
    (mul_nonneg (ht.le.trans (packet_bounds ht).1) (mul_nonneg hd' (exp_pos t).le))
theorem mean_strict : StrictMonoOn (mean P) (Ioi (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    obtain ⟨_, h, _⟩ := mean_deriv P hx
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨d, h, hd⟩ := mean_deriv P (interior_subset hx)
    rwa [h.deriv]
theorem mean_bounds (ht : 0 < t) :
    (P.m:ℝ) * packet t ≤ mean P t ∧ mean P t ≤ ((P.m:ℝ)+P.r) * packet t := by
  have hp := ht.le.trans (packet_bounds ht).1
  have h := degree_bounds P (pos_y ht).le
  rw [mean, mul_comm (packet t)]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hp, mul_le_mul_of_nonneg_right h.2 hp⟩
theorem mean_ge (ht : 0 < t) : t ≤ mean P t := by
  have hm : 1 ≤ (P.m:ℝ) := by exact_mod_cast P.mpos
  have h := (packet_bounds ht).1
  exact h.trans ((le_mul_of_one_le_left (ht.le.trans h) hm).trans (mean_bounds P ht).1)
theorem degree_zero : degreeMean P 0 = (P.m:ℝ) := by
  have h : mom P 1 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp
  simp [degreeMean, h]
theorem degree_cont : ContinuousAt (degreeMean P) 0 := by
  have cont (j : ℕ) : Continuous (mom P j) := by
    unfold mom
    fun_prop
  exact continuousAt_const.add (((cont 1).continuousAt).div
    (cont 0).continuousAt (pos_base P le_rfl).ne')
theorem mean_small {u : ℝ} (hu : (P.m:ℝ) < u) :
    ∃ t, 0 < t ∧ mean P t < u := by
  have hc : ContinuousAt (fun x => exp x * degreeMean P (exp x - 1)) 0 := by
    have e : ContinuousAt (degreeMean P) (exp 0 - 1) := by simpa using degree_cont P
    have d : ContinuousAt (fun x => exp x - 1) 0 := by fun_prop
    have ec : ContinuousAt (degreeMean P ∘ (fun x => exp x - 1)) 0 := e.comp (f := fun x => exp x - 1) (x := 0) d
    exact continuous_exp.continuousAt.mul ec
  have h0 : exp 0 * degreeMean P (exp 0 - 1) < u := by simpa [degree_zero] using hu
  have h := (hc.eventually (gt_mem_nhds h0))
  have hx : ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), exp x * degreeMean P (exp x-1) < u :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hp, hb⟩ := (Filter.Eventually.and
    (show ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), 0 < x from self_mem_nhdsWithin) hx).exists
  have hg := (degree_bounds P (pos_y hp).le).1
  exact ⟨x, hp, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (packet_bounds hp).2
    ((Nat.cast_nonneg _).trans hg)) hb⟩
theorem mean_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! t, 0 < t ∧ mean P t = u := by
  obtain ⟨l, hl, hlow⟩ := mean_small P hu
  have hu' := (mean_ge P hl).trans hlow.le
  have hhi := mean_ge P (hl.trans_le hu')
  have hc : ContinuousOn (mean P) (Icc l u) := by
    intro x hx
    obtain ⟨_, hd, _⟩ := mean_deriv P (hl.trans_le hx.1)
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu' hc (show u ∈ Icc _ _ from ⟨hlow.le, hhi⟩)
  have ht' := hl.trans_le ht.1
  exact ⟨t, ⟨ht', he⟩, fun v hv => (mean_strict P).injOn hv.1 ht' (hv.2.trans he.symm)⟩
theorem Q_deriv (hy : 0 < y) :
    HasDerivAt (Q P) (Q P y * degreeMean P y / y) y := by
  have h0 := pos_base P hy.le
  have he : y^(P.m-1) * y = y^P.m := by
    rw [← pow_succ, Nat.sub_add_cancel P.mpos]
  have eq : Q P y * degreeMean P y / y =
      (↑P.m * y^(P.m-1)) * mom P 0 y + y^P.m * (mom P 1 y / y) := by
    unfold Q degreeMean
    rw [← he]
    field_simp
  rw [eq]
  exact (hasDerivAt_pow P.m y).fun_mul (mom_deriv P 0 hy)
theorem psi_deriv (z : ℝ) : HasDerivAt (psi P) (mean P (exp z)) z := by
  have hy := pos_y (exp_pos z)
  have hp : 0 < Q P (exp (exp z)-1) := mul_pos (pow_pos hy _) (pos_base P hy.le)
  have h1 := ((hasDerivAt_exp (exp z)).comp z (hasDerivAt_exp z)).sub_const 1
  have h2 := (Q_deriv P hy).comp z h1
  have h3 := h2.log hp.ne'
  have eq : mean P (exp z) =
      (Q P (exp (exp z)-1) * degreeMean P (exp (exp z)-1) / (exp (exp z)-1) *
        (exp (exp z) * exp z)) / Q P (exp (exp z)-1) := by
    unfold mean packet
    field_simp
  rw [eq]
  exact h3
theorem psi_second_pos (z : ℝ) : 0 < deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, hp⟩ := mean_deriv P (exp_pos z)
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv]
  exact mul_pos hp (exp_pos z)
theorem saddle_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! z, deriv (psi P) z = u := by
  obtain ⟨t, ⟨ht, he⟩, huniq⟩ := mean_unique P hu
  refine ⟨log t, ?_, ?_⟩
  · change deriv (psi P) (log t) = u
    rw [(psi_deriv P _).deriv, Real.exp_log ht, he]
  · intro z hz
    rw [(psi_deriv P _).deriv] at hz
    exact exp_injective ((huniq (exp z) ⟨exp_pos z, hz⟩).trans (exp_log ht).symm)
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
theorem factor_pos (ht : 0 < t) : 0 < factor t := by
  rw [factor, exp_neg, ← div_eq_mul_inv, sub_pos, div_lt_iff₀ (exp_pos t)]
  linarith [add_one_lt_exp ht.ne']
theorem factor_mono (h₀ : 0 < t₀) (ht : t₀ ≤ t) : factor t₀ ≤ factor t := by
  have h : 1+t ≤ (1+t₀) * exp (t-t₀) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (t-t₀)) (by linarith : 0 ≤ 1+t₀)
    nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr ht)]
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos t₀)] at h
  unfold factor
  rw [exp_neg, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact sub_le_sub_left ((div_le_div_iff₀ (exp_pos t) (exp_pos t₀)).mpr h) 1
theorem packet_exact (ht : 0 < t) :
    HasDerivAt packet (factor t * (exp t / (exp t - 1))^2) t := by
  have hy := pos_y ht
  have he : factor t * (exp t / (exp t - 1))^2 =
      ((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) / (exp t - 1)^2 := by
    rw [factor, exp_neg]
    have hp := exp_pos t
    field_simp
    ring
  rw [he]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem packet_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    factor t₀ ≤ deriv packet t := by
  have hp := h₀.trans_le ht
  have h : 1 ≤ exp t / (exp t - 1) := by
    rw [le_div_iff₀ (pos_y hp)]
    linarith
  rw [(packet_exact hp).deriv]
  exact (factor_mono h₀ ht).trans (le_mul_of_one_le_right (factor_pos hp).le
    (one_le_pow₀ h))
variable (P : Data)
theorem mean_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * factor t₀ ≤ deriv (mean P) t := by
  have hp := h₀.trans_le ht
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y hp)
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  have hpacket := (packet_exact hp).differentiableAt.hasDerivAt
  have he : HasDerivAt (mean P)
      (deriv packet t * degreeMean P (exp t - 1) + packet t * (d * exp t)) t :=
    hpacket.fun_mul der
  rw [he.deriv, mul_comm (P.m:ℝ)]
  refine le_add_of_le_of_nonneg ?_ ?_
  · exact mul_le_mul (packet_lower h₀ ht) (degree_bounds P (pos_y hp).le).1
      (Nat.cast_nonneg _) ((factor_pos h₀).le.trans (packet_lower h₀ ht))
  · exact mul_nonneg (hp.le.trans (packet_bounds hp).1) (mul_nonneg hd' (exp_pos t).le)
theorem psi_lower (z : ℝ) (h₀ : 0 < t₀) (ht : t₀ ≤ exp z) :
    (P.m : ℝ) * exp z * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, _⟩ := mean_deriv P (exp_pos z)
  have h := mean_lower P h₀ ht
  rw [hd.deriv] at h
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (exp_pos z).le
theorem variance_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * t * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) (log t) := by
  have hp := h₀.trans_le ht
  simpa only [exp_log hp] using psi_lower P (log t) h₀ (by rwa [exp_log hp])
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
noncomputable section
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
theorem nonzero (p : Polynomial ℕ) (h : 0 < p.eval 0) : p ≠ 0 := by
  intro e
  simp [e] at h
theorem pair_shape (j : ℕ) :
    (pair j).1.natDegree = j ∧ (pair j).2.natDegree = j ∧
    (pair j).1.eval 0 = 2 ∧ 0 < (pair j).2.eval 0 := by
  induction j with
  | zero => norm_num [pair]
  | succ j ih =>
    obtain ⟨d,e,h,k⟩ := ih
    have t : (X * (pair j).2).natDegree = j+1 := by
      rw [natDegree_X_mul (nonzero _ k),e]
    have q : (X * (pair j).2 + (pair j).1).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), t]
    have r : (X * (pair j).2 + (pair j).1 + (pair j).2).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), q]
    refine ⟨q,r,?_,?_⟩ <;> simp [pair,h]
theorem cycle_formula (j : ℕ) (y : ℝ) :
    LogSwitch.cycle y (2*j) = y^j * ev (pair j).1 y ∧
    LogSwitch.cycle y (2*j+1) = y^(j+1) * ev (pair j).2 y := by
  simp only [LogSwitch.cycle_trace]
  induction j with
  | zero => norm_num [LogSwitch.trace,LogSwitch.transfer,ev,pair]
  | succ j ih =>
    obtain ⟨he,ho⟩ := ih
    have hr := LogSwitch.trace_step y (2*j+1)
    rw [show 2*j+1+1=2*j+2 by omega,LogSwitch.trace_step y (2*j),ho,he] at hr
    rw [Nat.mul_succ,show 2*j+2+1=2*j+1+2 by omega,hr,LogSwitch.trace_step,ho,he]
    simp only [pair,ev,eval₂_add,eval₂_mul,eval₂_X,pow_succ]
    constructor <;> ring
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
theorem factors_shape (g : List ℕ) (hg : even g) :
    g.sum % 2 = 0 ∧ (factors g).natDegree = g.sum / 2 ∧
    (factors g).eval 0 = 2 ^ g.length ∧
    ∀ y : ℝ, LogSwitch.coverProduct y g = y^(g.sum/2) * ev (factors g) y := by
  induction g with
  | nil => simp [factors, LogSwitch.coverProduct, ev]
  | cons j g ih =>
    obtain ⟨hj,_⟩ := hg j List.mem_cons_self
    obtain ⟨he,d,h,f⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    obtain ⟨dk,_,hk,_⟩ := pair_shape (j/2)
    have nz := nonzero (factors g) (by rw [h]; positivity)
    have nk := nonzero (pair (j/2)).1 (by rw [hk]; decide)
    rw [List.sum_cons,show (j+g.sum)/2=j/2+g.sum/2 by omega]
    change _ ∧ ((pair (j/2)).1 * factors g).natDegree = _ ∧
      ((pair (j/2)).1 * factors g).eval 0 = _ ∧ _
    rw [natDegree_mul nk nz,dk,d,eval_mul,hk,h,List.length_cons,pow_succ,mul_comm 2]
    refine ⟨by omega,rfl,rfl,?_⟩
    intro y
    have q := (cycle_formula (j/2) y).1
    rw [show 2*(j/2)=j by omega] at q
    change LogSwitch.cycle y j * LogSwitch.coverProduct y g =
      y^(j/2+g.sum/2) * ev ((pair (j/2)).1 * factors g) y
    rw [q,f,pow_add]
    simp only [ev,eval₂_mul]
    ring
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
theorem data (l : ℕ) (g : List ℕ) (hg : even g) (hn : 0 < 2*l + g.sum) :
    ∃ P : SaddleReal.Data, P.m=l+g.sum/2 ∧ P.r=g.sum/2 ∧
      (∀ y, SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g) ∧
      SaddleReal.psi P = field l g := by
  obtain ⟨he,d,h,f⟩ := factors_shape g hg
  let P : SaddleReal.Data :=
    ⟨l+g.sum/2, (factors g).natDegree, fun i => ((factors g).coeff i:ℝ),
      by omega, by rw [coeff_zero_eq_eval_zero,h]; positivity, fun _ _ => by positivity⟩
  have q (y : ℝ) : SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g := by
    rw [f]
    simp only [SaddleReal.Q,SaddleReal.mom,P,ev,eval₂_eq_sum_range,
      pow_zero,one_mul,pow_add,mul_assoc]
    rfl
  exact ⟨P,rfl,d,q,funext fun z => congrArg log (q (exp (exp z)-1))⟩
theorem real_axis (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) :
    (∀ α : ℝ, 1/2 < α → ∃! z, deriv (field l g) z = n*α) ∧
    (∀ z, 0 < deriv (deriv (field l g)) z) ∧ StrictMono (deriv (field l g)) ∧
    ∀ z, (n:ℝ)/2 * SaddleReal.packet (exp z) ≤ deriv (field l g) z ∧
      deriv (field l g) z ≤ ((n:ℝ)-l) * SaddleReal.packet (exp z) := by
  obtain ⟨P,m,r,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have a : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have b : (P.m:ℝ)+P.r = (n:ℝ)-l := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show P.m+P.r+l=n by omega)
  rw [← q]
  refine ⟨fun α ha => SaddleReal.saddle_unique P ?_,SaddleReal.psi_second_pos P,?_,?_⟩
  · rw [a,div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  · intro x y hxy
    rw [(SaddleReal.psi_deriv P x).deriv,(SaddleReal.psi_deriv P y).deriv]
    exact SaddleReal.mean_strict P (exp_pos x) (exp_pos y) (exp_lt_exp.mpr hxy)
  · intro z
    rw [(SaddleReal.psi_deriv P z).deriv,← a,← b]
    exact SaddleReal.mean_bounds P (exp_pos z)
theorem root_cap (y : ℝ) (hy : 0 < y) :
    LogSwitch.U y ≤ √y * exp (√y) := by
  have h := Real.sq_sqrt hy.le
  have k : √(y^2+4*y) ≤ y+2*√y := by
    have s := Real.sq_sqrt (show 0 ≤ y^2+4*y by positivity)
    nlinarith [Real.sqrt_nonneg y, show 0 ≤ y*√y by positivity]
  unfold LogSwitch.U
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (√y)) (Real.sqrt_nonneg y)]
theorem single_cap (t : ℝ) (ht : 0 < t) (j : ℕ) :
    2*t^j ≤ LogSwitch.cycle (exp t-1) (2*j) ∧
    LogSwitch.cycle (exp t-1) (2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√(exp t-1))) := by
  let y := exp t-1
  have hy : 0 < y := SaddleReal.pos_y ht
  have hty : t ≤ y := by unfold y; linarith [Real.add_one_le_exp t]
  have hyv : y ≤ t * exp t := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    unfold y
    linarith
  obtain ⟨hu,hv,_,_⟩ := LogSwitch.root_bounds hy
  obtain ⟨sum,prod,_⟩ := LogSwitch.root_relations hy
  rw [LogSwitch.cycle_trace,LogSwitch.trace_roots hy]
  let u := LogSwitch.U y
  let v := -LogSwitch.V y
  have vp : 0 < v := neg_pos.mpr hv
  have vu : v ≤ u := by unfold v u; linarith
  have eq : u*v=y := by unfold u v; rw [mul_neg,prod,neg_neg]
  have ht' : 2*t^j ≤ 2*y^j := by gcongr
  have vv : LogSwitch.V y^(2*j)=v^(2*j) := by unfold v; rw [pow_mul,pow_mul,neg_sq]
  rw [vv]
  constructor
  · apply ht'.trans
    change 2*y^j ≤ u^(2*j)+v^(2*j)
    rw [← eq,mul_pow,mul_comm 2 j,pow_mul,pow_mul]
    nlinarith [sq_nonneg (u^j-v^j)]
  · have he : u^2 ≤ t * exp (t+2*√y) := by
      have hh := pow_le_pow_left₀ hu.le (root_cap y hy) 2
      rw [mul_pow,Real.sq_sqrt hy.le,← Real.exp_natCast_mul] at hh
      norm_num at hh
      exact hh.trans (by rw [Real.exp_add t, ← mul_assoc]; gcongr)
    have hp := pow_le_pow_left₀ (sq_nonneg u) he j
    rw [← pow_mul,mul_pow,← Real.exp_natCast_mul] at hp
    have hq := pow_le_pow_left₀ vp.le vu (2*j)
    change u^(2*j)+v^(2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√y))
    linarith
def remTerm (t : ℝ) := t+2*√(exp t-1)
theorem mono_low (l : ℕ) (t : ℝ) (ht : 0 < t) :
    t^l ≤ (exp t-1)^l ∧ (exp t-1)^l ≤ t^l*exp ((l:ℝ)*remTerm t) := by
  have h : t ≤ exp t-1 := by linarith [Real.add_one_le_exp t]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
  have k : exp t-1 ≤ t * exp (remTerm t) := by
    apply le_trans (b := t*exp t) (by linarith)
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact exp_le_exp.mpr (by unfold remTerm; linarith [Real.sqrt_nonneg (exp t-1)])
  rw [Real.exp_natCast_mul,← mul_pow]
  exact ⟨pow_le_pow_left₀ ht.le h l,pow_le_pow_left₀ (ht.le.trans h) k l⟩
theorem global_cap (l : ℕ) (g : List ℕ) (hg : even g) (t : ℝ) (ht : 0 < t) :
    let m := l + g.sum/2
    let A := (2:ℝ)^g.length * t^m
    let B := (exp t-1)^l * LogSwitch.coverProduct (exp t-1) g
    A ≤ B ∧ B ≤ A * exp ((m:ℝ)*remTerm t) := by
  dsimp only
  induction g with
  | nil => simpa [LogSwitch.coverProduct] using mono_low l t ht
  | cons j g ih =>
    have he := (hg j List.mem_cons_self).1
    obtain ⟨lo,hi⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    have hc := single_cap t ht (j/2)
    rw [show 2*(j/2)=j by omega] at hc
    rw [List.sum_cons,List.length_cons,show l+(j+g.sum)/2=j/2+(l+g.sum/2) by omega,
      Nat.cast_add,add_mul,Real.exp_add,pow_add,pow_succ]
    have hB := (show (0:ℝ) ≤ 2^g.length * t^(l+g.sum/2) by positivity).trans lo
    have hC := (show (0:ℝ) ≤ 2*t^(j/2) by positivity).trans hc.1
    change _ ≤ (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ∧
      (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ≤ _
    constructor
    · convert mul_le_mul hc.1 lo (by positivity) hC using 1 <;> ring
    · unfold remTerm at *
      convert mul_le_mul hc.2 hi hB (by positivity) using 1 <;> ring
theorem field_cap (l : ℕ) (g : List ℕ) (hg : even g) (z : ℝ) :
    let m := ((l+g.sum/2:ℕ):ℝ)
    let s := g.length * log 2 + m*z
    s ≤ field l g z ∧ field l g z ≤ s + m * remTerm (exp z) := by
  dsimp only
  obtain ⟨lo,hi⟩ := global_cap l g hg (exp z) (exp_pos _)
  have pos : (0:ℝ) < 2^g.length * exp z^(l+g.sum/2) := by positivity
  have h := Real.log_le_log pos lo
  have k := Real.log_le_log (pos.trans_le lo) hi
  rw [Real.log_mul pos.ne' (exp_pos _).ne', Real.log_exp] at k
  rw [Real.log_mul (by positivity : (2:ℝ)^g.length ≠ 0) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at h k
  exact ⟨h,k⟩
theorem upper_mean (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) (z : ℝ) :
    deriv (field l g) z ≤ (n:ℝ)/2 * (1+remTerm (exp z * exp 1)) := by
  obtain ⟨P,_,_,_,e⟩ := data l g hg (by omega)
  have df : Differentiable ℝ (field l g) := by
    rw [← e]
    exact fun z => (SaddleReal.psi_deriv P z).differentiableAt
  obtain ⟨c,hc,hv⟩ := exists_deriv_eq_slope (field l g)
    (show z < z+1 by linarith) df.continuous.continuousOn df.differentiableOn
  have lt := (real_axis l g hg hn hn').2.2.1 hc.1
  rw [show z+1-z=1 by ring,div_one] at hv
  have he := (factors_shape g hg).1
  have hm : ((l+g.sum/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show (l+g.sum/2)*2=n by omega)
  have lo := (field_cap l g hg z).1
  have hi := (field_cap l g hg (z+1)).2
  rw [hm] at lo hi
  rw [exp_add] at hi
  linarith
theorem uniformly_positive {a : ℝ} (ha : 1/2 < a) :
    ∃ u : ℝ, 0 < u ∧ ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l+g.sum=n →
    ∀ z : ℝ, n*a ≤ deriv (field l g) z → u ≤ exp z := by
  have cont : Continuous (fun t : ℝ => 1 + remTerm (t * exp 1)) := by unfold remTerm; fun_prop
  have lim := cont.continuousAt (x := 0)
  have h0 : 1 + remTerm (0 * exp 1) < 2*a := by
    simp only [zero_mul,remTerm,exp_zero,sub_self,Real.sqrt_zero,mul_zero,add_zero]
    linarith
  obtain ⟨u,hu,hl⟩ := (Filter.Eventually.and
    (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)
    ((lim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0))).exists
  refine ⟨u,hu,?_⟩
  intro l g hg n hn hn' z hz
  by_contra! hlt
  have hu' := log_lt_log (exp_pos z) hlt
  rw [log_exp] at hu'
  have ht := (real_axis l g hg hn hn').2.2.1 hu'
  have hm := upper_mean l g hg hn hn' (log u)
  rw [exp_log hu] at hm
  change 1 + remTerm (u*exp 1) < 2*a at hl
  linarith [mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ)<n)]
theorem packet_linear {t : ℝ} (ht : 0 < t) : SaddleReal.packet t ≤ 1+t := by
  rw [SaddleReal.packet,div_le_iff₀ (SaddleReal.pos_y ht)]
  linarith [Real.add_one_le_exp t]
theorem compare_t (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) {z α : ℝ} (hz : deriv (field l g) z = n*α) :
    α ≤ 1+exp z ∧ exp z ≤ 2*α := by
  obtain ⟨lo,hi⟩ := (real_axis l g hg hn hn').2.2.2 z
  have ht := exp_pos z
  have hp := (SaddleReal.packet_bounds ht).1
  have nh : (0:ℝ) < n := by positivity
  have hq : (n:ℝ)-l ≤ n := sub_le_self _ (by positivity)
  have h1 := mul_le_mul hq (packet_linear ht) (ht.le.trans hp) nh.le
  have h2 := mul_le_mul_of_nonneg_left hp nh.le
  constructor
  · apply le_of_mul_le_mul_left _ nh
    linarith
  · apply le_of_mul_le_mul_left _ nh
    linarith
theorem real_uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ c v : ℝ, 0 < c ∧ 0 < v ∧ ∀ (l : ℕ) (g : List ℕ), even g →
      ∀ n : ℕ, 0 < n → 2*l+g.sum=n → ∀ α : ℝ, a ≤ α →
      (∃! z, deriv (field l g) z = n*α) ∧
      ∀ z : ℝ, deriv (field l g) z = n*α →
        c*(1+α) ≤ exp z ∧ exp z ≤ 2*α ∧
        v*n*(1+α) ≤ deriv (deriv (field l g)) z := by
  obtain ⟨u,hu,ub⟩ := uniformly_positive ha
  let c := u/(2+u)
  have hc : 0 < c := by unfold c; positivity
  let b := VarianceLower.factor u
  have hb : 0 < b := VarianceLower.factor_pos hu
  refine ⟨c,c*b/2,hc,by positivity,?_⟩
  intro l g hg n hn hn' α hα
  refine ⟨(real_axis l g hg hn hn').1 α (ha.trans_le hα), ?_⟩
  intro z hz
  have ht := ub l g hg n hn hn' z (by rw [hz]; gcongr)
  obtain ⟨h₁,h₂⟩ := compare_t l g hg hn hn' hz
  have low : c*(1+α) ≤ exp z := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hu.le]
  obtain ⟨P,m,_,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have hhalf : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have h := VarianceLower.psi_lower P z hu ht
  rw [q,hhalf] at h
  refine ⟨low,h₂,le_trans ?_ h⟩
  change _ ≤ (n:ℝ)/2 * exp z * b
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ (n:ℝ)*b by positivity)]
end
end Coupon.SaddleFamily
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
theorem diff_coord (f : ℕ → ℝ) (k a : ℕ) :
    diff (k+1) (fun b => (b:ℝ)*f b) a =
      (a:ℝ) * diff (k+1) f a + (k+1 : ℝ) * diff k f (a+1) := by
  induction k generalizing a with
  | zero => simp [diff]; ring
  | succ k ih =>
    rw [diff, ih, ih]
    simp only [diff]
    push_cast
    ring
theorem diff_one (k a : ℕ) : diff k (fun _ => 1) a = if k = 0 then 1 else 0 := by
  induction k generalizing a with
  | zero => simp [diff]
  | succ k ih => simp [diff, ih]
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
theorem diff_pow (d k : ℕ) : diff k (fun b => (b:ℝ)^d) 0 =
    (k.factorial : ℝ) * (stirling d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, diff_one, stirling]
    cases k <;> simp
  | succ d ih =>
    cases k with
    | zero => simp [diff, stirling]
    | succ k =>
      simp only [pow_succ']
      rw [diff_coord (fun b => (b:ℝ)^d) k 0, Nat.cast_zero, zero_mul, zero_add,
        show diff k (fun b => (b:ℝ)^d) (0+1) =
          diff (k+1) (fun b => (b:ℝ)^d) 0 + diff k (fun b => (b:ℝ)^d) 0 by
            rw [diff, sub_add_cancel], ih, ih, stirling, Nat.factorial_succ]
      push_cast
      ring
theorem diff_hasSum (k a : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => diff k (fun b => (b:ℝ)^d) a * t^d / d.factorial)
      (exp ((a:ℝ)*t) * (exp t - 1)^k) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, mul_one, Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp ((a:ℝ)*t)).congr_fun ?_
    intro d
    rw [diff, mul_pow]
  | succ k ih =>
    have e : exp (((a+1:ℕ):ℝ)*t) * (exp t - 1)^k - exp ((a:ℝ)*t) * (exp t - 1)^k =
        exp ((a:ℝ)*t) * (exp t - 1)^(k+1) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, pow_succ]
      ring
    rw [← e]
    refine ((ih (a+1)).sub (ih a)).congr_fun ?_
    intro d
    rw [diff, sub_mul, sub_div]
theorem onto_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => (k.factorial:ℝ) * (stirling d k : ℝ) * t^d / d.factorial)
      ((exp t - 1)^k) := by
  simpa only [diff_pow, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using diff_hasSum k 0 t
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
theorem law_real (law : CountLaw n r m W) (d : ℕ) :
    (W d:ℝ) = ∑ j ∈ range (r+1), (m j:ℝ) * (n-j).factorial * stirling d (n-j) := by
  rw [law d, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  simp only [Nat.cast_mul]
theorem count_hasSum (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (W d:ℝ) * t^d / d.factorial) (Q n r m (exp t - 1)) := by
  let f : ℕ → ℕ → ℝ := fun j d =>
    (m j:ℝ) * (((n-j).factorial:ℝ) * (stirling d (n-j) : ℝ) * t^d / d.factorial)
  have e : ∀ j ∈ range (r+1), HasSum (f j) ((m j:ℝ) * (exp t - 1)^(n-j)) :=
    fun j _ => (onto_hasSum (n-j) t).mul_left _
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [law_real law d, div_eq_mul_inv, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  unfold f
  ring
theorem probability_hasSum (hn : 0 < n) (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (n:ℝ)^d * probability n W d * t^d / d.factorial)
      (Q n r m (exp t - 1)) := by
  refine (count_hasSum law t).congr_fun ?_
  intro d
  rw [probability, mul_div_cancel₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr hn.ne') : (n:ℝ)^d ≠ 0)]
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
theorem atom_formula (p : ℝ) (A M : List ℕ)
    (hm : A.filter (fun i => decide (i ∈ M)) = M) :
    atom p A M = p^(A.length-M.length) * (1-p)^M.length := by
  have h (L : List ℕ) :
      (L.filter fun i => decide (i ∈ M)).length +
      (L.filter fun i => decide (i ∉ M)).length = L.length := by
    induction L with
    | nil => simp
    | cons i L ih => by_cases hi : i ∈ M <;> simp [hi] at ih ⊢ <;> omega
  have c := h A
  rw [hm] at c
  have z : (A.filter fun i => decide (i ∉ M)).length = A.length - M.length := by omega
  have e (L : List ℕ) (w : ℝ) : (L.map fun _ => w).prod = w^L.length := by
    rw [show (fun _ : ℕ => w) = Function.const ℕ w by rfl, List.map_const, List.prod_replicate]
  rw [atom, List.prod_map_ite, hm, e, e, z, mul_comm]
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
theorem hist_cons (L : List (List ℕ)) (M : List ℕ) (j : ℕ) :
    (hist (M::L) j : ℝ) = (if M.length = j then 1 else 0) + (hist L j : ℝ) := by
  by_cases h : M.length = j <;> simp [hist, h, add_comm]
theorem by_size (L : List (List ℕ)) (w : ℕ → ℝ)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    (L.map fun M => w M.length).sum = ∑ j ∈ range (r+1), (hist L j:ℝ) * w j := by
  induction L with
  | nil => simp [hist]
  | cons M L ih =>
    have h : M.length ∈ range (r+1) := mem_range.mpr (Nat.lt_succ_of_le (bound M (by simp)))
    rw [List.map_cons, List.sum_cons, ih (fun x hx => bound x (by simp [hx]))]
    simp only [hist_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, ite_eq_left h]
theorem group_atoms (A : List ℕ) (L : List (List ℕ)) (p : ℝ)
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    event p A L = ∑ j ∈ range (r+1),
      (hist L j:ℝ) * (p^(A.length-j) * (1-p)^j) := by
  rw [← by_size L (fun j => p^(A.length-j) * (1-p)^j) bound, event]
  exact congrArg List.sum (List.map_congr_left fun M hM => atom_formula p A M (hm M hM))
theorem cutoff_length (L : List (List ℕ)) (cut : ∀ j, r < j → hist L j = 0)
    (M : List ℕ) (hM : M ∈ L) : M.length ≤ r := by
  by_contra! h
  have q : 0 < hist L M.length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hM, by simp⟩)
  exact q.ne' (cut M.length h)
theorem exp_atom (t : ℝ) (j : ℕ) (hj : j ≤ n) :
    (1-exp (-t))^(n-j) * (1-(1-exp (-t)))^j =
      exp (-(n:ℝ)*t) * (exp t - 1)^(n-j) := by
  have h : 1-exp (-t) = exp (-t) * (exp t - 1) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [sub_sub_cancel, h, mul_pow, neg_mul, ← mul_neg, Real.exp_natCast_mul n (-t)]
  have z : exp (-t)^n = exp (-t)^(n-j) * exp (-t)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [z]
  ring
theorem keep_range {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1-exp (-t) ∧ 1-exp (-t) ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    sub_le_self _ (Real.exp_pos _).le⟩
theorem event_formula (A : List ℕ) (L : List (List ℕ))
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0)
    (hr : r ≤ A.length) (t : ℝ) :
    event (1-exp (-t)) A L = exp (-(A.length:ℝ)*t) * Q A.length r m (exp t - 1) := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [group_atoms A L _ hm bound, Q, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [counts j, exp_atom t j (show j ≤ A.length by omega)]
  ring
theorem Q_by_support (n : ℕ) (L : List (List ℕ)) (counts : ∀ j, hist L j = m j)
    (cut : ∀ j, r < j → m j = 0) (y : ℝ) :
    Q n r m y = (L.map fun M => y^(n-M.length)).sum := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [by_size L (fun j => y^(n-j)) bound, Q]
  simp only [counts]
theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A M : List ℕ) :
    0 ≤ atom p A M := by
  induction A with
  | nil => simp [atom]
  | cons x A ih =>
    change 0 ≤ (if x ∈ M then 1-p else p) * atom p A M
    exact mul_nonneg (by split; exact sub_nonneg.mpr hq; exact hp) ih
theorem event_total (sets : List ℕ → List (List ℕ))
    (base : sets [] = [[]])
    (step : ∀ x A, sets (x::A) = sets A ++ (sets A).map (x :: ·))
    (sub : ∀ A M, M ∈ sets A → M.Sublist A)
    (A : List ℕ) (ha : A.Nodup) (p : ℝ) :
    event p A (sets A) = 1 := by
  unfold event
  induction A with
  | nil => simp [base, atom]
  | cons x A ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
    have h₀ : ((sets A).map fun M => atom p (x::A) M) =
        (sets A).map fun M => p * atom p A M := by
      apply List.map_congr_left
      intro M hM
      have h : x ∉ M := fun e => hx ((sub _ _ hM).subset e)
      simp [atom,h]
    have h₁ : (fun M => atom p (x::A) M) ∘ (x :: ·) = fun M => (1-p) * atom p A M := by
      funext M
      have t : atom p A (x::M) = atom p A M := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro i hi
        have ne : i ≠ x := by intro e; exact hx (e ▸ hi)
        simp [ne]
      change (if x ∈ x::M then 1-p else p) * atom p A (x::M) = _
      simp [t]
    rw [step, List.map_append, List.sum_append, List.map_map, h₀, h₁,
      List.sum_map_mul_left, List.sum_map_mul_left, ih ha]
    ring
end
end Coupon.WordSeries
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
theorem poisson_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ poisson t d := by
  unfold poisson
  positivity
theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have e : HasSum (fun d : ℕ => t^d / d.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h := e.mul_left (exp (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h
theorem positive_condition (ht : 0 < t) (d : ℕ) :
    0 < 1 - poisson t 0 ∧ positivePoisson t d =
      if d = 0 then 0 else poisson t d / (1 - poisson t 0) := by
  have hy := pos_y ht
  have e : 1 - poisson t 0 = exp (-t) * (exp t - 1) := by
    simp only [poisson, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [e]
  refine ⟨mul_pos (exp_pos _) hy, ?_⟩
  by_cases hd : d = 0
  · simp [hd, positivePoisson]
  · rw [positivePoisson, ite_eq_right hd, ite_eq_right hd, poisson,
      mul_div_mul_left _ _ (Real.exp_ne_zero _)]
theorem positive_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ positivePoisson t d := by
  have h := pos_y ht
  unfold positivePoisson
  split <;> positivity
theorem positive_pgf (t s : ℝ) :
    HasSum (fun d => positivePoisson t d * s^d) ((exp (t*s) - 1) / (exp t - 1)) := by
  have e : HasSum (fun d : ℕ => (t*s)^d / d.factorial) (exp (t*s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine ((e.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).div_const (exp t - 1)).congr_fun ?_
  intro d
  by_cases hd : d = 0
  · simp [hd,positivePoisson]
  · simp only [positivePoisson, ite_eq_right hd, sub_zero, mul_pow]
    ring
theorem positive_sum (ht : 0 < t) : HasSum (positivePoisson t) 1 := by
  simpa [div_self (pos_y ht).ne'] using positive_pgf t 1
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
theorem convolution_nonneg (ht : 0 < t) (k d : ℕ) : 0 ≤ convolution t k d := by
  induction k generalizing d with
  | zero => rw [convolution]; split <;> positivity
  | succ k ih =>
    rw [convolution]
    exact sum_nonneg fun j _ => mul_nonneg (ih _) (positive_nonneg ht _)
theorem convolution_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => convolution t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun ?_
    intro d
    by_cases h : d = 0 <;> simp [convolution,h]
  | succ k ih =>
    have e := positive_pgf t s
    have p := hasSum_sum_range_mul_of_summable_norm ih.summable.norm e.summable.norm
    rw [ih.tsum_eq, e.tsum_eq, ← pow_succ] at p
    refine p.congr_fun ?_
    intro d
    rw [convolution, sum_mul]
    apply sum_congr rfl
    intro j hj
    have c : s^j * s^(d-j) = s^d := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    conv_lhs => rw [← c]
    ring
theorem convolution_sum (ht : 0 < t) (k : ℕ) : HasSum (convolution t k) 1 := by
  simpa [div_self (pos_y ht).ne'] using convolution_pgf t 1 k
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
theorem B_pos (ht : 0 < t) : 0 < B P t :=
  mul_pos (pow_pos (pos_y ht) _) (pos_base P (pos_y ht).le)
theorem Q_expansion (y : ℝ) :
    Q P y = ∑ i ∈ range (P.r+1), P.a i * y^(P.m+i) := by
  rw [Q, mom, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add, pow_zero, one_mul]
  ring
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
theorem weight_nonneg (ht : 0 < t) (i : ℕ) (hi : i ∈ range (P.r+1)) :
    0 ≤ weight P t i :=
  div_nonneg (mul_nonneg (P.an i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (pow_nonneg (pos_y ht).le _)) (B_pos P ht).le
theorem weight_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i = 1 := by
  unfold weight
  rw [← sum_div, ← Q_expansion]
  exact div_self (B_pos P ht).ne'
theorem exponent_mean (ht : 0 < t) :
    ∑ i ∈ range (P.r+1), ((P.m+i:ℕ):ℝ) * weight P t i =
      degreeMean P (exp t - 1) := by
  have hy := pos_y ht
  have positive := pos_base P hy.le
  have e (i : ℕ) : ((P.m+i:ℕ):ℝ) * weight P t i = (P.m:ℝ)*weight P t i +
      (i:ℝ)^1 * P.a i * (exp t - 1)^i / mom P 0 (exp t - 1) := by
    rw [Nat.cast_add, pow_one, weight, B, Q, pow_add]
    field_simp
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, weight_sum P ht, mul_one, ← sum_div]
  rfl
def mass (t : ℝ) (d : ℕ) :=
  ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
theorem mass_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ mass P t d :=
  sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (convolution_nonneg ht _ _)
theorem mixture_pgf (ht : 0 < t) (s : ℝ) :
    HasSum (fun d => mass P t d * s^d) (B P (t*s) / B P t) := by
  let f (i d : ℕ) := weight P t i * (convolution t (P.m+i) d * s^d)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp (t*s)-1)^(P.m+i) / B P t) := by
    intro i _
    have y := pos_y ht
    have h := (convolution_pgf t s (P.m+i)).mul_left (weight P t i)
    have id : weight P t i * ((exp (t*s)-1) / (exp t-1))^(P.m+i) =
        P.a i * (exp (t*s)-1)^(P.m+i) / B P t := by
      rw [weight, div_pow]
      have e₀ := B_pos P ht
      field_simp
    rw [id] at h
    exact h
  rw [show B P (t*s) = _ from Q_expansion P (exp (t*s)-1), sum_div]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  simp only [mass, sum_mul, mul_assoc, f]
theorem mass_sum (ht : 0 < t) : HasSum (mass P t) 1 := by
  simpa [div_self (B_pos P ht).ne'] using mixture_pgf P ht 1
def coefficient (d : ℕ) : ℝ :=
  ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
theorem B_series (x : ℝ) :
    HasSum (fun d => coefficient P d * x^d) (B P x) := by
  let f (i d : ℕ) := P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) * x^d / d.factorial)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp x - 1)^(P.m+i)) :=
    fun i _ => (WordSeries.onto_hasSum (P.m+i) x).mul_left _
  rw [B, Q_expansion]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [coefficient, sum_mul]
  apply sum_congr rfl
  intro i _
  unfold f
  ring
theorem scalar_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ x, HasSum (fun d => a d * x^d) (f x)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  refine ⟨1, ?_, one_pos, ?_⟩
  · have h := (hs 1).summable.norm
    have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
      (by simpa [FormalMultilinearSeries.ofScalars_norm] using h)
    simpa using e
  · intro x _
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
theorem coefficient_taylor (d : ℕ) :
    coefficient P d = iteratedDeriv d (B P) 0 / d.factorial := by
  have h := scalar_series (B_series P)
  have an : AnalyticAt ℝ (B P) 0 := ⟨_,h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (h.eq_formalMultilinearSeries an.hasFPowerSeriesAt)) d
theorem mass_coefficient (ht : 0 < t) (d : ℕ) :
    mass P t d = t^d * coefficient P d / B P t := by
  have h (s : ℝ) : HasSum (fun k : ℕ => t^k * coefficient P k / B P t * s^k)
      (B P (t*s) / B P t) := by
    refine ((B_series P (t*s)).div_const (B P t)).congr_fun ?_
    intro k
    rw [mul_pow]
    ring
  have e := (scalar_series (mixture_pgf P ht)).eq_formalMultilinearSeries (scalar_series h)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e) d
theorem sum_integral {v : ℕ → ℝ} (hv : Integrable v Measure.count) :
    (∫ d, v d ∂Measure.count) = ∑' d, v d := by
  simp [integral_countable hv, measureReal_def]
theorem tilt_deriv {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (z : ℝ) :
    HasSum (fun d : ℕ => p d * d * exp ((d:ℝ)*z)) (deriv g z) := by
  let F (x : ℝ) (d : ℕ) := p d * exp ((d:ℝ) * x)
  let D (x : ℝ) (d : ℕ) := p d * d * exp ((d:ℝ) * x)
  have hF (x : ℝ) : Integrable (F x) Measure.count :=
    integrable_count_iff.mpr (hs x).summable.norm
  have eq : (fun x => ∫ d, F x d ∂Measure.count) = g := by
    funext x
    rw [sum_integral (hF x)]
    exact (hs x).tsum_eq
  have hd (d : ℕ) (x : ℝ) : HasDerivAt (fun u => F u d) (D x d) x := by
    have h := (((hasDerivAt_id' x).const_mul (d:ℝ)).exp).const_mul (p d)
    rw [mul_one, mul_comm (exp _) (d:ℝ), ← mul_assoc] at h
    exact h
  have dom (d : ℕ) (x : ℝ) (hx : x < z+1) : ‖D x d‖ ≤ ‖F (z+2) d‖ := by
    simp only [D,F,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),
      abs_of_pos (exp_pos _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ exp d * exp ((d:ℝ)*x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (d:ℝ)]) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
  obtain ⟨hi,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.count) (F := F) (F' := D) (bound := fun d => ‖F (z+2) d‖)
    (Iio_mem_nhds (show z < z+1 by linarith))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) (hF z)
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun d x hx => dom d x hx)
    (hF (z+2)).norm
    (Eventually.of_forall fun d x _ => hd d x)
  rw [eq, sum_integral hi] at hg
  rw [hg.deriv]
  exact (integrable_count_iff.mp hi).of_norm.hasSum
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
theorem G_zero (t : ℝ) : G P t 0 = 1 := by simp [G]
theorem G_sum (ht : 0 < t) (x : ℝ) :
    HasSum (fun d : ℕ => mass P t d * exp ((d:ℝ)*x)) (G P t x) := by
  have eq : G P t x = B P (t*exp x) / B P t := by
    rw [G, exp_sub, psi, psi, exp_add, exp_log ht]
    exact congrArg₂ (· / ·) (Real.exp_log (B_pos P (mul_pos ht (exp_pos x))))
      (Real.exp_log (B_pos P ht))
  rw [eq]
  simpa only [Real.exp_natCast_mul] using mixture_pgf P ht (exp x)
theorem G_deriv (t x : ℝ) :
    HasDerivAt (G P t) (G P t x * deriv (psi P) (log t+x)) x := by
  have e := ((psi_deriv P (log t+x)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).const_add (log t))).sub_const (psi P (log t))
  have h := e.exp
  rw [mul_one] at h
  exact h
theorem psi_twice (x : ℝ) : DifferentiableAt ℝ (deriv (psi P)) x := by
  have eq : deriv (psi P) = mean P ∘ exp := funext fun y => (psi_deriv P y).deriv
  obtain ⟨_,h,_⟩ := mean_deriv P (exp_pos x)
  rw [eq]
  exact (h.comp x (hasDerivAt_exp x)).differentiableAt
theorem G_first (t : ℝ) : deriv (G P t) 0 = deriv (psi P) (log t) := by
  rw [(G_deriv P t 0).deriv, G_zero, add_zero, one_mul]
theorem G_second (t : ℝ) : deriv (deriv (G P t)) 0 =
    deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t) := by
  have eq : deriv (G P t) = fun x => G P t x * deriv (psi P) (log t+x) :=
    funext fun x => (G_deriv P t x).deriv
  rw [eq]
  have e := (psi_twice P (log t+0)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add (log t))
  have h := (G_deriv P t 0).fun_mul e
  simpa only [Function.comp_def, G_zero, one_mul, add_zero, mul_one, sq] using h.deriv
theorem tilt_moments {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (h₀ : g 0 = 1) :
    HasSum (fun d : ℕ => p d * d) (deriv g 0) ∧
    HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv g 0)^2)
      (deriv (deriv g) 0 - (deriv g 0)^2) := by
  have h : HasSum p 1 := by simpa only [h₀, mul_zero, exp_zero, mul_one] using hs 0
  have h₁ : HasSum (fun d : ℕ => p d * d) (deriv g 0) := by
    simpa only [mul_zero, exp_zero, mul_one] using tilt_deriv hs 0
  have h₂ : HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) := by
    simpa only [mul_zero, exp_zero, mul_one, mul_assoc, sq] using
      tilt_deriv (p := fun d => p d * d) (tilt_deriv hs) 0
  refine ⟨h₁,h₂,?_⟩
  have v := (h₂.sub (h₁.mul_right (2*deriv g 0))).add (h.mul_right ((deriv g 0)^2))
  rw [show deriv (deriv g) 0 - deriv g 0 * (2*deriv g 0) + 1 * (deriv g 0)^2 =
    deriv (deriv g) 0 - (deriv g 0)^2 by ring] at v
  refine v.congr_fun ?_
  intro d
  ring
theorem mean_variance (ht : 0 < t) :
    HasSum (fun d : ℕ => mass P t d * d) (deriv (psi P) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * (d:ℝ)^2)
      (deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * ((d:ℝ) - deriv (psi P) (log t))^2)
      (deriv (deriv (psi P)) (log t)) := by
  have h := tilt_moments (G_sum P ht) (G_zero P t)
  rwa [G_first, G_second, add_sub_cancel_left] at h
theorem taylor_distribution (z : ℝ) :
    let p (d : ℕ) := exp z ^ d * (iteratedDeriv d (B P) 0 / d.factorial) / B P (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (psi P) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (psi P) z)^2) (deriv (deriv (psi P)) z) := by
  intro p
  have e : p = mass P (exp z) := by
    funext d
    rw [mass_coefficient P (exp_pos z), coefficient_taylor]
  rw [e]
  have h := mean_variance P (exp_pos z)
  rw [log_exp] at h
  exact ⟨mass_nonneg P (exp_pos z),mass_sum P (exp_pos z),h.1,h.2.2⟩
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) :=
  (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
theorem family_moments (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    (hn : 0 < 2*l + g.sum) (z : ℝ) :
    let p (d : ℕ) := exp z ^ d *
      (iteratedDeriv d (familyB l g) 0 / d.factorial) / familyB l g (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (SaddleFamily.field l g) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (SaddleFamily.field l g) z)^2)
      (deriv (deriv (SaddleFamily.field l g)) z) := by
  obtain ⟨R,_,_,hB,hψ⟩ := SaddleFamily.data l g hg hn
  have e : familyB l g = B R := funext fun x => (hB _).symm
  rw [e, ← hψ]
  exact taylor_distribution R z
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) :=
  ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
theorem joint_nonneg (ht : 0 < t) {k : ℕ} (v : Fin k → ℕ) : 0 ≤ joint t v :=
  prod_nonneg fun _ _ => positive_nonneg ht _
theorem joint_zero (t : ℝ) {k : ℕ} (v : Fin k → ℕ) (i : Fin k) (hi : v i = 0) :
    joint t v = 0 :=
  prod_eq_zero (mem_univ i) (by simp [positivePoisson,hi])
theorem pair_sum {ι κ : Type} {p : ι → ℝ} {q : κ → ℝ} {a b : ℝ}
    (hp : HasSum p a) (hq : HasSum q b) :
    HasSum (fun x : ι × κ => p x.1 * q x.2) (a*b) :=
  hp.mul hq (summable_mul_of_summable_norm hp.summable.norm hq.summable.norm)
theorem tuple_sum {p : ℕ → ℝ} {a : ℝ} (hp : HasSum p a) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => ∏ i, p (v i)) (a^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have e : HasSum (fun x : ℕ × (Fin k → ℕ) => p x.1 * ∏ i, p (x.2 i)) (a*a^k) :=
      pair_sum (p := p) (q := fun v : Fin k → ℕ => ∏ i, p (v i)) hp ih
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff.mp
    refine e.congr_fun ?_
    intro v
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
theorem joint_sum (ht : 0 < t) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v) 1 := by
  simpa only [joint, one_pow] using tuple_sum (positive_sum ht) k
theorem joint_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v * s^(total v))
      (((exp (t*s)-1)/(exp t-1))^k) := by
  refine (tuple_sum (positive_pgf t s) k).congr_fun ?_
  intro v
  rw [joint, total, prod_mul_distrib, prod_pow_eq_pow_sum]
def totalMass (t : ℝ) (k d : ℕ) :=
  ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
theorem totalMass_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => totalMass t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  refine ((joint_pgf t s k).tsum_fiberwise total).congr_fun ?_
  intro d
  rw [totalMass, ← tsum_mul_right]
  apply tsum_congr
  intro v
  rw [show total v.val = d from v.property]
theorem convolution_joint (t : ℝ) (k d : ℕ) :
    convolution t k d = ∑' v : ((@total k) ⁻¹' {d}), ∏ i, positivePoisson t (v.val i) := by
  have h := (scalar_series (fun s => convolution_pgf t s k)).eq_formalMultilinearSeries
    (scalar_series (fun s => totalMass_pgf t s k))
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ h) d
theorem mixture_joint (ht : 0 < t) (d : ℕ) :
    t^d * (iteratedDeriv d (B P) 0 / d.factorial) / B P t =
      ∑ i ∈ range (P.r+1), weight P t i *
        ∑' v : ((@total (P.m+i)) ⁻¹' {d}), ∏ j, positivePoisson t (v.val j) := by
  rw [← coefficient_taylor, ← mass_coefficient P ht, mass]
  exact sum_congr rfl fun i _ => congrArg (weight P t i * ·) (convolution_joint t _ d)
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) :=
  mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
theorem packetVariance_deriv (ht : 0 < t) :
    HasDerivAt packet (packetVariance t / t) t := by
  have hy := pos_y ht
  have e : packetVariance t / t =
      (((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) /
        (exp t - 1)^2) := by
    unfold packetVariance packet
    field_simp
  rw [e]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem degreeVariance_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (degreeMean P) (degreeVariance P y / y) y := by
  have base := pos_base P hy.le
  have d := ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) base.ne').const_add (P.m:ℝ)
  convert d using 1
  · rfl
  unfold degreeVariance
  field_simp
theorem sum_index (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range (P.r+1), (i:ℝ)^k * weight P t i =
      mom P k (exp t - 1) / mom P 0 (exp t - 1) := by
  have hy := pos_y ht
  have base := pos_base P hy.le
  rw [mom, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weight, B, Q, pow_add]
  field_simp
theorem degree_variance_sum (ht : 0 < t) :
    ∑ i ∈ range (P.r+1),
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
      degreeVariance P (exp t-1) := by
  let u := mom P 1 (exp t-1) / mom P 0 (exp t-1)
  have e (i : ℕ) :
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
        (i:ℝ)^2 * weight P t i - 2*u*((i:ℝ)^1 * weight P t i) + u^2 * weight P t i := by
    rw [Nat.cast_add, degreeMean]
    unfold u
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_index P ht 2, sum_index P ht 1, weight_sum P ht]
  unfold degreeVariance u
  ring
theorem total_variance (ht : 0 < t) :
    deriv (deriv (psi P)) (log t) = packetVariance t * degreeMean P (exp t - 1) +
      (packet t)^2 * degreeVariance P (exp t - 1) := by
  have e : deriv (psi P) = mean P ∘ exp := funext fun z => (psi_deriv P z).deriv
  have d := (packetVariance_deriv ht).fun_mul
    ((degreeVariance_deriv P (pos_y ht)).comp t ((hasDerivAt_exp t).sub_const 1))
  have h : HasDerivAt exp t (log t) := by simpa [Real.exp_log ht] using hasDerivAt_exp (log t)
  have k := d.comp_of_eq (log t) h (exp_log ht).symm
  rw [e]
  refine k.deriv.trans ?_
  simp only [Function.comp_apply]
  have hy := pos_y ht
  unfold packet
  field_simp
theorem conditional_moments (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    HasSum (fun d : ℕ => convolution t k d * d) (k * packet t) ∧
    HasSum (fun d : ℕ => convolution t k d * ((d:ℝ) - k * packet t)^2)
      (k * packetVariance t) := by
  let R : Data := ⟨k, 0, fun _ => 1, hk, one_pos, fun _ _ => zero_le_one⟩
  have w : weight R t 0 = 1 := by
    have e := weight_sum R ht
    rw [show R.r = 0 from rfl, sum_range_one] at e
    exact e
  have f : mass R t = convolution t k := by
    funext d
    rw [mass, show R.r = 0 from rfl, sum_range_one, w, one_mul]
    rfl
  have h := mean_variance R ht
  rw [f, total_variance R ht, (psi_deriv R _).deriv, exp_log ht] at h
  simpa [mean, degreeMean, degreeVariance, mom, R, mul_comm] using And.intro h.1 h.2.2
theorem positive_moments (ht : 0 < t) :
    HasSum (fun d : ℕ => positivePoisson t d * d) (packet t) ∧
    HasSum (fun d : ℕ => positivePoisson t d * ((d:ℝ) - packet t)^2)
      (packetVariance t) := by
  have h (s : ℝ) : HasSum (fun d => convolution t 1 d * s^d)
      ((exp (t*s)-1)/(exp t-1)) := by
    simpa only [pow_one] using convolution_pgf t s 1
  have e := (scalar_series h).eq_formalMultilinearSeries (scalar_series (positive_pgf t))
  have f : convolution t 1 = positivePoisson t :=
    FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e
  simpa [f] using conditional_moments ht (k := 1) one_pos
theorem packetVariance_pos (ht : 0 < t) : 0 < packetVariance t := by
  obtain ⟨d, hd, hp⟩ := packet_deriv ht
  rw [hd.unique (packetVariance_deriv ht)] at hp
  simpa only [div_mul_cancel₀ _ ht.ne'] using mul_pos hp ht
theorem variance_lower (ht : 0 < t) :
    (P.m : ℝ) * packetVariance t ≤ deriv (deriv (psi P)) (log t) := by
  have hv : 0 ≤ degreeVariance P (exp t - 1) := by
    rw [← degree_variance_sum P ht]
    exact sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (sq_nonneg _)
  rw [total_variance P ht, mul_comm (packetVariance t)]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (degree_bounds P (pos_y ht).le).1 (packetVariance_pos ht).le)
    (mul_nonneg (sq_nonneg _) hv)
theorem family_bounds (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    (n:ℝ)/2 * (t / (1-exp (-t))) ≤ deriv (SaddleFamily.field l g) (log t) ∧
    deriv (SaddleFamily.field l g) (log t) ≤ ((n:ℝ)-l) * (t / (1-exp (-t))) ∧
    (n:ℝ)/2 * packetVariance t ≤ deriv (deriv (SaddleFamily.field l g)) (log t) := by
  have hp : packet t = t / (1-exp (-t)) := by
    have h : 1 - exp (-t) = (exp t - 1) / exp t := by
      rw [exp_neg, sub_div, div_self (exp_pos t).ne', one_div]
    rw [packet, h, div_div_eq_mul_div]
  have h := (SaddleFamily.real_axis l g hg hn hn').2.2.2 (log t)
  rw [exp_log ht, hp] at h
  refine ⟨h.1,h.2,?_⟩
  obtain ⟨R,m,_,_,hψ⟩ := SaddleFamily.data l g hg (by omega)
  have he := (SaddleFamily.factors_shape g hg).1
  have e : (R.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show R.m*2=n by omega)
  rw [← e, ← hψ]
  exact variance_lower R ht
end
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
noncomputable section
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
theorem shift (μ : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * poisson μ (n+1) = μ*poisson μ n := by
  rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
theorem first (μ : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)*poisson μ k) μ := by
  have h : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)*poisson μ (k+1)) μ := by
    have e := (poisson_sum μ).mul_left μ
    rw [mul_one] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,shift]
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k:ℝ)*poisson μ k) 1).mp h
theorem pair (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) (μ^2) := by
  have h : HasSum (fun k : ℕ => (((k+1:ℕ):ℝ)-1)*((k+1:ℕ):ℝ)*poisson μ (k+1)) (μ^2) := by
    have e := (first μ).mul_left μ
    rw [← pow_two] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_assoc,shift]
    ring
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) 1).mp h
theorem variance (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-μ)^2*poisson μ k) μ := by
  have e := ((pair μ).add ((first μ).mul_left (1-2*μ))).add ((poisson_sum μ).mul_left (μ^2))
  rw [show μ^2+(1-2*μ)*μ+μ^2*1 = μ by ring] at e
  apply e.congr
  intro s
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem lower (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : μ+r ≤ d) :
    a - μ / r^2 ≤ p d := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  rw [sub_le_iff_le_add]
  apply hasSum_le _ hs (e.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : k ≤ d
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (d:ℝ) ≤ k := by exact_mod_cast (show d ≤ k by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb k).2,(pb d).1]
theorem upper (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : d+r ≤ μ) :
    p d ≤ a + μ / r^2 := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  apply hasSum_le _ e (hs.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : d ≤ k
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity),sub_sq_comm]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb d).2,(pb k).1]
end
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
open PoissonTransfer (shift first variance)
noncomputable section
theorem segment (s : Finset ℕ) (p : ℕ → ℝ) :
    HasSum (fun k => if k ∈ s then p k else 0) (∑ k ∈ s, p k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := s) (f := fun k => if k ∈ s then p k else 0) (fun k hk => by simp [hk])
  simpa only [Finset.sum_ite_mem,Finset.inter_self] using h
theorem mode {d : ℕ} (hd : 0 < d) (k : ℕ) :
    poisson d k ≤ poisson d d := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have up (l : ℕ) (hl : l ≤ d) : ∀ j ≤ l, poisson d j ≤ poisson d l := by
    induction l with
    | zero => intro j hj; rw [show j = 0 by omega]
    | succ l ih =>
      intro j hj
      by_cases e : j = l+1
      · rw [e]
      apply (ih (by omega) j (by omega)).trans
      have x : (l:ℝ)+1 ≤ d := by exact_mod_cast hl
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<l+1 by positivity)).mp
      rw [PoissonTransfer.shift]
      exact mul_le_mul_of_nonneg_right x (poisson_nonneg p _)
  rcases le_total k d with h|h
  · exact up d le_rfl _ h
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k+1 by positivity)).mp
    rw [PoissonTransfer.shift]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le h) (poisson_nonneg p _)
def window (d : ℕ) :=
  (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
theorem window_mem {d k : ℕ} (hd : 0 < d) :
    k ∈ window d ↔ |(k:ℝ)-d| ≤ 2*√(d:ℝ) := by
  rw [window,mem_filter,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have u : √(d:ℝ) ≤ d := by
    have m : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have q : (k:ℝ) ≤ 3*d := by linarith [(abs_le.mp h).2]
  exact Nat.lt_succ_of_le (by exact_mod_cast q)
theorem concentration {d : ℕ} (hd : 0 < d) :
    (3:ℝ)/4 ≤ ∑ k ∈ window d, poisson d k := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have a : 1 ≤ (∑ k ∈ window d, poisson d k) + d/(4*(d:ℝ)) := by
    apply hasSum_le _ (poisson_sum (d:ℝ)) ((segment _ _).add ((variance d).div_const (4*d)))
    intro k
    have pk := poisson_nonneg p k
    by_cases h : k ∈ window d
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson d k)]
    apply mul_le_mul_of_nonneg_right _ pk
    have hm := lt_of_not_ge (mt (window_mem hd).mpr h)
    have y := pow_le_pow_left₀ (by positivity) hm.le 2
    rw [sq_abs,mul_pow,Real.sq_sqrt p.le] at y
    linarith
  rw [show (d:ℝ)/(4*d)=1/4 by field_simp] at a
  linarith
theorem truncation {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L) :
    1 ≤ (∑ k ∈ Icc 1 L, poisson t k) + exp (-t) + t/L := by
  apply hasSum_le _ (poisson_sum t)
    (((segment (Icc 1 L) (poisson t)).add (hasSum_ite_eq 0 (exp (-t)))).add
      ((first t).div_const (L:ℝ)))
  intro k
  have pk := poisson_nonneg ht k
  by_cases e : k = 0
  · subst k
    simp [poisson]
  rw [ite_eq_right e,add_zero]
  by_cases h : k ∈ Icc 1 L
  · rw [ite_eq_left h];exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson t k)]
  rw [mem_Icc] at h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L ≤ k by omega)) pk
theorem half_exp {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L)
    (h₀ : 10 ≤ exp t) (h₁ : 5*t ≤ 2*L) :
    exp t / 2 ≤ ∑ k ∈ Icc 1 L, t^k/k.factorial := by
  have a := truncation ht hL
  have p := exp_pos t
  have b : exp (-t) ≤ 1/10 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ p (by norm_num)]
    linarith
  have c : t/L ≤ 2/5 := by rw [div_le_iff₀ (by positivity)];linarith
  have e : 1/2 ≤ ∑ k ∈ Icc 1 L, poisson t k := by linarith
  simp only [poisson] at e
  rw [← Finset.mul_sum,exp_neg,← div_eq_inv_mul] at e
  linarith [(le_div_iff₀ p).mp e]
end
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
noncomputable section
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
theorem numeric (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < cut n ∧ 0 < n ∧
    ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      0 < rate n N B ∧ 10 ≤ exp (rate n N B) ∧
      5*rate n N B ≤ 2*cut n ∧ (log n+B)/2-3/2 ≤ rate n N B := by
  have v : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have L : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 16,L.eventually (eventually_gt_atTop (24+|B|)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40))] with n hn l t
  change 24+|B| < log n at l
  change log n/(n:ℝ) < 1/40 at t
  have np : (16:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have low : 24 < log n + B := by linarith [neg_le_abs B]
  have high : log n + B < 2*log n := by linarith [le_abs_self B]
  have cl : 5*log n ≤ (cut n:ℝ) := Nat.le_ceil _
  have ch : (cut n:ℝ) < 5*log n+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*log n)
  have sl : (n:ℝ)*(log n+B)/2 ≤ start n B := Nat.le_ceil _
  have sh : (start n B:ℝ) < n*(log n+B)/2+1 :=
    Nat.ceil_lt_add_one (by
      have h : 0 < log n+B := by linarith
      positivity)
  have hcut : 0 < (cut n:ℝ) := by linarith
  refine ⟨by exact_mod_cast hcut,by omega,?_⟩
  intro N h h'
  have pp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have x : (n:ℝ) ≤ 2*N := by exact_mod_cast h
  have y : (N:ℝ) ≤ n := by exact_mod_cast h'
  have rem : 2*(cut n:ℝ) ≤ (n:ℝ)/2 := by linarith [(div_lt_iff₀ p).mp t]
  have scale : 2*cut n + N ≤ start n B := by
    have q : 2*(cut n:ℝ) + N ≤ start n B := by
      nlinarith [mul_lt_mul_of_pos_left low p]
    exact_mod_cast q
  have eq : rate n N B = ((start n B:ℝ)-2*cut n-N)/N := by
    unfold rate
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have lb : (log n+B)/2-3/2 ≤ rate n N B := by
    rw [eq,le_div_iff₀ pp]
    linarith [mul_le_mul_of_nonneg_left y (show 0 ≤ (log n+B)/2-1/2 by linarith)]
  have ub : rate n N B ≤ log n+B := by
    rw [eq,div_le_iff₀ pp]
    have pn : 1 ≤ (N:ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ log n+B by linarith)]
  exact ⟨by linarith,by linarith [Real.add_one_le_exp (rate n N B)],by linarith,lb⟩
theorem tail (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      let v := rate n N B
      let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
      exp v/2 ≤ S ∧ n ≤ 4*exp (3-B)*S^2 := by
  filter_upwards [numeric B] with n hn
  intro N l u
  obtain ⟨p,h,h',q⟩ := hn.2.2 N l u
  let v := rate n N B
  let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
  have a : exp v/2 ≤ S := PoissonCut.half_exp p hn.1 h h'
  refine ⟨a,?_⟩
  have x : (n:ℝ) ≤ exp (3-B)*(exp v)^2 := by
    rw [sq,← exp_add,← exp_add,← Real.log_le_iff_le_exp (by exact_mod_cast hn.2.1)]
    unfold v
    linarith
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ exp v/2 by positivity) a 2) (exp_pos (3-B)).le
  change (n:ℝ) ≤ 4*exp (3-B)*S^2
  linarith
end
end Coupon.TailWindow
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
noncomputable section
theorem fac_eq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fac_succ,ih,Nat.factorial_succ]
theorem cast_sum (f : ℕ → ℕ) (L : ℕ) :
    (sumTo L f : ℝ) = ∑ k ∈ Icc 1 L, (f k : ℝ) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih =>
    have e : Icc 1 (L+1) = insert (L+1) (Icc 1 L) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [sumTo, Nat.cast_add, ih, e, sum_insert (by simp), add_comm]
theorem scaled {i L N : ℕ} (h : i ≤ L) (p : 0 < N) (z : ℕ) :
    (scaledTerm L N z i : ℝ) =
      (fac L * (N : ℝ)^L) * (((z : ℝ)/N)^i/i.factorial) := by
  have e := scaled_factor h N z
  rw [fac_eq i] at e
  have a : (scaledTerm L N z i : ℝ) * i.factorial =
      (fac L : ℝ) * (N:ℝ)^(L-i) * (z:ℝ)^i := by exact_mod_cast e
  have pn : (N:ℝ) ≠ 0 := by positivity
  have pf : (i.factorial:ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff pf, a, ← mul_div_assoc, eq_div_iff (pow_ne_zero i pn)]
  calc
    _ = (fac L : ℝ)*((N:ℝ)^(L-i)*N^i)*z^i := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]
theorem scale_sum {N : ℕ} (p : 0 < N) (L z : ℕ) :
    (sumTo L (scaledTerm L N z) : ℝ) = (fac L * (N:ℝ)^L) *
      ∑ i ∈ Icc 1 L, ((z:ℝ)/N)^i/i.factorial := by
  rw [cast_sum, Finset.mul_sum]
  exact sum_congr rfl fun _ hi => scaled (mem_Icc.mp hi).2 p z
variable {α : Type} [DecidableEq α]
theorem square (A : List α) (clauses : List (List α)) (p : 0 < A.length)
    {d₀ d : ℕ} (hd : d₀ ≤ d) (L : ℕ) :
    let z := d₀-2*L-A.length
    let S := ∑ i ∈ Icc 1 L, ((z:ℝ)/A.length)^i/i.factorial
    S^2 * (count A (covers clauses) d : ℝ) ≤
      count (extend (extend A)) (required (required (covers clauses))) d := by
  intro z S
  let c := (fac L : ℝ) * (A.length : ℝ)^L
  have hc : 0 < c := by unfold c; rw [fac_eq]; positivity
  have he : (sumTo L (scaledTerm L A.length z) : ℝ) = c*S :=
    scale_sum p L z
  have h : (sumTo L (scaledTerm L A.length z) : ℝ)^2 *
      count A (covers clauses) d ≤
      ((fac L : ℝ)*(A.length:ℝ)^L)^2 *
      count (extend (extend A)) (required (required (covers clauses))) d := by
    exact_mod_cast cover_two_required A clauses hd L
  rw [he, mul_pow, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hc 2)
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : List α) (clauses : List (List α)),
      n ≤ 2*A.length → A.length ≤ n → ∀ d : ℕ, start n B ≤ d →
      (n : ℝ) * count A (covers clauses) d ≤
        4*exp (3-B)*count (extend (extend A)) (required (required (covers clauses))) d := by
  filter_upwards [tail B, eventually_ge_atTop 1] with n hn pn
  intro A clauses lo hi d hd
  have p : 0 < A.length := by omega
  have a := (hn A.length lo hi).2
  have b := square A clauses p hd (cut n)
  refine le_trans (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)
end
end Coupon.TailCounts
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
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
noncomputable section
variable {α : Type}
theorem map_words (f : α → ℕ) (A : List α) (d : ℕ) :
    (words A d).map (List.map f) = Words.words (A.map f) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [words,block,Words.words,← ih,List.map_flatMap,List.flatMap_map]
    simp [Function.comp_def]
theorem count_onto (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℤ) = onto d A.length := by
  classical
  have hm := ha.map hf
  have h := Words.exact_support hm hm (List.Subset.refl _) d
  rw [List.length_map, ← map_words] at h
  rw [← h, count,Words.count,List.filter_map,List.length_map, List.countP_eq_length_filter]
  congr 2
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,hp]
  have hw' := (mem_words A d w).mp hw
  constructor
  · intro he
    funext i
    exact propext ⟨fun hi => List.map_subset _ hw'.2 hi,fun hi => List.map_subset _ he hi⟩
  · intro h x hx
    have hx' : Words.seen (A.map f) (f x) := List.mem_map_of_mem hx
    rw [← h] at hx'
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hx'
    rwa [← hf hyx]
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
theorem inj_codeLetter {f : α → ℕ} (h : Function.Injective f) :
    Function.Injective (codeLetter f) := by
  intro a b e
  cases a <;> cases b <;> simp [codeLetter,h.eq_iff] at *
  assumption
def singletons (A : List ℕ) := A.map fun i => [i]
theorem singles (A w : List ℕ) : covers (singletons A) w = true ↔ A ⊆ w := by
  simp [covers_iff,singletons, List.subset_def]
theorem doubles (A : List ℕ) (w : List (Option (Option ℕ))) :
    required (required (covers (singletons A))) w = true ↔ extend (extend A) ⊆ w := by
  simp [required_pair_iff, singletons, extend, List.subset_def]
theorem transfer (d k : ℕ) :
    onto d k = ((k.factorial * WordSeries.stirling d k : ℕ) : ℤ) := by
  induction d generalizing k with
  | zero => cases k <;> simp [onto, WordSeries.stirling]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases k with
    | zero => simp [WordSeries.stirling]
    | succ k =>
      rw [Nat.add_sub_cancel, WordSeries.stirling, Nat.factorial_succ]
      push_cast
      ring
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
theorem cast_count (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℝ) = weight d A.length := by
  have e := count_onto A ha p hp f hf d
  rw [transfer] at e
  unfold weight
  exact_mod_cast e
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ 2*k → k ≤ n →
      ∀ d : ℕ, start n B ≤ d → (n:ℝ)*weight d k ≤ 4*exp (3-B)*weight d (k+2) := by
  filter_upwards [TailCounts.uniform (α := ℕ) B] with n hn
  intro k lo hi d hd
  let A := List.range k
  have ha : A.Nodup := List.nodup_range
  have e : A.length = k := List.length_range
  have h := hn A (singletons A) (by rwa [e]) (by rwa [e]) d hd
  rw [cast_count A ha _ (singles A) id Function.injective_id,
      cast_count _ (extend_nodup (extend_nodup ha)) _ (doubles A) _
        (inj_codeLetter (inj_codeLetter Function.injective_id))] at h
  simpa only [extend, List.length_cons, List.length_map, e, Nat.add_assoc] using h
theorem egf (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => weight d k * t^d / d.factorial) ((exp t - 1)^k) :=
  WordSeries.onto_hasSum k t
end
end Coupon.TailOnto
namespace Coupon.ExactInterpolation
open Real Complex
noncomputable section
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ :=
  iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ :=
  1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π,
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
      Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ :=
  deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
theorem kernel_periodic (P : ℂ → ℂ) (d : ℕ) (t : ℝ) :
    Function.Periodic (kernel P d t) (2 * π) := by
  intro θ
  simp only [kernel, deriv_circleMap, periodic_circleMap 0 t θ]
theorem kernel_integral (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (∫ θ : ℝ in -π..π, kernel P d t θ) =
      (2 * (π : ℂ) * I / d.factorial) * iteratedDeriv d P 0 := by
  have he := (kernel_periodic P d t).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at he
  rw [he]
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := 0) ht d hP.differentiableOn
  simpa only [circleIntegral, sub_zero, smul_eq_mul, kernel] using hc
theorem kernel_phase (B P : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < t)
    (hb : B t ≠ 0) (θ : ℝ) :
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
        Complex.exp (-(d : ℂ) * ((θ : ℂ) * I)) =
      ((t : ℂ)^d / (I * B t)) * kernel P d t θ := by
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp := Complex.exp_ne_zero ((θ : ℂ) * I)
  have hi := Complex.I_ne_zero
  rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, kernel, deriv_circleMap,
      circleMap_zero, pow_succ, mul_pow]
  field_simp
theorem extract (B P : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) :
    IB B P n α t = (t : ℂ)^d * coeff P d / B t := by
  unfold IB
  simp only [hd, Complex.ofReal_natCast, kernel_phase B P d ht hb]
  rw [intervalIntegral.integral_const_mul, kernel_integral P hP d ht, coeff]
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp
theorem ratio (B P : ℂ → ℂ) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : B t ≠ 0) (hc : coeff B d ≠ 0) :
    IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  rw [extract B P hP n d hd ht hb, extract B B hB n d hd ht hb]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ :=
  psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
theorem self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b c : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (hc : 0 < c) (eb : B t = b) (ec : coeff B d = c) :
    IB B B n α t = ((t^d * c / b : ℝ) : ℂ) ∧ 0 < (IB B B n α t).re := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B B hB n d hd ht hb', eb, ec, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨rfl, div_pos (mul_pos (pow_pos ht d) hc) hb⟩
theorem log_identity (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α z b c : ℝ} (hd : (n : ℝ) * α = d) (hb : 0 < b) (hc : 0 < c)
    (eb : B (Real.exp z) = b) (ec : coeff B d = c) :
    LB B n α z = Real.log c := by
  have ht := Real.exp_pos z
  have hp := pow_pos ht d
  rw [LB, psi, (self_integral B hB n d hd ht hb hc eb ec).1, eb, hd,
      Complex.ofReal_re, Complex.ofReal_re, Real.log_div (mul_pos hp hc).ne' hb.ne',
      Real.log_mul hp.ne' hc.ne', Real.log_pow, Real.log_exp]
  ring
theorem interpolation (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b c : ℝ} (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b)
    (ec : coeff B d = c) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    LB B n α z = Real.log c ∧ IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  have hb' : B (Real.exp z) ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' : coeff B d ≠ 0 := by rw [ec]; exact Complex.ofReal_ne_zero.mpr hc.ne'
  exact ⟨log_identity B hB n d hd hb hc eb ec,
    ratio B P hB hP n d hd (Real.exp_pos z) hb' hc'⟩
theorem coeff_of_self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b a : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (ha : 0 < a) (eb : B t = b) (ea : IB B B n α t = a) :
    coeff B d = ((a*b/t^d : ℝ) : ℂ) ∧ 0 < a*b/t^d := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_, div_pos (mul_pos ha hb) (pow_pos ht d)⟩
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, ← ea,
      extract B B hB n d hd ht hb', ← eb]
  field_simp
theorem interpolation_from_integral (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b a : ℝ} (hb : 0 < b) (ha : 0 < a) (eb : B (Real.exp z) = b)
    (ea : IB B B n ((d : ℝ)/n) (Real.exp z) = a) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    0 < (coeff B d).re ∧ (coeff B d).im = 0 ∧
      LB B n α z = Real.log (coeff B d).re ∧
      IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  obtain ⟨ec, hc⟩ := coeff_of_self_integral B hB n d hd (Real.exp_pos z) hb ha eb ea
  obtain ⟨hl, hr⟩ := interpolation B P hB hP n d hn hb hc eb ec
  refine ⟨?_, ?_, ?_, hr⟩
  · rw [ec, Complex.ofReal_re]; exact hc
  · rw [ec, Complex.ofReal_im]
  · rw [ec, Complex.ofReal_re]; exact hl
end
end Coupon.ExactInterpolation
namespace Coupon.SeriesCoefficient
open ExactInterpolation
noncomputable section
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
theorem restrict_iterated (hP : Differentiable ℂ P) (hf : ∀ x : ℝ, P x = (f x:ℂ))
    (d : ℕ) (x : ℝ) :
    iteratedDeriv d P (x:ℂ) = ((iteratedDeriv d f x:ℝ):ℂ) := by
  induction d generalizing P f with
  | zero => simpa only [iteratedDeriv_zero] using hf x
  | succ d ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih hP.deriv
    intro y
    have hr : HasDerivAt f (deriv P y).re y := by
      simpa only [hf, Complex.ofReal_re] using (hP y).hasDerivAt.real_of_complex (z := y)
    have hc : HasDerivAt (fun t : ℝ => (f t:ℂ)) (deriv P y) y := by
      simpa only [hf] using (hP y).hasDerivAt.comp_ofReal (z := y)
    rw [hr.deriv]
    exact hc.unique hr.ofReal_comp
theorem taylor {a : ℕ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d => a d * x^d) (f x)) (d : ℕ) :
    iteratedDeriv d f 0 / d.factorial = a d := by
  have h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    refine ⟨1, ?_, one_pos, ?_⟩
    · have h₁ := (hs 1).summable.norm
      have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using h₁)
      simpa using e
    · intro x _
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
  have an : AnalyticAt ℝ f 0 := ⟨_, h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (an.hasFPowerSeriesAt.eq_formalMultilinearSeries h)) d
theorem coeff_of_extension (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by
  have ht : iteratedDeriv d f 0 / d.factorial = W d / d.factorial := by
    apply taylor (a := fun j => W j / j.factorial)
    intro t
    refine (hs t).congr_fun ?_
    intro j
    ring
  have h := restrict_iterated hP hf d 0
  rw [Complex.ofReal_zero] at h
  rw [coeff, h, ← ht, Complex.ofReal_div, Complex.ofReal_natCast]
theorem coeff_of_series (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (P t).re)
    (hi : ∀ t : ℝ, (P t).im = 0) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) :=
  coeff_of_extension hP hs (fun t => Complex.ext rfl (hi t)) d
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
theorem of_real (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) :
    Represents P n p := by
  refine ⟨hP, fun t => ?_, fun t => ?_⟩
  · rw [hf, Complex.ofReal_re]
    exact hs t
  · rw [hf, Complex.ofReal_im]
theorem prob_coeff (hp : Represents P n p) (d : ℕ) :
    coeff P d = (((n:ℝ)^d * p d / d.factorial : ℝ) : ℂ) :=
  coeff_of_series (W := fun j => (n:ℝ)^j * p j) hp.entire hp.series hp.real d
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
theorem scale_pos (hn : 0 < n) (d : ℕ) : 0 < scale n d :=
  div_pos (pow_pos (by exact_mod_cast hn) d) (by exact_mod_cast Nat.factorial_pos d)
theorem coeff_re (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re = scale n d * p d := by
  rw [prob_coeff hp, Complex.ofReal_re, scale]
  ring
theorem coeff_real (hp : Represents P n p) (d : ℕ) :
    coeff P d = ((coeff P d).re:ℂ) := by
  rw [prob_coeff hp, Complex.ofReal_re]
theorem recover (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re / scale n d = p d := by
  rw [coeff_re hp, mul_div_cancel_left₀ _ (scale_pos hn d).ne']
theorem positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    0 < (coeff P d).re ↔ 0 < p d := by
  rw [coeff_re hp, mul_pos_iff_of_pos_left (scale_pos hn d)]
theorem rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re < (coeff Q d).re ↔ p d < q d := by
  rw [coeff_re hp, coeff_re hq, mul_lt_mul_iff_right₀ (scale_pos hn d)]
theorem tie_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d = coeff Q d ↔ p d = q d := by
  rw [coeff_real hp, coeff_real hq, Complex.ofReal_inj, coeff_re hp, coeff_re hq,
    mul_right_inj' (scale_pos hn d).ne']
theorem ratio_real (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re / (coeff Q d).re = p d / q d := by
  rw [coeff_re hp, coeff_re hq, mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d / coeff Q d = ((p d / q d:ℝ):ℂ) := by
  rw [coeff_real hp, coeff_real hq, ← Complex.ofReal_div, ratio_real hn hp hq]
theorem exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (Real.log (coeff P d).re - Real.log (coeff Q d).re) = p d / q d := by
  rw [Real.exp_sub, Real.exp_log ((positive_iff hn hp d).mpr ha),
    Real.exp_log ((positive_iff hn hq d).mpr hb), ratio_real hn hp hq]
theorem axis (hp : Represents P n p) (t : ℝ) : P t = ((P t).re:ℂ) :=
  Complex.ext rfl (hp.real t)
theorem integral_value (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t = (((t^d * scale n d / b) * p d : ℝ):ℂ) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hB : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B P hp.entire n d hd ht hB, coeff_real hp, coeff_re hp, eb,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  ring
theorem integral_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    (IB B P n ((d:ℝ)/n) t).re < (IB B Q n ((d:ℝ)/n) t).re ↔ p d < q d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    Complex.ofReal_re, Complex.ofReal_re, mul_lt_mul_iff_right₀ h]
theorem integral_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t / IB B Q n ((d:ℝ)/n) t = ((p d / q d : ℝ):ℂ) := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    ← Complex.ofReal_div, mul_div_mul_left _ _ h.ne']
theorem self_positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (hb : 0 < (P t).re) :
    0 < (IB P P n ((d:ℝ)/n) t).re ↔ 0 < p d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb (axis hp t), Complex.ofReal_re, mul_pos_iff_of_pos_left h]
theorem log_probability (hn : 0 < n) (hp : Represents P n p) (d : ℕ) (z : ℝ)
    (hP : 0 < (P (Real.exp z)).re) (ha : 0 < p d) :
    LB P n ((d:ℝ)/n) z = Real.log (scale n d) + Real.log (p d) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  rw [log_identity P hp.entire n d hd hP ((positive_iff hn hp d).mpr ha)
    (axis hp (Real.exp z)) (coeff_real hp d), coeff_re hp,
    Real.log_mul (scale_pos hn d).ne' ha.ne']
theorem log_gap (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y = Real.log (p d) - Real.log (q d) := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb]
  ring
theorem log_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x < LB Q n ((d:ℝ)/n) y ↔ p d < q d := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb,
    add_lt_add_iff_left, Real.log_lt_log_iff ha hb]
theorem log_exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y) = p d / q d := by
  rw [log_gap hn hp hq d x y hP hQ ha hb, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
theorem exp_threshold_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) (r : ℝ) :
    r < LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y ↔ Real.exp r * q d < p d := by
  rw [← Real.exp_lt_exp, log_exp_ratio hn hp hq d x y hP hQ ha hb, lt_div_iff₀ hb]
theorem comparison_from_integrals (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (hI : 0 < (IB P P n ((d:ℝ)/n) (Real.exp x)).re)
    (hJ : 0 < (IB Q Q n ((d:ℝ)/n) (Real.exp y)).re) :
    let α := (d:ℝ)/n
    0 < p d ∧ 0 < q d ∧
    (LB P n α x < LB Q n α y ↔ p d < q d) ∧
    Real.exp (LB P n α x - LB Q n α y) = p d / q d ∧
    ∀ r : ℝ, r < LB P n α x - LB Q n α y ↔ Real.exp r * q d < p d := by
  have ha := (self_positive_iff hn hp d (Real.exp_pos x) hP).mp hI
  have hb := (self_positive_iff hn hq d (Real.exp_pos y) hQ).mp hJ
  exact ⟨ha, hb, log_rank_iff hn hp hq d x y hP hQ ha hb,
    log_exp_ratio hn hp hq d x y hP hQ ha hb, exp_threshold_iff hn hp hq d x y hP hQ ha hb⟩
end
end Coupon.SeriesCoefficient
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
noncomputable section
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
theorem lift_tr (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V (k+2)) :
    a*tr U r j ≤ b*tr V r (j+2) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 =>
      rw [tr,tr]
      exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr,tr,mul_add,mul_add]
      apply add_le_add
      · exact ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega)
      · exact ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega)
theorem lift_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V (k+2)) :
    a*prod U g j ≤ b*prod V g (j+2) := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply lift_tr
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem tr_pos (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → 0 < W k) : 0 < tr W r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr]
      exact add_pos (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 => rw [tr]; exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr]
      exact add_pos (ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega))
        (ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega))
theorem prod_pos (W : ℕ → ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → 0 < W k) :
    0 < prod W g j := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply tr_pos
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem rest_sum (g : List ℕ) (r : ℕ) : (rest g r).sum = r + g.sum := by
  by_cases e : r=0 <;> simp [rest,e]
theorem stirling_pos {d k : ℕ} (p : 0 < k) (h : k ≤ d) : 0 < WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    obtain _|k := k
    · omega
    rw [WordSeries.stirling]
    by_cases he : k+1 ≤ d
    · have : 0 < WordSeries.stirling d (k+1) := ih p he
      positivity
    · by_cases hk : k = 0
      · have : d = 0 := by omega
        subst k d
        decide
      · have : 0 < WordSeries.stirling d k := ih (by omega) (by omega)
        omega
theorem positive (g : List ℕ) (j r d : ℕ) (p : 0 < 2*j+r+g.sum)
    (hd : 2*j+r+g.sum ≤ d) : 0 < K g j r d := by
  apply prod_pos
  rw [rest_sum]
  intro k l u
  have h := stirling_pos (d:=d) (k:=k) (by omega) (by omega)
  unfold weight
  positivity
theorem step (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r → 0 < W k) :
    tr W r (j+1) ≤ tr W (r+1) j ∨ r = 0 := by
  cases r with
  | zero => exact .inr rfl
  | succ r =>
    left
    conv_rhs => rw [tr]
    exact le_add_of_nonneg_right (tr_pos W r (j+1) fun k l u => h k (by omega) (by omega)).le
theorem insert_four (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r+4 → 0 < W k) :
    (if r = 0 then W (j+4) else tr W r (j+4)) ≤ tr W (r+4) j := by
  have e3 := (step W (r+3) j fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e3
  have e2' := (step W (r+2) (j+1) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e2'
  have e1' := (step W (r+1) (j+2) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e1'
  split
  · subst r; exact le_rfl
  · exact (step W r (j+3) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
theorem compare (g : List ℕ) (j r d : ℕ) (hd : 2*j+(r+4)+g.sum ≤ d) :
    K g (j+4) r d ≤ K g j (r+4) d := by
  have h := insert_four (prod (weight d) g) r j (by
    intro k l u
    apply prod_pos
    intro m x y
    have p := stirling_pos (d := d) (k := m) (by omega) (by omega)
    unfold weight
    positivity)
  by_cases e : r = 0 <;> simpa [K,rest,prod,e] using h
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (j r d : ℕ),
      n = 2*j+(r+4)+g.sum → start n B ≤ d →
      0 < K g j (r+4) d ∧ 0 < K g (j+2) r d ∧
      K g (j+2) r d / K g j (r+4) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailOnto.uniform B, TailWindow.numeric B] with n hn hn'
  intro g j r d e hd
  have np := hn'.2.1
  have lo := (hn'.2.2 n (by omega) le_rfl).1
  unfold rate at lo
  have nd : n ≤ d := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have p := positive g j (r+4) d (by omega) (by omega)
  refine ⟨p, positive _ _ _ _ (by omega) (by omega), ?_⟩
  rw [div_le_div_iff₀ p (by positivity),mul_comm _ (n:ℝ)]
  have h := lift_prod (weight d) (weight d) (n:ℝ) (4*exp (3-B)) (rest g r) (j+2) (by
    rw [rest_sum]
    intro k l u
    exact hn k (by omega) (by omega) d hd)
  exact h.trans (mul_le_mul_of_nonneg_left (compare g j r d (by omega)) (by positivity))
end
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
noncomputable section
def egf (W : ℕ → ℝ) (t v : ℝ) :=
  HasSum (fun d : ℕ => W d * t^d / d.factorial) v
theorem add {U V : ℕ → ℝ} {t u v : ℝ} (a : egf U t u) (b : egf V t v) :
    egf (fun d => U d + V d) t (u+v) := by
  unfold egf at *
  simpa only [add_mul,add_div] using a.add b
theorem trace_series (W : ℕ → ℕ → ℝ) (t y f : ℝ)
    (h : ∀ j, egf (fun d => W d j) t (y^j*f)) (r j : ℕ) :
    egf (fun d => tr (W d) r j) t (y^j*(Coupon.cycle y r*f)) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [Coupon.cycle,show y^j*(2*f)=y^j*f+y^j*f by ring]
      exact add (h j) (h j)
    | 1 =>
      rw [Coupon.cycle,show y^j*(y*f)=y^(j+1)*f by ring]
      exact h (j+1)
    | r+2 =>
      rw [Coupon.cycle,show y^j*(y*(Coupon.cycle y (r+1)+Coupon.cycle y r)*f)=
        y^(j+1)*(Coupon.cycle y (r+1)*f)+y^(j+1)*(Coupon.cycle y r*f) by ring]
      exact add (ih (r+1) (by omega) (j+1)) (ih r (by omega) (j+1))
theorem prod_series (g : List ℕ) (t : ℝ) (j : ℕ) :
    egf (fun d => prod (weight d) g j) t ((exp t-1)^j*coverProduct (exp t-1) g) := by
  induction g generalizing j with
  | nil => rw [coverProduct,mul_one]; exact TailOnto.egf j t
  | cons r g ih =>
    rw [coverProduct]
    exact trace_series (fun d => prod (weight d) g) t (exp t-1) _ ih r j
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
theorem series (g : List ℕ) (j r : ℕ) (t : ℝ) :
    egf (K g j r) t (Bfun g j r t) := by
  have e : Bfun g j r t = (exp t-1)^j*coverProduct (exp t-1) (rest g r) := by
    by_cases h : r=0
    · simp [Bfun,rest,h,mul_comm]
    · simp [Bfun,rest,h,coverProduct]
      ring
  rw [e]
  exact prod_series (rest g r) t j
def kernel (g : List ℕ) (j r d : ℕ) :=
  (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
theorem coefficient (g : List ℕ) (j r d : ℕ) :
    kernel g j r d = K g j r d := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r) (a := fun i => K g j r i/i.factorial)
    (fun t => by
      have h := series g j r t
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
theorem kernel_pos (g : List ℕ) (m j d : ℕ)
    (hp : 0 < m+g.sum) (hj : 2*j ≤ m) (hd : m+g.sum ≤ d) :
    0 < kernel g j (m-2*j) d := by
  rw [coefficient]
  exact positive _ _ _ _ (by omega) (by omega)
theorem ratio (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m j d : ℕ),
      n = m+g.sum → 2*(j+2) ≤ m → start n B ≤ d →
      0 < kernel g j (m-2*j) d ∧ 0 < kernel g (j+2) (m-2*(j+2)) d ∧
      kernel g (j+2) (m-2*(j+2)) d / kernel g j (m-2*j) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailTrace.uniform B] with n hn
  intro g m j d he h hd
  rw [coefficient,coefficient,show m-2*j = m-2*(j+2)+4 by omega]
  exact hn g j _ d (by omega) hd
end
end Coupon.TailKernel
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
        cases l <;> cases b <;> simp at h0 ⊢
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
  split at h <;> omega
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
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
noncomputable section
theorem factorial_eq (k : ℕ) : GraphVariation.factorial k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [GraphVariation.factorial, Nat.factorial_succ, ih]
theorem stirling_eq (d k : ℕ) :
    GraphVariation.stirling d k = WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k => rw [GraphVariation.stirling, WordSeries.stirling, ih, ih]
theorem count_law (g : List ℕ) (hg : admissible g) :
    CountLaw g.sum (g.sum/2) (GraphVariation.m g) (successes g) := by
  intro d
  rw [GraphVariation.count_formula g hg d]
  simp only [factorial_eq, stirling_eq]
theorem graph_series (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1)) := by
  refine (probability_hasSum hn (count_law g hg) t).congr_fun ?_
  intro d
  rw [(GraphVariation.space g d).2, Nat.cast_pow, probability]
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
theorem good_mem (g M : List ℕ) : M ∈ good g ↔
    M.Sublist (List.range g.sum) ∧ Words.matching (left g) (right g) M := by
  simp only [good, List.mem_filter, Words.mem_subsets, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem good_nodup (g : List ℕ) : (good g).Nodup :=
  (Words.nodup_subsets List.nodup_range).filter _
theorem hist_good (g : List ℕ) (j : ℕ) : hist (good g) j = GraphVariation.m g j := by
  classical
  unfold hist good GraphVariation.m Words.matchings Words.count
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro M _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem full_event (g : List ℕ) (p : ℝ) :
    event p (List.range g.sum) (Words.subsets (List.range g.sum)) = 1 :=
  event_total Words.subsets rfl (fun _ _ => rfl)
    (fun A M => (Words.mem_subsets A M).mp) _ List.nodup_range p
theorem graph_retention (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    let p := 1-exp (-t)
    0 ≤ p ∧ p ≤ 1 ∧
    event p (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1) := by
  refine ⟨(keep_range ht).1, (keep_range ht).2, ?_⟩
  have e := event_formula (List.range g.sum) (good g)
    (fun M hM => Words.picked_sublist List.nodup_range ((good_mem g M).mp hM).1)
    (hist_good g) (GraphVariation.cutoff g hg) (by rw [List.length_range]; omega) t
  rw [List.length_range] at e
  exact e
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega
open scoped Classical in
theorem wt_mask (g : List ℕ) (y : ℝ) (M : List ℕ)
    (hm : M ∈ Words.subsets (List.range g.sum)) :
    wt g y (Words.mask (List.range g.sum) M) =
      (if Words.covered (left g) (right g)
        (Words.seen (Words.complement (List.range g.sum) M)) then y^(g.sum-M.length) else 0) := by
  classical
  have z : (Words.mask (List.range g.sum) M).count true = M.length :=
    Words.mask_size _ M List.nodup_range ((Words.mem_subsets _ _).mp hm)
  have e := count_bits (Words.mask (List.range g.sum) M)
  rw [z, Words.mask_length, List.length_range] at e
  simp only [wt, mask_ok, Words.covered_complement (left_mem g) (right_mem g),
    ← Nat.sub_eq_of_eq_add e.symm]
theorem Q_masks (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (GraphVariation.cutoff g hg),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem same_valid (a b : Bool) (w : List Bool) :
    CycleCount.valid a b w = LogSwitch.valid a b w := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => rw [CycleCount.valid, LogSwitch.valid, ih]
theorem same_cyclic (w : List Bool) :
    CycleCount.cyclic w = LogSwitch.cyclic w := by
  cases w with
  | nil => rfl
  | cons b w => exact same_valid b b w
theorem same_words (n : ℕ) :
    CycleCount.words n = LogSwitch.words n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CycleCount.words, LogSwitch.words, ih]
theorem wt_append (g : List ℕ) (y : ℝ) (u v : List Bool) :
    wt (u.length::g) y (u++v) =
      LogSwitch.cyclicWeight y u * wt g y v := by
  classical
  simp only [wt, ok, List.length_append, Nat.le_add_right, true_and, List.take_left,
    List.drop_left, List.count_append, pow_add, same_cyclic, LogSwitch.cyclicWeight]
  by_cases e : ok g v <;> cases h : LogSwitch.cyclic u <;> simp [e]
theorem map_block (b : Bool) (P R : List (List Bool)) :
    block (P.map (b :: ·)) R = (block P R).map (b :: ·) := by
  simp [block, List.flatMap_map, List.map_flatMap, Function.comp_def]
theorem words_block (n m : ℕ) :
    CycleCount.words (n+m) = block (CycleCount.words n) (CycleCount.words m) := by
  induction n with
  | zero => simp [CycleCount.words, block]
  | succ n ih =>
    rw [Nat.succ_add, CycleCount.words, ih, CycleCount.words]
    have app (P R S : List (List Bool)) : block (P++R) S = block P S ++ block R S := by
      simp [block]
    rw [app, map_block, map_block]
theorem block_sum (g : List ℕ) (y : ℝ) (n : ℕ) (P R : List (List Bool))
    (size : ∀ u ∈ P, u.length = n) :
    ((block P R).map (wt (n::g) y)).sum =
      (P.map (LogSwitch.cyclicWeight y)).sum * (R.map (wt g y)).sum := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    have e : block (u::P) R = R.map (u ++ ·) ++ block P R := by rfl
    have z : wt (n::g) y ∘ (u ++ ·) =
        fun v => LogSwitch.cyclicWeight y u * wt g y v := by
      rw [← size u (by simp)]
      funext v
      exact wt_append g y u v
    rw [e, List.map_append, List.sum_append, List.map_map, z,
      List.sum_map_mul_left, ih (fun w hw => size w (by simp [hw])),
      List.map_cons, List.sum_cons, add_mul]
theorem masks_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := (hg n (by simp)).2
    have htail : admissible g := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem Q_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y = LogSwitch.coverProduct y g :=
  (Q_masks g hg y).trans (masks_product g hg y)
theorem union_product (g h : List ℕ) (hg : admissible g) (hh : admissible h) (y : ℝ) :
    Q (g++h).sum ((g++h).sum/2) (GraphVariation.m (g++h)) y =
      Q g.sum (g.sum/2) (GraphVariation.m g) y * Q h.sum (h.sum/2) (GraphVariation.m h) y := by
  have both : admissible (g++h) := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hg i h
    · exact hh i h
  rw [Q_product _ both, Q_product _ hg, Q_product _ hh]
  simp [LogSwitch.coverProduct]
theorem graph_series_product (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (LogSwitch.coverProduct (exp t - 1) g) := by
  rw [← Q_product g hg]
  exact graph_series g hg hn t
theorem graph_retention_product (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    event (1-exp (-t)) (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t - 1) g := by
  rw [← Q_product g hg]
  exact (graph_retention g hg t ht).2.2
end
end Coupon.WordBridgeTest
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
noncomputable section
theorem law (g : List ℕ) :
    CountLaw g.sum g.sum (GraphVariation.m g) (successes g) := by
  intro d
  apply Int.ofNat_inj.mp
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  simp only [TailOnto.transfer, Nat.mul_assoc]
  exact GraphVariation.dot_as_sum (fun j => (g.sum-j).factorial * stirling d (g.sum-j))
    (GraphVariation.m g) _
theorem cutoff (g : List ℕ) (j : ℕ) (h : g.sum < j) : GraphVariation.m g j = 0 := by
  rw [← hist_good, hist, List.filter_eq_nil_iff.mpr]
  · rfl
  intro M hm
  have hl := ((good_mem g M).mp hm).1.length_le
  rw [List.length_range] at hl
  simp [show M.length ≠ j by omega]
theorem all_masks (g : List ℕ) (y : ℝ) :
    Q g.sum g.sum (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (cutoff g),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem all_product (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := hg n (by simp)
    have htail : ∀ i ∈ g, 0 < i := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem same_cycle (y : ℝ) (r : ℕ) : LogSwitch.cycle y r = Coupon.cycle y r := by
  rw [LogSwitch.cycle_trace]
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | 1 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | r+2 =>
      rw [LogSwitch.trace_step, Coupon.cycle, ih r (by omega), ih (r+1) (by omega)]
theorem same_product (g : List ℕ) (y : ℝ) :
    LogSwitch.coverProduct y g = Coupon.coverProduct y g := by
  induction g with
  | nil => simp [LogSwitch.coverProduct,Coupon.coverProduct]
  | cons r g ih => simp [LogSwitch.coverProduct,Coupon.coverProduct,same_cycle] at ih ⊢; simp [ih]
theorem series (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (t : ℝ) :
    egf (fun d => (successes g d : ℝ)) t (Coupon.coverProduct (exp t - 1) g) := by
  rw [← same_product, ← all_product g hg, ← all_masks]
  exact count_hasSum (law g) t
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
theorem block_length (g : List ℕ) (j r : ℕ) : (blocks g j r).sum = j + (r + g.sum) := by
  simp [blocks, TailTrace.rest_sum]
theorem block_pos {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r : ℕ) :
    ∀ i ∈ blocks g j r, 0 < i := by
  intro i hi
  rw [blocks,List.mem_append] at hi
  rcases hi with e|e
  · have := (List.mem_replicate.mp e).2
    omega
  by_cases h : r = 0
  · exact hg _ (by simpa [TailTrace.rest,h] using e)
  simp only [TailTrace.rest,ite_eq_right h,List.mem_cons] at e
  rcases e with e|e
  · omega
  · exact hg _ e
theorem required (y : ℝ) (g : List ℕ) (j : ℕ) :
    Coupon.coverProduct y (List.replicate j 1 ++ g) = y^j * Coupon.coverProduct y g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,Coupon.coverProduct,Coupon.cycle,ih]
    ring
theorem block_product (g : List ℕ) (j r : ℕ) (t : ℝ) :
    Coupon.coverProduct (exp t-1) (blocks g j r) = Bfun g j r t := by
  rw [blocks, required]
  by_cases h : r=0
  · simp [Bfun,TailTrace.rest,h,mul_comm]
  · simp [Bfun,TailTrace.rest,h,Coupon.coverProduct]
    ring
theorem count_kernel {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r d : ℕ) :
    kernel g j r d = (successes (blocks g j r) d : ℝ) := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r)
    (a := fun i => (successes (blocks g j r) i : ℝ)/i.factorial)
    (fun t => by
      have h := series _ (block_pos hg j r) t
      rw [block_product] at h
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
def clauses (g : List ℕ) :=
  (List.finRange g.sum).map fun v => [left g v, right g v]
theorem cover (g w : List ℕ) :
    Deletion.covers (clauses g) w = true ↔ Words.covered (left g) (right g) (Words.seen w) := by
  simp [Deletion.covers_iff, clauses, Words.covered, Words.seen]
theorem words (A : List ℕ) (d : ℕ) : Deletion.words A d = Words.words A d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Deletion.words,Deletion.block,Words.words,ih]
theorem count_eq (g : List ℕ) (d : ℕ) :
    Deletion.count (List.range g.sum) (Deletion.covers (clauses g)) d = successes g d := by
  classical
  rw [Deletion.count, words, List.countP_eq_length_filter,successes,Words.successes,Words.count]
  congr 1
  apply List.filter_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,cover])
theorem deletion {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r s : ℕ) :
    let N := j+(r+g.sum)
    ((s-N:ℕ):ℝ) * kernel g j r s ≤ s*(N:ℝ)*kernel g j r (s-1) := by
  intro N
  have h := Deletion.cover_deletion (List.range (blocks g j r).sum) (clauses (blocks g j r)) s
  rw [count_eq,count_eq,List.length_range,block_length] at h
  rw [count_kernel hg, count_kernel hg]
  exact_mod_cast h
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
theorem split (n : ℕ) (g : List ℕ) (P : ℕ → Prop) : hits (n::g) P ↔
    (∀ i : ℕ, i < n → P i ∨ P ((i+1)%n)) ∧ hits g (fun i => P (n+i)) := by
  unfold hits Words.covered left right
  constructor
  · intro h
    constructor
    · intro i hi
      have a := h ⟨i,by simp; omega⟩
      simpa only [following,ite_eq_left hi] using a
    · intro v
      have a := h ⟨n+v.val,by simp⟩
      simpa only [following_tail] using a
  · rintro ⟨a,b⟩ ⟨i,hi⟩
    change P i ∨ P (following _ i)
    rw [List.sum_cons] at hi
    by_cases e : i < n
    · rw [following,ite_eq_left e]
      exact a i e
    · rw [following,ite_eq_right e]
      simpa only [Nat.add_sub_of_le (by omega : n ≤ i)] using b ⟨i-n,by omega⟩
theorem one (g : List ℕ) (P : ℕ → Prop) :
    hits (1::g) P ↔ P 0 ∧ hits g (fun i => P (i+1)) := by
  rw [split]
  simp [Nat.add_comm]
theorem two (g : List ℕ) (P : ℕ → Prop) :
    hits (2::g) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2)) := by
  rw [split]
  simp only [Nat.add_comm 2]
  apply and_congr_left
  intro _
  constructor
  · exact fun h => h 0 (by omega)
  · intro h i hi
    have e : i=0 ∨ i=1 := by omega
    rcases e with e|e
    · subst i; exact h
    · subst i; exact h.symm
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
theorem range (n : ℕ) :
    (Deletion.extend (Deletion.extend (List.range n))).map renumber =
      List.range (n+2) := by
  have h (m : ℕ) : List.range (m+1) = 0 :: (List.range m).map Nat.succ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      conv_lhs => rw [List.range_succ, ih]
      rw [List.range_succ, List.map_append]
      rfl
  rw [h (n+1), h n]
  simp [Deletion.extend,renumber,codeLetter,Function.comp_def]
theorem required_pair (g : List ℕ) (w : List (Option (Option ℕ))) :
    Deletion.required (Deletion.required (Deletion.covers (clauses g))) w = true ↔
      hits (1::1::g) (Words.seen (w.map renumber)) := by
  rw [Deletion.required_pair_iff,one,one]
  have z (a : Option (Option ℕ)) :
      Words.seen (w.map renumber) (renumber a) ↔ a ∈ w :=
    List.mem_map_of_injective (inj_codeLetter (inj_codeLetter Function.injective_id))
  change _ ↔ Words.seen _ (renumber none) ∧ Words.seen _ (renumber (some none)) ∧
    hits g (fun i => Words.seen _ (renumber (some (some i))))
  simp only [z,clauses,List.forall_mem_map,List.mem_finRange,forall_const,hits,Words.covered]
  simp
theorem pair_count (g : List ℕ) (d : ℕ) :
    Deletion.count (Deletion.extend (Deletion.extend (List.range g.sum)))
      (Deletion.required (Deletion.required (Deletion.covers (clauses g)))) d =
      successes (1::1::g) d := by
  classical
  rw [Deletion.count, List.countP_eq_length_filter, successes, Words.successes, Words.count]
  have he : (1::1::g).sum = g.sum+2 := by simp; omega
  rw [congrArg List.range he,← range,← map_words,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact required_pair g w
theorem block_square (g : List ℕ) (hp : 0 < g.sum) {D d : ℕ} (hd : D ≤ d) (L : ℕ) :
    let z := D-2*L-g.sum
    let S := ∑ i ∈ Finset.Icc 1 L, ((z:ℝ)/g.sum)^i/i.factorial
    S^2*(successes g d : ℝ) ≤ successes (1::1::g) d := by
  have h := TailCounts.square (List.range g.sum) (clauses g) (by simpa using hp) hd L
  rw [count_eq, pair_count,List.length_range] at h
  exact h
theorem square {g : List ℕ} (hg : ∀ i ∈ g, 0 < i)
    (j r d D L : ℕ) (hd : D ≤ d) (hn : 2*j+(r+4)+g.sum ≤ d) :
    let N := j+2+(r+g.sum)
    let v := ((D-2*L-N : ℕ):ℝ)/N
    let S := ∑ i ∈ Finset.Icc 1 L, v^i/i.factorial
    S^2 * kernel g (j+2) r d ≤ kernel g j (r+4) d := by
  intro N v S
  have h := block_square (blocks g (j+2) r) (by rw [block_length]; omega) hd L
  rw [block_length,← count_kernel hg] at h
  have e : 1::1::blocks g (j+2) r = blocks g (j+4) r := by
    unfold blocks
    rw [show j+4=j+2+1+1 by omega, List.replicate_succ,List.replicate_succ]
    rfl
  rw [e,← count_kernel hg] at h
  apply le_trans h
  rw [coefficient, coefficient]
  exact TailTrace.compare g j r d hn
end
end Coupon.TailWords
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
theorem log_step (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1/2) * (log (x+1) - log x) := by
  have lo : 0 ≤ 1/(2*x+1) := by positivity
  have hi : 1/(2*x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have b := Real.sum_range_le_log_div lo hi 1
  rw [show (1+1/(2*x+1))/(1-1/(2*x+1)) = (x+1)/x by
    rw [div_eq_iff (by linarith)]
    field_simp
    ring, Real.log_div (by positivity) hx.ne'] at b
  simp at b
  have h : 2/(2*x+1) ≤ log (x+1) - log x := by
    rw [div_eq_mul_inv]
    norm_num at b
    linarith
  have := (div_le_iff₀ (by positivity : 0 < 2*x+1)).mp h
  linarith
theorem factorial_bound (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2) * log n - n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul
      (by positivity) (by positivity)]
    linarith [log_step n (by exact_mod_cast hn)]
theorem poisson_mass (n : ℕ) (hn : 0 < n) :
    exp (-1) / √(n:ℝ) ≤ exp (-(n:ℝ)) * (n:ℝ)^n / n.factorial := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp, Real.log_sqrt h.le, Real.log_pow]
  linarith [factorial_bound n hn]
theorem power_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    a^j+b^j ≤ (a+b)^j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb),
      show 0 ≤ a^j*b by positivity, show 0 ≤ b^j*a by positivity]
theorem pair_cap (g : List ℕ) (hg : admissible g) (a b : ℝ) :
    0 ≤ F a b g ∧ F a b g ≤ (a^2+b^2)^(g.sum/2) := by
  induction g with
  | nil => simp [F]
  | cons n g ih =>
    obtain ⟨h₀,h₁⟩ := hg n List.mem_cons_self
    have ht : admissible g := fun k hk => hg k (List.mem_cons_of_mem n hk)
    obtain ⟨lo,hi⟩ := ih ht
    have he : n = 2*(n/2) := by omega
    have hn : 0 ≤ a^n + b^n := by rw [he, pow_mul, pow_mul]; positivity
    have hb : a^n + b^n ≤ (a^2+b^2)^(n/2) := by
      have t := power_sum _ _ (sq_nonneg a) (sq_nonneg b) (n/2) (by omega)
      rw [← pow_mul, ← pow_mul, ← he] at t
      exact t
    rw [List.sum_cons, show (n+g.sum)/2=n/2+g.sum/2 by omega, pow_add]
    exact ⟨mul_nonneg hn lo, mul_le_mul hb hi lo (by positivity)⟩
theorem signed_counts :
    DrawExample.diff 83 = -4096 * (Nat.factorial 83 : ℤ) ∧
    DrawExample.diff 84 = 58060800 * (Nat.factorial 83 : ℤ) := by
  rw [DrawExample.real_output, DrawExample.real_output]
  set_option maxRecDepth 8000 in
  set_option maxHeartbeats 1500000 in
    decide +kernel
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by
  have hy : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [cover_eq_F hy]
  have h := (pair_cap g hg (U (exp t-1)) (V (exp t-1))).2
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  have hsum : U (exp t-1)^2 + V (exp t-1)^2 = exp (2*t) - 1 := by
    obtain ⟨s,p,_⟩ := root_relations hy
    rw [two_mul, Real.exp_add]
    nlinarith [congrArg (fun z : ℝ => z^2) s]
  have he := even_sum g hg
  have e : exp (-(g.sum:ℝ)*t) = exp (-2*t) ^ (g.sum/2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have hh : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
    rw [hh]
    ring
  rw [hsum,e,← mul_pow,mul_sub,← Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero,mul_one]
theorem single (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (t : ℝ) (ht : 0 < t) (hh : (g.sum:ℝ)*t=d) :
    exp (-(d:ℝ)) * (d:ℝ)^d / d.factorial * prob g d ≤ (1-exp (-2*t))^(g.sum/2) := by
  have S := WordBridgeTest.graph_series_product g hg hn t
  apply le_trans _ (cap g hg t ht)
  rw [neg_mul,hh]
  have single :
      (g.sum:ℝ)^d * prob g d * t^d / d.factorial ≤ LogSwitch.coverProduct (exp t-1) g := by
    rw [← S.tsum_eq]
    apply S.summable.le_tsum d
    intro k _
    positivity
  have a := mul_le_mul_of_nonneg_left single (exp_pos (-(d:ℝ))).le
  convert a using 1
  rw [show (d:ℝ)^d = (g.sum:ℝ)^d*t^d by rw [← mul_pow,hh]]
  ring
theorem compact_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) (b : ℝ) (hdn : (d:ℝ) ≤ b * g.sum) :
    exp (-1) / √(d:ℝ) * prob g d ≤ exp (-(exp (-2*b)/2) * g.sum) := by
  have hp : 0 ≤ prob g d := by unfold prob; positivity
  have h : (0:ℝ) < g.sum := by exact_mod_cast hn
  let t := (d:ℝ)/g.sum
  have ht : 0 < t := by unfold t; positivity
  have hb' : t ≤ b := (div_le_iff₀ h).mpr hdn
  have hh : (g.sum:ℝ)*t=d := mul_div_cancel₀ _ h.ne'
  apply (mul_le_mul_of_nonneg_right (poisson_mass d hd) hp).trans
  apply (single g hg hn d t ht hh).trans
  have he := even_sum g hg
  have he' : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by
    exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
  rw [show -(exp (-2*b)/2) * g.sum = ((g.sum/2:ℕ):ℝ) * -exp (-2*b) by rw [he']; ring,
      Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  linarith [exp_le_exp.mpr (show -2*b ≤ -2*t by linarith), Real.add_one_le_exp (-exp (-2*b))]
theorem exponential (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g : List ℕ, admissible g → 0 < g.sum →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ b * g.sum → prob g d ≤ C * exp (-c * g.sum) := by
  let c := exp (-2*b)/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨b / (c * exp (-1)), c, by positivity, hc, ?_⟩
  intro g hg hn d hd hd'
  have h := compact_cap g hg hn d hd b hd'
  have he : exp (-(exp (-2*b)/2) * g.sum) * exp (c*g.sum) = exp (-c*g.sum) := by
    rw [← Real.exp_add]; congr 1; unfold c; ring
  have hs : √(d:ℝ) ≤ (d:ℝ) := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    prob g d ≤ (√(d:ℝ) / exp (-1)) * exp (-(exp (-2*b)/2) * g.sum) := by
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ √(d:ℝ) / exp (-1) by positivity)
      convert h' using 1
      field_simp
    _ ≤ (b / (c * exp (-1)) * exp (c*g.sum)) * exp (-(exp (-2*b)/2) * g.sum) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have hh : c * √(d:ℝ) ≤ b * exp (c*g.sum) := by
        calc
          _ ≤ c * (b*g.sum) := mul_le_mul_of_nonneg_left (hs.trans hd') hc.le
          _ = b * (c*g.sum) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c*g.sum)]) hb.le
      field_simp
      linarith
    _ = _ := by rw [← he]; ring
end
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
noncomputable section
def probability (g : List ℕ) (d : ℕ) :=
  (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) :=
  iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
theorem counting (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    coefficient g d = scale g.sum d * probability g d := by
  refine taylor (a := fun i => scale g.sum i * probability g i) (f := fun t => LogSwitch.coverProduct (exp t-1) g) ?_ d
  intro t
  have h := WordBridgeTest.graph_series_product g hg hn t
  apply h.congr
  intro s
  apply Finset.sum_congr rfl
  intro j _
  unfold scale probability
  ring
theorem bridge (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (he : ∀ t : ℝ, P t = (LogSwitch.coverProduct (exp t-1) g:ℂ)) :
    Represents P g.sum (probability g) :=
  of_real hP (WordBridgeTest.graph_series_product g hg hn) he
theorem exponential_comparison {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (r : ℝ) :
    exp r * coefficient h d < coefficient g d ↔
      exp r * probability h d < probability g d := by
  rw [counting g hg hn,counting h hh (by omega),eq,mul_left_comm (exp r)]
  exact mul_lt_mul_iff_right₀ (scale_pos hn d)
theorem coefficient_pos {g : List ℕ} (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    0 < coefficient g d ↔ 0 < probability g d := by
  rw [counting g hg hn]
  exact mul_pos_iff_of_pos_left (scale_pos hn d)
theorem log_ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) :
    exp (log (coefficient g d) - log (coefficient h d)) =
      probability g d / probability h d := by
  rw [exp_sub,exp_log hp,exp_log hq,counting g hg hn,counting h hh (by omega),eq,
    mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem gap {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) (r : ℝ) :
    r ≤ log (coefficient g d) - log (coefficient h d) ↔
      exp r * probability h d ≤ probability g d := by
  have hv := (coefficient_pos hh (by omega) d).mp hq
  rw [← exp_le_exp, log_ratio hg hh hn eq d hp hq, le_div_iff₀ hv]
end
end Coupon.ProbabilityBridge
namespace Coupon.DrawBridge
open Unions TailWords TailKernel Real
noncomputable section
theorem append_product (x : ℝ) (g h : List ℕ) :
    coverProduct x (g ++ h) = coverProduct x g * coverProduct x h := by
  induction g with
  | nil => simp [coverProduct]
  | cons i g ih => rw [List.cons_append, coverProduct, coverProduct, ih, mul_assoc]
theorem egf_sub {f g : ℕ → ℝ} {t u v : ℝ} (hf : egf f t u) (hg : egf g t v) :
    egf (fun d => f d - g d) t (u-v) := by
  exact (HasSum.sub hf hg).congr_fun fun d => by simp only [sub_mul,sub_div]
theorem egf_mul {f : ℕ → ℝ} {t u : ℝ} (k : ℝ) (hf : egf f t u) :
    egf (fun d => k*f d) t (k*u) := by
  exact (HasSum.mul_left k hf).congr_fun fun d => by ring
theorem egf_equal {f g : ℕ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ t, egf f t (F t)) (hg : ∀ t, egf g t (F t)) (d : ℕ) :
    f d = g d := by
  have coeff (p : ℕ → ℝ) (h : ∀ t, egf p t (F t)) :
      iteratedDeriv d F 0 / d.factorial = p d / d.factorial := by
    refine SeriesCoefficient.taylor (f := F) (a := fun i => p i/i.factorial) ?_ d
    intro t
    exact (h t).congr_fun fun i => by ring
  exact (div_left_inj₀ (by positivity : (d.factorial : ℝ) ≠ 0)).mp
    ((coeff f hf).symm.trans (coeff g hg))
def factor (a b : ℕ) : ℝ := (-1:ℝ)^a * (if a=b then 2 else 1)
def counts (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * (successes (blocks (shared ++ xs) a (b-a)) d : ℝ) +
    counts shared d (a+b) xs
theorem block_egf (shared xs : List ℕ) (a b : ℕ) (h : a ≤ b)
    (hg : ∀ i ∈ shared ++ xs, 0 < i) (t : ℝ) :
    egf (fun d => factor a b * (successes (blocks (shared ++ xs) a (b-a)) d : ℝ)) t
      (coverProduct (exp t-1) shared * (-(exp t-1))^a *
        Coupon.cycle (exp t-1) (b-a) * coverProduct (exp t-1) xs) := by
  have hs := egf_mul (factor a b) (TailWords.series _ (block_pos hg a (b-a)) t)
  simp only [block_product, Bfun, append_product] at hs
  unfold factor at *
  rw [neg_pow (exp t-1) a]
  by_cases e : a=b
  · subst b
    simp only [Nat.sub_self, ite_true, Coupon.cycle] at hs ⊢
    convert hs using 1
    ring
  · have ne : b-a ≠ 0 := by omega
    simp only [ite_eq_right e, ite_eq_right ne] at hs ⊢
    convert hs using 1
    ring
theorem corrections_egf (shared : List ℕ) (b : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, a ≤ b) (hp : ∀ i ∈ shared, 0 < i) (hx : ∀ i ∈ xs, 0 < i) (t : ℝ) :
    egf (fun d => counts shared d b xs) t
      (coverProduct (exp t-1) shared * Impact.corrections (exp t-1) b xs) := by
  induction xs generalizing b with
  | nil => simp [counts, Impact.corrections, egf]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ i ∈ xs, 0 < i := fun i hi => hx i (by simp [hi])
    have hg : ∀ i ∈ shared ++ xs, 0 < i := by
      intro i hi
      exact (List.mem_append.mp hi).elim (hp i) (ht i)
    have hn : ∀ i ∈ xs, i ≤ a+b := by
      intro i hi
      have := h i (by simp [hi])
      omega
    rw [Impact.corrections, mul_add, ← mul_assoc, ← mul_assoc]
    exact TailKernel.add (block_egf shared xs a b ha hg t) (ih (a+b) hn ht)
theorem signed_counts (shared : List ℕ) (b c : ℕ) (xs zs : List ℕ)
    (hp : ∀ i ∈ shared, 0 < i)
    (hx : ∀ i ∈ b::xs, 0 < i) (hz : ∀ i ∈ c::zs, 0 < i)
    (hb : ∀ i ∈ xs, i ≤ b) (hc : ∀ i ∈ zs, i ≤ c)
    (he : b+xs.sum = c+zs.sum) (d : ℕ) :
    (successes (shared ++ b::xs) d : ℝ) - successes (shared ++ c::zs) d =
      counts shared d b xs - counts shared d c zs := by
  let F : ℝ → ℝ := fun t => coverProduct (exp t-1) (shared ++ b::xs) -
    coverProduct (exp t-1) (shared ++ c::zs)
  refine egf_equal (F := F)
    (f := fun i => (successes (shared ++ b::xs) i : ℝ) - successes (shared ++ c::zs) i)
    (g := fun i => counts shared i b xs - counts shared i c zs) ?_ ?_ d
  · intro t
    exact egf_sub (TailWords.series _ (fun i hi => (List.mem_append.mp hi).elim (hp i) (hx i)) t)
      (TailWords.series _ (fun i hi => (List.mem_append.mp hi).elim (hp i) (hz i)) t)
  · intro t
    unfold F
    rw [append_product,append_product,Impact.compareResiduals _ _ _ _ _ _ hb hc he,mul_sub]
    exact egf_sub
      (corrections_egf shared b xs hb hp (fun i hi => hx i (by simp [hi])) t)
      (corrections_egf shared c zs hc hp (fun i hi => hz i (by simp [hi])) t)
theorem reduced_size (g : List ℕ) (a b n : ℕ) (h : a ≤ b) (hn : n = a+b+g.sum) :
    (blocks g a (b-a)).sum = n-a := by
  rw [TailWords.block_length]
  omega
def term (n : ℕ) (g : List ℕ) (a b d : ℕ) : ℝ :=
  (1 - (a:ℝ)/n)^d * ProbabilityBridge.probability (blocks g a (b-a)) d
theorem term_eq_word_count (g : List ℕ) (a b n d : ℕ)
    (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) :
    term n g a b d = (successes (blocks g a (b-a)) d : ℝ) / (n:ℝ)^d := by
  have hn' : 0 < n := by omega
  have hnz : (n:ℝ) ≠ 0 := by positivity
  have hp : (0:ℝ) < ↑(n-a) := by exact_mod_cast (show 0 < n-a by omega)
  have he : 1 - (a:ℝ)/n = (↑(n-a):ℝ)/n := by
    rw [Nat.cast_sub (by omega : a ≤ n),sub_div,div_self hnz]
  rw [term, ProbabilityBridge.probability, (GraphVariation.space _ _).2,
    reduced_size g a b n h hn, Nat.cast_pow, he, div_pow]
  rw [mul_comm]
  exact div_mul_div_cancel₀ (pow_pos hp d).ne'
theorem term_eq_coefficient (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) :
    term n g a b d = kernel g a (b-a) d / (n:ℝ)^d := by
  rw [count_kernel hg, term_eq_word_count g a b n d ha h hn]
def comparison (n : ℕ) (shared : List ℕ) (d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => factor a b * term n (shared ++ xs) a b d + comparison n shared d (a+b) xs
theorem comparison_eq (n : ℕ) (shared : List ℕ) (d b : ℕ) (xs : List ℕ)
    (hx : ∀ i ∈ xs, 0 < i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = shared.sum + (b+xs.sum)) :
    comparison n shared d b xs = counts shared d b xs / (n:ℝ)^d := by
  induction xs generalizing b with
  | nil => simp [comparison, counts]
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    have ha := hx a (by simp)
    have h := hb a (by simp)
    have hxs : ∀ i ∈ xs, 0 < i := fun i hi => hx i (by simp [hi])
    have hn' : ∀ i ∈ xs, i ≤ a+b := by
      intro i hi
      have := hb i (by simp [hi])
      omega
    rw [comparison, counts, add_div, ih _ hxs hn' (by omega),
        term_eq_word_count _ a b n d ha h (by rw [List.sum_append]; omega), mul_div_assoc]
theorem signed_probabilities (n : ℕ) (shared : List ℕ) (b c : ℕ) (xs zs : List ℕ)
    (hp : ∀ i ∈ shared, 0 < i)
    (hx : ∀ i ∈ b::xs, 0 < i) (hz : ∀ i ∈ c::zs, 0 < i)
    (hb : ∀ i ∈ xs, i ≤ b) (hc : ∀ i ∈ zs, i ≤ c)
    (hn : n = shared.sum + (b+xs.sum)) (hm : n = shared.sum + (c+zs.sum)) (d : ℕ) :
    ProbabilityBridge.probability (shared ++ b::xs) d -
      ProbabilityBridge.probability (shared ++ c::zs) d =
      comparison n shared d b xs - comparison n shared d c zs := by
  have e : b+xs.sum = c+zs.sum := by omega
  rw [comparison_eq _ _ _ _ _ (fun i hi => hx i (by simp [hi])) hb hn,
      comparison_eq _ _ _ _ _ (fun i hi => hz i (by simp [hi])) hc hm,
      ← sub_div, ← signed_counts _ _ _ _ _ hp hx hz hb hc e d, sub_div]
  unfold ProbabilityBridge.probability
  rw [(GraphVariation.space _ _).2,(GraphVariation.space _ _).2,
      Nat.cast_pow,Nat.cast_pow,List.sum_append,List.sum_append,List.sum_cons,
      List.sum_cons,← hn,← hm]
theorem stirling_cut {d k : ℕ} (h : d < k) : WordSeries.stirling d k = 0 := by
  induction d generalizing k with
  | zero => simp [WordSeries.stirling, show k ≠ 0 by omega]
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [WordSeries.stirling, ih (by omega : d < k+1), ih (by omega : d < k)]
      simp
theorem trace_cut (W : ℕ → ℝ) (r j d : ℕ)
    (hW : ∀ i, d < i → W i = 0) (hd : 2*d < 2*j+r) :
    TailTrace.tr W r j = 0 := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 => rw [TailTrace.tr, hW _ (by omega), add_zero]
    | 1 => rw [TailTrace.tr, hW _ (by omega)]
    | r+2 =>
      rw [TailTrace.tr, ih (r+1) (by omega) (j+1) (by omega),
          ih r (by omega) (j+1) (by omega), add_zero]
theorem product_cut (g : List ℕ) (j d : ℕ) (hd : 2*d < 2*j+g.sum) :
    TailTrace.prod (TailOnto.weight d) g j = 0 := by
  induction g generalizing j with
  | nil =>
    simp only [List.sum_nil] at hd
    rw [TailTrace.prod, TailOnto.weight, stirling_cut (by omega : d < j)]
    simp
  | cons r g ih =>
    rw [List.sum_cons] at hd
    rw [TailTrace.prod]
    by_cases h : 2*d < g.sum
    · have h0 : ∀ i : ℕ, 0 < i →
          TailTrace.prod (TailOnto.weight d) g i = 0 :=
        fun i _ => ih _ (by omega)
      by_cases h' : 0 < 2*j+r
      · exact trace_cut _ r j 0 h0 (by omega)
      · rw [show r=0 by omega, TailTrace.tr, ih _ (by omega), add_zero]
    · refine trace_cut _ r j ((2*d-g.sum)/2) ?_ (by omega)
      intro i hi
      exact ih i (by omega)
theorem term_cut (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) (hd : 2*d < n) :
    term n g a b d = 0 := by
  rw [term_eq_coefficient g a b n d hg ha h hn, TailKernel.coefficient, TailTrace.K,
      product_cut _ _ _ (by rw [TailTrace.rest_sum]; omega), zero_div]
theorem term_nonneg (g : List ℕ) (a b n d : ℕ)
    (ha : 0 < a) (h : a ≤ b) (hn : n = a+b+g.sum) :
    0 ≤ term n g a b d := by
  rw [term_eq_word_count g a b n d ha h hn]
  positivity
def multiplicity (k b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => (if a=k then (if a=b then 2 else 1) else 0) + multiplicity k (a+b) xs
theorem strict_carrier (k b : ℕ) (xs : List ℕ)
    (h : ∀ i ∈ xs, i < b) : multiplicity k b xs = xs.count k := by
  induction xs generalizing b with
  | nil => simp [multiplicity]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ i ∈ xs, i < a+b := by
      intro i hi
      have := h i (by simp [hi])
      omega
    rw [multiplicity, ih (a+b) ht, List.count_cons]
    simp [ha.ne, Nat.add_comm]
theorem multiplicity_bound (k b : ℕ) (xs : List ℕ)
    (hp : ∀ i ∈ xs, 0 < i) (h : ∀ i ∈ xs, i ≤ b) :
    multiplicity k b xs ≤ (b::xs).count k ∧
    (b::xs).count k ≤ multiplicity k b xs + 1 := by
  cases xs with
  | nil =>
    rw [multiplicity, List.count_cons, List.count_nil]
    split <;> omega
  | cons a xs =>
    have ha := hp a (by simp)
    have ht : ∀ i ∈ xs, i < a+b := by
      intro i hi
      have := h i (by simp [hi])
      omega
    rw [multiplicity, strict_carrier k _ xs ht, List.count_cons, List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> omega
theorem simple_successors (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n)
    (i : ℕ) (hi : i < g.sum) :
    following g i ≠ i ∧ following g (following g i) ≠ i := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have hn := hg n List.mem_cons_self
    have ht : ∀ m ∈ g, 3 ≤ m := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · have hh : following (n::g) i < n := by
        rw [following_head _ _ _ h]
        split <;> omega
      rw [following_head _ _ _ hh, following_head _ _ _ h]
      split <;> split <;> omega
    · obtain ⟨j,rfl⟩ : ∃ j, i = n+j := ⟨i-n,by omega⟩
      obtain ⟨h₁,h₂⟩ := ih ht j (by omega)
      rw [following_tail, following_tail]
      omega
theorem packet_model (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) :
    (∀ v : Fin g.sum, left g v ≠ right g v) ∧
    (∀ x < g.sum, ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v) ∧
    (∀ x < g.sum, ∀ y < g.sum, (∀ v, incident g x v ↔ incident g y v) → x = y) := by
  refine ⟨fun v => Ne.symm (simple_successors g hg _ v.isLt).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,he,hu⟩ := following_preimage _ _ hx
    refine ⟨⟨x,hx⟩,⟨i,hi⟩,?_,?_⟩
    · intro h
      exact (simple_successors g hg i hi).1 (he.trans (congrArg Fin.val h))
    · intro w
      constructor
      · rintro (h|h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (hu _ w.isLt h))
      · rintro (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr he
  · intro x hx y hy h
    by_contra hne
    have hxy : following g x = y :=
      ((h ⟨x,hx⟩).mp (Or.inl rfl)).resolve_left hne
    have hyx : following g y = x :=
      ((h ⟨y,hy⟩).mpr (Or.inl rfl)).resolve_left (Ne.symm hne)
    exact (simple_successors g hg x hx).2 (by rw [hxy,hyx])
theorem mandatory (g : List ℕ) (a r : ℕ) (P : ℕ → Prop) :
    hits (blocks g a r) P ↔ (∀ i < a, P i) ∧
      hits (TailTrace.rest g r) (fun i => P (i+a)) := by
  induction a generalizing P with
  | zero => simp [blocks]
  | succ a ih =>
    rw [show blocks g (a+1) r = 1::blocks g a r by
          simp only [blocks,List.replicate_succ,List.cons_append],
        TailWords.one, ih, and_assoc.symm]
    simp only [Nat.add_assoc]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨h0,h⟩ (_|i) hi
      · exact h0
      · exact h i (by omega)
    · intro h
      exact ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
theorem auxiliary (g : List ℕ) (P : ℕ → Prop) :
    (hits (TailTrace.rest g 0) P ↔ hits g P) ∧
    (hits (TailTrace.rest g 1) P ↔ P 0 ∧ hits g (fun i => P (i+1))) ∧
    (hits (TailTrace.rest g 2) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2))) :=
  ⟨Iff.rfl,TailWords.one g P,TailWords.two g P⟩
theorem carrier (g : List ℕ) (hne : g ≠ []) :
    ∃ b xs, g.Perm (b::xs) ∧ ∀ i ∈ xs, i ≤ b := by
  induction g with
  | nil => contradiction
  | cons a g ih =>
    by_cases h : g = []
    · subst g
      exact ⟨a,[],List.Perm.refl _,by simp⟩
    obtain ⟨b,xs,hp,hb⟩ := ih h
    by_cases e : a ≤ b
    · refine ⟨b,a::xs,(hp.cons a).trans (List.Perm.swap _ _ _),?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact e
      · exact hb _ hi
    · refine ⟨a,b::xs,hp.cons a,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · have := hb i hi
        omega
theorem product_perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) :
    coverProduct y g = coverProduct y h := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [coverProduct,coverProduct,ih]
  | swap _ _ _ => simp only [coverProduct]; ring
  | trans _ _ ih ik => exact ih.trans ik
theorem probability_perm {g h : List ℕ} (hg : ∀ i ∈ g, 0 < i)
    (e : g.Perm h) (d : ℕ) :
    ProbabilityBridge.probability g d = ProbabilityBridge.probability h d := by
  have hh : ∀ i ∈ h, 0 < i := fun i hi => hg i (e.mem_iff.mpr hi)
  have he : (successes g d : ℝ) = successes h d := by
    refine egf_equal (f := fun i => (successes g i : ℝ))
      (g := fun i => (successes h i : ℝ))
      (F := fun t => coverProduct (exp t-1) g) (TailWords.series g hg) ?_ d
    intro t
    rw [product_perm _ e]
    exact TailWords.series h hh t
  unfold ProbabilityBridge.probability
  rw [he,(GraphVariation.space g d).2,(GraphVariation.space h d).2,e.sum_eq]
theorem residual_pair (shared g h : List ℕ)
    (hp : ∀ i ∈ shared, 0 < i) (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i)
    (ne : g ≠ []) (eq : g.sum = h.sum) :
    ∃ b c xs zs, g.Perm (b::xs) ∧ h.Perm (c::zs) ∧
      (∀ i ∈ xs, i ≤ b) ∧ (∀ i ∈ zs, i ≤ c) ∧
      ∀ d : ℕ, ProbabilityBridge.probability (shared ++ g) d -
          ProbabilityBridge.probability (shared ++ h) d =
        comparison (shared.sum+g.sum) shared d b xs -
          comparison (shared.sum+g.sum) shared d c zs := by
  obtain ⟨b,xs,pb,hb⟩ := carrier g ne
  have hx : ∀ i ∈ b::xs, 0 < i := fun i hi => hg i (pb.mem_iff.mpr hi)
  have ne' : h ≠ [] := by
    intro z
    have := hx b (by simp)
    rw [z,pb.sum_eq,List.sum_cons,List.sum_nil] at eq
    omega
  obtain ⟨c,zs,pc,hc⟩ := carrier h ne'
  have hz : ∀ i ∈ c::zs, 0 < i := fun i hi => hh i (pc.mem_iff.mpr hi)
  refine ⟨b,c,xs,zs,pb,pc,hb,hc,?_⟩
  intro d
  rw [probability_perm (fun i hi => (List.mem_append.mp hi).elim (hp i) (hg i))
        (pb.append_left shared),
      probability_perm (fun i hi => (List.mem_append.mp hi).elim (hp i) (hh i))
        (pc.append_left shared)]
  exact signed_probabilities _ _ _ _ _ _ hp hx hz hb hc
    (by rw [pb.sum_eq,List.sum_cons]) (by rw [eq,pc.sum_eq,List.sum_cons]) d
end
end Coupon.DrawBridge
namespace Coupon.Hit
open Coupon.Words
def allHit (G : List (List Nat)) (P : Nat → Prop) : Prop :=
  ∀ g ∈ G, ∃ y ∈ g, P y
theorem size_flatten (G : List (List Nat)) (l : Nat) (hl : ∀ g ∈ G, g.length = l) :
    G.flatten.length = G.length * l := by
  rw [List.length_flatten, show G.map List.length = G.map (Function.const _ l) from
    List.map_congr_left hl, List.map_const, List.sum_replicate_nat]
theorem remove_hit {G : List (List Nat)} {x : Nat}
    (h : G.flatten.Nodup) (hx : x ∈ G.flatten) :
    ∃ R : List (List Nat), R ⊆ G ∧ R.flatten.Sublist G.flatten ∧
      x ∉ R.flatten ∧ R.length + 1 = G.length := by
  induction G with
  | nil => simp at hx
  | cons g G ih =>
    rw [List.flatten_cons] at h hx ⊢
    obtain ⟨_, hn, hsep⟩ := List.nodup_append.mp h
    by_cases hmem : x ∈ g
    · exact ⟨G, fun _ hy => List.mem_cons_of_mem _ hy, List.sublist_append_right _ _,
        fun hh => hsep x hmem x hh rfl, rfl⟩
    · obtain ⟨R, hs, hf, he, hk⟩ := ih hn ((List.mem_append.mp hx).resolve_left hmem)
      refine ⟨g :: R, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons_of_mem _ (hs h)
      · rw [List.flatten_cons]; exact hf.append_left g
      · simp [hmem, he]
      · simp [hk]
theorem mono {α : Type} (L : List α) {P Q : α → Prop}
    (h : ∀ w ∈ L, P w → Q w) : count L P ≤ count L Q := by
  classical
  unfold count
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun w hw hp => decide_eq_true (h w hw (of_decide_eq_true hp))
theorem prefix_bound {G R : List (List Nat)} {x : Nat} (W : List (List Nat))
    (hs : R ⊆ G) (hx : x ∉ R.flatten) :
    count (W.map (x :: ·)) (fun w => allHit G (seen w)) ≤
      count W (fun w => allHit R (seen w)) := by
  have eq : count (W.map (x :: ·)) (fun w => allHit G (seen w)) =
      count W (fun w => allHit G (seen (x :: w))) := by
    classical
    unfold count
    rw [List.filter_map, List.length_map]
    rfl
  rw [eq]
  apply mono
  intro w _ hw g hg
  obtain ⟨y, hy, hv⟩ := hw g (hs hg)
  have he : y ≠ x := by
    intro e
    exact hx (List.mem_flatten.mpr ⟨g, hg, e ▸ hy⟩)
  exact ⟨y, hy, (List.mem_cons.mp hv).resolve_left he⟩
theorem sum_blocks {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (W : List (List Nat)) (P : List Nat → Prop) (scale base extra : Nat)
    (bound : ∀ x, count (W.map (x :: ·)) P * scale ≤ base + if x ∈ S then extra else 0) :
    count (A.flatMap (fun x => W.map (x :: ·))) P * scale ≤
      A.length * base + S.length * extra := by
  have eq : (A.filter (fun x => decide (x ∈ S))).length = S.length := by
    have nd : (A.filter (fun x => decide (x ∈ S))).Nodup := ha.sublist List.filter_sublist
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup nd hs).mpr
    intro x
    simp
    exact fun hx => sub hx
  rw [← eq]
  clear eq sub ha
  induction A with
  | nil => simp [count]
  | cons x A ih =>
    have h := bound x
    rw [List.flatMap_cons, show ∀ U V : List (List Nat),
        count (U ++ V) P = count U P + count V P by
          intro U V
          simp [count], Nat.add_mul, List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases hx : x ∈ S
    · simp only [hx, ite_true, List.filter_cons, decide_true, List.length_cons,
        Nat.add_mul, Nat.one_mul] at h ⊢
      omega
    · simp only [hx, ite_false, List.filter_cons, decide_false, Bool.false_eq_true] at h ⊢
      omega
theorem tangent (x y k : Nat) :
    x^(k+1) + (k+1)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (x^(k+1) + (k+1)*y*x^k) * (x+y) := by
        have h := Nat.le_add_right (x^(k+1+1) + (k+1+1)*y*x^(k+1))
          ((k+1)*y*y*x^k)
        refine Nat.le_trans h (Nat.le_of_eq ?_)
        simp only [Nat.pow_succ]
        grind only
      _ ≤ _ := by
        rw [Nat.pow_succ (x+y) (k+1)]
        exact Nat.mul_le_mul_right _ ih
def oneHit (N l d : Nat) := N^d - (N-l)^d
theorem split_count (N l d : Nat) :
    oneHit N l d + (N-l)^d = N^d :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le N l) d)
theorem one_step {N l : Nat} (hl : l ≤ N) (d : Nat) :
    oneHit N l (d+1) = N * oneHit N l d + l * (N-l)^d := by
  have e := split_count N l d
  have f := Nat.sub_add_cancel hl
  apply Nat.add_right_cancel (m := (N-l)^(d+1))
  rw [split_count, Nat.pow_succ, Nat.pow_succ]
  grind only
theorem raise_step {N l : Nat} (hl : l ≤ N) (d k c : Nat)
    (bound : c * (N^d)^(k+1) ≤ N * (oneHit N l d ^ (k+1) * N^d)
      + (k+1)*l * (oneHit N l d ^ k * N^d * (N-l)^d)) :
    c * (N^(d+1))^(k+1) ≤ oneHit N l (d+1) ^ (k+1) * N^(d+1) := by
  rw [one_step hl, Nat.pow_succ N d, Nat.mul_pow]
  calc
    _ = c * (N^d)^(k+1) * N^(k+1) := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right (N^(k+1)) bound
    _ = ((N * oneHit N l d)^(k+1) +
        (k+1)*(l*(N-l)^d)*(N * oneHit N l d)^k) * (N^d * N) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ N k]
      grind only
    _ ≤ _ := Nat.mul_le_mul_right _ (tangent _ _ _)
theorem fewer_step (N l d k c : Nat)
    (bound : c * (N^d)^k ≤ oneHit N l d ^ k * N^d) :
    c * (N^d)^(k+1) ≤ oneHit N l d ^ (k+1) * N^d
      + oneHit N l d ^ k * N^d * (N-l)^d := by
  rw [Nat.pow_succ (N^d), ← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ bound) (Nat.le_of_eq ?_)
  rw [Nat.pow_succ (oneHit N l d)]
  have := split_count N l d
  grind only
theorem product_bound {A : List Nat} (ha : A.Nodup) {l : Nat} (hl : l ≤ A.length)
    (d : Nat) (G : List (List Nat)) (hs : G.flatten.Nodup) (sub : G.flatten ⊆ A)
    (size : ∀ g ∈ G, g.length = l) :
    successes A (allHit G) d * (A.length^d)^G.length ≤
      oneHit A.length l d ^ G.length * A.length^d := by
  induction d generalizing G with
  | zero =>
    cases G with
    | nil => simp [successes, words, count, allHit]
    | cons g G =>
      have h : ¬ allHit (g :: G) (seen []) := by
        intro he
        obtain ⟨x, _, hx⟩ := he g List.mem_cons_self
        simp [seen] at hx
      simp [successes, words, count, h]
  | succ d ih =>
    match he : G.length with
    | 0 =>
      rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      unfold successes count
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_words _ _))
    | k+1 =>
      apply raise_step hl
      unfold successes
      rw [words, ← show G.flatten.length = (k+1)*l by rw [size_flatten G l size, he]]
      apply sum_blocks ha hs sub
      intro x
      by_cases hx : x ∈ G.flatten
      · rw [ite_eq_left hx]
        obtain ⟨R, hR, hflat, hxR, hlen⟩ := remove_hit hs hx
        have small := ih R (hs.sublist hflat) (fun _ h => sub (hflat.subset h))
          (fun g hg => size g (hR hg))
        rw [show R.length = k by omega] at small
        exact Nat.le_trans (Nat.mul_le_mul_right _ (prefix_bound _ hR hxR))
          (fewer_step _ _ _ _ _ small)
      · rw [ite_eq_right hx, Nat.add_zero]
        have same := ih G hs sub size
        rw [he] at same
        exact Nat.le_trans (Nat.mul_le_mul_right _ (prefix_bound _ (fun _ h => h) hx)) same
theorem pair_bound {A : List Nat} (ha : A.Nodup) (hn : 2 ≤ A.length) (d : Nat)
    (G : List (List Nat)) (hs : G.flatten.Nodup) (sub : G.flatten ⊆ A)
    (size : ∀ g ∈ G, g.length = 2)
    (ok : (Nat → Prop) → Prop) (impliesHit : ∀ P, ok P → allHit G P) :
    successes A ok d * (A.length^d)^G.length ≤
      (A.length^d - (A.length-2)^d)^G.length * A.length^d := by
  apply Nat.le_trans _ (product_bound ha hn d G hs sub size)
  apply Nat.mul_le_mul_right
  exact mono (words A d) (fun w _ hw => impliesHit (seen w) hw)
def chunks (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | 1 => []
  | n+2 => [start,start+1] :: chunks (start+2) n
theorem chunk_length (n start : Nat) : (chunks start n).length = n/2 := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | j+2 =>
      rw [chunks, List.length_cons, ih j (by omega)]
      omega
theorem chunk_pair (n start : Nat) (p : List Nat) (hp : p ∈ chunks start n) :
    ∃ i, i+1 < n ∧ p = [start+i, start+(i+1)] := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [chunks] at hp
    | j+2 =>
      rw [chunks, List.mem_cons] at hp
      rcases hp with rfl | h
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih j (by omega) _ h
        refine ⟨i+2, by omega, ?_⟩
        simp
        omega
theorem chunk_range (n start x : Nat) (h : x ∈ (chunks start n).flatten) :
    start ≤ x ∧ x < start + n := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatten.mp h
  obtain ⟨i,hi,rfl⟩ := chunk_pair n start p hp
  simp at hx
  omega
theorem chunk_nodup (n start : Nat) : (chunks start n).flatten.Nodup := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [chunks]
    | j+2 =>
      rw [chunks, List.flatten_cons, List.nodup_append]
      refine ⟨by simp, ih j (by omega) _, ?_⟩
      intro x hx y hy
      simp at hx
      have := chunk_range _ _ _ hy
      omega
def selected (start : Nat) : List Nat → List (List Nat)
  | [] => []
  | n::g => chunks start n ++ selected (start+n) g
theorem selected_range (start : Nat) (g : List Nat) (x : Nat)
    (hx : x ∈ (selected start g).flatten) : start ≤ x ∧ x < start + g.sum := by
  induction g generalizing start with
  | nil => simp [selected] at hx
  | cons n g ih =>
    rw [selected, List.flatten_append, List.mem_append] at hx
    rw [List.sum_cons]
    rcases hx with h|h
    · have := chunk_range _ _ _ h
      omega
    · have := ih _ h
      omega
theorem selected_nodup (start : Nat) (g : List Nat) :
    (selected start g).flatten.Nodup := by
  induction g generalizing start with
  | nil => simp [selected]
  | cons n g ih =>
    rw [selected, List.flatten_append, List.nodup_append]
    refine ⟨chunk_nodup _ _, ih _, ?_⟩
    intro x hx y hy
    have := chunk_range _ _ _ hx
    have := selected_range _ _ _ hy
    omega
theorem selected_pair (g : List Nat) (start : Nat) (p : List Nat) (hp : p ∈ selected start g) :
    ∃ i, i < g.sum ∧ p = [start+i, start + Unions.following g i] := by
  induction g generalizing start with
  | nil => simp [selected] at hp
  | cons n g ih =>
    rw [selected, List.mem_append] at hp
    rw [List.sum_cons]
    rcases hp with h|h
    · obtain ⟨i, hi, rfl⟩ := chunk_pair _ _ _ h
      refine ⟨i, by omega, ?_⟩
      rw [Unions.following_head _ _ _ (by omega), ite_eq_right (by omega)]
    · obtain ⟨i, hi, rfl⟩ := ih _ h
      refine ⟨n+i, by omega, ?_⟩
      rw [Unions.following_tail, Nat.add_assoc, Nat.add_assoc]
theorem many (g : List Nat) (start : Nat) :
    g.sum ≤ 3 * (selected start g).length + g.count 1 := by
  induction g generalizing start with
  | nil => simp
  | cons n g ih =>
    rw [List.sum_cons, selected, List.length_append, chunk_length, List.count_cons]
    have := ih (start+n)
    by_cases h : n = 1
    · simp [h] at *
      omega
    · simp [h]
      omega
theorem cycle_bound (g : List Nat) (hn : 2 ≤ g.sum) (d : Nat) :
    Unions.successes g d * (g.sum^d)^(selected 0 g).length ≤
      (g.sum^d - (g.sum-2)^d)^(selected 0 g).length * g.sum^d := by
  have sub : (selected 0 g).flatten ⊆ List.range g.sum := by
    intro x hx
    exact List.mem_range.mpr (by have := selected_range _ _ _ hx; omega)
  have size : ∀ p ∈ selected 0 g, p.length = 2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := selected_pair g 0 p hp
    rfl
  have necessary : ∀ P, covered (Unions.left g) (Unions.right g) P → allHit (selected 0 g) P := by
    intro P cov p hp
    obtain ⟨i, hi, rfl⟩ := selected_pair g 0 p hp
    simp only [Nat.zero_add]
    rcases cov ⟨i,hi⟩ with hl|hr
    · exact ⟨i, List.mem_cons_self, hl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hr⟩
  have hh := pair_bound List.nodup_range (by simpa using hn) d _ (selected_nodup 0 g)
    sub size _ necessary
  rw [List.length_range] at hh
  exact hh
def residual (g : List Nat) (a r : Nat) :=
  List.replicate a 1 ++ if r = 0 then g else r :: g
theorem residual_sum (g : List Nat) (a r : Nat) :
    (residual g a r).sum = a + r + g.sum := by
  by_cases h : r = 0 <;> simp [residual, h, Nat.add_assoc]
theorem residual_singletons (g : List Nat) (hg : ∀ i ∈ g, 3 ≤ i) (a r : Nat) :
    (residual g a r).count 1 ≤ a+1 := by
  have one : 1 ∉ g := by intro h; have := hg 1 h; omega
  have h0 : g.count 1 = 0 := List.count_eq_zero_of_not_mem one
  rw [residual, List.count_append, List.count_replicate]
  by_cases h : r = 0
  · simp [h, h0]
  · simp [h, List.count_cons, h0]
    split <;> omega
theorem kernel_bound (g : List Nat) (hg : ∀ i ∈ g, 3 ≤ i) (a r d n : Nat)
    (size : n = 2*a + r + g.sum) (hn : 15 ≤ n) (ha : 6*a ≤ n) :
    ∃ k, n ≤ 5*k ∧ Unions.successes (residual g a r) d * ((n-a)^d)^k ≤
      ((n-a)^d - (n-a-2)^d)^k * (n-a)^d := by
  have total : (residual g a r).sum = n-a := by rw [residual_sum]; omega
  have hs := residual_singletons g hg a r
  have lower := many (residual g a r) 0
  refine ⟨(selected 0 (residual g a r)).length, by omega, ?_⟩
  have hh := cycle_bound (residual g a r) (by omega) d
  rw [total] at hh
  exact hh
end Coupon.Hit
namespace Coupon.Diameter
open ProbabilityBridge
noncomputable section
def admits (m : ℕ) (evenOnly : Bool) (n : ℕ) (g : List ℕ) : Prop :=
  g.sum = n ∧ ∀ x ∈ g, m ≤ x ∧ (evenOnly = true → Even x)
def P (g h : List ℕ) : ℝ := sSup {x : ℝ | ∃ d, x = probability g d - probability h d}
def R (g h : List ℕ) : ℝ := min (P g h) (P h g)
def D (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧
    x = probability g d - probability h d}
def Rmax (m : ℕ) (evenOnly : Bool) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧ x = R g h}
variable {n m : ℕ} {evenOnly : Bool}
theorem cycle (hn : m ≤ n) (he : evenOnly = true → Even n) :
    admits m evenOnly n [n] := by
  simpa [admits, hn] using he
theorem length_bound (g : List ℕ) (hg : ∀ x ∈ g, m ≤ x) : g.length * m ≤ g.sum := by
  induction g with
  | nil => simp
  | cons a g ih =>
    rw [List.length_cons, Nat.succ_mul, List.sum_cons, Nat.add_comm a]
    exact Nat.add_le_add (ih fun i hi => hg i (List.mem_cons_of_mem _ hi)) (hg _ List.mem_cons_self)
theorem count_bound (g : List ℕ) (hg : ∀ x ∈ g, m ≤ x) : g.count m * m ≤ g.sum :=
  (Nat.mul_le_mul_right m (List.count_le_length)).trans (length_bound g hg)
theorem count_fraction {g : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : g.sum = n) (h : ∀ x ∈ g, m ≤ x) : (g.count m : ℝ) / n ≤ 1 / (m : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (count_bound g h).trans_eq hg
end
end Coupon.Diameter
namespace Coupon.Diameter
open Filter
open scoped Topology
noncomputable section
variable {m n : ℕ} {evenOnly : Bool}
def pack (m n : ℕ) : List ℕ := (m + n%m) :: List.replicate (n/m-1) m
theorem pack_size (hm : 0 < m) (hn : m ≤ n) :
    m + n%m + (n/m-1)*m = n := by
  have h : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [one_mul]; exact hn)
  have e := Nat.mod_add_div n m
  rw [Nat.mul_comm m] at e
  rw [Nat.sub_mul,one_mul]
  have u := Nat.mul_le_mul_right m h
  rw [one_mul] at u
  omega
theorem pack_admits (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n)
    (hp : evenOnly = true → Even m) : admits m evenOnly n (pack m n) := by
  constructor
  · rw [pack, List.sum_cons, List.sum_replicate_nat]
    exact pack_size hm hn
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · refine ⟨by omega, fun h => (hp h).add ?_⟩
    rw [Nat.even_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp (hp h))]
    exact Nat.even_iff.mp (he h)
  rw [(List.mem_replicate.mp hx).2]
  exact ⟨le_rfl,hp⟩
theorem pack_deficit (hm : 0 < m) (hn : m ≤ n) :
    n ≤ (pack m n).count m * m + 2*m := by
  have z : n/m-1 ≤ (pack m n).count m := by
    rw [pack, List.count_cons, List.count_replicate_self]
    omega
  have k := Nat.mul_le_mul_right m z
  have e := pack_size hm hn
  have h := Nat.mod_lt n hm
  omega
theorem pack_limit (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((pack m n).count m : ℝ) / n) atTop (𝓝 (1 / (m:ℝ))) := by
  have bot := (tendsto_const_nhds (x := 1 / (m:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at bot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    have p : 0 < n := by omega
    have k : (n:ℝ) ≤ ((pack m n).count m:ℝ) * m + 2*m := by exact_mod_cast pack_deficit hm hn
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [k]
  filter_upwards [eventually_ge_atTop m] with n hn
  have ha := pack_admits (evenOnly := false) hm hn (by simp) (by simp)
  exact count_fraction hm (by omega) ha.1 (fun i hi => (ha.2 i hi).1)
end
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
theorem q_nonneg (j : ℕ) (hx : 0 ≤ x) : 0 ≤ q j x :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_pos _).le
theorem q_pos (j : ℕ) (hx : 0 < x) : 0 < q j x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
theorem q_zero (hj : 0 < j) : q j 0 = 0 := by
  rw [q, Real.zero_rpow (by positivity : (j : ℝ) / 2 ≠ 0), zero_mul]
theorem q_add_two (j : ℕ) (hx : 0 ≤ x) : q (j + 2) x = q j x * x := by
  unfold q
  rw [show ((↑(j + 2) : ℝ) / 2) = (j : ℝ) / 2 + 1 by push_cast; ring,
    Real.rpow_add_of_nonneg hx (by positivity) zero_le_one, Real.rpow_one]
  ring
theorem continuous_q (j : ℕ) : Continuous (q j) :=
  (continuous_id'.rpow_const (p := (j : ℝ) / 2) (fun _ => Or.inr (by positivity))).mul
    continuous_id'.neg.rexp
theorem q_tendsto_zero (hj : 0 < j) : Tendsto (q j) (𝓝 0) (𝓝 0) := by
  simpa only [q_zero hj] using (continuous_q j).tendsto 0
theorem q_tendsto_atTop (j : ℕ) : Tendsto (q j) atTop (𝓝 0) := by
  unfold q
  simpa only [neg_mul, one_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j : ℝ) / 2) 1 zero_lt_one
theorem hasDerivAt_q (j : ℕ) (hx : 0 < x) :
    HasDerivAt (q j) (q j x / x * ((j : ℝ) / 2 - x)) x := by
  have h := ((hasDerivAt_id' x).rpow_const (p := (j : ℝ) / 2) (Or.inl hx.ne')).mul
    (hasDerivAt_id' x).neg.exp
  rw [Real.rpow_sub_one hx.ne'] at h
  convert h using 1
  · rfl
  simp only [q, Pi.neg_apply]
  field_simp
  ring
theorem q_strictMonoOn (j : ℕ) : StrictMonoOn (q j) (Icc 0 ((j : ℝ) / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_q j).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_q j hx.1).deriv]
  exact mul_pos (div_pos (q_pos _ hx.1) hx.1) (sub_pos.mpr hx.2)
theorem q_strictAntiOn (j : ℕ) : StrictAntiOn (q j) (Ici ((j : ℝ) / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_q j).continuousOn
  rw [interior_Ici]
  intro x hx
  have h : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ (j : ℝ) / 2) hx
  rw [(hasDerivAt_q j h).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (q_pos _ h) h) (sub_neg.mpr hx)
theorem q_lt_max (j : ℕ) (hx : 0 ≤ x) (hne : x ≠ (j : ℝ) / 2) :
    q j x < q j ((j : ℝ) / 2) := by
  rcases hne.lt_or_gt with h | h
  · exact q_strictMonoOn j ⟨hx, h.le⟩ ⟨by positivity, le_rfl⟩ h
  · exact q_strictAntiOn j (mem_Ici.mpr le_rfl) h.le h
theorem q_max (j : ℕ) (hx : 0 ≤ x) : q j x ≤ q j ((j : ℝ) / 2) := by
  by_cases h : x = (j : ℝ) / 2
  · rw [h]
  exact (q_lt_max j hx h).le
theorem q_eq_max_iff (j : ℕ) (hx : 0 ≤ x) :
    q j x = q j ((j : ℝ) / 2) ↔ x = (j : ℝ) / 2 :=
  ⟨fun h => by_contra fun hne => (q_lt_max j hx hne).ne h, fun h => by rw [h]⟩
theorem s_pos (r : ℕ) : 0 < s r := by unfold s; positivity
theorem s_lt_u (r : ℕ) : s r < u r := by
  have h := s_pos r
  have hs : s r < Real.sqrt (s r * (s r + 16)) := by
    apply (Real.lt_sqrt h.le).mpr
    nlinarith
  unfold u
  linarith
theorem u_pos (r : ℕ) : 0 < u r := (s_pos r).trans (s_lt_u r)
theorem u_root (r : ℕ) : 2 * u r ^ 2 - 3 * s r * u r + (r : ℝ) * s r = 0 := by
  have hs := s_pos r
  have h := Real.sq_sqrt (by positivity : 0 ≤ s r * (s r + 16))
  have e : (r : ℝ) = s r - 2 := by unfold s; ring
  unfold u
  rw [e]
  nlinarith only [h]
theorem u_upper (hr : 0 < r) : 2 * u r < 3 * s r := by
  have h : 0 < (r : ℝ) * s r := mul_pos (by positivity) (s_pos r)
  apply lt_of_mul_lt_mul_right _ (u_pos r).le
  nlinarith only [h, u_root r]
theorem L_pos (r : ℕ) : 0 < L r :=
  mul_pos (q_pos r (u_pos r)) (sub_pos.mpr ((one_lt_div (s_pos r)).mpr (s_lt_u r)))
theorem continuous_profile (r : ℕ) : Continuous (profile r) :=
  (continuous_q r).mul ((continuous_id'.div_const (s r)).sub continuous_const)
theorem profile_tendsto_zero (hr : 0 < r) : Tendsto (profile r) (𝓝 0) (𝓝 0) := by
  have h : profile r 0 = 0 := by rw [profile, q_zero hr, zero_mul]
  simpa only [h] using (continuous_profile r).tendsto 0
theorem profile_eq (r : ℕ) (hx : 0 ≤ x) :
    profile r x = q (r + 2) x / s r - q r x := by
  rw [q_add_two r hx, profile]
  ring
theorem profile_tendsto_atTop (r : ℕ) : Tendsto (profile r) atTop (𝓝 0) := by
  have h := ((q_tendsto_atTop (r + 2)).div_const (s r)).sub (q_tendsto_atTop r)
  rw [zero_div, sub_zero] at h
  exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => (profile_eq r hx).symm)
theorem hasDerivAt_profile (r : ℕ) (hx : 0 < x) :
    HasDerivAt (profile r) (q r x / (2 * x * s r) *
      ((u r - x) * (2 * x + 2 * u r - 3 * s r))) x := by
  have h := (hasDerivAt_q r hx).mul (((hasDerivAt_id' x).div_const (s r)).sub_const 1)
  convert h using 1
  · rfl
  have hs := s_pos r
  have e : (r : ℝ) = s r - 2 := by unfold s; ring
  have root := u_root r
  rw [e] at root ⊢
  field_simp
  linear_combination q r x * root
theorem profile_strictMonoOn (r : ℕ) : StrictMonoOn (profile r) (Icc (s r) (u r)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_profile r).continuousOn
  rw [interior_Icc]
  intro x hx
  have hs := s_pos r
  have h := hs.trans hx.1
  rw [(hasDerivAt_profile r h).deriv]
  exact mul_pos (div_pos (q_pos r h) (by positivity)) (mul_pos (sub_pos.mpr hx.2)
    (by linarith [hx.1, s_lt_u r]))
theorem profile_strictAntiOn (r : ℕ) : StrictAntiOn (profile r) (Ici (u r)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_profile r).continuousOn
  rw [interior_Ici]
  intro x hx
  have hs := s_pos r
  have h := (u_pos r).trans hx
  rw [(hasDerivAt_profile r h).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (q_pos r h) (by positivity))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (by linarith [show u r < x from hx, s_lt_u r]))
theorem profile_nonpos (r : ℕ) (hx : 0 ≤ x) (h : x ≤ s r) : profile r x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (q_nonneg r hx) (sub_nonpos.mpr ((div_le_one (s_pos r)).mpr h))
theorem profile_lt_max (r : ℕ) (hx : 0 ≤ x) (hne : x ≠ u r) : profile r x < L r := by
  rcases hne.lt_or_gt with h | h
  · rcases le_total x (s r) with hs | hs
    · exact (profile_nonpos r hx hs).trans_lt (L_pos r)
    exact profile_strictMonoOn r ⟨hs, h.le⟩ ⟨(s_lt_u r).le, le_rfl⟩ h
  exact profile_strictAntiOn r (mem_Ici.mpr le_rfl) h.le h
theorem profile_max (r : ℕ) (hx : 0 ≤ x) : profile r x ≤ L r := by
  by_cases h : x = u r
  · rw [h, L]
  exact (profile_lt_max r hx h).le
theorem profile_eq_max_iff (r : ℕ) (hx : 0 ≤ x) : profile r x = L r ↔ x = u r :=
  ⟨fun h => by_contra fun hne => (profile_lt_max r hx hne).ne h, fun h => by rw [h, L]⟩
theorem opposite_larger (hr : 0 < r) :
    L r < q r ((r : ℝ) / 2) * (1 - (r : ℝ) / (2 * s r)) := by
  have hs := s_pos r
  have h : u r / s r - 1 < 1 - (r : ℝ) / (2 * s r) := by
    field_simp
    have e : (r : ℝ) < s r := by unfold s; linarith
    linarith [u_upper hr]
  have hp : 0 < u r / s r - 1 := sub_pos.mpr ((one_lt_div hs).mpr (s_lt_u r))
  exact (mul_lt_mul_of_pos_left h (q_pos r (u_pos r))).trans_le
    (mul_le_mul_of_nonneg_right (q_max r (u_pos r).le) (hp.trans h).le)
theorem tie_negative (hr : 0 < r) : q (2 * r) (u r) * (2 * u r / s r - 3) < 0 :=
  mul_neg_of_pos_of_neg (q_pos _ (u_pos r)) (sub_neg.mpr ((div_lt_iff₀ (s_pos r)).mpr (u_upper hr)))
theorem tie_difference (r : ℕ) :
    2 * (q (r + (r + 2)) (u r) / s r - q (2 * r) (u r)) - q (2 * r) (u r) =
      q (2 * r) (u r) * (2 * u r / s r - 3) := by
  rw [show r + (r + 2) = 2 * r + 2 by omega, q_add_two _ (u_pos r).le]
  ring
variable {α : Type*} {l : Filter α} {v t : α → ℝ}
theorem tendsto_u (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (h : Tendsto (fun i => profile r (v i)) l (𝓝 (L r))) : Tendsto v l (𝓝 (u r)) := by
  have hleft : ∀ᶠ i in l, s r < v i := by
    filter_upwards [hv, h.eventually_const_lt (L_pos r)] with i hvi hi
    exact lt_of_not_ge fun hle => hi.not_ge (profile_nonpos r hvi hle)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases le_total a (s r) with hs | hs
    · exact hleft.mono fun _ hsi => hs.trans_lt hsi
    have ha' := profile_lt_max r ((s_pos r).le.trans hs) ha.ne
    filter_upwards [hleft, h.eventually_const_lt ha'] with i hsi hi
    apply lt_of_not_ge
    intro hia
    exact hi.not_ge ((profile_strictMonoOn r).monotoneOn ⟨hsi.le, hia.trans ha.le⟩ ⟨hs, ha.le⟩ hia)
  · intro a ha
    have ha' := profile_lt_max r ((u_pos r).trans ha).le ha.ne'
    filter_upwards [h.eventually_const_lt ha'] with i hi
    apply lt_of_not_ge
    intro hai
    exact hi.not_ge ((profile_strictAntiOn r).antitoneOn ha.le (ha.le.trans hai) hai)
theorem envelope_le (r : ℕ) (hx : 0 ≤ x) {a : ℝ} (ha : a ≤ 1 / s r) :
    a * q (r + 2) x - q r x ≤ profile r x := by
  rw [profile_eq r hx, div_eq_mul_one_div, mul_comm (q (r + 2) x)]
  exact sub_le_sub (mul_le_mul_of_nonneg_right ha (q_nonneg _ hx)) le_rfl
theorem envelope_tendsto_iff (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (ht : ∀ᶠ i in l, t i ≤ 1 / s r) :
    Tendsto (fun i => t i * q (r + 2) (v i) - q r (v i)) l (𝓝 (L r)) ↔
      Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) := by
  constructor
  · intro h
    have hp : Tendsto (fun i => profile r (v i)) l (𝓝 (L r)) := by
      apply h.squeeze' tendsto_const_nhds
      · filter_upwards [hv, ht] with i hvi hti
        exact envelope_le r hvi hti
      exact hv.mono fun _ hvi => profile_max r hvi
    have hu := tendsto_u r hv hp
    refine ⟨hu, ?_⟩
    have hq := (continuous_q r).tendsto (u r) |>.comp hu
    have hs := (continuous_q (r + 2)).tendsto (u r) |>.comp hu
    have hpq := q_pos (r + 2) (u_pos r)
    have ht' := (h.add hq).div hs hpq.ne'
    have he : (L r + q r (u r)) / q (r + 2) (u r) = 1 / s r := by
      rw [L, profile_eq r (u_pos r).le, sub_add_cancel]
      field_simp
    rw [he] at ht'
    apply ht'.congr'
    filter_upwards [hs.eventually_const_lt hpq] with i hi
    simp only [Pi.div_apply, Function.comp_apply, sub_add_cancel]
    exact mul_div_cancel_right₀ _ hi.ne'
  · rintro ⟨hu, ht'⟩
    have hq := (continuous_q r).tendsto (u r) |>.comp hu
    have hs := (continuous_q (r + 2)).tendsto (u r) |>.comp hu
    rw [L, profile_eq r (u_pos r).le, div_eq_mul_one_div, mul_comm (q (r + 2) (u r))]
    exact (ht'.mul hs).sub hq
theorem envelope_localizes (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {p e : α → ℝ}
    (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - q r (v i) + e i) :
    Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) := by
  apply (envelope_tendsto_iff r hv ht).mp
  have hpe := hp.sub he
  rw [sub_zero] at hpe
  apply hpe.squeeze' tendsto_const_nhds
  · exact h.mono fun _ hi => sub_le_iff_le_add.mpr hi
  filter_upwards [hv, ht] with i hvi hti
  exact (envelope_le r hvi hti).trans (profile_max r hvi)
theorem exclude_extra (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {p e : α → ℝ}
    (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - q r (v i) + e i) :
    ∀ᶠ i in l, t i * q (r + 2) (v i) - 2 * q r (v i) + e i < p i := by
  have hu := (envelope_localizes r hv ht hp he h).1
  have hq := (continuous_q r).tendsto (u r) |>.comp hu
  have hlt : L r - q r (u r) + 0 < L r := by linarith [q_pos r (u_pos r)]
  have hlim := ((tendsto_const_nhds (x := L r)).sub hq).add he
  filter_upwards [hv, ht, hlim.eventually_lt hp hlt] with i hvi hti hi
  change L r - q r (v i) + e i < p i at hi
  linarith [(envelope_le r hvi hti).trans (profile_max r hvi)]
theorem count_localization (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {a : α → ℕ} (ha : ∀ᶠ i in l, 1 ≤ a i)
    {p e : α → ℝ} (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - (a i : ℝ) * q r (v i) + e i) :
    Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) ∧ ∀ᶠ i in l, a i = 1 := by
  have h' : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - q r (v i) + e i := by
    filter_upwards [hv, ha, h] with i hvi hai hi
    have h1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hai
    linarith only [hi, mul_le_mul_of_nonneg_right h1 (q_nonneg r hvi)]
  obtain ⟨hu, ht'⟩ := envelope_localizes r hv ht hp he h'
  refine ⟨hu, ht', ?_⟩
  filter_upwards [hv, ha, h, exclude_extra r hv ht hp he h'] with i hvi hai hi hi'
  by_contra hne
  have h2 : (2 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (show 2 ≤ a i by omega)
  linarith only [hi, hi', mul_le_mul_of_nonneg_right h2 (q_nonneg r hvi)]
theorem count_tendsto_iff (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i)
    (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {a : α → ℕ} (ha : ∀ᶠ i in l, 1 ≤ a i)
    {p : α → ℝ}
    (he : Tendsto (fun i => p i - (t i * q (r + 2) (v i) - (a i : ℝ) * q r (v i))) l (𝓝 0)) :
    Tendsto p l (𝓝 (L r)) ↔
      Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) ∧ ∀ᶠ i in l, a i = 1 := by
  constructor
  · intro hp
    apply count_localization r hv ht ha hp he
    exact Eventually.of_forall fun i => by linarith
  rintro ⟨hu, ht', ha'⟩
  have h := ((envelope_tendsto_iff r hv ht).mpr ⟨hu, ht'⟩).add he
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [ha'] with i hi
  rw [hi, Nat.cast_one, one_mul]
  ring
end Coupon.MaxProfile
end
namespace Coupon.Occupancy
open Finset Real MixtureMoments
noncomputable section
variable {n : ℕ}
def occ (w : List (Fin n)) (i : Fin n) := w.count i
def total (c : Fin n → ℕ) := ∑ i, c i
def fac (c : Fin n → ℕ) := ∏ i, (c i).factorial
def drop (c : Fin n → ℕ) (i j : Fin n) := if j=i then c i-1 else c j
def sample (n d : ℕ) := Deletion.words (List.finRange n) d
def num (c : Fin n → ℕ) (d : ℕ) :=
  (sample n d).countP (fun w => decide (occ w = c))
theorem to_words (n d : ℕ) :
    (sample n d).map (List.map Fin.val) = Words.words (List.range n) d := by
  rw [sample,TailOnto.map_words]
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [h]
theorem cardinal (n d : ℕ) : (sample n d).length = n^d := by
  have h := congrArg List.length (to_words n d)
  simpa only [List.length_map,Words.length_words,List.length_range] using h
theorem total_occ (w : List (Fin n)) : total (occ w) = w.length := by
  unfold total occ
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.count_cons,beq_iff_eq, Finset.sum_add_distrib,ih,List.length_cons]
    simp
theorem uncons (c : Fin n → ℕ) (i : Fin n) (w : List (Fin n)) :
    occ (i::w) = c ↔ 0 < c i ∧ occ w = drop c i := by
  constructor
  · intro h
    subst c
    constructor
    · simp [occ]
    · funext j
      by_cases e : j=i
      · subst j; simp [occ,drop]
      · simp [occ,drop,e,Ne.symm e]
  · rintro ⟨p,h⟩
    funext j
    have a := congrFun h j
    by_cases e : j=i
    · subst j; simp [occ,drop] at a ⊢; omega
    · simpa [occ,drop,e,Ne.symm e] using a
theorem total_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) :
    total (drop c i)+1 = total c := by
  unfold total
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ c (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, drop c i j = ∑ j ∈ univ.erase i, c j :=
    Finset.sum_congr rfl (fun j hj => by simp [drop,(mem_erase.mp hj).1])
  rw [e,drop,ite_eq_left rfl]; omega
theorem fac_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) :
    fac c = fac (drop c i) * c i := by
  unfold fac
  rw [← Finset.prod_erase_mul _ _ (mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => (drop c i j).factorial) (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, (drop c i j).factorial =
      ∏ j ∈ univ.erase i, (c j).factorial :=
    Finset.prod_congr rfl (fun j hj => by simp [drop,(mem_erase.mp hj).1])
  have q : (c i).factorial = c i * (c i-1).factorial := by
    simpa [Nat.sub_add_cancel p] using Nat.factorial_succ (c i-1)
  rw [e,drop,ite_eq_left rfl,q]
  ring
theorem step (c : Fin n → ℕ) (d : ℕ) :
    num c (d+1) = ∑ i, if 0 < c i then num (drop c i) d else 0 := by
  rw [num,sample,Deletion.words,Deletion.block,List.countP_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  have he : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,List.countP_map]
  by_cases e : 0 < c i
  · rw [ite_eq_left e]
    apply List.countP_congr
    intro w _
    simp [uncons,e]
  · rw [ite_eq_right e]
    apply List.countP_eq_zero.mpr
    intro w _
    simp [uncons,e]
theorem multinomial (c : Fin n → ℕ) (d : ℕ) (hc : total c = d) :
    num c d * fac c = d.factorial := by
  induction d generalizing c with
  | zero =>
    have e : c = fun _ => 0 := by
      funext i
      have h : c i ≤ total c := Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    rw [e]
    have z : occ ([]:List (Fin n)) = fun _ => 0 := by funext; simp [occ]
    simp [num,sample,Deletion.words,z,fac]
  | succ d ih =>
    rw [step,Finset.sum_mul,Nat.factorial_succ]
    calc
      _ = ∑ i, c i*d.factorial := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases p : 0 < c i
        · have a := ih (drop c i) (by have := total_drop c i p;omega)
          rw [ite_eq_left p,fac_drop c i p, ← mul_assoc,a,mul_comm]
        · simp [show c i=0 by omega]
      _ = _ := by rw [← Finset.sum_mul,show ∑ i, c i = d+1 from hc]
def joint (t : ℝ) (c : Fin n → ℕ) := ∏ i, poisson t (c i)
theorem product (t : ℝ) (c : Fin n → ℕ) :
    joint t c = exp (-(n*t)) * t^(total c)/(fac c:ℝ) := by
  unfold joint poisson total fac
  rw [prod_mul_distrib,prod_const,prod_div_distrib,prod_pow_eq_pow_sum,
    Finset.card_univ,Fintype.card_fin,← Real.exp_natCast_mul,mul_neg,← mul_div_assoc]
  push_cast
  rfl
theorem atom (t : ℝ) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) (hc : total c = d) :
    joint t c = poisson (n*t) d * ((num c d : ℝ) / (n:ℝ)^d) := by
  have F : 0 < fac c := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have e : (num c d:ℝ)*(fac c:ℝ) = d.factorial := by exact_mod_cast multinomial c d hc
  rw [product, hc, poisson,mul_pow]
  field_simp
  rw [← e]
  ring
theorem num_zero (c : Fin n → ℕ) (d : ℕ) (h : total c ≠ d) : num c d = 0 := by
  apply List.countP_eq_zero.mpr
  intro w hw e
  have a := (Deletion.mem_words (List.finRange n) d w).mp hw
  apply h
  rw [← of_decide_eq_true e,total_occ,a.1]
theorem occurrences (W : List (List (Fin n))) :
    HasSum (fun c => ((W.countP fun w => decide (occ w=c) : ℕ) : ℝ)) (W.length:ℝ) := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simpa [List.countP_cons] using ih.add (hasSum_ite_eq' (occ w) (1:ℝ))
theorem total_mass (t : ℝ) (hn : 0 < n) (d : ℕ) :
    HasSum (fun c : Fin n → ℕ => if total c = d then joint t c else 0)
      (poisson (n*t) d) := by
  have h : HasSum (fun c : Fin n → ℕ => (num c d:ℝ)/(n:ℝ)^d) 1 := by
    have a := occurrences (sample n d)
    rw [cardinal,Nat.cast_pow] at a
    have b := a.div_const ((n:ℝ)^d)
    rw [div_self (by positivity)] at b
    exact b
  have r := h.mul_left (poisson (n*t) d)
  rw [mul_one] at r
  apply r.congr_fun
  intro c
  by_cases e : total c = d
  · rw [ite_eq_left e,atom t hn d c e]
  · simp [e,num_zero c d e]
theorem conditional (t : ℝ) (ht : 0 < t) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) :
    (if total c = d then joint t c else 0) /
      (∑' a : Fin n → ℕ, if total a = d then joint t a else 0) =
      (num c d : ℝ) / (sample n d).length := by
  rw [(total_mass t hn d).tsum_eq,cardinal,Nat.cast_pow]
  by_cases h : total c = d
  · have p : 0 < poisson (n*t) d := by unfold poisson; positivity
    rw [ite_eq_left h,atom t hn d c h,mul_div_cancel_left₀ _ p.ne']
  · simp [h,num_zero c d h]
end
end Coupon.Occupancy
namespace Coupon.Alternating
open Filter Real Finset Occupancy
open MixtureMoments (poisson)
noncomputable section
theorem joint_mass (t : ℝ) (n : ℕ) : HasSum (joint (n:=n) t) 1 := by
  have a := MixtureMoments.tuple_sum (MixtureMoments.poisson_sum t) n
  rw [one_pow] at a
  exact a
def pair (t : ℝ) (p : ℕ × ℕ) :=
  if 0 < p.1+p.2 then poisson t p.1 * poisson t p.2 else 0
theorem pair_pos {t : ℝ} (ht : 0 < t) : 0 ≤ pair t := by
  intro p
  change 0 ≤ pair t p
  unfold pair
  split
  · exact mul_nonneg (MixtureMoments.poisson_nonneg ht _) (MixtureMoments.poisson_nonneg ht _)
  · exact le_rfl
theorem pair_sum {t : ℝ} (ht : 0 < t) : HasSum (pair t) (1-exp (-2*t)) := by
  have h := MixtureMoments.poisson_sum t
  have a := h.mul h (h.summable.mul_of_nonneg h.summable (MixtureMoments.poisson_nonneg ht) (MixtureMoments.poisson_nonneg ht))
  have e := a.sub (hasSum_ite_eq ((0,0):ℕ × ℕ) (exp (-2*t)))
  rw [one_mul] at e
  apply e.congr_fun
  rintro ⟨i,j⟩
  by_cases z : 0 < i+j
  · simp [pair,z,show ¬(i=0 ∧ j=0) by omega]
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    simp [pair,poisson,← Real.exp_add,show -t + -t = -2*t by ring]
def hit {n : ℕ} (c : Fin n → ℕ) := ∀ i : ℕ, ∀ l : 2*i < n, ∀ h : 2*i+1 < n,
  0 < c ⟨2*i,l⟩ + c ⟨2*i+1,h⟩
theorem shift {n : ℕ} (u v : ℕ) (c : Fin n → ℕ) :
    hit (Fin.cons u (Fin.cons v c)) ↔ 0 < u+v ∧ hit c := by
  have next_pair (i : ℕ) (h : 2*i+1 < n) :
      (Fin.cons u (Fin.cons v c) : Fin (n+2) → ℕ) (⟨2*(i+1),by omega⟩ : Fin (n+2)) +
        (Fin.cons u (Fin.cons v c) : Fin (n+2) → ℕ) (⟨2*(i+1)+1,by omega⟩ : Fin (n+2)) =
      c ⟨2*i,by omega⟩ + c ⟨2*i+1,h⟩ := by
    have a : (⟨2*(i+1),by omega⟩ : Fin (n+2)) =
        (⟨2*i,by omega⟩ : Fin n).succ.succ := by ext; simp; omega
    have b : (⟨2*(i+1)+1,by omega⟩ : Fin (n+2)) =
        (⟨2*i+1,h⟩ : Fin n).succ.succ := by ext; simp; omega
    rw [a,b]
    simp only [Fin.cons_succ]
  constructor
  · intro e
    refine ⟨?_,fun i _ hi => ?_⟩
    · simpa using e 0 (by omega) (by omega)
    · rw [← next_pair i hi]
      exact e _ _ _
  · rintro ⟨p,q⟩ i _ hi
    cases i with
    | zero => simpa using p
    | succ i =>
      rw [next_pair i (by omega)]
      exact q _ _ _
open scoped Classical in
def mass (t : ℝ) {n : ℕ} (c : Fin n → ℕ) := if hit c then joint t c else 0
theorem two_more (t : ℝ) {n : ℕ} (x : ℕ × ℕ) (c : Fin n → ℕ) :
    mass t (Fin.cons x.1 (Fin.cons x.2 c)) = pair t x * mass t c := by
  classical
  have a : joint t (Fin.cons x.1 (Fin.cons x.2 c)) =
      poisson t x.1 * (poisson t x.2 * joint t c) := by
    rw [joint, Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [Fin.prod_univ_succ]
    simp [joint]
  simp only [mass,shift,a,pair]
  by_cases p : 0 < x.1+x.2 <;> by_cases q : hit c <;> simp [p,q,mul_assoc]
theorem probability {t : ℝ} (ht : 0 < t) (n : ℕ) (he : n%2 = 0) :
    HasSum (mass (n:=n) t) ((1-exp (-2*t))^(n/2)) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h (c : Fin 0 → ℕ) : hit c := fun i p => by omega
      have q (c : Fin 0 → ℕ) : mass t c = 1 := by rw [mass,ite_eq_left (h c)]; simp [joint]
      have z := hasSum_unique (mass (n:=0) t)
      rw [q] at z
      simpa only [Nat.zero_div,pow_zero] using z
    | 1 => omega
    | n+2 =>
      have e := MixtureMoments.pair_sum (pair_sum ht) (ih n (by omega) (by omega))
      rw [show (n+2)/2=n/2+1 by omega, pow_succ']
      let tr : (ℕ × ℕ) × (Fin n → ℕ) ≃ (Fin (n+2) → ℕ) :=
        (Equiv.prodAssoc ℕ ℕ _).trans
         ((Equiv.prodCongr (Equiv.refl ℕ) (Fin.consEquiv (fun _ : Fin (n+1) => ℕ))).trans
          (Fin.consEquiv (fun _ : Fin (n+2) => ℕ)))
      apply tr.hasSum_iff.mp
      apply e.congr_fun
      intro x
      exact two_more t x.1 x.2
open Unions
theorem successor (g : List ℕ) (hg : admissible g) (i : ℕ)
    (hi : i < g.sum) (he : i%2 = 0) : following g i = i+1 := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have a := (hg n (by simp)).1
    have b : admissible g := fun j hj => hg j (by simp [hj])
    rw [List.sum_cons] at hi
    by_cases e : i < n
    · rw [following_head _ _ _ e,ite_eq_right (by omega)]
    · rw [following,ite_eq_right e,ih b _ (by omega) (by omega)]
      omega
def selected (g : List ℕ) (c : Fin g.sum → ℕ) :=
  ∀ v : Fin g.sum, v.val%2=0 →
    0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem iff_hit (g : List ℕ) (hg : admissible g) (c : Fin g.sum → ℕ) :
    selected g c ↔ hit c := by
  constructor
  · intro h i _ hi
    have e := h ⟨2*i,by omega⟩ (by simp)
    simpa only [successor g hg (2*i) (by omega) (by omega)] using e
  · rintro h ⟨i,hi⟩ p
    change i%2=0 at p
    have ev := even_sum g hg
    have e := h (i/2) (by omega) (by omega)
    simp only [show 2*(i/2)=i by omega] at e
    simpa only [successor g hg i hi p] using e
theorem partition (g : List ℕ) (hg : admissible g) (i : Fin g.sum) :
    ∃! v : Fin g.sum, v.val%2=0 ∧ (left g v = i.val ∨ right g v = i.val) := by
  let j : Fin g.sum := ⟨2*(i.val/2),by omega⟩
  have pj : j.val%2 = 0 := by simp [j]
  refine ⟨j,⟨pj,?_⟩,?_⟩
  · rw [left,right,successor g hg _ j.isLt pj]
    unfold j
    simp only
    omega
  · intro k hk
    obtain ⟨p,q⟩ := hk
    rw [left,right,successor g hg _ k.isLt p] at q
    apply Fin.ext
    change k.val = 2*(i.val/2)
    omega
open scoped Classical
theorem selected_mass (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    HasSum (fun c : Fin g.sum → ℕ => if selected g c then joint t c else 0)
      ((1-exp (-2*t))^(g.sum/2)) := by
  apply (probability ht g.sum (even_sum g hg)).congr_fun
  intro c
  simp [mass,iff_hit g hg c]
def full (g : List ℕ) (c : Fin g.sum → ℕ) :=
  ∀ v : Fin g.sum, 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem full_occ (g : List ℕ) (w : List (Fin g.sum)) :
    Words.covered (left g) (right g) (Words.seen (w.map Fin.val)) ↔ full g (occ w) := by
  have h (i : Fin g.sum) : Words.seen (w.map Fin.val) i.val ↔ 0 < occ w i := by
    rw [Words.seen, occ, List.count_pos_iff]
    exact List.mem_map_of_injective Fin.val_injective
  unfold Words.covered full left right
  apply forall_congr'
  intro i
  have f := h ⟨following g i.val, following_lt g _ i.isLt⟩
  change (Words.seen _ i.val ∨ Words.seen _ (⟨following g i.val, following_lt g _ i.isLt⟩ :
    Fin g.sum).val) ↔ _
  rw [h i,f]
  omega
theorem success_sum (g : List ℕ) (d : ℕ) :
    HasSum (fun c : Fin g.sum → ℕ => if full g c then (num c d:ℝ) else 0)
      (successes g d:ℝ) := by
  let W := (sample g.sum d).filter fun w => decide (full g (occ w))
  have len : successes g d = W.length := by
    rw [successes,Words.successes,Words.count,← to_words,List.filter_map,List.length_map]
    unfold W
    congr 1
    apply List.filter_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    simp [full_occ]
  rw [len]
  apply (occurrences W).congr_fun
  intro c
  have step : W.countP (fun w => decide (occ w = c)) = if full g c then num c d else 0 := by
    unfold W num
    rw [List.countP_filter]
    by_cases h : full g c
    · rw [ite_eq_left h]
      apply List.countP_congr
      intro w _
      by_cases e : occ w=c <;> simp [e,h]
    · rw [ite_eq_right h]
      apply List.countP_eq_zero.mpr
      intro w _
      by_cases e : occ w=c <;> simp [e,h]
  simp only [step,Nat.cast_ite,Nat.cast_zero]
theorem conditioned_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) :
    poisson d d * ProbabilityBridge.probability g d ≤ (1-exp (-2*d/(g.sum:ℝ)))^(g.sum/2) := by
  let t := (d:ℝ)/g.sum
  have p : 0 < t := by unfold t; positivity
  have m := selected_mass g hg t p
  rw [show -2*(d:ℝ)/(g.sum:ℝ) = -2*t by unfold t; ring]
  have s := ((success_sum g d).div_const ((g.sum:ℝ)^d)).mul_left (poisson d d)
  rw [ProbabilityBridge.probability,(GraphVariation.space g d).2,Nat.cast_pow]
  apply hasSum_le _ s m
  intro c
  have e := atom t hn d c
  have q : (g.sum:ℝ) * t = d := by unfold t; field_simp
  rw [q] at e
  have nn : 0 ≤ joint t c := Finset.prod_nonneg fun _ _ => MixtureMoments.poisson_nonneg p _
  by_cases a : full g c
  · have b : selected g c := fun v _ => a v
    rw [ite_eq_left a,ite_eq_left b]
    by_cases z : total c=d
    · exact (e z).ge
    · simpa [num_zero c d z] using nn
  · rw [ite_eq_right a,zero_div,mul_zero]
    split
    · exact nn
    · exact le_rfl
theorem mode_lower (d : ℕ) (hd : 0 < d) :
    (3:ℝ)/20 / √(d:ℝ) ≤ poisson d d := by
  let w := PoissonCut.window d
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have one : (1:ℝ) ≤ √(d:ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have h : w.Nonempty := ⟨d,(PoissonCut.window_mem hd).mpr (by simp)⟩
  let u := w.max' h
  let l := w.min' h
  have a := (abs_le.mp ((PoissonCut.window_mem hd).mp (w.max'_mem h))).2
  have b := (abs_le.mp ((PoissonCut.window_mem hd).mp (w.min'_mem h))).1
  have e : w ⊆ Finset.Icc l u :=
    fun i hi => mem_Icc.mpr ⟨w.min'_le _ hi,w.le_max' _ hi⟩
  have f := Finset.card_le_card e
  rw [Nat.card_Icc] at f
  have le : l ≤ u := w.min'_le _ (w.max'_mem h)
  have fl : w.card + l ≤ u+1 := by omega
  have fl' : (w.card:ℝ) + l ≤ u+1 := by exact_mod_cast fl
  have cap : (w.card:ℝ) ≤ 5*√(d:ℝ) := by
    unfold u l at fl'
    linarith
  have sub : (3:ℝ)/4 ≤ 5*√(d:ℝ)*poisson d d := by
    apply (PoissonCut.concentration hd).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right cap (MixtureMoments.poisson_nonneg p d))
    have m := Finset.sum_le_sum (s:=w) (fun i _ => PoissonCut.mode hd i)
    simpa only [Finset.sum_const,nsmul_eq_mul] using m
  rw [div_le_iff₀ (by positivity)]
  linarith
end
end Coupon.Alternating
namespace Coupon.Isolated
open Finset Unions Occupancy
open scoped Classical
noncomputable section
variable {n j : ℕ}
def collision (f : Fin n → Fin n) (a b : Fin j) :=
  univ.filter (fun x : Fin j → Fin n => a ≠ b ∧ x a = f (x b))
theorem collision_card (f : Fin n → Fin n) (a b : Fin j) :
    (collision f a b).card ≤ n^(j-1) := by
  cases j with
  | zero => exact Fin.elim0 a
  | succ j =>
    have e : n^(j+1-1) = (univ : Finset (Fin j → Fin n)).card := by
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_cancel]
    rw [e]
    apply card_le_card_of_injOn (fun x => x ∘ a.succAbove) (fun _ _ => mem_univ _)
    intro x hx y hy h
    have q := (mem_filter.mp hx).2
    have r := (mem_filter.mp hy).2
    have sub (i : Fin (j+1)) (ne : i ≠ a) : x i = y i := by
      obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq ne
      rw [← hz]
      exact congrFun h z
    funext i
    by_cases eq : i=a
    · rw [eq,q.2,r.2,sub b q.1.symm]
    · exact sub i eq
def avoid (f : Fin n → Fin n) (x : Fin j → Fin n) :=
  ∀ a b, a ≠ b → x a ≠ x b ∧ x a ≠ f (x b)
def separated (f : Fin n → Fin n) (j : ℕ) :=
  univ.filter (fun x : Fin j → Fin n => avoid f x)
theorem bound (f : Fin n → Fin n) (j : ℕ) :
    (separated f j).card ≤ n^j ∧
      n^j ≤ (separated f j).card + 2*j^2*n^(j-1) := by
  let I := (univ : Finset (Fin j × Fin j))
  let bad (p : Fin j × Fin j) := collision id p.1 p.2 ∪ collision f p.1 p.2
  have sub : (univ : Finset (Fin j → Fin n)) ⊆ separated f j ∪ I.biUnion bad := by
    intro x _
    by_cases ok : avoid f x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
    unfold avoid at ok
    push Not at ok
    obtain ⟨a,b,e,h⟩ := ok
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(a,b),mem_univ _,?_⟩
    by_cases eq : x a = x b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,h eq⟩)
  have c : (I.biUnion bad).card ≤ 2*j^2*n^(j-1) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ I, (n^(j-1)+n^(j-1)) := by
        apply Finset.sum_le_sum
        intro p _
        exact (card_union_le _ _).trans (Nat.add_le_add (collision_card id _ _) (collision_card f _ _))
      _ = _ := by simp [I,Fintype.card_prod]; ring
  have top : (univ : Finset (Fin j → Fin n)).card = n^j := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [← top]
  exact ⟨card_le_univ _, (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))⟩
def after (g : List ℕ) (i : Fin g.sum) : Fin g.sum :=
  ⟨following g i.val,following_lt g _ i.isLt⟩
theorem injective (g : List ℕ) : Function.Injective (after g) := by
  intro a b h
  obtain ⟨i,_,_,uniq⟩ := following_preimage g (after g a).val (after g a).isLt
  exact Fin.ext ((uniq a.val a.isLt rfl).trans (uniq b.val b.isLt (congrArg Fin.val h.symm)).symm)
def edges (f : Fin n → Fin n) (x : Fin j → Fin n) :=
  univ.image x ∪ univ.image (f ∘ x)
theorem size (g : List ℕ) (hg : admissible g) (x : Fin j → Fin g.sum)
    (hx : avoid (after g) x) : (edges (after g) x).card = 2*j := by
  have inj : Function.Injective x := fun i k e => by_contra fun h => (hx i k h).1 e
  have dis : Disjoint (univ.image x) (univ.image (after g ∘ x)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,eq⟩ := mem_image.mp hb
    by_cases e : i=k
    · subst k
      exact (following_distinct g hg _ (x i).isLt).1 (congrArg Fin.val eq)
    · exact (hx i k e).2 eq.symm
  rw [edges,card_union_of_disjoint dis,card_image_of_injective _ inj,
    card_image_of_injective _ ((injective g).comp inj),card_univ,Fintype.card_fin]
  omega
def missed (E : Finset (Fin n)) (w : List (Fin n)) := ∀ a ∈ w, a ∉ E
theorem block (A : List (Fin n)) (E : Finset (Fin n)) (W : List (List (Fin n))) :
    (Deletion.block A W).countP (fun w => decide (missed E w)) =
      (A.countP (fun a => decide (a ∉ E))) * W.countP (fun w => decide (missed E w)) := by
  induction A with
  | nil => simp [Deletion.block]
  | cons a A ih =>
    unfold Deletion.block at *
    rw [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons,add_mul,add_comm]
    congr 1
    by_cases e : a ∈ E
    · simp [Function.comp_def,missed,e]
    · rw [ite_eq_left (by exact decide_eq_true e),one_mul]
      apply List.countP_congr
      intro w _
      simp only [Function.comp_apply,decide_eq_true_eq]
      simp [missed,e]
theorem letters (E : Finset (Fin n)) :
    (List.finRange n).countP (fun a => decide (a ∉ E)) = n-E.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _)]
  have e : ((List.finRange n).filter fun a => decide (a ∉ E)).toFinset = Eᶜ := by
    ext i
    simp
  rw [e,Finset.card_compl,Fintype.card_fin]
theorem omit_count (E : Finset (Fin n)) (d : ℕ) :
    (sample n d).countP (fun w => decide (missed E w)) = (n-E.card)^d := by
  unfold sample
  induction d with
  | zero => simp [Deletion.words,missed]
  | succ d ih => rw [Deletion.words, block,letters,ih,pow_succ']
def uncovered (g : List ℕ) (w : List (Fin g.sum)) (v : Fin g.sum) :=
  v ∉ w ∧ after g v ∉ w
theorem omission (g : List ℕ) (x : Fin j → Fin g.sum) (w : List (Fin g.sum)) :
    (∀ i, uncovered g w (x i)) ↔ missed (edges (after g) x) w := by
  constructor
  · intro h a ha he
    rcases mem_union.mp he with e|e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact (h i).1 ha
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact (h i).2 ha
  · intro h i
    exact ⟨fun e => h _ e (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      fun e => h _ e (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
def probability (g : List ℕ) (d : ℕ) (x : Fin j → Fin g.sum) :=
  ((sample g.sum d).countP (fun w => decide (∀ i, uncovered g w (x i))) : ℝ) /
    (sample g.sum d).length
theorem exact_omit (g : List ℕ) (hn : 0 < g.sum) (d : ℕ) (x : Fin j → Fin g.sum) :
    probability g d x = (1-((edges (after g) x).card:ℝ)/g.sum)^d := by
  have h : (edges (after g) x).card ≤ g.sum := by
    simpa using Finset.card_le_univ (edges (after g) x)
  have e : (fun w => decide (∀ i, uncovered g w (x i))) =
      (fun w => decide (missed (edges (after g) x) w)) := by
    funext w
    exact Bool.eq_iff_iff.mpr (by simp [omission])
  rw [probability,e,omit_count,cardinal,Nat.cast_pow,Nat.cast_sub h,Nat.cast_pow,← div_pow,sub_div,
    div_self (by positivity)]
theorem joint (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (x : Fin j → Fin g.sum) (hx : avoid (after g) x) :
    probability g d x = (1-2*(j:ℝ)/g.sum)^d := by
  rw [exact_omit _ hn,size g hg _ hx]
  push_cast
  rfl
end
end Coupon.Isolated
namespace Coupon.Components
open Finset Relation Isolated
open scoped Classical
noncomputable section
variable {j n : ℕ}
def part (R : Fin j → Fin j → Prop) : Setoid (Fin j) :=
  ⟨EqvGen R, EqvGen.equivalence R⟩
def label (R : Fin j → Fin j → Prop) (i : Fin j) : Fin j :=
  (Quotient.mk (part R) i).out
def classes (R : Fin j → Fin j → Prop) := univ.image (label R)
def sinks (R : Fin j → Fin j → Prop) := univ.filter (fun i => ∀ k, ¬ R i k)
def paths (R : Fin j → Fin j → Prop) := (sinks R).image (label R)
def cycles (R : Fin j → Fin j → Prop) := classes R \ paths R
def edge (f : Fin n → Fin n) (x : Fin j → Fin n) (i k : Fin j) := f (x i) = x k
theorem same (R : Fin j → Fin j → Prop) (i k : Fin j) :
    label R i = label R k ↔ EqvGen R i k := by
  constructor
  · intro e
    apply Quotient.exact (s := part R)
    exact (Quotient.out_eq (Quotient.mk (part R) i)).symm.trans
      ((congrArg (Quotient.mk (part R)) e).trans (Quotient.out_eq _))
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := part R) h)
theorem related (R : Fin j → Fin j → Prop) (i : Fin j) :
    EqvGen R i (label R i) := by
  exact Quotient.exact (s := part R) (Quotient.out_eq (Quotient.mk (part R) i)).symm
theorem propagate (R : Fin j → Fin j → Prop) (P : Fin j → Prop)
    (h : ∀ i k, R i k → (P i ↔ P k)) (i k : Fin j) (e : EqvGen R i k) : P i ↔ P k := by
  induction e with
  | rel i k r => exact h i k r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
theorem reaches (R : Fin j → Fin j → Prop) (hr : ∀ i a b, R i a → R i b → a=b)
    {s : Fin j} (hs : s ∈ sinks R) (i : Fin j) (h : label R i = label R s) :
    ReflTransGen R i s := by
  apply (propagate R (fun a => ReflTransGen R a s) _ i s ((same R i s).mp h)).mpr
    ReflTransGen.refl
  intro a b e
  refine ⟨fun u => ?_, ReflTransGen.head e⟩
  rcases ReflTransGen.cases_head u with rfl | ⟨k,r,t⟩
  · exact ((mem_filter.mp hs).2 _ e).elim
  · rwa [hr a b k e r]
theorem sink_inj (R : Fin j → Fin j → Prop) (hr : ∀ i a b, R i a → R i b → a=b) :
    Set.InjOn (label R) (sinks R : Set (Fin j)) := by
  intro i hi k hk e
  rcases (reaches R hr hk i e).cases_head with q | ⟨a,r,_⟩
  · exact q
  · exact ((mem_filter.mp hi).2 _ r).elim
theorem path_card (f : Fin n → Fin n) (x : Fin j → Fin n) (hx : Function.Injective x) :
    (paths (edge f x)).card = (sinks (edge f x)).card := by
  exact card_image_iff.mpr (sink_inj _ fun _ _ _ h k => hx (h.symm.trans k))
theorem split (R : Fin j → Fin j → Prop) :
    (paths R).card + (cycles R).card = (classes R).card := by
  rw [cycles, add_comm]
  exact card_sdiff_add_card_eq_card (image_mono (label R) (subset_univ (sinks R)))
theorem incident (f : Fin n → Fin n) (hf : Function.Injective f)
    (x : Fin j → Fin n) (hx : Function.Injective x) :
    (edges f x).card = j + (paths (edge f x)).card := by
  have e : univ.image (f ∘ x) \ univ.image x = (sinks (edge f x)).image (f ∘ x) := by
    ext v
    simp only [mem_sdiff,mem_image,mem_univ,true_and,mem_filter,sinks]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,fun k e => h ⟨k,e.symm⟩,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,rfl⟩,fun ⟨k,e⟩ => h k e.symm⟩
  rw [edges,← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right,
    e,card_image_of_injective _ hx,card_univ,Fintype.card_fin,card_image_of_injective _ (hf.comp hx),
    path_card _ _ hx]
def fiber (R : Fin j → Fin j → Prop) (l : Fin j) :=
  univ.filter (fun i => label R i = l)
theorem step {R : Fin j → Fin j → Prop} {l : Fin j} (hl : l ∈ cycles R)
    {i : Fin j} (hi : i ∈ fiber R l) : ∃ k ∈ fiber R l, R i k := by
  have h : i ∉ sinks R := fun e => (mem_sdiff.mp hl).2
    (mem_image.mpr ⟨i,e,(mem_filter.mp hi).2⟩)
  simp [sinks] at h
  obtain ⟨k,r⟩ := h
  exact ⟨k,mem_filter.mpr ⟨mem_univ _, ((same R i k).mpr (.rel _ _ r)).symm.trans
    (mem_filter.mp hi).2⟩,r⟩
theorem forward (f : Fin n → Fin n) (x : Fin j → Fin n) {l : Fin j}
    (hl : l ∈ cycles (edge f x)) :
    ((fiber (edge f x) l).image x).image f ⊆ (fiber (edge f x) l).image x := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨k,hk,e⟩ := step hl hi
  exact mem_image.mpr ⟨k,hk,e.symm⟩
theorem closed_cycle (f : Fin n → Fin n) (hf : Function.Injective f)
    (x : Fin j → Fin n) {l : Fin j} (hl : l ∈ cycles (edge f x)) :
    ((fiber (edge f x) l).image x).image f = (fiber (edge f x) l).image x :=
  eq_of_subset_of_card_le (forward f x hl) (card_image_of_injective _ hf).symm.le
theorem encoding (f : Fin n → Fin n) (hf : Function.Injective f)
    (R : Fin j → Fin j → Prop) (x y : Fin j → Fin n) (hx : edge f x = R)
    (hy : edge f y = R) (he : ∀ v ∈ classes R, x v = y v) : x = y := by
  funext i
  apply (propagate R (fun a => x a = y a) _ i _ (related R i)).mpr
    (he _ (mem_image_of_mem _ (mem_univ i)))
  intro a k h
  have u : f (x a) = x k := (show edge f x a k by rwa [hx])
  have v : f (y a) = y k := (show edge f y a k by rwa [hy])
  rw [← u,← v,hf.eq_iff]
def realizes (f : Fin n → Fin n) (R : Fin j → Fin j → Prop) :=
  univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧ edge f x = R)
theorem count (f : Fin n → Fin n) (hf : Function.Injective f)
    (R : Fin j → Fin j → Prop) :
    (realizes f R).card ≤ n^((paths R).card + (cycles R).card) := by
  have e : n^((paths R).card + (cycles R).card) =
      (univ : Finset (↥(classes R) → Fin n)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,split]
  rw [e]
  apply card_le_card_of_injOn (fun x (v : ↥(classes R)) => x v.val) (fun _ _ => mem_univ _)
  intro x hx y hy h
  apply encoding f hf R x y (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
  intro v hv
  exact congrFun h ⟨v,hv⟩
theorem fiber_pos {R : Fin j → Fin j → Prop} {l : Fin j} (hl : l ∈ classes R) :
    1 ≤ (fiber R l).card := by
  obtain ⟨i,_,e⟩ := mem_image.mp hl
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,e⟩⟩
theorem cycle_size (g : List ℕ) (hg : Unions.admissible g) (x : Fin j → Fin g.sum)
    {l : Fin j} (hl : l ∈ cycles (edge (after g) x)) :
    3 ≤ (fiber (edge (after g) x) l).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (fiber_pos (mem_sdiff.mp hl).1)
  obtain ⟨a,ha,h⟩ := step hl hi
  obtain ⟨b,hb,k⟩ := step hl ha
  have e := Unions.following_distinct g hg _ (x i).isLt
  have z := Unions.following_distinct g hg _ (x a).isLt
  change after g (x i) = x a at h
  change after g (x a) = x b at k
  have ia : i ≠ a := fun E => e.1 (congrArg Fin.val (h.trans (congrArg x E.symm)))
  have ab : a ≠ b := fun E => z.1 (congrArg Fin.val (k.trans (congrArg x E.symm)))
  have ib : i ≠ b := fun E => e.2 (congrArg Fin.val ((congrArg (after g) h).trans
    (k.trans (congrArg x E.symm))))
  have sub : ({i,a,b} : Finset (Fin j)) ⊆ fiber (edge (after g) x) l := by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact hi
    · exact ha
    · exact hb
  simpa [ia,ab,ib] using card_le_card sub
theorem total (R : Fin j → Fin j → Prop) :
    (∑ l ∈ paths R, (fiber R l).card) + (∑ l ∈ cycles R, (fiber R l).card) = j := by
  have sub : paths R ⊆ classes R := image_mono (label R) (subset_univ _)
  rw [cycles,add_comm,Finset.sum_sdiff sub]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin j)))
    (t := classes R) (f := label R) (fun i hi => mem_image_of_mem _ hi)
  simpa [fiber] using h.symm
theorem gap (g : List ℕ) (hg : Unions.admissible g) (x : Fin j → Fin g.sum)
    (hx : Function.Injective x) (bad : ¬ avoid (after g) x) :
    (paths (edge (after g) x)).card + 2 * (cycles (edge (after g) x)).card < j := by
  let R := edge (after g) x
  change (paths R).card + 2 * (cycles R).card < j
  have sub : paths R ⊆ classes R := image_mono (label R) (subset_univ _)
  have lp : (paths R).card ≤ ∑ l ∈ paths R, (fiber R l).card := by
    simpa using sum_le_sum (s := paths R) (fun l h => fiber_pos (sub h))
  have lc : (cycles R).card * 3 ≤ ∑ l ∈ cycles R, (fiber R l).card := by
    simpa using sum_le_sum (s := cycles R) (fun l h => cycle_size g hg x h)
  have all := total R
  by_cases e : (cycles R).card = 0
  · unfold avoid at bad
    push Not at bad
    obtain ⟨i,k,ne,h⟩ := bad
    have r : R k i := (h (fun u => ne (hx u))).symm
    have u : label R k = label R i := (same R k i).mpr (.rel _ _ r)
    have hp : label R i ∈ paths R := by
      by_contra hn
      have hc : label R i ∈ cycles R :=
        mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hn⟩
      exact (card_pos.mpr ⟨_,hc⟩).ne' e
    have big : 1 < (fiber R (label R i)).card := by
      have sub' : ({i,k} : Finset _) ⊆ fiber R (label R i) := by
        intro y hy
        simp at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _,u⟩
      have c : 2 ≤ (fiber R (label R i)).card := by simpa [ne] using card_le_card sub'
      omega
    have lt : (∑ _ ∈ paths R, 1) < ∑ l ∈ paths R, (fiber R l).card :=
      sum_lt_sum (fun l hl => fiber_pos (sub hl)) ⟨_,hp,big⟩
    simp only [sum_const,smul_eq_mul,mul_one] at lt
    omega
  · omega
def strata (f : Fin n → Fin n) (j p b : ℕ) :=
  univ.filter (fun x : Fin j → Fin n => Function.Injective x ∧
    (paths (edge f x)).card = p ∧ (cycles (edge f x)).card = b)
def patterns (j : ℕ) := Fintype.card (Fin j → Fin j → Prop)
theorem population (f : Fin n → Fin n) (hf : Function.Injective f)
    (j p b : ℕ) : (strata f j p b).card ≤ patterns j * n^(p+b) := by
  let S := univ.filter (fun R : Fin j → Fin j → Prop =>
    (paths R).card = p ∧ (cycles R).card = b)
  have sub : strata f j p b ⊆ S.biUnion (realizes f) := by
    intro x hx
    obtain ⟨h,u⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨edge f x,mem_filter.mpr ⟨mem_univ _,u⟩,
      mem_filter.mpr ⟨mem_univ _,h,rfl⟩⟩
  calc
    _ ≤ ∑ R ∈ S, (realizes f R).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ S, n^(p+b) := by
      apply sum_le_sum
      intro R hr
      obtain ⟨u,v⟩ := (mem_filter.mp hr).2
      simpa only [u,v] using count f hf R
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ _)
end
end Coupon.Components
namespace Coupon.Bonferroni
open Filter Finset Real
open scoped Topology
noncomputable section
def alt (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1:ℝ)^j * n.choose j
theorem truncate (n k : ℕ) : alt (n+1) k = (-1:ℝ)^k * n.choose k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ, Nat.cast_add,pow_succ]
    ring
theorem adjacent (n r : ℕ) :
    alt n (2*r+1) ≤ (if n=0 then 1 else 0) ∧
    (if n=0 then 1 else 0) ≤ alt n (2*r) := by
  cases n with
  | zero =>
    have h (k : ℕ) : alt 0 k = 1 := by
      unfold alt
      rw [Finset.sum_range_succ']
      simp
    simp [h]
  | succ n =>
    rw [truncate,truncate,pow_succ,pow_mul]
    norm_num
variable {Ω : Type} [Fintype Ω]
def target (p : Ω → ℝ) (X : Ω → ℕ) :=
  ∑ w, p w * (if X w = 0 then 1 else 0)
def moment (p : Ω → ℝ) (X : Ω → ℕ) (j : ℕ) :=
  ∑ w, p w * ((X w).descFactorial j : ℝ)
def partialSum (m : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (-1:ℝ)^j * m j / j.factorial
theorem expectation (p : Ω → ℝ) (X : Ω → ℕ) (k : ℕ) :
    partialSum (moment p X) k = ∑ w, p w * alt (X w) k := by
  simp only [partialSum,moment,alt,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp
theorem bracket (p : Ω → ℝ) (X : Ω → ℕ) (hp : ∀ w, 0 ≤ p w) (r : ℕ) :
    partialSum (moment p X) (2*r+1) ≤ target p X ∧
      target p X ≤ partialSum (moment p X) (2*r) := by
  rw [expectation,expectation]
  constructor
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (adjacent (X w) r).1 (hp w)
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (adjacent (X w) r).2 (hp w)
def pol (x : ℝ) (n : ℕ) := ∑ j ∈ range n, x^j/j.factorial
theorem tendsto (x : ℝ) : Tendsto (pol x) atTop (𝓝 (exp x)) := by
  have h : HasSum (fun d : ℕ => x^d / d.factorial) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact h.tendsto_sum_nat
theorem remainder {x B : ℝ} (h : |x| ≤ B) (n : ℕ) :
    |exp x-pol x n| ≤ exp B-pol B n := by
  apply le_of_tendsto_of_tendsto ((tendsto x).sub_const (pol x n)).abs ((tendsto B).sub_const (pol B n))
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [pol, Finset.sum_range_add,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (↑(n+i).factorial:ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) h _) (by positivity)
theorem uniform (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x| ≤ B →
      |partialSum (fun j => x^j) k - exp (-x)| < ε := by
  filter_upwards [(tendsto B).eventually (lt_mem_nhds (show exp B - ε < exp B by linarith))] with k hk
  intro x hx
  have z : partialSum (fun j => x^j) k = pol (-x) (k+1) := by
    rw [show -x=(-1)*x by ring]
    simp only [partialSum,pol,mul_pow]
  have a := remainder (x := -x) (by rwa [abs_neg] : |-x| ≤ B) (k+1)
  have b : pol B k ≤ pol B (k+1) := by
    unfold pol
    rw [Finset.sum_range_succ]
    have hb : 0 ≤ B := (abs_nonneg _).trans hx
    exact le_add_of_nonneg_right (by positivity)
  rw [z,abs_sub_comm]
  change exp B-ε < pol B k at hk
  linarith
theorem stable (m : ℕ → ℝ) (x δ : ℝ) (k : ℕ)
    (h : ∀ j ≤ k, |m j - x^j| ≤ δ) :
    |partialSum m k - partialSum (fun j => x^j) k| ≤ ((k:ℝ)+1)*δ := by
  rw [partialSum,partialSum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have e : ((k:ℝ)+1)*δ = ∑ _ ∈ range (k+1), δ := by simp
  rw [e]
  apply Finset.sum_le_sum
  intro j hj
  rw [← sub_div, ← mul_sub,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
  apply le_trans _ (h j (by simp at hj;omega))
  exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j)
theorem squeeze (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (Ω : Type) [Fintype Ω]
      (p : Ω → ℝ) (X : Ω → ℕ) (x : ℝ), (∀ w, 0 ≤ p w) → |x| ≤ B →
      (∀ j ≤ 2*r+1, |moment p X j - x^j| ≤ δ) →
      |target p X - exp (-x)| < ε := by
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.1 (uniform B (half_pos he))
  let δ := ε/2 / ((↑(2*r+1:ℕ):ℝ)+1)
  have pδ : 0 < δ := by unfold δ; positivity
  refine ⟨r,δ,pδ,?_⟩
  intro Ω _ p X x hp hx hm
  have bound (k : ℕ) (l : r ≤ k) (u : k ≤ 2*r+1) :
      |partialSum (moment p X) k - exp (-x)| < ε := by
    apply lt_of_le_of_lt (abs_sub_le _ (partialSum (fun j => x^j) k) _)
    have a := stable _ x δ k (fun j hj => hm j (hj.trans u))
    have b := mul_le_mul_of_nonneg_right
      (add_le_add_left (show (k:ℝ) ≤ (↑(2*r+1:ℕ):ℝ) by exact_mod_cast u) 1) pδ.le
    have c : ((↑(2*r+1:ℕ):ℝ)+1)*δ = ε/2 := by unfold δ; field_simp
    linarith [hr k l x hx]
  obtain ⟨l,u⟩ := bracket p X hp r
  rw [abs_lt]
  exact ⟨by linarith [(abs_lt.mp (bound (2*r+1) (by omega) le_rfl)).1],
    by linarith [(abs_lt.mp (bound (2*r) (by omega) (by omega))).2]⟩
end
end Coupon.Bonferroni
namespace Coupon.WordMoment
open Occupancy Alternating Unions Finset Isolated Bonferroni
open scoped Classical
noncomputable section
variable {n j : ℕ}
def distinct (n j : ℕ) := univ.filter (fun x : Fin j → Fin n => Function.Injective x)
theorem factorial (S : Finset (Fin n)) (j : ℕ) :
    S.card.descFactorial j =
      ((distinct n j).filter (fun x => ∀ i, x i ∈ S)).card := by
  let T := ((distinct n j).filter (fun x => ∀ i, x i ∈ S))
  have e : Fintype.card (Fin j ↪ ↥S) = S.card.descFactorial j := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  rw [← e,← Fintype.card_coe T]
  apply Fintype.card_congr
  refine {
    toFun := fun f => ⟨fun i => (f i).val, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp f.injective⟩,fun i => (f i).property⟩⟩
    invFun := fun x => ⟨fun i => ⟨x.val i,(mem_filter.mp x.property).2 i⟩,
      fun _ _ h => (mem_filter.mp (mem_filter.mp x.property).1).2 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
def missing (g : List ℕ) (w : List (Fin g.sum)) := univ.filter (uncovered g w)
def weight (n d : ℕ) (_ : ↥(sample n d).toFinset) : ℝ := 1 / (sample n d).length
def X (g : List ℕ) (d : ℕ) (w : ↥(sample g.sum d).toFinset) := (missing g w.val).card
theorem empirical (n d : ℕ) (P : List (Fin n) → Prop) [DecidablePred P] :
    (∑ w, weight n d w * (if P w.val then 1 else 0)) =
      ((sample n d).countP (fun w => decide (P w)) : ℝ) / (sample n d).length := by
  have h : (sample n d).Nodup := Deletion.words_nodup (List.nodup_finRange _) _
  simp only [weight,← Finset.mul_sum]
  rw [← Finset.sum_subtype (s := (sample n d).toFinset)
    (p := fun w => w ∈ (sample n d).toFinset) (fun _ => Iff.rfl) (fun w => if P w then (1:ℝ) else 0),
    sum_boole,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (h.filter _),
    List.toFinset_filter]
  simp only [decide_eq_true_eq]
  ring
theorem zero (g : List ℕ) (w : List (Fin g.sum)) :
    (missing g w).card = 0 ↔ full g (occ w) := by
  rw [card_eq_zero,missing,filter_eq_empty_iff]
  unfold uncovered full after occ
  simp only [mem_univ,forall_const]
  apply forall_congr'
  intro i
  rw [Nat.add_pos_iff_pos_or_pos,List.count_pos_iff,List.count_pos_iff]
  tauto
theorem completion (g : List ℕ) (d : ℕ) :
    target (weight g.sum d) (X g d) = ProbabilityBridge.probability g d := by
  have q := empirical g.sum d (fun w => (missing g w).card = 0)
  unfold target X
  rw [q,ProbabilityBridge.probability, (GraphVariation.space g d).2,cardinal]
  congr 2
  rw [List.countP_eq_length_filter,successes,Words.successes,Words.count,← to_words,
    List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simpa [full_occ] using zero g w
theorem expand (g : List ℕ) (d j : ℕ) :
    moment (weight g.sum d) (X g d) j =
      ∑ x ∈ distinct g.sum j, Isolated.probability g d x := by
  have eq (w : ↥(sample g.sum d).toFinset) :
      ((X g d w).descFactorial j : ℝ) =
        ∑ x ∈ distinct g.sum j, if ∀ i, uncovered g w.val (x i) then (1:ℝ) else 0 := by
    rw [X,factorial,sum_boole]
    simp [missing]
  simp only [moment,eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact empirical g.sum d (fun w => ∀ i, uncovered g w (x i))
theorem squeeze_words (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (g : List ℕ) (d : ℕ) (x : ℝ), |x| ≤ B →
      (∀ j ≤ 2*r+1, |(∑ u ∈ distinct g.sum j, Isolated.probability g d u) - x^j| ≤ δ) →
      |ProbabilityBridge.probability g d - Real.exp (-x)| < ε := by
  obtain ⟨r,δ,hδ,h⟩ := Bonferroni.squeeze B he
  refine ⟨r,δ,hδ,?_⟩
  intro g d x hx hm
  rw [← completion]
  apply h _ _ _ _ (fun w => by unfold weight; positivity) hx
  simpa only [expand] using hm
end
end Coupon.WordMoment
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
theorem sqrt_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < √x ∧ √x < 1 := by
  exact ⟨Real.sqrt_pos.mpr hx.1, by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2⟩
theorem back_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < back x := by
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  exact div_pos (pow_pos (sub_pos.mpr hl) 2) hp
theorem back_strict : StrictAntiOn back (Ioo (0 : ℝ) 1) := by
  intro x hx z hz h
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  have ha := Real.sqrt_lt_sqrt hx.1.le h
  have hb := (sqrt_bounds hz).2
  exact div_lt_div₀ ((sq_lt_sq₀ (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl.le)).mpr
    (sub_lt_sub_left ha 1)) ha.le (sq_nonneg _) hp
theorem X_mem {y : ℝ} (hy : 0 < y) : X y ∈ Ioo (0 : ℝ) 1 :=
  (root_bounds hy).2.2
theorem back_X {y : ℝ} (hy : 0 < y) : back (X y) = y :=
  (root_relations hy).2.2.symm
theorem X_back {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : X (back x) = x :=
  back_strict.injOn (X_mem (back_pos hx)) hx (back_X (back_pos hx))
theorem X_strict : StrictAntiOn X (Ioi (0 : ℝ)) := by
  intro y hy z hz h
  apply (back_strict.lt_iff_gt (X_mem hy) (X_mem hz)).mp
  rwa [back_X hy, back_X hz]
theorem X_image : X '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact X_mem hy
  · intro x hx
    exact ⟨back x, back_pos hx, X_back hx⟩
theorem exp_sub_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
theorem param_mem {t : ℝ} (ht : 0 < t) : param t ∈ Ioo (0 : ℝ) 1 :=
  X_mem (exp_sub_pos ht)
theorem param_strict : StrictAntiOn param (Ioi (0 : ℝ)) := by
  intro t ht s hs h
  exact X_strict (exp_sub_pos ht) (exp_sub_pos hs) (sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1)
theorem param_preimage {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < log (back x + 1) ∧ param (log (back x + 1)) = x := by
  have hp := back_pos hx
  refine ⟨Real.log_pos (by linarith), ?_⟩
  rw [param, Real.exp_log (by linarith), add_sub_cancel_right, X_back hx]
theorem param_image : param '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact param_mem ht
  · intro x hx
    exact ⟨log (back x + 1), param_preimage hx⟩
theorem sqrt_smooth {z : ℝ} (hz : 0 < z) : ContDiffAt ℝ ∞ Real.sqrt z := by
  have h : ContDiffAt ℝ ∞ (fun a : ℝ => exp (log a / 2)) z :=
    Real.contDiff_exp.contDiffAt.comp z
      ((Real.contDiffAt_log.mpr hz.ne').div_const 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with a ha
  rw [Real.exp_half, Real.exp_log ha]
theorem X_smooth {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ X y := by
  have hd : ContDiffAt ℝ ∞ (fun a : ℝ => a^2 + 4*a) y :=
    (contDiffAt_id.pow 2).add (contDiffAt_const.mul contDiffAt_id)
  have hs : ContDiffAt ℝ ∞ (fun a : ℝ => √(a^2 + 4*a)) y :=
    (sqrt_smooth (by positivity)).comp y hd
  have hu : ContDiffAt ℝ ∞ U y := (contDiffAt_id.add hs).div_const 2
  have hv : ContDiffAt ℝ ∞ V y := (contDiffAt_id.sub hs).div_const 2
  exact (hv.div hu (root_bounds hy).1.ne').pow 2
theorem back_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ back x := by
  have hs := sqrt_smooth hx
  exact ((contDiffAt_const.sub hs).pow 2).div hs (Real.sqrt_pos.mpr hx).ne'
theorem param_smooth {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ param t :=
  (X_smooth (exp_sub_pos ht)).comp t (Real.contDiff_exp.contDiffAt.sub contDiffAt_const)
theorem param_smoothOn : ContDiffOn ℝ ∞ param (Ioi (0 : ℝ)) :=
  fun _ ht => (param_smooth ht).contDiffWithinAt
theorem param_continuous : ContinuousOn param (Ioi (0 : ℝ)) :=
  param_smoothOn.continuousOn
theorem X_continuous : ContinuousOn X (Ioi (0 : ℝ)) :=
  fun _ hy => (X_smooth hy).continuousAt.continuousWithinAt
theorem inverse_derivative {y : ℝ} (hy : 0 < y) :
    deriv back (X y) * deriv X y = 1 := by
  have hb := (back_smooth (X_mem hy).1).differentiableAt (by simp)
  have hx := (X_smooth hy).differentiableAt (by simp)
  have h : (back ∘ X) =ᶠ[𝓝 y] id := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact back_X hz
  rw [← deriv_comp y hb hx, h.deriv_eq, deriv_id]
theorem X_deriv_neg {y : ℝ} (hy : 0 < y) : deriv X y < 0 := by
  have hd := X_strict.antitoneOn.derivWithin_nonpos (x := y)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hy)] at hd
  apply lt_of_le_of_ne hd
  intro he
  have hh := inverse_derivative hy
  rw [he, mul_zero] at hh
  exact zero_ne_one hh
theorem param_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt param (deriv X (exp t - 1) * exp t) t := by
  have hx := (X_smooth (exp_sub_pos ht)).differentiableAt (by simp)
  exact hx.hasDerivAt.comp t ((Real.hasDerivAt_exp t).sub_const 1)
theorem param_deriv_neg {t : ℝ} (ht : 0 < t) : deriv param t < 0 := by
  rw [(param_deriv ht).deriv]
  exact mul_neg_of_neg_of_pos (X_deriv_neg (exp_sub_pos ht)) (Real.exp_pos t)
theorem param_deriv_ne {t : ℝ} (ht : 0 < t) : deriv param t ≠ 0 :=
  (param_deriv_neg ht).ne
theorem param_at_zero : Tendsto param (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hb)
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨(max_lt_iff.mp hu).1, hu'⟩)
    have ht' : 0 < t := ht
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht').filter_mono nhdsWithin_le_nhds] with z hz hzt
    exact lt_trans (max_lt_iff.mp hu).2 (htu ▸ param_strict hz ht hzt)
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact lt_trans (param_mem hz).2 hb
theorem param_at_top : Tendsto param atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact lt_trans hb (param_mem hz).1
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hb (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, (lt_min_iff.mp hu').2⟩)
    filter_upwards [eventually_gt_atTop t] with z hz
    have hp : 0 < z := lt_trans ht hz
    exact lt_trans (htu ▸ param_strict ht hp hz) (lt_min_iff.mp hu').1
end Coupon.RootParam
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
noncomputable section
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
theorem u_pos (ht : 0 < t) : 0 < u t := (root_bounds (SaddleReal.pos_y ht)).1
theorem rho_eq (ht : 0 < t) : rho t = √(RootParam.param t) := by
  obtain ⟨hu,hv,_⟩ := root_bounds (SaddleReal.pos_y ht)
  rw [rho, u, RootParam.param, X, sqrt_sq_eq_abs, abs_of_neg
    (div_neg_of_neg_of_pos hv hu), neg_div]
theorem rho_bounds (ht : 0 < t) : 0 < rho t ∧ rho t < 1 := by
  rw [rho_eq ht]
  exact RootParam.sqrt_bounds (RootParam.param_mem ht)
theorem rho_strict : StrictAntiOn rho (Ioi (0 : ℝ)) := by
  intro t ht s hs h
  rw [rho_eq ht, rho_eq hs]
  exact sqrt_lt_sqrt (RootParam.param_mem hs).1.le (RootParam.param_strict ht hs h)
theorem gap_pos (hy : 0 < y) : 0 < gap y := by unfold gap; positivity
theorem gap_sq (hy : 0 < y) : gap y ^ 2 = y^2 + 4*y :=
  sq_sqrt (by positivity)
theorem U_deriv (hy : 0 < y) :
    HasDerivAt U (U y / y * ((1 + y / gap y) / 2)) y := by
  have d : HasDerivAt (fun x : ℝ => x^2 + 4*x) (2*y+4) y := by
    simpa using! ((hasDerivAt_id' y).pow 2).add ((hasDerivAt_id' y).const_mul 4)
  have e : U y / y * ((1 + y / gap y) / 2) = (1 + (2*y+4) / (2 * gap y)) / 2 := by
    have hg := gap_pos hy
    rw [show U y = (y + gap y) / 2 from rfl]
    field_simp
    nlinarith [gap_sq hy]
  rw [e]
  exact ((hasDerivAt_id' y).add (d.sqrt (show y^2 + 4*y ≠ 0 by positivity))).div_const 2
theorem u_deriv (ht : 0 < t) :
    HasDerivAt u (u t / (exp t - 1) * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) * exp t) t :=
  (U_deriv (SaddleReal.pos_y ht)).comp t ((hasDerivAt_exp t).sub_const 1)
theorem root_identity (ht : 0 < t) :
    t * deriv u t / u t = SaddleReal.packet t * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) := by
  have hu := u_pos ht
  rw [(u_deriv ht).deriv, SaddleReal.packet]
  field_simp
theorem packet_one (ht : 0 < t) : 1 ≤ SaddleReal.packet t := by
  rw [SaddleReal.packet, le_div_iff₀ (SaddleReal.pos_y ht)]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at e
  linarith
theorem gap_fraction (ht : 0 < t) :
    (exp t - 1) / gap (exp t - 1) ≤ √t := by
  have hy := SaddleReal.pos_y ht
  have hg := gap_pos hy
  have h := packet_one ht
  rw [SaddleReal.packet, le_div_iff₀ hy, one_mul] at h
  rw [Real.le_sqrt (by positivity) ht.le, div_pow, div_le_iff₀ (by positivity), gap_sq hy]
  nlinarith [mul_le_mul_of_nonneg_right h hy.le, mul_pos ht hy]
theorem root_estimate (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ t * deriv u t / u t ∧ t * deriv u t / u t ≤ 1/2 + 3/2 * √t := by
  rw [root_identity ht]
  have hq := div_nonneg (SaddleReal.pos_y ht).le (gap_pos (SaddleReal.pos_y ht)).le
  have hp := packet_one ht
  have he := gap_fraction ht
  have hst : t ≤ √t := (Real.le_sqrt ht.le ht.le).mpr (by nlinarith)
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ SaddleReal.packet t by linarith) hq]
  · have h := mul_le_mul (SaddleFamily.packet_linear ht) he hq
      (show 0 ≤ 1+t by positivity)
    nlinarith [SaddleFamily.packet_linear ht,
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)]
theorem root_bigO :
    (fun t : ℝ => t * deriv u t / u t - 1/2) =O[𝓝[>] 0] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨3/2, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  obtain ⟨a,b⟩ := root_estimate ht (le_of_lt ht')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonneg (Real.sqrt_nonneg t)]
  linarith
theorem y_factor (ht : 0 < t) : exp t - 1 = u t ^ 2 * rho t := by
  have hp : u t * V (exp t - 1) = -(exp t - 1) :=
    (root_relations (SaddleReal.pos_y ht)).2.1
  have hu := u_pos ht
  rw [rho, pow_two, mul_assoc, mul_div_cancel₀ _ hu.ne', mul_neg, hp, neg_neg]
theorem cycle_factor (ht : 0 < t) {j : ℕ} (hj : j % 2 = 0) :
    LogSwitch.cycle (exp t - 1) j = u t ^ j * (1 + rho t ^ j) := by
  have hy := SaddleReal.pos_y ht
  have h : rho t ^ 2 = (V (exp t - 1) / u t)^2 := by rw [rho,neg_div,neg_sq]
  rw [cycle_trace, trace_roots hy, show j = 2 * (j/2) by omega]
  change u t ^ (2*(j/2)) + V (exp t-1) ^ (2*(j/2)) = _
  rw [even_factor (u_pos ht) h, pow_mul (rho t)]
def correction (l : ℕ) (g : List ℕ) (q : ℝ) :=
  q^l * (g.map fun j => 1 + q^j).prod
theorem correction_cons (l j : ℕ) (g : List ℕ) (q : ℝ) :
    correction l (j::g) q = (1 + q^j) * correction l g q := by
  simp only [correction, List.map_cons, List.prod_cons]
  ring
theorem correction_pos (l : ℕ) (g : List ℕ) {q : ℝ} (hq : 0 < q) :
    0 < correction l g q := by
  induction g with
  | nil => simpa [correction] using pow_pos hq l
  | cons j g ih =>
    rw [correction_cons]
    exact mul_pos (by positivity) ih
theorem correction_mono (l : ℕ) (g : List ℕ) :
    MonotoneOn (correction l g) (Ioi (0 : ℝ)) := by
  intro q hq r hr h
  induction g with
  | nil => simpa [correction] using pow_le_pow_left₀ (le_of_lt hq) h l
  | cons j g ih =>
    rw [correction_cons, correction_cons]
    exact mul_le_mul (add_le_add_right (pow_le_pow_left₀ (le_of_lt hq) h j) 1) ih
      (correction_pos l g hq).le (add_nonneg zero_le_one (pow_nonneg (le_of_lt hr) j))
theorem family_factor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) (ht : 0 < t) :
    (exp t - 1)^l * LogSwitch.coverProduct (exp t - 1) g =
      u t ^ (2*l + g.sum) * correction l g (rho t) := by
  induction g with
  | nil =>
    simp only [correction, List.map_nil, List.prod_nil, List.sum_nil, Nat.add_zero,
      LogSwitch.coverProduct, mul_one]
    rw [y_factor ht, mul_pow, pow_mul]
  | cons j g ih =>
    have e := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    change (exp t - 1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) = _
    rw [cycle_factor ht (hg j List.mem_cons_self).1, mul_left_comm, e, correction_cons,
      List.sum_cons, show 2*l + (j + g.sum) = j + (2*l + g.sum) by omega, pow_add]
    ring
theorem field_difference (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) (z : ℝ) :
    SaddleFamily.field l g z - n * log (u (exp z)) =
      log (correction l g (rho (exp z))) := by
  have ht := exp_pos z
  unfold SaddleFamily.field
  dsimp only
  rw [family_factor l g hg ht, hn,
    Real.log_mul (pow_pos (u_pos ht) n).ne' (correction_pos l g (rho_bounds ht).1).ne',
    log_pow, add_sub_cancel_left]
theorem difference_anti (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) :
    Antitone (SaddleFamily.field l g - fun z => (n:ℝ) * log (u (exp z))) := by
  intro a b hab
  rw [Pi.sub_apply, Pi.sub_apply, field_difference l g hg hn, field_difference l g hg hn]
  have ha := (rho_bounds (exp_pos a)).1
  have hb := (rho_bounds (exp_pos b)).1
  exact log_le_log (correction_pos l g hb)
    (correction_mono l g hb ha (rho_strict.antitoneOn (exp_pos a) (exp_pos b)
      (exp_le_exp.mpr hab)))
theorem leading_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (fun x => (n:ℝ) * log (u (exp x)))
      (n * (exp z * deriv u (exp z) / u (exp z))) z := by
  have hu := (u_deriv (exp_pos z)).differentiableAt.hasDerivAt
  have h := (hu.comp z (hasDerivAt_exp z)).log (u_pos (exp_pos z)).ne'
  rw [mul_comm (exp z)]
  exact h.const_mul (n:ℝ)
theorem field_root_bound (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    deriv (SaddleFamily.field l g) (log t) / n ≤ t * deriv u t / u t := by
  have h := (difference_anti l g hg hn').deriv_nonpos (x := log t)
  have hf : DifferentiableAt ℝ (SaddleFamily.field l g) (log t) := by
    obtain ⟨P,_,_,_,e⟩ := SaddleFamily.data l g hg (by omega)
    rw [← e]
    exact (SaddleReal.psi_deriv P _).differentiableAt
  have d := leading_deriv n (log t)
  rw [deriv_sub hf d.differentiableAt, d.deriv, exp_log ht] at h
  rw [div_le_iff₀ (by positivity), mul_comm _ (n:ℝ)]
  exact sub_nonpos.mp h
theorem field_estimate (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ deriv (SaddleFamily.field l g) (log t) / n ∧
    deriv (SaddleFamily.field l g) (log t) / n ≤ 1/2 + 3/2 * √t := by
  refine ⟨?_,(field_root_bound l g hg hn hn' ht).trans (root_estimate ht h1).2⟩
  have h := ((SaddleFamily.real_axis l g hg hn hn').2.2.2 (log t)).1
  rw [exp_log ht] at h
  rw [le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_left (packet_one ht) (show 0 ≤ (n:ℝ) by positivity)
  linarith
theorem field_uniform :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g →
      ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
      |deriv (SaddleFamily.field l g) (log t) / n - 1/2| ≤ 3/2 * √t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  intro l g hg n hn hn'
  obtain ⟨a,b⟩ := field_estimate l g hg hn hn' ht (le_of_lt ht')
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  linarith
theorem field_bigO (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) :
    (fun t : ℝ => deriv (SaddleFamily.field l g) (log t) / n - 1/2)
      =O[𝓝[>] 0] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨3/2, ?_⟩
  filter_upwards [field_uniform] with t h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact h l g hg n hn hn'
theorem saddle_floor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) {a z : ℝ}
    (ha : 1/2 < a) (hz : n * a ≤ deriv (SaddleFamily.field l g) z) :
    0 < min 1 (((2*a-1)/3)^2) ∧ min 1 (((2*a-1)/3)^2) ≤ exp z := by
  have ha' : 0 < (2*a-1)/3 := by linarith
  refine ⟨lt_min zero_lt_one (sq_pos_of_pos ha'),?_⟩
  by_cases h : exp z ≤ 1
  · have e := (field_estimate l g hg hn hn' (exp_pos z) h).2
    rw [log_exp] at e
    have d : a ≤ deriv (SaddleFamily.field l g) z / n := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hz
    exact min_le_of_right_le ((Real.le_sqrt ha'.le (exp_pos z).le).mp (by linarith))
  · exact min_le_of_left_le (le_of_not_ge h)
end
end Coupon.RootSmall
namespace Coupon.PoissonWindow
open Real Set Filter RootSmall
open scoped Topology
noncomputable section
variable {t a q : ℝ}
theorem identities (ht : 0 < t) :
    u t = exp t - rho t ∧ rho t * exp t = 1-rho t+(rho t)^2 := by
  have su : u t + LogSwitch.V (exp t-1) = exp t - 1 :=
    (LogSwitch.root_relations (SaddleReal.pos_y ht)).1
  have v : rho t * u t = -LogSwitch.V (exp t-1) :=
    div_mul_cancel₀ _ (u_pos ht).ne'
  have p := y_factor ht
  have a : u t * rho t = 1 - rho t := by
    apply mul_left_cancel₀ (u_pos ht).ne'
    linarith
  have b : u t = exp t - rho t := by linarith
  exact ⟨b,by rw [b] at a; linarith⟩
theorem bounds (ht : 0 < t) :
    rho t ≤ exp (-t) ∧ exp (-t)-rho t ≤ exp (-t)^2 ∧
      exp (-t)*u t = 1 - exp (-t)*rho t := by
  obtain ⟨a,b⟩ := identities ht
  obtain ⟨p,l⟩ := rho_bounds ht
  have e : exp (-t) * exp t = 1 := by rw [← exp_add];simp
  have x : rho t ≤ exp (-t) := by
    apply (mul_le_mul_iff_left₀ (exp_pos t)).mp
    rw [b,e]
    nlinarith
  refine ⟨x,?_,by rw [a,mul_sub,e]⟩
  have r : rho t = (1-rho t+(rho t)^2)*exp (-t) := by
    rw [← b,mul_assoc,mul_comm (exp t),e,mul_one]
  nlinarith [mul_le_mul_of_nonneg_right x (exp_pos (-t)).le,
    mul_nonneg (sq_nonneg (rho t)) (exp_pos (-t)).le]
theorem log_small (hb : a ≤ 1/2) :
    |log (1-a)+a| ≤ 2*a^2 := by
  have p : 0 < 1-a := by linarith
  have l := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have e : (1-a)⁻¹-1 ≤ a+2*a^2 := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-2*a by linarith)]
  exact abs_le.mpr ⟨by linarith,by linarith [log_le_sub_one_of_pos p,sq_nonneg a]⟩
theorem single (ht : 0 < t) (hq : exp (-t) ≤ 1/2) :
    |log (exp (-t)*u t)+exp (-t)^2| ≤ 2*exp (-t)^3 := by
  obtain ⟨x,y,z⟩ := bounds ht
  have p := exp_pos (-t)
  have r := (rho_bounds ht).1
  have l := mul_le_mul_of_nonneg_left x p.le
  have e : exp (-t)*rho t ≤ 1/2 := by nlinarith
  have h := abs_le.mp (log_small e)
  have g : (exp (-t)*rho t)^2 ≤ (exp (-t)^2)^2 :=
    pow_le_pow_left₀ (mul_pos p r).le (by linarith) _
  have g' := mul_le_mul_of_nonneg_left hq (pow_nonneg p.le 3)
  rw [z]
  exact abs_le.mpr ⟨by linarith [h.1,pow_pos p 3],
    by linarith [h.2,mul_le_mul_of_nonneg_left y p.le,pow_pos p 3]⟩
theorem factors (g : List ℕ) (hg : ∀ j ∈ g, 4 ≤ j) (hp : 0 < q) (hq : q ≤ 1) :
    0 ≤ log (correction 0 g q) ∧ log (correction 0 g q) ≤ g.sum*q^4 := by
  induction g with
  | nil => simp [correction]
  | cons j g ih =>
    obtain ⟨l,u⟩ := ih (fun k hk => hg k (by simp [hk]))
    have a : 4 ≤ j := hg j (by simp)
    have e := pow_le_pow_of_le_one hp.le hq a
    have z := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)) (pow_nonneg hp.le 4)
    rw [correction_cons,Real.log_mul (by positivity) (correction_pos _ _ hp).ne',
      List.sum_cons,Nat.cast_add]
    constructor
    · exact add_nonneg (Real.log_nonneg (by linarith [pow_pos hp j])) l
    · linarith [Real.log_le_sub_one_of_pos (show 0 < 1+q^j by positivity)]
def poisson (g : List ℕ) (t : ℝ) := exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g
theorem normalize {g : List ℕ} (hg : SaddleFamily.even g) (ht : 0 < t) :
    poisson g t = (exp (-t)*u t)^g.sum * correction 0 g (rho t) := by
  have h := family_factor 0 g hg ht
  simp only [pow_zero,one_mul,Nat.mul_zero,Nat.zero_add] at h
  rw [poisson,h,mul_pow,← Real.exp_natCast_mul,neg_mul,mul_neg,mul_assoc]
theorem estimate {g : List ℕ} (hg : SaddleFamily.even g) (hl : ∀ j ∈ g, 4 ≤ j)
    (ht : 0 < t) (hq : exp (-t) ≤ 1/2) :
    0 < poisson g t ∧
      |log (poisson g t) + g.sum*exp (-t)^2| ≤ 3*g.sum*exp (-t)^3 := by
  have p := exp_pos (-t)
  have r := (rho_bounds ht).1
  have s := (rho_bounds ht).2
  have q := (bounds ht).1
  have v := correction_pos 0 g r
  have w := u_pos ht
  rw [normalize hg ht]
  refine ⟨by positivity,?_⟩
  rw [Real.log_mul (by positivity) v.ne',Real.log_pow]
  have k := mul_le_mul_of_nonneg_left (single ht hq) (Nat.cast_nonneg (α := ℝ) g.sum)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g.sum), ← abs_mul] at k
  obtain ⟨lo,hi⟩ := factors g hl r s.le
  have l : rho t^4 ≤ exp (-t)^3 :=
    (pow_le_pow_left₀ r.le q 4).trans (pow_le_pow_of_le_one p.le (by linarith) (by decide))
  have e := hi.trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g.sum)] at k
  have m : 0 ≤ (g.sum:ℝ)*exp (-t)^3 := by positivity
  exact abs_le.mpr ⟨by linarith [(abs_le.mp k).1], by linarith [(abs_le.mp k).2]⟩
theorem increase {x y : ℝ} (hx : x ≤ 0) (h : y ≤ x) : exp x - exp y ≤ x-y := by
  have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x) = y by ring] at m
  have k := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr hx) (sub_nonneg.mpr h)
  linarith
theorem approximate {g : List ℕ} (hg : SaddleFamily.even g) (hl : ∀ j ∈ g, 4 ≤ j)
    (ht : 0 < t) (hq : exp (-t) ≤ 1/3) :
    |poisson g t - exp (-(g.sum:ℝ)*exp (-t)^2)| ≤ 3*g.sum*exp (-t)^3 := by
  obtain ⟨p,e⟩ := estimate hg hl ht (by linarith)
  rw [← sub_neg_eq_add] at e
  have l : (g.sum:ℝ)*exp (-t)^2 ≥ 0 := by positivity
  have u : log (poisson g t) ≤ 0 := by
    linarith [(abs_le.mp e).2,mul_le_mul_of_nonneg_left hq l]
  rw [neg_mul,← exp_log p]
  rcases le_total (log (poisson g t)) (-((g.sum:ℝ)*exp (-t)^2)) with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h))]
    exact (increase (neg_nonpos.mpr l) h).trans (by linarith [(abs_le.mp e).1])
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h))]
    exact (increase u h).trans (abs_le.mp e).2
end
end Coupon.PoissonWindow
namespace Coupon.OmissionLimit
open Real Finset Filter Isolated Components WordMoment
open scoped Classical Topology
noncomputable section
def center (n d : ℕ) : ℝ := 2*(d:ℝ)/n-log n
def miss (n d k : ℕ) : ℝ := (1-((k:ℝ)/n))^d
def err (n d j : ℕ) : ℝ := 2*(2*(j:ℝ))^2 * (d:ℝ) / (n:ℝ)^2
theorem identity_exp {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    (n:ℝ)^j * exp (-(d:ℝ)*(2*j/n)) = exp (-center n d)^j := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (n:ℝ)^j = exp ((j:ℝ)*log n) := by rw [exp_natCast_mul,exp_log p]
  rw [q,← Real.exp_add, ← Real.exp_natCast_mul,center]
  congr 1
  ring
theorem basic {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (d : ℕ) :
    0 ≤ miss n d k ∧ miss n d k ≤ exp (-(d:ℝ)*(k/n)) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have u : (k:ℝ)/n ≤ 1 := (div_le_one p).mpr (by exact_mod_cast hk)
  have l : 1-((k:ℝ)/n) ≤ exp (-((k:ℝ)/n)) := by
    linarith [Real.add_one_le_exp (-((k:ℝ)/n))]
  refine ⟨pow_nonneg (sub_nonneg.mpr u) _,?_⟩
  rw [show -(d:ℝ)*(k/n) = (d:ℝ)*(-((k:ℝ)/n)) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr u) l _
theorem close {n j : ℕ} (hn : 0 < n) (hj : 4*j ≤ n) (d : ℕ) :
    exp (-center n d)^j * (1-err n d j) ≤ (n:ℝ)^j * miss n d (2*j) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have a : 2*(j:ℝ)/n ≤ 1/2 := by
    rw [div_le_iff₀ p]
    have u : (4:ℝ)*j ≤ n := by exact_mod_cast hj
    linarith
  have l := (abs_le.mp (PoissonWindow.log_small a)).1
  have pos : 0 < 1-2*(j:ℝ)/n := by linarith
  have h : -(d:ℝ)*(2*j/n) - err n d j ≤ (d:ℝ)*log (1-2*j/n) := by
    unfold err
    convert mul_le_mul_of_nonneg_left
      (show -(2*(j:ℝ)/n)-2*(2*(j:ℝ)/n)^2 ≤ log (1-2*j/n) by linarith)
      (Nat.cast_nonneg (α := ℝ) d) using 1
    ring
  rw [← identity_exp hn, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold miss
  rw [Nat.cast_mul,Nat.cast_ofNat, ← Real.exp_log pos, ← Real.exp_natCast_mul]
  calc
    _ ≤ exp (-(d:ℝ)*(2*j/n)) * exp (-err n d j) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-err n d j)])
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,← sub_eq_add_neg]; exact exp_le_exp.mpr h
theorem square_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (d : ℕ) :
    (n:ℝ)^k * miss n d k ^ 2 ≤ exp (-center n d)^k := by
  obtain ⟨u,v⟩ := basic hn hk d
  rw [← identity_exp hn d k]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert pow_le_pow_left₀ u v 2 using 1
  rw [sq,← Real.exp_add]
  congr 1
  ring
theorem sparse {n j p b : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) (d : ℕ)
    (gap : p+2*b < j) {B : ℝ} (h : |center n d| ≤ B) :
    (n:ℝ)^(p+b) * miss n d (j+p) ≤ exp B^j / √n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)
  rw [le_div_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,← pow_mul,← pow_mul]
  have u := square_bound hn (show j+p ≤ n by omega) d
  calc
    _ = (n:ℝ)^((p+b)*2+1) * miss n d (j+p)^2 := by rw [pow_succ]; ring
    _ ≤ (n:ℝ)^(j+p) * miss n d (j+p)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega)) (sq_nonneg _)
    _ ≤ exp (-center n d)^(j+p) := u
    _ ≤ exp B^(j+p) := pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (by linarith [(abs_le.mp h).1])) _
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp (by linarith [abs_nonneg (center n d)])) (by omega)
theorem dense {n j : ℕ} (hn : 0 < n) (hj : 4*j ≤ n) (d s : ℕ)
    (hs : s ≤ n^j) (lo : n^j ≤ s + 2*j^2*n^(j-1)) {B : ℝ} (h : |center n d| ≤ B) :
    |(s:ℝ)*miss n d (2*j) - exp (-center n d)^j| ≤
      (err n d j + 2*(j:ℝ)^2/n)*exp B^j := by
  have hn' : (0:ℝ) < n := by positivity
  let e := exp (-center n d)^j
  let a := miss n d (2*j)
  have eb : e ≤ exp B^j := by
    apply pow_le_pow_left₀ (exp_pos _).le
    exact exp_le_exp.mpr (by linarith [(abs_le.mp h).1])
  have u := basic hn (show 2*j ≤ n by omega) d
  have top : (n:ℝ)^j*a ≤ e := by
    unfold e
    rw [← identity_exp hn]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using u.2
  have less : (s:ℝ)*a ≤ e :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s:ℝ) ≤ (n:ℝ)^j) u.1).trans top
  have dif : ((n:ℝ)^j-s)*a ≤ (2*(j:ℝ)^2/n)*e := by
    apply le_trans _ (mul_le_mul_of_nonneg_left top (by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ u.1
    cases j with
    | zero => simp at lo; simp; exact_mod_cast lo
    | succ j =>
      rw [pow_succ,← mul_assoc,div_mul_eq_mul_div]
      have z : (n:ℝ)^(j+1) ≤ (s:ℝ) + 2*(↑(j+1:ℕ):ℝ)^2*n^j := by
        exact_mod_cast lo
      rw [pow_succ] at z
      field_simp
      linarith
  have lw : e * (1-err n d j) ≤ (n:ℝ)^j*a := close hn hj d
  rw [abs_of_nonpos (sub_nonpos.mpr less)]
  apply le_trans _ (mul_le_mul_of_nonneg_left eb
    (show 0 ≤ err n d j + 2*(j:ℝ)^2/n by unfold err;positivity))
  change -((s:ℝ)*a-e) ≤ _
  linarith
end
end Coupon.OmissionLimit
namespace Coupon.Diameter
open DrawBridge OmissionLimit MaxProfile Real Filter ProbabilityBridge
open scoped Topology
noncomputable section
def Uniform : Prop := ∀ (s : ℕ) {ε : ℝ}, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) →
    |(n:ℝ)^((s:ℝ)/2) * term n g s b d - q s (exp (-center n d))| < ε
def Bounded : Prop := ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
  ∀ (d a b : ℕ) (g : List ℕ), s ≤ a → a ≤ b → n = a+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((s:ℝ)/2) * term n g a b d ≤ C
variable {m n : ℕ} {δ : ℝ}
theorem single (hu : Uniform) (hb : Bounded) (m : ℕ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), m ≤ a → a ≤ b →
      n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((m:ℝ)/2) * term n g a b d - (if a=m then q m (exp (-center n d)) else 0)| ≤ δ := by
  obtain ⟨M,hm⟩ := hu m hd
  obtain ⟨C,_,K,hk⟩ := hb (m+1)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hl⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (C/δ)))
  refine ⟨M+K+L+1, ?_⟩
  intro n hn d a b g ha hab e hg
  by_cases h : a = m
  · subst a
    rw [ite_eq_left rfl]
    exact (hm n (by omega) d b g hab e hg).le
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [ite_eq_right h, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (term_nonneg g a b n d (by omega) hab e))]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p ((1:ℝ)/2))
  rw [← mul_assoc, ← Real.rpow_add p,
    show (1:ℝ)/2+m/2 = ((↑(m+1) : ℝ)/2) by push_cast; ring]
  exact (hk n (by omega) d a b g (by omega) hab e hg).trans
    ((div_le_iff₀ hd).mp (hl n (by omega)))
theorem head_error (a b : ℕ) (T Q : ℝ)
    (h : |T - (if a=m then Q else 0)| ≤ δ) :
    |factor a b * T -
      ((↑(if a=m then (if a=b then 2 else 1) else 0 : ℕ) : ℝ) * ((-1:ℝ)^m * Q))| ≤ 2*δ := by
  have e : |factor a b| ≤ 2 := by
    rw [factor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split <;> norm_num
  have he := mul_le_mul e h (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_sub] at he
  by_cases ha : a = m
  · subst a
    simp only [ite_true] at he ⊢
    convert he using 2
    unfold factor
    split <;> push_cast <;> ring
  simp only [ite_eq_right ha, Nat.cast_zero, zero_mul, mul_zero] at he ⊢
  exact he
theorem merge_error (b d : ℕ) (xs : List ℕ) (hm : 3 ≤ m)
    (hx : ∀ i ∈ xs, m ≤ i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = b + xs.sum)
    (h : ∀ (a c : ℕ) (g : List ℕ), m ≤ a → a ≤ c → n = a+c+g.sum →
      (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((m:ℝ)/2) * term n g a c d - (if a=m then q m (exp (-center n d)) else 0)| ≤ δ) :
    |(n:ℝ)^((m:ℝ)/2) * comparison n [] d b xs -
      (multiplicity m b xs : ℝ) * ((-1:ℝ)^m * q m (exp (-center n d)))| ≤
        xs.length * (2*δ) := by
  induction xs generalizing b with
  | nil => simp [comparison, DrawBridge.multiplicity]
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    have ht : ∀ i ∈ xs, m ≤ i := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    have he := head_error a b _ _ (h a b xs (hx a List.mem_cons_self)
      (hb a List.mem_cons_self) (by omega) fun i hi => hm.trans (ht i hi))
    have hi := ih (a+b) ht (fun i hi => (hb i (List.mem_cons_of_mem _ hi)).trans
      (Nat.le_add_left _ _)) (by omega)
    rw [comparison, List.nil_append, mul_add, mul_left_comm _ (factor _ _), DrawBridge.multiplicity,
      Nat.cast_add, add_mul, add_sub_add_comm, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((xs.length : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add he hi)
theorem from_carrier (d : ℕ) (g : List ℕ) (p : 0 < n) (hg : g.sum = n)
    (h : ∀ x ∈ g, 0 < x) :
    ∃ b xs, g.Perm (b::xs) ∧ (∀ i ∈ xs, i ≤ b) ∧
      probability g d - probability [n] d = comparison n [] d b xs := by
  obtain ⟨b,xs,e,hb⟩ := carrier g (by intro u; simp [u] at hg; omega)
  refine ⟨b,xs,e,hb,?_⟩
  have he := signed_probabilities n [] b n xs [] (by simp)
    (fun i hi => h i (e.mem_iff.mpr hi)) (by simpa using p) hb (by simp)
    (by rw [← List.sum_cons, ← e.sum_eq, hg]; simp) (by simp) d
  rw [probability_perm h e]
  simpa only [List.nil_append, comparison, sub_zero] using he
theorem profile (hu : Uniform) (hb : Bounded) (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ), g.sum = n → (∀ x ∈ g, m ≤ x) →
      |(n:ℝ)^((m:ℝ)/2-1) * (probability g d - probability [n] d) -
        (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m (exp (-center n d))| < ε := by
  obtain ⟨M,hM⟩ := single hu hb m (show 0 < ε/4 by positivity)
  have ht := (tendsto_const_nhds (x := q m (m/2))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually_lt_const (show 0 < ε/2 by positivity))
  refine ⟨M+K+1, ?_⟩
  intro n hn d g hg h
  have pn : 0 < n := by omega
  have p : (0:ℝ) < n := by positivity
  obtain ⟨b,xs,e,hb',eq⟩ := from_carrier d g pn hg (fun i hi => lt_of_lt_of_le (by omega : 0 < m) (h i hi))
  have hx : ∀ i ∈ xs, m ≤ i := fun i hi => h i (e.mem_iff.mpr (List.mem_cons_of_mem _ hi))
  have hsum : n = b + xs.sum := by rw [← List.sum_cons, ← e.sum_eq, hg]
  have hlen : xs.length ≤ n := by
    have h1 := length_bound (m := 1) xs fun i hi => (show 1 ≤ m by omega).trans (hx i hi)
    rw [Nat.mul_one] at h1
    omega
  have u := merge_error b d xs hm hx hb' hsum (hM n (by omega) d)
  obtain ⟨lo,hi⟩ := multiplicity_bound m b xs
    (fun i hi => lt_of_lt_of_le (by omega : 0 < m) (hx i hi)) hb'
  have count : |(multiplicity m b xs : ℝ) - (g.count m : ℝ)| ≤ 1 := by
    rw [e.count_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast lo)),
      sub_le_iff_le_add']
    exact_mod_cast hi
  let Y := (-1:ℝ)^m * q m (exp (-center n d))
  have v : |(multiplicity m b xs : ℝ) * Y - (g.count m : ℝ) * Y| ≤ q m (m/2) := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) count).trans ?_
    unfold Y
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (q_nonneg _ (exp_pos _).le)]
    exact q_max _ (exp_pos _).le
  have hz : q m (m/2) < ε/2 * n := (div_lt_iff₀ p).mp (hK n (by omega))
  have hl : (xs.length:ℝ) * (2*(ε/4)) ≤ n * (2*(ε/4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
  rw [eq, Real.rpow_sub_one p.ne', div_mul_eq_mul_div,
    show (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m (exp (-center n d)) =
      g.count m * Y / n by unfold Y; ring,
    ← sub_div, abs_div, abs_of_pos p, div_lt_iff₀ p]
  refine (abs_sub_le _ ((multiplicity m b xs : ℝ)*Y) _).trans_lt ?_
  exact (add_le_add (u.trans hl) v).trans_lt (by linarith only [hz])
end
end Coupon.Diameter
namespace Coupon.Ends
open OmissionLimit Real Filter
open scoped Topology
noncomputable section
theorem miss_lower (m d j : ℕ) (hj : j < m) :
    exp (-(d:ℝ) * j / (m-j:ℝ)) ≤ miss m d j := by
  have p : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have q : (0:ℝ) < m-j := sub_pos.mpr (by exact_mod_cast hj)
  have r := div_pos q p
  rw [miss, one_sub_div p.ne', ← exp_log r, ← exp_natCast_mul, exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos r)
    (Nat.cast_nonneg d))
  rw [inv_div]
  apply le_of_eq
  field_simp
  ring
theorem normalized_upper {n d j s : ℕ} (hn : 0 < n) (hj : j ≤ n) (hs : s ≤ j) :
    (n:ℝ)^((s:ℝ)/2) * miss n d j ≤ exp (-center n d)^((s:ℝ)/2) := by
  have p : (0:ℝ) < n := by positivity
  apply (mul_le_mul_of_nonneg_left (basic hn hj d).2 (Real.rpow_nonneg p.le _)).trans
  rw [Real.rpow_def_of_pos p, ← exp_add, ← exp_mul, exp_le_exp, center]
  have le : (s:ℝ) ≤ j := by exact_mod_cast hs
  have u := mul_le_mul_of_nonneg_left le (show 0 ≤ (d:ℝ)/n by positivity)
  rw [mul_div_assoc, show -(d:ℝ)*(j/n) = -((d:ℝ)/n*j) by ring]
  linarith
theorem normalized_lower {n d j : ℕ} (hj : j < n) :
    exp (-center n d)^((j:ℝ)/2) * exp (-((j:ℝ)^2)*((d:ℝ)/n)/((n:ℝ)-j)) ≤
      (n:ℝ)^((j:ℝ)/2) * miss n d j := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have q : (0:ℝ) < n-j := sub_pos.mpr (by exact_mod_cast hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (miss_lower n d j hj)
    (Real.rpow_nonneg p.le _))
  rw [Real.rpow_def_of_pos p, ← exp_add, ← exp_mul, ← exp_add, center]
  apply le_of_eq
  congr 1
  field_simp
  ring
variable {ι : Type*} {l : Filter ι} {n d a b : ι → ℕ} {g : ι → List ℕ} {L : ℝ}
theorem normalized (j : ℕ) (hn : Tendsto n l atTop)
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) :
    Tendsto (fun i => (n i:ℝ)^((j:ℝ)/2) * (1-(j:ℝ)/n i)^(d i)) l
      (𝓝 (exp (-L)^((j:ℝ)/2))) := by
  have nr : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have lg : Tendsto (fun i => log (n i)/(n i:ℝ)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nr
  have small : Tendsto (fun i => ((d i:ℝ)/n i)/(n i:ℝ)) l (𝓝 0) := by
    have e := ((hw.div_atTop nr).add lg).div_const 2
    rw [add_zero,zero_div] at e
    exact e.congr' (Eventually.of_forall fun i => by unfold center; ring)
  have rem : Tendsto (fun i => 1-(j:ℝ)/(n i:ℝ)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (j:ℝ))).div_atTop nr)
  have er : Tendsto (fun i => -((j:ℝ)^2)*((d i:ℝ)/n i)/((n i:ℝ)-j)) l (𝓝 0) := by
    have e := ((small.const_mul (-((j:ℝ)^2))).div rem one_ne_zero)
    rw [mul_zero,zero_div] at e
    apply e.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop j)] with i hi
    have p : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
    have q : (0:ℝ) < n i-j := sub_pos.mpr (by exact_mod_cast hi)
    rw [Pi.div_apply,one_sub_div p.ne']
    field_simp
  have top := hw.neg.rexp.rpow_const (p := (j:ℝ)/2) (Or.inl (exp_pos _).ne')
  have bot := top.mul er.rexp
  rw [exp_zero,mul_one] at bot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop j)] with i hi
    exact normalized_lower hi
  · filter_upwards [hn.eventually (eventually_gt_atTop j)] with i hi
    exact normalized_upper (by omega) hi.le le_rfl
theorem probability_unit (g : List ℕ) (d : ℕ) (hg : 0 < g.sum) :
    0 ≤ ProbabilityBridge.probability g d ∧ ProbabilityBridge.probability g d ≤ 1 := by
  rw [ProbabilityBridge.probability,(GraphVariation.space _ _).2]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  norm_cast
  unfold Unions.successes Words.successes Words.count
  apply (List.length_filter_le _ _).trans
  rw [Words.length_words,List.length_range]
theorem term_unit {g : List ℕ} {n a b d : ℕ} (hn : 0 < n) (h : a ≤ b)
    (he : n = a+b+g.sum) :
    0 ≤ DrawBridge.term n g a b d ∧ DrawBridge.term n g a b d ≤ miss n d a := by
  have q := probability_unit (TailWords.blocks g a (b-a)) d
    (by rw [DrawBridge.reduced_size g a b n h he]; omega)
  have p := (basic hn (show a ≤ n by omega) d).1
  exact ⟨mul_nonneg p q.1,mul_le_of_le_one_right p q.2⟩
theorem late {s : ℕ} (hs : 0 < s) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, s ≤ a i ∧ a i ≤ b i ∧ n i = a i+b i+(g i).sum)
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) :
    Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * DrawBridge.term (n i) (g i) (a i) (b i) (d i))
      l (𝓝 0) := by
  have p : 0 < (s:ℝ)/2 := by positivity
  have top := hw.rpow_const (Or.inr p.le)
  rw [Real.zero_rpow p.ne'] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top ?_ ?_
  · filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hni
    exact mul_nonneg (by positivity) (term_unit hni hi.2.1 hi.2.2).1
  · filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hni
    refine le_trans (mul_le_mul_of_nonneg_left (term_unit hni hi.2.1 hi.2.2).2
      (by positivity)) ?_
    exact normalized_upper hni (by obtain ⟨_,_,_⟩ := hi; omega) hi.1
theorem pair_bound {g : List ℕ} {n a b : ℕ} (d : ℕ) (hn : 15 ≤ n)
    (ha : 6*a ≤ n) (h : a ≤ b) (he : n = a+b+g.sum) (hg : ∀ i ∈ g, 3 ≤ i) :
    ∃ k : ℕ, n ≤ 5*k ∧ ProbabilityBridge.probability (TailWords.blocks g a (b-a)) d ≤
      exp (-(k:ℝ) * miss (n-a) d 2) := by
  obtain ⟨k,hk,words⟩ := Hit.kernel_bound g hg a (b-a) d n (by omega) hn ha
  refine ⟨k,hk,?_⟩
  have pm : (0:ℝ) < ((n-a:ℕ):ℝ) := by exact_mod_cast (show 0 < n-a by omega)
  have p := pow_pos pm d
  have q : ((n-a-2:ℕ):ℝ)^d ≤ ((n-a:ℕ):ℝ)^d := by
    exact_mod_cast Nat.pow_le_pow_left (show n-a-2 ≤ n-a by omega) d
  have count : (Unions.successes (TailWords.blocks g a (b-a)) d:ℝ) * (((n-a:ℕ):ℝ)^d)^k ≤
      (((n-a:ℕ):ℝ)^d - ((n-a-2:ℕ):ℝ)^d)^k * ((n-a:ℕ):ℝ)^d := by
    have w := Nat.cast_le (α := ℝ) |>.mpr words
    simp only [Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (Nat.pow_le_pow_left (show n-a-2 ≤ n-a by omega) d)] at w
    exact w
  have equal : miss (n-a) d 2 = ((n-a-2:ℕ):ℝ)^d / ((n-a:ℕ):ℝ)^d := by
    rw [miss, one_sub_div pm.ne', div_pow, Nat.cast_sub (show 2 ≤ n-a by omega)]
  rw [ProbabilityBridge.probability,(GraphVariation.space _ _).2,
    DrawBridge.reduced_size g a b n h he,Nat.cast_pow]
  calc
    _ ≤ (1-miss (n-a) d 2)^k := by
      rw [equal, one_sub_div p.ne',div_pow,div_le_div_iff₀ p (pow_pos p k)]
      exact count
    _ ≤ exp (-miss (n-a) d 2)^k := by
      apply pow_le_pow_left₀
      · rw [equal]
        exact sub_nonneg.mpr ((div_le_one p).mpr q)
      · linarith [add_one_le_exp (-miss (n-a) d 2)]
    _ = _ := by rw [← exp_natCast_mul,mul_neg,neg_mul]
theorem pair_lower {n a d : ℕ} (hn : 15 ≤ n) (ha : 6*a ≤ n)
    (h : 2*((d:ℝ)/n)*(a+2) ≤ (n:ℝ)/2) :
    exp (-1) * exp (-center n d) ≤ (n:ℝ) * miss (n-a) d 2 := by
  have x : (15:ℝ) ≤ n := by exact_mod_cast hn
  have y : 6*(a:ℝ) ≤ n := by exact_mod_cast ha
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < n-a-2 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (miss_lower (n-a) d 2 (by omega)) p.le)
  rw [Nat.cast_sub (show a ≤ n by omega),Nat.cast_ofNat,center,
    show -(2*(d:ℝ)/n-log n) = log n + (-2*((d:ℝ)/n)) by ring,
    exp_add,exp_log p, mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ p.le
  rw [exp_le_exp,le_div_iff₀ q]
  have e : (d:ℝ)/n*n = d := div_mul_cancel₀ _ p.ne'
  linarith
theorem early_bound {g : List ℕ} {n a b d s : ℕ} (hn : 15 ≤ n) (hs : s ≤ a)
    (h : a ≤ b) (he : n = a+b+g.sum) (hg : ∀ i ∈ g, 3 ≤ i)
    (hw : 1 ≤ exp (-center n d))
    (hl : (12*((s:ℝ)/2+1)+4)*log n ≤ n) :
    (n:ℝ)^((s:ℝ)/2)*DrawBridge.term n g a b d ≤
      (n:ℝ)⁻¹ + exp (-center n d)^((s:ℝ)/2)*exp (-(exp (-1)/5)*exp (-center n d)) := by
  have p : 0 < n := by omega
  have q : (0:ℝ) < n := by positivity
  have z := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast p)
  have y := log_nonneg hw
  rw [log_exp,center,mul_div_assoc] at y
  have aj : a ≤ n := by omega
  by_cases large : ((s:ℝ)/2+1)*log n ≤ (a:ℝ)*((d:ℝ)/n)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left ((term_unit p h he).2.trans (basic p aj d).2)
      (by positivity)) ?_
    rw [Real.rpow_def_of_pos q,← exp_add,show (n:ℝ)⁻¹ = exp (-log n) by rw [exp_neg,exp_log q],
      exp_le_exp,show -(d:ℝ)*(a/n) = -((a:ℝ)*((d:ℝ)/n)) by ring]
    linarith
  apply le_add_of_nonneg_of_le (by positivity)
  by_cases ha : 6*a ≤ n
  · obtain ⟨k,hk,hp⟩ := pair_bound d hn ha h he hg
    have lo := pair_lower (d := d) hn ha (by
      linarith [show 0 ≤ ((s:ℝ)/2+1)*log n from mul_nonneg (by positivity) z])
    have kr : (n:ℝ) ≤ 5*k := by exact_mod_cast hk
    have mk := mul_le_mul_of_nonneg_right kr
      (basic (show 0 < n-a by omega) (show 2 ≤ n-a by omega) d).1
    rw [DrawBridge.term, ← mul_assoc]
    apply mul_le_mul (normalized_upper p aj hs) _ (probability_unit _ _
      (by rw [DrawBridge.reduced_size g a b n h he]; omega)).1 (by positivity)
    exact hp.trans (exp_le_exp.mpr (by linarith))
  · have cut : 2*d < n := by
      by_contra! contra
      have dd : (n:ℝ) ≤ 2*d := by exact_mod_cast contra
      have aa : (n:ℝ) < 6*a := by exact_mod_cast (show n < 6*a by omega)
      have h2 : (1:ℝ)/2 ≤ (d:ℝ)/n := (le_div_iff₀ q).mpr (by linarith)
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a)]
    rw [DrawBridge.term_cut g a b n d (fun i hi => lt_of_lt_of_le (by decide) (hg i hi))
      (by omega) h he cut,mul_zero]
    positivity
theorem early (s : ℕ) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, s ≤ a i ∧ a i ≤ b i ∧ n i = a i+b i+(g i).sum ∧ ∀ j ∈ g i, 3 ≤ j)
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l atTop) :
    Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * DrawBridge.term (n i) (g i) (a i) (b i) (d i))
      l (𝓝 0) := by
  have nr : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have lg : Tendsto (fun i => log (n i)/(n i:ℝ)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nr
  have shr := lg.const_mul (12*((s:ℝ)/2+1)+4)
  rw [mul_zero] at shr
  have tiny := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s:ℝ)/2) (exp (-1)/5)
    (by positivity)).comp hw
  have top := nr.inv_tendsto_atTop.add tiny
  rw [add_zero] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top ?_ ?_
  · filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hni
    exact mul_nonneg (by positivity) (term_unit hni hi.2.1 hi.2.2.1).1
  · filter_upwards [h,hn.eventually (eventually_ge_atTop 15),hw.eventually
      (eventually_ge_atTop 1),shr.eventually (gt_mem_nhds zero_lt_one)] with i hi hni hw hs
    obtain ⟨ha,hb,e,hg⟩ := hi
    apply early_bound hni ha hb e hg hw
    rw [← mul_div_assoc] at hs
    exact (div_le_one (by exact_mod_cast (show 0 < n i by omega))).mp hs.le
open WordMoment Bonferroni Isolated Finset
open scoped Classical
theorem successor {g : List ℕ} {b : ℕ} (hg : ∀ i ∈ g, 3 ≤ i) (i : ℕ)
    (hi : i < (TailWords.blocks g 0 (b-0)).sum) (hp : i ≠ 0) :
    Unions.following (TailWords.blocks g 0 (b-0)) i ≠ i := by
  change i < (Hit.residual g 0 b).sum at hi
  change Unions.following (Hit.residual g 0 b) i ≠ i
  by_cases h : b = 0
  · simp [Hit.residual,h] at hi ⊢
    exact (DrawBridge.simple_successors g hg i hi).1
  simp [Hit.residual,h] at hi ⊢
  by_cases e : i < b
  · rw [Unions.following_head _ _ _ e]
    split <;> omega
  · obtain ⟨j,rfl⟩ : ∃ j, i = b+j := ⟨i-b,by omega⟩
    have k := (DrawBridge.simple_successors g hg j (by omega)).1
    rw [Unions.following_tail]
    omega
theorem union_bound (g : List ℕ) (d : ℕ) (hn : 2 ≤ g.sum)
    (hg : ∀ i, i < g.sum → i ≠ 0 → Unions.following g i ≠ i) :
    1 - ProbabilityBridge.probability g d ≤ exp (-center g.sum d) + exp (-(d:ℝ)/g.sum) := by
  have p : 0 < g.sum := by omega
  have z : moment (weight g.sum d) (X g d) 0 = 1 := by
    rw [WordMoment.expand]
    have e : distinct g.sum 0 = univ := by
      ext x
      simp [distinct,Function.Injective]
    rw [e]
    simp [exact_omit g p,edges]
  have q := (bracket (weight g.sum d) (X g d)
    (fun w => by unfold weight; positivity) 0).1
  rw [completion] at q
  norm_num [partialSum,sum_range_succ,z] at q
  have le : 1 - ProbabilityBridge.probability g d ≤ moment (weight g.sum d) (X g d) 1 :=
    by linarith
  apply le.trans
  rw [WordMoment.expand]
  let x₀ : Fin 1 → Fin g.sum := fun _ => ⟨0,p⟩
  have all : distinct g.sum 1 = univ := by
    ext x
    exact mem_filter.trans (and_iff_left (fun _ _ _ => Subsingleton.elim _ _))
  rw [all]
  have eq (x : Fin 1 → Fin g.sum) :
      edges (after g) x = {x 0, after g (x 0)} := by
    ext y
    simp [edges]
  calc
    _ ≤ ∑ x : Fin 1 → Fin g.sum, (exp (-(d:ℝ)*(2/g.sum)) +
        if x = x₀ then exp (-(d:ℝ)/g.sum) else 0) := by
      refine sum_le_sum fun x _ => ?_
      rw [exact_omit g p,eq]
      by_cases hx : after g (x 0) = x 0
      · have he : x = x₀ := by
          have u := show (x 0).val = 0 from by_contra fun hh =>
            hg _ (x 0).isLt hh (congrArg Fin.val hx)
          funext i
          rw [Subsingleton.elim i (0:Fin 1)]
          exact Fin.ext u
        rw [ite_eq_left he,hx,pair_eq_singleton,card_singleton]
        apply le_add_of_nonneg_of_le (exp_pos _).le
        simpa [miss,div_eq_mul_inv] using (basic p (show 1 ≤ g.sum by omega) d).2
      · rw [card_pair (Ne.symm hx)]
        apply le_add_of_le_of_nonneg _ (by split <;> positivity)
        simpa [miss] using (basic p hn d).2
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_one]
      simpa using congrArg (fun t : ℝ => t + exp (-(d:ℝ)/g.sum)) (identity_exp p d 1)
theorem late_zero (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, n i = b i+(g i).sum ∧ ∀ j ∈ g i, 3 ≤ j)
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) :
    Tendsto (fun i => DrawBridge.term (n i) (g i) 0 (b i) (d i)) l (𝓝 1) := by
  have little := hw.rpow_const (p := 1/2) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at little
  have bot := (hw.add little).const_sub 1
  rw [add_zero,sub_zero] at bot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds ?_ ?_
  · filter_upwards [h,hn.eventually (eventually_ge_atTop 2)] with i hi hni
    have size : (TailWords.blocks (g i) 0 (b i-0)).sum = n i := by
      rw [DrawBridge.reduced_size _ _ _ (n i) (by omega) (by rw [zero_add]; exact hi.1),
        Nat.sub_zero]
    have e := union_bound _ (d i) (by rw [size]; exact hni) (successor hi.2 (b := b i))
    rw [size] at e
    have lg := log_nonneg (show (1:ℝ) ≤ n i by exact_mod_cast (show 1 ≤ n i by omega))
    have c : exp (-(d i:ℝ)/n i) ≤ exp (-center (n i) (d i))^((1:ℝ)/2) := by
      rw [← exp_mul,exp_le_exp,center]
      rw [mul_div_assoc,neg_div]
      linarith
    simp only [DrawBridge.term,Nat.cast_zero,zero_div,sub_zero,one_pow,one_mul]
    linarith
  · filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hni
    have e := (term_unit (a := 0) (d := d i) hni (Nat.zero_le (b i))
      (g := g i) (by rw [zero_add]; exact hi.1)).2
    simpa [miss] using e
end
end Coupon.Ends
namespace Coupon.MomentLimit
open Finset Filter Real Components Isolated WordMoment OmissionLimit
open scoped Classical Topology
noncomputable section
def remainder (g : List ℕ) (j : ℕ) := distinct g.sum j \ separated (after g) j
theorem stratum (g : List ℕ) (hn : 0 < g.sum) (d j p b : ℕ) (hj : j+p ≤ g.sum)
    {B : ℝ} (h : |center g.sum d| ≤ B) :
    (g.sum:ℝ)^(j+p) * (∑ x ∈ strata (after g) j p b, probability g d x)^2 ≤
      ((patterns j:ℝ) * g.sum^(p+b))^2 * exp B^(j+p) := by
  let S := strata (after g) j p b
  have e (x : Fin j → Fin g.sum) (hx : x ∈ S) :
      probability g d x = miss g.sum d (j+p) := by
    obtain ⟨u,v,_⟩ := (mem_filter.mp hx).2
    rw [exact_omit _ hn,incident _ (Isolated.injective g) _ u,v,miss]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_pow,mul_left_comm]
  have bound : (S.card:ℝ) ≤ (patterns j:ℝ) * (g.sum:ℝ)^(p+b) := by
    exact_mod_cast population (after g) (Isolated.injective g) j p b
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) bound _)
    ((square_bound hn hj d).trans (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (by linarith [(abs_le.mp h).1])) _)) (by positivity) (by positivity)
theorem clustered (g : List ℕ) (hg : Unions.admissible g) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 2*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B) :
    (∑ x ∈ remainder g j, probability g d x) ≤
      (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) := by
  rw [← sum_fiberwise _ (edge (after g))]
  have eq : (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) =
      ∑ _ : Fin j → Fin j → Prop, (exp B ^ j / √(g.sum:ℝ)) := by simp [patterns]
  rw [eq]
  apply sum_le_sum
  intro R _
  let s := (remainder g j).filter (fun x => edge (after g) x = R)
  change (∑ x ∈ s, probability g d x) ≤ _
  by_cases hv : s.Nonempty
  · have data (x : Fin j → Fin g.sum) (hx : x ∈ s) :
        Function.Injective x ∧ ¬ avoid (after g) x ∧ edge (after g) x = R := by
      obtain ⟨m,e⟩ := mem_filter.mp hx
      obtain ⟨i,b⟩ := mem_sdiff.mp m
      exact ⟨(mem_filter.mp i).2,fun t => b (mem_filter.mpr ⟨mem_univ _,t⟩),e⟩
    obtain ⟨x,hx⟩ := hv
    obtain ⟨a,b,c⟩ := data x hx
    have u := gap g hg x a b
    rw [c] at u
    have sz : s.card ≤ g.sum^((paths R).card+(cycles R).card) := by
      apply le_trans _ (Components.count _ (Isolated.injective g) R)
      apply card_le_card
      intro y hy
      obtain ⟨v,_,w⟩ := data y hy
      exact mem_filter.mpr ⟨mem_univ _,v,w⟩
    have e (y : Fin j → Fin g.sum) (hy : y ∈ s) :
        probability g d y = miss g.sum d (j+(paths R).card) := by
      obtain ⟨v,_,w⟩ := data y hy
      rw [exact_omit _ hn,incident _ (Isolated.injective g) _ v,w,miss]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    apply le_trans _ (sparse hn hj d u h)
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast sz)
    exact (basic hn (by omega) d).1
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity
def envelope (B : ℝ) (n j : ℕ) :=
  ((2*(2*(j:ℝ))^2*(log n/(n:ℝ)) + 2*(j:ℝ)^2/n)*exp B^j) +
    (patterns j:ℝ) * (exp B ^ j / √(n:ℝ))
theorem estimate (g : List ℕ) (hg : Unions.admissible g) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 4*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B)
    (hb : B ≤ log g.sum) :
    |(∑ x ∈ distinct g.sum j, probability g d x) - exp (-center g.sum d)^j| ≤
      envelope B g.sum j := by
  have a : separated (after g) j ⊆ distinct g.sum j := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i k e => by_contra fun z =>
      ((mem_filter.mp hx).2 i k z).1 e⟩
  have good : (∑ x ∈ separated (after g) j, probability g d x) =
      ((separated (after g) j).card:ℝ)*miss g.sum d (2*j) := by
    have e (x : Fin j → Fin g.sum) (hx : x ∈ separated (after g) j) :
        probability g d x = miss g.sum d (2*j) := by
      rw [Isolated.joint g hg hn _ _ (mem_filter.mp hx).2,miss]
      push_cast
      rfl
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  have bad := clustered g hg hn d j (by omega) h
  have pos : 0 ≤ ∑ x ∈ remainder g j, probability g d x := by
    apply sum_nonneg
    intro x _
    unfold probability
    positivity
  obtain ⟨v,w⟩ := Isolated.bound (after g) j
  have p : (0:ℝ) < g.sum := by positivity
  have dl : (d:ℝ)/g.sum ≤ log g.sum := by
    unfold center at h
    rw [mul_div_assoc] at h
    linarith [(abs_le.mp h).2]
  have l : err g.sum d j ≤ 2*(2*(j:ℝ))^2*(log g.sum/(g.sum:ℝ)) := by
    rw [err,pow_two (g.sum:ℝ),mul_div_assoc,← div_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dl p.le) (by positivity)
  have m := dense hn hj d _ v w h
  rw [← sum_sdiff a,good,add_comm,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  unfold remainder at pos bad
  rw [abs_of_nonneg pos]
  exact add_le_add (m.trans (mul_le_mul_of_nonneg_right (add_le_add_left l _) (by positivity))) bad
theorem tends (B : ℝ) (j : ℕ) : Tendsto (fun n : ℕ => envelope B n j) atTop (𝓝 0) := by
  have n : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have v := (((a.const_mul (2*(2*(j:ℝ))^2)).add
    ((tendsto_const_nhds (x := 2*(j:ℝ)^2)).div_atTop n)).mul_const (exp B ^ j)).add
    (((tendsto_const_nhds (x := exp B ^ j)).div_atTop
      (Real.tendsto_sqrt_atTop.comp n)).const_mul (patterns j:ℝ))
  simpa [envelope,Function.comp_def] using v
theorem moments (B : ℝ) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, Unions.admissible g → g.sum = n → ∀ d : ℕ,
      |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < ε := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*j),
    l.eventually (eventually_ge_atTop B),(tends B j).eventually (gt_mem_nhds he)] with n hn hj hb hv
  intro g hg e d h
  subst n
  rw [WordMoment.expand]
  exact (estimate g hg hn d j hj h hb).trans_lt hv
theorem uniform (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, Unions.admissible g → g.sum = n →
      ∀ d : ℕ, |2*(d:ℝ)/n-log n| ≤ B →
        |ProbabilityBridge.probability g d - exp (-exp (-(2*(d:ℝ)/n-log n)))| < ε := by
  obtain ⟨r,δ,hδ,h⟩ := squeeze_words (exp B) he
  have e : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range (2*r+2), ∀ g : List ℕ,
      Unions.admissible g → g.sum = n → ∀ d : ℕ, |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < δ :=
    (eventually_all_finset _).2 fun j _ => moments B j hδ
  filter_upwards [e] with n hn
  intro g hg eq d hc
  apply h g d (exp (-center n d))
  · rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact neg_le.mp ((abs_le.mp hc).1)
  intro j hj
  rw [← WordMoment.expand]
  exact (hn j (mem_range.mpr (by omega)) g hg eq d hc).le
end
end Coupon.MomentLimit
namespace Coupon.Window42
open Finset Filter Real Isolated Components WordMoment OmissionLimit MomentLimit
open scoped Classical Topology
noncomputable section
variable {j : ℕ}
theorem isolated_size (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum)
    (hx : avoid (after g) x) : (edges (after g) x).card = 2*j := by
  have inj : Function.Injective x := fun i k e => by_contra fun h => (hx i k h).1 e
  have dis : Disjoint (univ.image x) (univ.image (after g ∘ x)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,eq⟩ := mem_image.mp hb
    by_cases e : i=k
    · subst k
      exact (DrawBridge.simple_successors g hg _ (x i).isLt).1 (congrArg Fin.val eq)
    · exact (hx i k e).2 eq.symm
  rw [edges,card_union_of_disjoint dis,card_image_of_injective _ inj,
    card_image_of_injective _ ((injective g).comp inj),card_univ,Fintype.card_fin]
  omega
theorem whole_cycle (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum)
    {l : Fin j} (hl : l ∈ cycles (edge (after g) x)) :
    3 ≤ (fiber (edge (after g) x) l).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (fiber_pos (mem_sdiff.mp hl).1)
  obtain ⟨a,ha,h⟩ := Components.step hl hi
  obtain ⟨b,hb,k⟩ := Components.step hl ha
  have e := DrawBridge.simple_successors g hg _ (x i).isLt
  have z := DrawBridge.simple_successors g hg _ (x a).isLt
  change after g (x i) = x a at h
  change after g (x a) = x b at k
  have ia : i ≠ a := fun E => e.1 (congrArg Fin.val (h.trans (congrArg x E.symm)))
  have ab : a ≠ b := fun E => z.1 (congrArg Fin.val (k.trans (congrArg x E.symm)))
  have ib : i ≠ b := fun E => e.2 (congrArg Fin.val ((congrArg (after g) h).trans
    (k.trans (congrArg x E.symm))))
  have sub : ({i,a,b} : Finset (Fin j)) ⊆ fiber (edge (after g) x) l := by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact hi
    · exact ha
    · exact hb
  simpa [ia,ab,ib] using card_le_card sub
theorem cluster_gap (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (x : Fin j → Fin g.sum)
    (hx : Function.Injective x) (bad : ¬ avoid (after g) x) :
    (paths (edge (after g) x)).card + 2 * (cycles (edge (after g) x)).card < j := by
  let R := edge (after g) x
  change (paths R).card + 2 * (cycles R).card < j
  have sub : paths R ⊆ classes R := image_mono (label R) (subset_univ _)
  have lp : (paths R).card ≤ ∑ l ∈ paths R, (fiber R l).card := by
    simpa using sum_le_sum (s := paths R) (fun l h => fiber_pos (sub h))
  have lc : (cycles R).card * 3 ≤ ∑ l ∈ cycles R, (fiber R l).card := by
    simpa using sum_le_sum (s := cycles R) (fun l h => whole_cycle g hg x h)
  have all := total R
  by_cases e : (cycles R).card = 0
  · unfold avoid at bad
    push Not at bad
    obtain ⟨i,k,ne,h⟩ := bad
    have r : R k i := (h (fun u => ne (hx u))).symm
    have u : label R k = label R i := (same R k i).mpr (.rel _ _ r)
    have hp : label R i ∈ paths R := by
      by_contra hn
      have hc : label R i ∈ cycles R :=
        mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hn⟩
      exact (card_pos.mpr ⟨_,hc⟩).ne' e
    have big : 1 < (fiber R (label R i)).card := by
      have sub' : ({i,k} : Finset _) ⊆ fiber R (label R i) := by
        intro y hy
        simp at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _,u⟩
      have c : 2 ≤ (fiber R (label R i)).card := by simpa [ne] using card_le_card sub'
      omega
    have lt : (∑ _ ∈ paths R, 1) < ∑ l ∈ paths R, (fiber R l).card :=
      sum_lt_sum (fun l hl => fiber_pos (sub hl)) ⟨_,hp,big⟩
    simp only [sum_const,smul_eq_mul,mul_one] at lt
    omega
  · omega
theorem cluster_bound (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 2*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B) :
    (∑ x ∈ remainder g j, probability g d x) ≤
      (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) := by
  rw [← sum_fiberwise _ (edge (after g))]
  have eq : (patterns j:ℝ) * (exp B ^ j / √(g.sum:ℝ)) =
      ∑ _ : Fin j → Fin j → Prop, (exp B ^ j / √(g.sum:ℝ)) := by simp [patterns]
  rw [eq]
  apply sum_le_sum
  intro R _
  let s := (remainder g j).filter (fun x => edge (after g) x = R)
  change (∑ x ∈ s, probability g d x) ≤ _
  by_cases hv : s.Nonempty
  · have data (x : Fin j → Fin g.sum) (hx : x ∈ s) :
        Function.Injective x ∧ ¬ avoid (after g) x ∧ edge (after g) x = R := by
      obtain ⟨m,e⟩ := mem_filter.mp hx
      obtain ⟨i,b⟩ := mem_sdiff.mp m
      exact ⟨(mem_filter.mp i).2,fun t => b (mem_filter.mpr ⟨mem_univ _,t⟩),e⟩
    obtain ⟨x,hx⟩ := hv
    obtain ⟨a,b,c⟩ := data x hx
    have u := cluster_gap g hg x a b
    rw [c] at u
    have sz : s.card ≤ g.sum^((paths R).card+(cycles R).card) := by
      apply le_trans _ (Components.count _ (Isolated.injective g) R)
      apply card_le_card
      intro y hy
      obtain ⟨v,_,w⟩ := data y hy
      exact mem_filter.mpr ⟨mem_univ _,v,w⟩
    have e (y : Fin j → Fin g.sum) (hy : y ∈ s) :
        probability g d y = miss g.sum d (j+(paths R).card) := by
      obtain ⟨v,_,w⟩ := data y hy
      rw [exact_omit _ hn,incident _ (Isolated.injective g) _ v,w,miss]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    apply le_trans _ (sparse hn hj d u h)
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast sz)
    exact (basic hn (by omega) d).1
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity
theorem moment_bound (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (hn : 0 < g.sum)
    (d j : ℕ) (hj : 4*j ≤ g.sum) {B : ℝ} (h : |center g.sum d| ≤ B)
    (hb : B ≤ log g.sum) :
    |(∑ x ∈ distinct g.sum j, probability g d x) - exp (-center g.sum d)^j| ≤
      envelope B g.sum j := by
  have a : separated (after g) j ⊆ distinct g.sum j := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i k e => by_contra fun z =>
      ((mem_filter.mp hx).2 i k z).1 e⟩
  have good : (∑ x ∈ separated (after g) j, probability g d x) =
      ((separated (after g) j).card:ℝ)*miss g.sum d (2*j) := by
    have e (x : Fin j → Fin g.sum) (hx : x ∈ separated (after g) j) :
        probability g d x = miss g.sum d (2*j) := by
      rw [exact_omit _ hn, isolated_size g hg x (mem_filter.mp hx).2,miss]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  have bad := cluster_bound g hg hn d j (by omega) h
  have pos : 0 ≤ ∑ x ∈ remainder g j, probability g d x := by
    apply sum_nonneg
    intro x _
    unfold probability
    positivity
  obtain ⟨v,w⟩ := Isolated.bound (after g) j
  have p : (0:ℝ) < g.sum := by positivity
  have dl : (d:ℝ)/g.sum ≤ log g.sum := by
    unfold center at h
    rw [mul_div_assoc] at h
    linarith [(abs_le.mp h).2]
  have l : err g.sum d j ≤ 2*(2*(j:ℝ))^2*(log g.sum/(g.sum:ℝ)) := by
    rw [err,pow_two (g.sum:ℝ),mul_div_assoc,← div_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dl p.le) (by positivity)
  have m := dense hn hj d _ v w h
  rw [← sum_sdiff a,good,add_comm,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  unfold remainder at pos bad
  rw [abs_of_nonneg pos]
  exact add_le_add (m.trans (mul_le_mul_of_nonneg_right (add_le_add_left l _) (by positivity))) bad
theorem moment_uniform (B : ℝ) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, (∀ n ∈ g, 3 ≤ n) → g.sum = n → ∀ d : ℕ,
      |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < ε := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*j),
    l.eventually (eventually_ge_atTop B),(tends B j).eventually (gt_mem_nhds he)] with n hn hj hb hv
  intro g hg e d h
  subst n
  rw [WordMoment.expand]
  exact (moment_bound g hg hn d j hj h hb).trans_lt hv
theorem uniform_simple (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ, (∀ n ∈ g, 3 ≤ n) → g.sum = n →
      ∀ d : ℕ, |2*(d:ℝ)/n-log n| ≤ B →
        |ProbabilityBridge.probability g d - exp (-exp (-(2*(d:ℝ)/n-log n)))| < ε := by
  obtain ⟨r,δ,hδ,h⟩ := squeeze_words (exp B) he
  have e : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range (2*r+2), ∀ g : List ℕ,
      (∀ n ∈ g, 3 ≤ n) → g.sum = n → ∀ d : ℕ, |center n d| ≤ B →
      |Bonferroni.moment (weight g.sum d) (X g d) j - exp (-center n d)^j| < δ :=
    (eventually_all_finset _).2 fun j _ => moment_uniform B j hδ
  filter_upwards [e] with n hn
  intro g hg eq d hc
  apply h g d (exp (-center n d))
  · rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact neg_le.mp ((abs_le.mp hc).1)
  intro j hj
  rw [← WordMoment.expand]
  exact (hn j (mem_range.mpr (by omega)) g hg eq d hc).le
open Unions Occupancy
def covers {n : ℕ} (g : List ℕ) (w : List (Fin n)) : Prop :=
  Words.covered (left g) (right g) (Words.seen (w.map Fin.val))
theorem empirical_cover (g : List ℕ) (n d : ℕ) (h : g.sum = n) :
    ProbabilityBridge.probability g d =
      ∑ w, weight n d w * (if covers g w.val then 1 else 0) := by
  subst n
  rw [empirical, ProbabilityBridge.probability, (GraphVariation.space g d).2, cardinal]
  congr 2
  rw [List.countP_eq_length_filter, successes, Words.successes, Words.count, ← to_words,
    List.filter_map, List.length_map]
  congr 1
theorem empirical_miss {n : ℕ} (i : Fin n) (d : ℕ) :
    (∑ w, weight n d w * (if i ∉ w.val then 1 else 0)) = miss n d 1 := by
  have h (w : List (Fin n)) : (i ∉ w) = missed {i} w := by
    simp [missed]
    exact ⟨fun h a ha eq => h (eq ▸ ha), fun h hi => h i hi rfl⟩
  have hn : 0 < n := i.pos
  simp_rw [h]
  rw [empirical, omit_count, card_singleton, cardinal, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ n), ← div_pow, sub_div, div_self (by positivity), miss]
theorem follow_suffix (p g : List ℕ) (i : ℕ) (hi : p.sum ≤ i) :
    following (p++g) i = p.sum + following g (i-p.sum) := by
  induction p generalizing i with
  | nil => simp
  | cons k p ih =>
    rw [List.sum_cons] at hi
    rw [List.sum_cons, List.cons_append, following, ite_eq_right (by omega), ih _ (by omega),
      ← Nat.add_assoc, Nat.sub_sub]
theorem transfer_cover {n k : ℕ} (g h : List ℕ) (hg : g.sum = n) (hh : h.sum = n)
    (f : Fin k → Fin n)
    (same : ∀ i < n, (∀ j, (f j).val ≠ i) → following g i = following h i)
    (w : List (Fin n)) (seen : ∀ j, f j ∈ w)
    (hc : covers g w) : covers h w := by
  intro v
  have hv : v.val < n := by simpa [hh] using v.isLt
  by_cases ht : ∃ j, (f j).val = v.val
  · obtain ⟨j,e⟩ := ht
    exact Or.inl (List.mem_map.mpr ⟨f j, seen j, e⟩)
  · push Not at ht
    have a := hc ⟨v.val,by omega⟩
    change v.val ∈ w.map Fin.val ∨ following g v.val ∈ w.map Fin.val at a
    rw [same _ hv ht] at a
    exact a
theorem repair {n k : ℕ} (g h : List ℕ) (hg : g.sum = n) (hh : h.sum = n)
    (f : Fin k → Fin n)
    (same : ∀ i < n, (∀ j, (f j).val ≠ i) → following g i = following h i)
    (d : ℕ) :
    |ProbabilityBridge.probability g d - ProbabilityBridge.probability h d| ≤
      (k:ℝ) * miss n d 1 := by
  rw [empirical_cover g n d hg, empirical_cover h n d hh, ← sum_sub_distrib]
  have eq : (k:ℝ) * miss n d 1 =
      ∑ w, ∑ i : Fin k, weight n d w * (if f i ∉ w.val then 1 else 0) := by
    rw [sum_comm]
    simp_rw [empirical_miss]
    simp
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro w _
  have hw : 0 ≤ weight n d w := by unfold weight; positivity
  by_cases hs : ∀ i, f i ∈ w.val
  · have iff : covers g w.val ↔ covers h w.val :=
      ⟨transfer_cover g h hg hh f same _ hs,
        transfer_cover h g hh hg f (fun i hi a => (same i hi a).symm) _ hs⟩
    simp [iff, hs]
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    apply le_trans _ (single_le_sum (f := fun j =>
      weight n d w * (if f j ∉ w.val then 1 else 0))
      (fun j _ => by split <;> simp [hw]) (mem_univ i))
    rw [ite_eq_left hi, mul_one]
    split_ifs <;> simp [abs_of_nonneg hw, hw]
theorem block_split (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n) (a r : ℕ) :
    ∃ p h : List ℕ, TailWords.blocks g a r = p++h ∧
      p.sum ≤ a+2 ∧ ∀ n ∈ h, 3 ≤ n := by
  by_cases hr : 3 ≤ r
  · refine ⟨List.replicate a 1, r::g, ?_, ?_, ?_⟩
    · simp [TailWords.blocks,TailTrace.rest,show r ≠ 0 by omega]
    · simp
    · simpa using And.intro hr hg
  · refine ⟨List.replicate a 1 ++ TailTrace.rest [] r, g, ?_, ?_, hg⟩
    · by_cases h : r = 0 <;> simp [TailWords.blocks,TailTrace.rest,h]
    · simp only [List.sum_append,TailTrace.rest_sum,List.sum_nil,Nat.add_zero]
      simp
      omega
theorem splice (p h : List ℕ) (hh : ∀ x ∈ h, 3 ≤ x) (n : ℕ)
    (hn : (p++h).sum = n) (h3 : 3 ≤ n) :
    ∃ z : List ℕ, z.sum = n ∧ (∀ x ∈ z, 3 ≤ x) ∧
      ∃ f : Fin (p.sum+1) → Fin n,
        ∀ i < n, (∀ j, (f j).val ≠ i) → following (p++h) i = following z i := by
  rw [List.sum_append] at hn
  cases h with
  | nil =>
    simp only [List.sum_nil,add_zero] at hn
    let f : Fin (p.sum+1) → Fin n := fun j => ⟨if j.val < n then j.val else 0, by split <;> omega⟩
    refine ⟨[n],by simp,by simpa using h3,f,?_⟩
    intro i hi hd
    exact False.elim (hd ⟨i,by omega⟩ (by simp [f,hi]))
  | cons x h =>
    rw [List.sum_cons] at hn
    have hx := hh x (by simp)
    have ht : ∀ y ∈ h, 3 ≤ y := fun y hy => hh y (by simp [hy])
    let f : Fin (p.sum+1) → Fin n := fun j =>
      ⟨if j.val < p.sum then j.val else p.sum+x-1, by split <;> omega⟩
    refine ⟨(p.sum+x)::h,by rw [List.sum_cons]; omega,?_,f,?_⟩
    · simpa using And.intro (show 3 ≤ p.sum+x by omega) ht
    intro i _ hd
    have hi : p.sum ≤ i := by
      by_contra! hl
      exact hd ⟨i,by omega⟩ (by simp [f,hl])
    have ne : p.sum+x-1 ≠ i := by simpa [f] using hd ⟨p.sum,by omega⟩
    rw [follow_suffix p _ _ hi]
    by_cases e : i < p.sum+x
    · rw [following_head _ _ _ (by omega), following_head _ _ _ e,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    · rw [following,ite_eq_right (by omega),following,ite_eq_right e,
        ← Nat.add_assoc, Nat.sub_sub]
theorem repaired_probability (g : List ℕ) (hg : ∀ n ∈ g, 3 ≤ n)
    (a r n d : ℕ) (h3 : 3 ≤ n) (hn : (TailWords.blocks g a r).sum = n) :
    ∃ z : List ℕ, z.sum = n ∧ (∀ k ∈ z, 3 ≤ k) ∧
      |ProbabilityBridge.probability (TailWords.blocks g a r) d -
        ProbabilityBridge.probability z d| ≤ ((a:ℝ)+3)*miss n d 1 := by
  obtain ⟨p,h,e,hb,hh⟩ := block_split g hg a r
  rw [e] at hn ⊢
  obtain ⟨z,hz,hz',f,same⟩ := splice p h hh n hn h3
  refine ⟨z,hz,hz',?_⟩
  have lt : p.sum+1 ≤ a+3 := by omega
  have hn' : 0 < n := by omega
  exact (repair _ _ hn hz f same d).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (basic hn' hn' d).1)
variable {ι : Type*} {l : Filter ι} {L : ℝ}
theorem shift_center (a : ℕ) (n d : ι → ℕ) (hn : Tendsto n l atTop)
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) :
    Tendsto (fun i => center (n i-a) (d i)) l (𝓝 L) := by
  have tn : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have tm : Tendsto (fun i => (↑(n i-a):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat a).comp hn)
  have tl : Tendsto (fun i => log (n i) / (n i:ℝ)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tn
  have tr : Tendsto (fun i => (n i:ℝ) / (↑(n i-a):ℝ)) l (𝓝 1) := by
    have tz := ((tendsto_const_nhds (x := (a:ℝ))).div_atTop tm).const_add 1
    rw [add_zero] at tz
    refine tz.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop a)] with i hi
    have hp : 0 < (↑(n i-a):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
    rw [eq_div_iff hp.ne', add_mul, one_mul, div_mul_cancel₀ _ hp.ne',
      Nat.cast_sub (by omega : a ≤ n i)]
    ring
  have tc := ((hw.div_atTop tm).add (tl.mul tr)).const_mul (a:ℝ)
  have th := (hw.add tc).add (tr.log one_ne_zero)
  simp only [zero_mul,add_zero,mul_zero,Real.log_one] at th
  refine th.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop a)] with i hi
  have hp : 0 < (↑(n i-a):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hq : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by omega)
  dsimp only [center]
  rw [Real.log_div hq.ne' hp.ne']
  have e : (a:ℝ) = (n i:ℝ) - (↑(n i-a):ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ n i)]
    ring
  rw [e]
  field_simp
  ring
theorem miss_one_zero (n d : ι → ℕ) (hn : Tendsto n l atTop)
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) :
    Tendsto (fun i => miss (n i) (d i) 1) l (𝓝 0) := by
  have tn : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have sq : Tendsto (fun i => miss (n i) (d i) 1 ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ (hw.neg.rexp.div_atTop tn)
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    apply (le_div_iff₀ (Nat.cast_pos.mpr hi)).mpr
    simpa [mul_comm] using square_bound hi (show 1 ≤ n i from hi) (d i)
  have h := sq.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact Real.sqrt_sq (basic hi hi (d i)).1
theorem blocks_limit (a : ℕ) (m d r : ι → ℕ) (g : ι → List ℕ)
    (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => center (m i) (d i)) l (𝓝 L))
    (ht : ∀ᶠ i in l, (TailWords.blocks (g i) a (r i)).sum = m i ∧ ∀ x ∈ g i, 3 ≤ x) :
    Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (r i)) (d i))
      l (𝓝 (exp (-exp (-L)))) := by
  have small := (miss_one_zero m d hm hw).const_mul ((a:ℝ)+3)
  rw [mul_zero] at small
  have law := hw.neg.rexp.neg.rexp
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have bounded : ∀ᶠ i in l, |center (m i) (d i)| < |L|+1 :=
    hw.abs.eventually (gt_mem_nhds (by linarith : |L| < |L|+1))
  filter_upwards [ht, bounded, hm.eventually (eventually_ge_atTop 3), hm.eventually (uniform_simple (|L|+1) he),
    small.eventually (gt_mem_nhds he), Metric.tendsto_nhds.mp law _ he]
    with i hi hb h3 hu hs hv
  obtain ⟨z, hz, hz', e⟩ := repaired_probability (g i) hi.2 a (r i) (m i) (d i) h3 hi.1
  have u := hu z hz' hz (d i) hb.le
  rw [Real.dist_eq] at hv ⊢
  change |ProbabilityBridge.probability z (d i) -
    exp (-exp (-center (m i) (d i)))| < ε/3 at u
  change |exp (-exp (-center (m i) (d i))) - exp (-exp (-L))| < ε/3 at hv
  exact (abs_sub_le _ (ProbabilityBridge.probability z (d i)) _).trans_lt
    (by linarith [e.trans_lt hs, (abs_sub_le (ProbabilityBridge.probability z (d i))
      (exp (-exp (-center (m i) (d i)))) (exp (-exp (-L))))])
theorem residual_limit (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ)
    (hn : Tendsto n l atTop)
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L))
    (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) :
    Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (b i-a)) (d i))
      l (𝓝 (exp (-exp (-L)))) := by
  refine blocks_limit a (fun i => n i-a) d (fun i => b i-a) g
    ((tendsto_sub_atTop_nat a).comp hn) (shift_center a n d hn hw) ?_
  filter_upwards [ht] with i hi
  exact ⟨DrawBridge.reduced_size _ _ _ _ hi.1 hi.2.1, hi.2.2⟩
theorem lambda_limit (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ)
    (hn : Tendsto n l atTop) (hL : 0 < L)
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 L))
    (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x) :
    Tendsto (fun i => ProbabilityBridge.probability (TailWords.blocks (g i) a (b i-a)) (d i))
      l (𝓝 (exp (-L))) := by
  have hc : Tendsto (fun i => center (n i) (d i)) l (𝓝 (-log L)) := by
    simpa only [log_exp, neg_neg] using (hw.log hL.ne').neg
  simpa only [neg_neg, exp_log hL] using residual_limit a n d b g hn hc ht
theorem scaled_term (a : ℕ) (n d b : ι → ℕ) (g : ι → List ℕ)
    (hn : Tendsto n l atTop)
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L))
    (ht : ∀ᶠ i in l, a ≤ b i ∧ n i = a+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x)
    (hm : Tendsto (fun i => (n i:ℝ)^((a:ℝ)/2) * (1-(a:ℝ)/n i)^(d i)) l
      (𝓝 (exp (-L)^((a:ℝ)/2)))) :
    Tendsto (fun i => (n i:ℝ)^((a:ℝ)/2) * DrawBridge.term (n i) (g i) a (b i) (d i)) l
      (𝓝 (exp (-L)^((a:ℝ)/2) * exp (-exp (-L)))) := by
  simpa only [DrawBridge.term, mul_assoc] using
    hm.mul (residual_limit a n d b g hn hw ht)
end
end Coupon.Window42
namespace Coupon.GapUniform
open Filter Real Set OmissionLimit MaxProfile DrawBridge
open scoped Topology
noncomputable section
theorem compact_or_infinite (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Tendsto v atTop atTop ∨
    ∃ L : ℝ, 0 ≤ L ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (v ∘ f) atTop (𝓝 L) := by
  by_cases top : Tendsto v atTop atTop
  · exact Or.inl top
  right
  rw [tendsto_atTop] at top
  push Not at top
  obtain ⟨B, hB⟩ := top
  have often : ∃ᶠ i in atTop, v i ∈ Icc 0 B := by
    intro bad
    apply hB
    filter_upwards [bad] with i hi
    exact fun lt => hi ⟨hv i,lt.le⟩
  obtain ⟨L,hL,h⟩ := isCompact_Icc.tendsto_subseq' often
  exact ⟨L,hL.1,h⟩
variable {n d b : ℕ → ℕ} {g : ℕ → List ℕ}
theorem finite_error (s : ℕ) (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ i in atTop, s ≤ b i ∧ n i = s+b i+(g i).sum ∧ ∀ x ∈ g i, 3 ≤ x)
    {L : ℝ} (hl : 0 ≤ L) (hv : Tendsto (fun i => exp (-center (n i) (d i))) atTop (𝓝 L)) :
    Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2)*term (n i) (g i) s (b i) (d i)
        - q s (exp (-center (n i) (d i)))) atTop (𝓝 0) := by
  have t : Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2)*term (n i) (g i) s (b i) (d i))
      atTop (𝓝 (q s L)) := by
    rcases hl.eq_or_lt with e | pos
    · subst L
      by_cases hs : s = 0
      · subst s
        have hh : ∀ᶠ i in atTop, n i = b i+(g i).sum ∧ ∀ j ∈ g i, 3 ≤ j :=
          h.mono fun _ hi => by simpa only [zero_add] using hi.2
        simpa [q] using Ends.late_zero hn hh hv
      · rw [q_zero (Nat.pos_of_ne_zero hs)]
        exact Ends.late (Nat.pos_of_ne_zero hs) hn (h.mono fun i hi => ⟨le_rfl,hi.1,hi.2.1⟩) hv
    · have hc : Tendsto (fun i => center (n i) (d i)) atTop (𝓝 (-log L)) := by
        simpa only [log_exp, neg_neg] using (hv.log pos.ne').neg
      simpa only [q, neg_neg, exp_log pos] using
        Window42.scaled_term s n d b g hn hc h (Ends.normalized s hn hc)
  simpa only [Function.comp_def,sub_self] using t.sub (((continuous_q s).tendsto L).comp hv)
theorem uniform (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
      (∀ x ∈ g, 3 ≤ x) →
      |(n:ℝ)^((s:ℝ)/2) * term n g s b d - q s (exp (-center n d))| < ε := by
  by_contra! bad
  choose n hn d b g hb heq hg err using bad
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let v := fun i => exp (-center (n i) (d i))
  have contra {f : ℕ → ℕ} (lim : Tendsto
      (fun i => (n (f i):ℝ)^((s:ℝ)/2) * term (n (f i)) (g (f i)) s (b (f i)) (d (f i))
            - q s (v (f i))) atTop (𝓝 0)) : False := by
    obtain ⟨i,hi⟩ := (lim.abs.eventually_lt_const (by simpa using he : |(0:ℝ)| < ε)).exists
    exact (err (f i)).not_gt hi
  rcases compact_or_infinite v (fun _ => (exp_pos _).le) with top|⟨L,hL,f,hf,t⟩
  · have small := Ends.early (a:=fun _ => s) (b:=b) (g:=g) s hn'
      (Eventually.of_forall fun i => ⟨le_rfl,hb i,heq i,hg i⟩) top
    apply contra (f:=id)
    simpa only [Function.comp_def,sub_zero,id_eq] using small.sub ((q_tendsto_atTop s).comp top)
  · apply contra (f:=f)
    exact finite_error (d:=d ∘ f) (b:=b ∘ f) (g:=g ∘ f) s (hn'.comp hf.tendsto_atTop)
      (Eventually.of_forall fun i => ⟨hb (f i),heq (f i),hg (f i)⟩) hL t
theorem bounded (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d a b : ℕ) (g : List ℕ), s ≤ a →
      a ≤ b → n = a+b+g.sum → (∀ x ∈ g, 3 ≤ x) →
      (n:ℝ)^((s:ℝ)/2) * term n g a b d ≤ C := by
  by_contra! bad
  have pick (k : ℕ) := bad ((k:ℝ)+1) (by positivity) (k+1)
  choose n hn d a b g hs hb heq hg err using pick
  have hn' : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hn k)) tendsto_id
  let v := fun i => exp (-center (n i) (d i))
  rcases compact_or_infinite v (fun _ => (exp_pos _).le) with top|⟨L,hL,f,hf,t⟩
  · have small := Ends.early (a:=a) (b:=b) (g:=g) s hn'
      (Eventually.of_forall fun i => ⟨hs i,hb i,heq i,hg i⟩) top
    obtain ⟨i,hi⟩ := (small.eventually_lt_const zero_lt_one).exists
    exact (err i).not_ge (hi.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg i)))
  · have powlim := t.rpow_const (p:=(s:ℝ)/2) (Or.inr (by positivity))
    have diverges : Tendsto (fun i => (f i:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop
    obtain ⟨i,hi₁,hi₂⟩ := ((powlim.eventually_lt_const
      (lt_add_one (L ^ ((s:ℝ)/2)))).and (diverges.eventually
        (eventually_ge_atTop (L ^ ((s:ℝ)/2) + 1)))).exists
    have hi := hi₁.trans_le hi₂
    have hp : 0 < n (f i) := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le (hn (f i)))
    have hu := (Ends.term_unit (d:=d (f i)) hp (hb (f i)) (heq (f i))).2
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ (n (f i):ℝ)^((s:ℝ)/2) by positivity)
    have ha : a (f i) ≤ n (f i) := by rw [heq]; omega
    have up := hu'.trans (Ends.normalized_upper hp ha (hs (f i)))
    exact (err (f i)).not_ge (up.trans (hi.le.trans (le_add_of_nonneg_right zero_le_one)))
end
end Coupon.GapUniform
namespace Coupon.Diameter
open Filter Real OmissionLimit ProbabilityBridge
open scoped Topology Classical
noncomputable section
variable {g h : List ℕ} {m n : ℕ} {evenOnly : Bool}
theorem zero_draw (hg : 0 < g.sum) : probability g 0 = 0 := by
  have no : ¬ Words.covered (Unions.left g) (Unions.right g) (Words.seen []) := by
    intro hc
    simpa [Words.seen] using hc ⟨0,hg⟩
  simp [probability, Unions.successes, Words.successes, Words.count, Words.words, no]
theorem difference_vanishes (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    Tendsto (fun d => probability g d - probability h d) atTop (𝓝 0) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : 0 ≤ 1 - (1:ℝ)/n :=
    sub_nonneg.mpr ((div_le_one p).mpr (by exact_mod_cast hn))
  have h₂ : 1 - (1:ℝ)/n < 1 := sub_lt_self _ (by positivity)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).const_mul (n:ℝ)
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro d
  simpa [Real.norm_eq_abs,miss] using Window42.repair g h hg hh id
    (fun i hi e => False.elim (e ⟨i,hi⟩ rfl)) d
theorem discrete_peak (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : Tendsto f atTop (𝓝 0)) : ∃ d, ∀ e, f e ≤ f d := by
  by_cases pos : ∃ k, 0 < f k
  · obtain ⟨k,hk⟩ := pos
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hk))
    obtain ⟨d,_,hd⟩ := Finset.exists_max_image (Finset.range (N+k+1)) f (by simp)
    refine ⟨d,fun e => ?_⟩
    by_cases he : N ≤ e
    · exact (hN e he).le.trans (hd k (Finset.mem_range.mpr (by omega)))
    · exact hd _ (Finset.mem_range.mpr (by omega))
  · push Not at pos
    exact ⟨0,fun e => (pos e).trans_eq h0.symm⟩
theorem P_greatest (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    IsGreatest {x : ℝ | ∃ d, x = probability g d - probability h d} (P g h) := by
  obtain ⟨d,hd⟩ := discrete_peak _ (by
    rw [zero_draw (show 0 < g.sum by omega),zero_draw (show 0 < h.sum by omega),sub_zero])
    (difference_vanishes hg hh hn)
  have top : IsGreatest {x : ℝ | ∃ t, x = probability g t - probability h t}
      (probability g d - probability h d) := by
    refine ⟨⟨d,rfl⟩,?_⟩
    rintro x ⟨e,rfl⟩
    exact hd e
  rwa [P,top.csSup_eq]
theorem P_attained (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    ∃ d, P g h = probability g d - probability h d := (P_greatest hg hh hn).1
theorem R_attained (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    ∃ d e, P g h = probability g d - probability h d ∧
      P h g = probability h e - probability g e ∧
      R g h = min (probability g d - probability h d) (probability h e - probability g e) := by
  obtain ⟨d,hd⟩ := P_attained hg hh hn
  obtain ⟨e,he⟩ := P_attained hh hg hn
  exact ⟨d,e,hd,he,by rw [R,hd,he]⟩
theorem R_greatest (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    IsGreatest {x : ℝ | ∃ d e, x = min (probability g d - probability h d)
      (probability h e - probability g e)} (R g h) := by
  obtain ⟨d,e,_,_,a⟩ := R_attained hg hh hn
  refine ⟨⟨d,e,a⟩,?_⟩
  rintro x ⟨u,v,rfl⟩
  exact min_le_min ((P_greatest hg hh hn).2 ⟨u,rfl⟩)
    ((P_greatest hh hg hn).2 ⟨v,rfl⟩)
theorem finite_lists (n k : ℕ) :
    {g : List ℕ | g.length ≤ k ∧ g.sum ≤ n}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    intro g h
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
  | succ k ih =>
    have fin := ((Set.finite_Iic_nat n).prod ih).image (fun p => p.1 :: p.2)
    apply ((Set.finite_singleton ([] : List ℕ)).union fin).subset
    intro g hg
    change g.length ≤ k+1 ∧ g.sum ≤ n at hg
    cases g with
    | nil => exact Or.inl rfl
    | cons a t =>
      rw [List.length_cons,List.sum_cons] at hg
      exact Or.inr ⟨(a,t), ⟨show a ≤ n by omega,
        show t.length ≤ k ∧ t.sum ≤ n by omega⟩, rfl⟩
theorem finite_class (hm : 0 < m) :
    {g : List ℕ | admits m evenOnly n g}.Finite := by
  apply (finite_lists n n).subset
  intro g hg
  obtain ⟨sz,legal⟩ := hg
  have len : g.length ≤ n := by
    have b := length_bound g (m := m) (fun x hx => (legal x hx).1)
    exact (Nat.le_mul_of_pos_right _ hm).trans (b.trans_eq sz)
  exact ⟨len,sz.le⟩
theorem pair_peak (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n)
    (F : List ℕ → List ℕ → ℝ) :
    ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      ∀ u v, admits m evenOnly n u → admits m evenOnly n v → F u v ≤ F g h := by
  let S := {g : List ℕ | admits m evenOnly n g}
  have fin : S.Finite := finite_class hm
  have non : (S ×ˢ S).Nonempty := ⟨([n],[n]),cycle hn he,cycle hn he⟩
  obtain ⟨⟨g,h⟩,hg,best⟩ := Set.exists_max_image (S ×ˢ S)
    (fun p => F p.1 p.2) (fin.prod fin) non
  exact ⟨g,h,hg.1,hg.2,fun u v hu hv => best (u,v) ⟨hu,hv⟩⟩
theorem D_greatest (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    IsGreatest {x : ℝ | ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      x = probability g d - probability h d} (D m evenOnly n) := by
  obtain ⟨g,h,hg,hh,best⟩ := pair_peak hm hn he P
  have pos := hm.trans_le hn
  have top : IsGreatest {x : ℝ | ∃ u v d, admits m evenOnly n u ∧ admits m evenOnly n v ∧
      x = probability u d - probability v d} (P g h) := by
    obtain ⟨d,hd⟩ := P_attained hg.1 hh.1 pos
    refine ⟨⟨g,h,d,hg,hh,hd⟩,?_⟩
    rintro x ⟨u,v,t,hu,hv,rfl⟩
    exact ((P_greatest hu.1 hv.1 pos).2 ⟨t,rfl⟩).trans (best u v hu hv)
  rwa [D,top.csSup_eq]
theorem D_attained (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    ∃ g h d, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      D m evenOnly n = probability g d - probability h d := (D_greatest hm hn he).1
theorem Rmax_greatest (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    IsGreatest {x : ℝ | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      x = R g h} (Rmax m evenOnly n) := by
  obtain ⟨g,h,hg,hh,best⟩ := pair_peak hm hn he R
  have top : IsGreatest {x : ℝ | ∃ u v, admits m evenOnly n u ∧ admits m evenOnly n v ∧
      x = R u v} (R g h) := by
    refine ⟨⟨g,h,hg,hh,rfl⟩,?_⟩
    rintro x ⟨u,v,hu,hv,rfl⟩
    exact best u v hu hv
  rwa [Rmax,top.csSup_eq]
theorem Rmax_attained (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      Rmax m evenOnly n = R g h := (Rmax_greatest hm hn he).1
theorem Rmax_deadlines (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    ∃ g h d e, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      Rmax m evenOnly n = min (probability g d - probability h d)
        (probability h e - probability g e) := by
  obtain ⟨g,h,hg,hh,best⟩ := Rmax_attained hm hn he
  obtain ⟨d,e,_,_,hit⟩ := R_attained hg.1 hh.1 (hm.trans_le hn)
  exact ⟨g,h,d,e,hg,hh,best.trans hit⟩
def deadline (x : ℝ) (n : ℕ) := ⌈(log n - log x) * n / 2⌉₊
theorem deadline_bound (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, -log x ≤ center n (deadline x n) ∧
      center n (deadline x n) < -log x + 2/(n:ℝ) := by
  have tl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,tl.eventually (eventually_ge_atTop (log x))]
    with n hn hx
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have l := Nat.le_ceil ((log n-log x)*n/2)
  have u := Nat.ceil_lt_add_one (show 0 ≤ (log n-log x)*n/2 from by
    have := sub_nonneg.mpr hx
    positivity)
  unfold center deadline
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ p]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ p,add_mul,add_mul,
      div_mul_cancel₀ _ p.ne']
    linarith
theorem center_approx (x : ℝ) :
    Tendsto (fun n => center n (deadline x n)) atTop (𝓝 (-log x)) := by
  have z := (tendsto_const_nhds (x := -log x)).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    ((deadline_bound x).mono fun _ h => h.1) ((deadline_bound x).mono fun _ h => h.2.le)
theorem lambda_approx (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => exp (-center n (deadline x n))) atTop (𝓝 x) := by
  simpa only [neg_neg,exp_log hx] using (center_approx x).neg.rexp
end
end Coupon.Diameter
namespace Coupon.Diameter
open Filter Real ProbabilityBridge OmissionLimit
open MaxProfile (q q_pos q_nonneg q_max continuous_q)
open scoped Topology
noncomputable section
variable {m n : ℕ} {evenOnly : Bool}
def shortest (m n d b : ℕ) : List ℕ → ℝ
  | [] => 0
  | a::xs => (if a=m then DrawBridge.factor a b * DrawBridge.term n xs a b d else 0) +
      shortest m n d (a+b) xs
theorem omitted_bound (hm : 3 ≤ m) {C : ℝ} (hc : 0 < C) (d b : ℕ) (xs : List ℕ)
    (hx : ∀ i ∈ xs, m ≤ i) (hb : ∀ i ∈ xs, i ≤ b) (hn : n = b + xs.sum)
    (h : ∀ (a c : ℕ) (g : List ℕ), m+1 ≤ a → a ≤ c → n = a+c+g.sum →
      (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((↑(m+1):ℝ)/2) * DrawBridge.term n g a c d ≤ C) :
    |(n:ℝ)^((↑(m+1):ℝ)/2) * (DrawBridge.comparison n [] d b xs - shortest m n d b xs)| ≤
      xs.length * (2*C) := by
  induction xs generalizing b with
  | nil => simp [DrawBridge.comparison, shortest]
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    have ht : ∀ i ∈ xs, m ≤ i := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    have hi := ih (a+b) ht (fun i hi => (hb i (List.mem_cons_of_mem _ hi)).trans
      (Nat.le_add_left _ _)) (by omega)
    rw [DrawBridge.comparison, List.nil_append, shortest, add_sub_add_comm, mul_add,
      List.length_cons, Nat.cast_add xs.length 1, Nat.cast_one, add_mul, one_mul,
      add_comm ((xs.length : ℝ) * _)]
    refine (abs_add_le _ _).trans (add_le_add ?_ hi)
    by_cases e : a=m
    · rw [ite_eq_left e, sub_self, mul_zero, abs_zero]
      positivity
    have ha := hx a List.mem_cons_self
    have hab := hb a List.mem_cons_self
    have ne : n = a+b+xs.sum := by omega
    have val := h a b xs (by omega) hab ne fun i hi => hm.trans (ht i hi)
    have factor : |DrawBridge.factor a b| ≤ 2 := by
      rw [DrawBridge.factor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      split <;> norm_num
    rw [ite_eq_right e, sub_zero, mul_left_comm _ (DrawBridge.factor _ _), abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (DrawBridge.term_nonneg xs a b n d
        (by omega) hab ne))]
    exact mul_le_mul factor val
      (mul_nonneg (by positivity) (DrawBridge.term_nonneg xs a b n d (by omega) hab ne))
      (by norm_num)
theorem longer_rate (hm : 3 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ),
      g.sum = n → (∀ x ∈ g, m ≤ x) →
      ∃ b xs, g.Perm (b::xs) ∧ (∀ i ∈ xs, i ≤ b) ∧
        |(n:ℝ)^((m:ℝ)/2-1) *
          (probability g d - probability [n] d - shortest m n d b xs)| ≤
          K / (n:ℝ)^((1:ℝ)/2) := by
  obtain ⟨C,hc,N,h⟩ := GapUniform.bounded (m+1)
  refine ⟨2*C, by positivity, N+1, ?_⟩
  intro n hn d g hg hp
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨b,xs,e,hb,eq⟩ := from_carrier d g (by omega) hg
    (fun i hi => lt_of_lt_of_le (by omega : 0 < m) (hp i hi))
  have hx : ∀ i ∈ xs, m ≤ i := fun i hi => hp i (e.mem_iff.mpr (List.mem_cons_of_mem _ hi))
  have hsum : n = b + xs.sum := by rw [← List.sum_cons, ← e.sum_eq, hg]
  have hlen : xs.length ≤ n := by
    have h1 := length_bound (m := 1) xs fun i hi => (show 1 ≤ m by omega).trans (hx i hi)
    rw [Nat.mul_one] at h1
    omega
  refine ⟨b,xs,e,hb,?_⟩
  have z := omitted_bound hm hc d b xs hx hb hsum (h n (by omega) d)
  rw [eq, le_div_iff₀ (Real.rpow_pos_of_pos p _), mul_comm]
  apply le_of_mul_le_mul_left _ p
  rw [← mul_assoc, ← abs_of_pos (mul_pos p (Real.rpow_pos_of_pos p ((1:ℝ)/2))),
    ← abs_mul, ← mul_assoc]
  have v : (n:ℝ) * (n:ℝ)^((1:ℝ)/2) * (n:ℝ)^((m:ℝ)/2-1) =
      (n:ℝ)^((↑(m+1):ℝ)/2) := by
    rw [mul_assoc, ← Real.rpow_add p, mul_comm, ← Real.rpow_add_one p.ne']
    congr 1
    push_cast
    ring
  rw [v]
  exact z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity))
theorem uniform_profile (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g : List ℕ), g.sum = n → (∀ x ∈ g, m ≤ x) →
      |(n:ℝ)^((m:ℝ)/2-1) * (probability g d - probability [n] d) -
        (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m (exp (-center n d))| < ε :=
  profile GapUniform.uniform GapUniform.bounded hm he
theorem pair_upper {g h : List ℕ} {v P Q : ℝ} {ε : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hg : admits m evenOnly n g) (hh : admits m evenOnly n h)
    (hv : 0 ≤ v)
    (u : |P - (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m v| < ε)
    (w : |Q - (-1:ℝ)^m * ((h.count m : ℝ)/n) * q m v| < ε) :
    P - Q < q m (m/2) / m + 2*ε := by
  have g1 := count_fraction hm hn hg.1 (fun i hi => (hg.2 i hi).1)
  have h1 := count_fraction hm hn hh.1 (fun i hi => (hh.2 i hi).1)
  have count : |(g.count m:ℝ)/n - (h.count m:ℝ)/n| ≤ 1 / (m:ℝ) :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans g1,
      (sub_le_self _ (by positivity)).trans h1⟩
  have diff : (-1:ℝ)^m * ((g.count m : ℝ)/n) * q m v -
      (-1:ℝ)^m * ((h.count m : ℝ)/n) * q m v ≤ q m (m/2) / m := by
    rw [← sub_mul, ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (q_nonneg _ hv), div_eq_mul_one_div (q m (m/2)), mul_comm (q m (m/2))]
    exact mul_le_mul count (q_max m hv) (q_nonneg _ hv) (by positivity)
  linarith only [diff, (abs_lt.mp u).2, (abs_lt.mp w).1]
theorem upper (hm : 3 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (evenOnly = true → Even n) →
      (n:ℝ)^((m:ℝ)/2-1) * D m evenOnly n < q m (m/2) / m + 2*ε := by
  obtain ⟨N,hN⟩ := uniform_profile hm he
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop m] with n hn hn'
  intro hp
  obtain ⟨g,h,d,hg,hh,eq⟩ := D_attained (by omega : 0 < m) hn' hp
  have u := hN n hn d g hg.1 (fun i hi => (hg.2 i hi).1)
  have w := hN n hn d h hh.1 (fun i hi => (hh.2 i hi).1)
  have z := pair_upper (by omega) (by omega) hg hh (exp_pos _).le u w
  rw [← mul_sub, sub_sub_sub_cancel_right, ← eq] at z
  exact z
theorem pair_lower {g h : List ℕ} (hm : 0 < m) (hn : m ≤ n)
    (he : evenOnly = true → Even n) (hg : admits m evenOnly n g)
    (hh : admits m evenOnly n h) (d : ℕ) : |probability g d - probability h d| ≤ D m evenOnly n := by
  have hd := (D_greatest hm hn he).2
  apply abs_le.mpr
  constructor
  · rw [neg_le, neg_sub]
    exact hd ⟨h,g,d,hh,hg,rfl⟩
  exact hd ⟨g,h,d,hg,hh,rfl⟩
def witness (m n : ℕ) : ℝ :=
  (n:ℝ)^((m:ℝ)/2-1) * |probability (pack m n) (deadline (m/2) n) -
    probability [n] (deadline (m/2) n)|
theorem witness_limit (hm : 3 ≤ m) :
    Tendsto (witness m) atTop (𝓝 (q m (m/2) / m)) := by
  have pm : 0 < m := by omega
  let v := fun n => exp (-center n (deadline (m/2) n))
  let main := fun n : ℕ => ((pack m n).count m : ℝ) / n * q m (v n)
  have hl : Tendsto main atTop (𝓝 (q m (m/2) / m)) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact (pack_limit pm).mul (((continuous_q m).tendsto _).comp (lambda_approx (m/2) (by positivity)))
  have err : Tendsto (fun n => witness m n - main n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,hN⟩ := uniform_profile hm he
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop m] with n hn hn'
    have hg := pack_admits (evenOnly := false) pm hn' (by simp) (by simp)
    have hc := hN n hn (deadline (m/2) n) (pack m n) hg.1 (fun i hi => (hg.2 i hi).1)
    have h := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hc
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (show (0:ℝ) ≤ ((pack m n).count m:ℝ)/n by positivity),
      abs_of_nonneg (q_nonneg _ (exp_pos _).le)] at h
    rw [Real.dist_eq, sub_zero]
    exact h
  have hs := err.add hl
  rw [zero_add] at hs
  simpa only [sub_add_cancel] using hs
variable {ι : Type*} {l : Filter ι} {order : ι → ℕ}
theorem diameter_limit (hm : 3 ≤ m) (hp : evenOnly = true → Even m)
    (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) :
    Tendsto (fun i => (order i:ℝ)^((m:ℝ)/2-1) * D m evenOnly (order i))
      l (𝓝 (q m (m/2) / m)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [he, hn.eventually (eventually_ge_atTop m),
      hn.eventually ((witness_limit hm).eventually_const_lt hx)] with i h h' hw
    exact hw.trans_le (mul_le_mul_of_nonneg_left
      (pair_lower (by omega) h' h (pack_admits (by omega) h' h hp) (cycle h' h)
        (deadline (m/2) (order i))) (by positivity))
  intro x hx
  have ht := upper (evenOnly := evenOnly) hm
    (show 0 < (x - q m (m/2)/m)/2 by linarith)
  filter_upwards [he, hn.eventually ht] with i h hi
  exact (hi h).trans_le (by linarith)
theorem diameter_constant_pos (hm : 0 < m) : 0 < q m (m/2) / m :=
  div_pos (q_pos m (by positivity)) (by positivity)
theorem diameter_equivalent (hm : 3 ≤ m) (hp : evenOnly = true → Even m)
    (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) :
    Tendsto (fun i => D m evenOnly (order i) /
      (q m (m/2) / m * (order i:ℝ)^(1-(m:ℝ)/2))) l (𝓝 1) := by
  have ht := (diameter_limit hm hp hn he).div_const (q m (m/2) / m)
  rw [div_self (diameter_constant_pos (by omega : 0 < m)).ne'] at ht
  apply ht.congr'
  filter_upwards with i
  rw [show (1:ℝ)-(m:ℝ)/2 = -((m:ℝ)/2-1) by ring,
    Real.rpow_neg (Nat.cast_nonneg _), div_mul_eq_div_div, div_inv_eq_mul]
  ring
theorem consecutive (hm : 3 ≤ m) :
    Tendsto (fun n : ℕ => D m false n / (q m (m/2) / m * (n:ℝ)^(1-(m:ℝ)/2)))
      atTop (𝓝 1) :=
  diameter_equivalent (evenOnly := false) (order := id) hm (by simp) tendsto_id (by simp)
theorem even_cycles (hm : 4 ≤ m) (hp : Even m) :
    Tendsto (fun k : ℕ => D m true (2*k) / (q m (m/2) / m * ((↑(2*k):ℝ))^(1-(m:ℝ)/2)))
      atTop (𝓝 1) := by
  exact diameter_equivalent (evenOnly := true) (order := fun k => 2*k)
    (by omega : 3 ≤ m) (fun _ => hp)
    (tendsto_atTop_mono (fun k => (show k ≤ 2*k by omega)) tendsto_id)
    (Eventually.of_forall fun k _ => ⟨k,by omega⟩)
theorem ratio_limit (hm : 3 ≤ m) (hp : evenOnly = true → Even m)
    (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i))
    (b : ℕ) {L : ℝ}
    (hR : Tendsto (fun i => (order i:ℝ)^((b:ℝ)/2-1) * Rmax m evenOnly (order i)) l (𝓝 L)) :
    Tendsto (fun i => (order i:ℝ)^(((b:ℝ)-m)/2) *
      (Rmax m evenOnly (order i) / D m evenOnly (order i))) l (𝓝 (L / (q m (m/2) / m))) := by
  have h := hR.div (diameter_limit hm hp hn he) (diameter_constant_pos (by omega)).ne'
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have p : (0:ℝ) < order i := by exact_mod_cast hi
  rw [Pi.div_apply, mul_div_mul_comm, ← Real.rpow_sub p, show (b:ℝ)/2-1-((m:ℝ)/2-1) = (b-m)/2 by ring]
end
end Coupon.Diameter
