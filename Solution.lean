module
public import ProofLibrary
@[expose] public section
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
noncomputable section
theorem geometric {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) (q : ℕ) :
    (∑ i ∈ Finset.range q, 2 * e^(i+1)) ≤ 2/3 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [sum_range_succ']
    have h : (∑ i ∈ Finset.range q, 2 * e^(i+1+1)) =
        e * (∑ i ∈ Finset.range q, 2 * e^(i+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ e (i+1)]
      ring
    rw [h,pow_one]
    linarith [mul_le_mul_of_nonneg_left ih hp]
theorem decay (n e : ℝ) (K : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (h : ∀ i, i < q → 0 < K i ∧ K (i+1)/K i ≤ e/n)
    (i : ℕ) (hi : i ≤ q) : n^i*K i ≤ e^i*K 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,l⟩ := h i hi
    have a := (div_le_div_iff₀ p hn).mp l
    calc
      _ = n^i * (K (i+1)*n) := by ring
      _ ≤ n^i * (e*K i) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = e * (n^i*K i) := by ring
      _ ≤ e * (e^i*K 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hp
      _ = _ := by ring
theorem leading (n e : ℝ) (K b : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (he : e ≤ 1/4) (hk : ∀ i, i ≤ q → 0 < K i)
    (h : ∀ i, i < q → K (i+1)/K i ≤ e/n) (h₀ : 1 ≤ b 0)
    (hb : ∀ i, 0 < i → i ≤ q → |b i| ≤ 2*n^i) :
    0 < ∑ i ∈ Finset.range (q+1), b i * K i := by
  have hK := hk 0 (by omega)
  have est : (∑ i ∈ Finset.range q, -(b (i+1)*K (i+1))) ≤ (2/3)*K 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (geometric hp he q) hK.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have l := Finset.mem_range.mp hi
    have d := decay n e K q hn hp (fun j p => ⟨hk j p.le,h j p⟩) (i+1) l
    rw [← neg_mul, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((neg_le_abs _).trans (hb (i+1) (by omega) l)) (hk (i+1) l).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left d (by norm_num)
  rw [Finset.sum_neg_distrib] at est
  rw [sum_range_succ']
  linarith [mul_le_mul_of_nonneg_right h₀ hK.le]
def sequence (g : List ℕ) (m k d i : ℕ) :=
  kernel g (k+2*i) (m-2*(k+2*i)) d
theorem sign :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m k d : ℕ) (b : ℕ → ℝ),
      n = m+g.sum → 2*k ≤ m → start n 20 ≤ d → 1 ≤ b 0 →
      (∀ i : ℕ, 0 < i → i ≤ (m-2*k)/4 → |b i| ≤ 2*(n:ℝ)^i) →
      0 < ∑ i ∈ Finset.range ((m-2*k)/4+1), b i * sequence g m k d i := by
  filter_upwards [ratio 20, TailWindow.numeric 20] with n hn ho
  intro g m k d b e hk hd h₀ hb
  have np := ho.2.1
  have nd : n ≤ d := by
    by_contra! h
    have lo := (ho.2.2 n (by omega) le_rfl).1
    unfold rate at lo
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have small : 4*exp (3-20) ≤ 1/4 := by
    rw [show (3:ℝ)-20 = -17 by norm_num,exp_neg,← div_eq_mul_inv]
    rw [div_le_iff₀ (exp_pos 17)]
    linarith [add_one_le_exp 17]
  refine leading n _ _ _ _ (by positivity) (by positivity) small ?_ ?_ h₀ hb
  · intro i hi
    exact kernel_pos g m (k+2*i) d (by omega) (by omega) (by omega)
  · intro i hi
    unfold sequence
    rw [show k+2*(i+1)=k+2*i+2 by omega]
    exact (hn g m (k+2*i) d e (by omega) hd).2.2
end
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
noncomputable section
def choices (g : List ℕ) (j : ℕ) :=
  (pairs g).countP (fun p => decide (p.2 = j))
theorem nil (j : ℕ) : choices [] j = if j=0 then 1 else 0 := by
  simp [choices,pairs,eq_comm]
theorem cons (g : List ℕ) (r j : ℕ) :
    choices (r::g) j = choices g j + if r ≤ j then choices g (j-r) else 0 := by
  unfold choices
  rw [pairs,List.countP_append,List.countP_map,List.countP_map]
  by_cases h : r ≤ j
  · rw [ite_eq_left h]
    congr 1
    apply List.countP_congr
    intro p _
    change decide (r+p.2 = j) = true ↔ decide (p.2 = j-r) = true
    simp [show r+p.2=j ↔ p.2=j-r by omega]
  · rw [ite_eq_right h]
    congr 1
    apply List.countP_eq_zero.mpr
    intro p _
    change ¬ decide (r+p.2 = j) = true
    simp [show r+p.2 ≠ j by omega]
theorem max_count (k s j : ℕ) (g : List ℕ)
    (hg : ∀ r ∈ g, k ≤ r) (hj : j < (s+1)*k) :
    choices g j ≤ (g.length+1)^s := by
  induction g generalizing s j with
  | nil =>
    simp only [List.length_nil,zero_add,one_pow,nil]
    split <;> omega
  | cons r g ih =>
    have hr := hg r (by simp)
    have ht : ∀ t ∈ g, k ≤ t := fun t h => hg t (by simp [h])
    rw [cons,List.length_cons]
    have a := ih s j ht hj
    split
    next h =>
      cases s with
      | zero => simp only [zero_add,one_mul] at hj; omega
      | succ s =>
        rw [Nat.succ_mul] at hj
        have b := ih s (j-r) ht (by omega)
        apply (Nat.add_le_add a b).trans
        rw [pow_succ, pow_succ, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s)
    next =>
      rw [add_zero]
      exact a.trans (Nat.pow_le_pow_left (by omega) s)
theorem empty (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) : choices g 0 = 1 := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem below (g : List ℕ) (k j : ℕ) (hg : ∀ i ∈ g, k ≤ i)
    (p : 0 < j) (l : j < k) : choices g j = 0 := by
  induction g with
  | nil => rw [nil, ite_eq_right (by omega)]
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem first (g : List ℕ) (k : ℕ) (hk : 0 < k) (hg : ∀ i ∈ g, k ≤ i) :
    choices g k = g.count k := by
  induction g with
  | nil => simp [nil, hk.ne']
  | cons r g ih =>
    have h := hg r (by simp)
    have ht : ∀ i ∈ g, k ≤ i := fun i hi => hg i (by simp [hi])
    rw [cons,ih ht,List.count_cons]
    by_cases e : r=k
    · subst r
      simp [empty g (fun i hi => hk.trans_le (ht i hi))]
    · simp [show ¬ r ≤ k by omega,e]
theorem coarse (g : List ℕ) (k : ℕ) (hk : 4 ≤ k) (hg : ∀ i ∈ g, k ≤ i) :
    4*g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons r g ih =>
    have h := hg r (by simp)
    have t := ih fun i hi => hg i (by simp [hi])
    rw [List.sum_cons,List.length_cons]
    omega
theorem bound (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    choices g (k+2*i) ≤ n^i := by
  have h := coarse g k hk hg
  apply (max_count k i _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.add_mul i 1 k,one_mul]
  have := Nat.mul_le_mul_left i hk
  omega
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
theorem diff_bound (l r : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hl : ∀ a ∈ l, k ≤ a) (hr : ∀ a ∈ r, k ≤ a)
    (ul : l.sum ≤ n) (ur : r.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    |diff l r (k+2*i)| ≤ 2*(n:ℝ)^i := by
  have a : (choices l (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound l k n i hk hl ul hn hi
  have b : (choices r (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound r k n i hk hr ur hn hi
  unfold diff
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (choices r (k+2*i)), Nat.cast_nonneg (α:=ℝ) (choices l (k+2*i))]
theorem dominant :
    ∀ᶠ n : ℕ in atTop, ∀ (g l r : List ℕ) (k d : ℕ),
      n = l.sum+g.sum → r.sum = l.sum → 4 ≤ k → 2*k ≤ l.sum →
      (∀ a ∈ l, k ≤ a) → (∀ a ∈ r, k ≤ a) → r.count k < l.count k →
      TailWindow.start n 20 ≤ d →
      0 < ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * TailSign.sequence g l.sum k d i := by
  filter_upwards [TailSign.sign] with n h
  intro g l r k d e eq hk hk' hl hr hc hd
  apply h g l.sum k d (fun i => diff l r (k+2*i)) e hk' hd
  · simp only [mul_zero,add_zero,diff,first l k (by omega) hl, first r k (by omega) hr]
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+r.count k ≤ l.count k by omega)
  · intro i hi _
    exact diff_bound _ _ _ _ _ hk hl hr (by omega) (by omega) (by omega) hi
theorem sharp (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) :
    choices g (k+2*i) ≤ n^(1+2*i/k) := by
  have h := coarse g k hk hg
  apply (max_count k (1+2*i/k) _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  have a := Nat.mod_lt (2*i) (show 0 < k by omega)
  have b := Nat.mod_add_div (2*i) k
  rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm (2*i/k)]
  omega
theorem sum_small {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) :
    2 * (∑' i : ℕ, e^(i+1)) < 1 := by
  have h := hasSum_geometric_of_lt_one hp (by linarith : e < 1)
  simp only [pow_succ]
  rw [(h.mul_right e).tsum_eq, inv_mul_eq_div,← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < 1-e)]
  linarith
end
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
noncomputable section
theorem member (g : List ℕ) (p : ℕ × ℕ) (h : p ∈ pairs g) :
    p.1+p.2 = g.sum := by
  induction g generalizing p with
  | nil => simp [pairs] at h; simp [h]
  | cons r g ih =>
    rw [pairs, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h|h <;>
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h <;>
      have := ih _ hp <;> simp only at this ⊢ <;> omega
theorem flipped (g : List ℕ) :
    ((pairs g).map Prod.swap).Perm (pairs g) := by
  induction g with
  | nil => exact List.Perm.refl _
  | cons r g ih =>
    rw [pairs, List.map_append, List.map_map, List.map_map]
    apply List.Perm.trans _ List.perm_append_comm
    apply List.Perm.append
    · have a := ih.map (fun p : ℕ × ℕ => (p.1,r+p.2))
      rw [List.map_map] at a
      exact a
    · have a := ih.map (fun p : ℕ × ℕ => (r+p.1,p.2))
      rw [List.map_map] at a
      exact a
theorem mirror (g : List ℕ) (j : ℕ) (h : j ≤ g.sum) :
    choices g (g.sum-j) = choices g j := by
  unfold choices
  rw [← (flipped g).countP_eq (p:=fun p => decide (p.2 = j)), List.countP_map]
  apply List.countP_congr
  intro p hp
  have := member g p hp
  change decide (p.2=g.sum-j) = true ↔ decide (p.1=j) = true
  simp only [decide_eq_true_eq]
  omega
theorem parity (g : List ℕ) (hg : ∀ r ∈ g, r%2=0) (j : ℕ) (hj : j%2 ≠ 0) :
    choices g j = 0 := by
  induction g generalizing j with
  | nil => rw [nil,ite_eq_right (by omega)]
  | cons r g ih =>
    have e := hg r (by simp)
    have h : ∀ a ∈ g, a%2=0 := fun a ha => hg a (by simp [ha])
    rw [TailSubsets.cons, ih h j hj]
    split
    · rw [ih h (j-r) (by omega),zero_add]
    · rfl
theorem group (u v : ℂ) (m : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1+p.2 = m) :
    termSum (fun p => u^p.1*v^p.2) l =
      ∑ j ∈ Finset.range (m+1), (l.countP fun p => decide (p.2=j) : ℂ)*(u^(m-j)*v^j) := by
  induction l with
  | nil => simp [termSum]
  | cons p l ih =>
    have e := h p (by simp)
    rw [termSum, ih (fun q hq => h q (by simp [hq]))]
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simp only [Nat.cast_ite, Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
    rw [ite_eq_left (by simp;omega),show m-p.2=p.1 by omega,add_comm]
theorem product (g : List ℕ) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y g =
      ∑ j ∈ Finset.range (g.sum+1), (choices g j:ℂ)*(u^(g.sum-j)*v^j) := by
  rw [Coupon.expand y u v a b g]
  exact group u v _ _ (member g)
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) :=
  (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
theorem pack (F : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), F j = ∑ j ∈ Finset.range (m+1), fold m F j := by
  unfold fold
  rw [Finset.sum_add_distrib,← Finset.sum_range_reflect (fun j => if 2*j<m then F (m-j) else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m+1-1=m by omega, Nat.sub_sub_self (by omega : i ≤ m)]
  split_ifs <;> first | omega | simp
theorem roots (y : ℝ) : ∃ u v : ℂ, u+v=y ∧ u*v= -(y:ℂ) := by
  let D := y^2+4*y
  have ex : ∃ z : ℂ, z^2 = D := by
    by_cases h : 0 ≤ D
    · refine ⟨(Real.sqrt D:ℂ),?_⟩
      exact_mod_cast Real.sq_sqrt h
    · refine ⟨Complex.I*(Real.sqrt (-D):ℂ),?_⟩
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow, Real.sq_sqrt (by linarith),Complex.ofReal_neg]
      ring
  obtain ⟨z,hz⟩ := ex
  refine ⟨((y:ℂ)+z)/2,((y:ℂ)-z)/2,by ring,?_⟩
  unfold D at hz
  push_cast at hz
  linear_combination -hz/4
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) :=
  (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
theorem signed (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) i := by
  rw [product _ _ _ _ a b,product _ _ _ _ a b,e, ← Finset.sum_sub_distrib,← pack]
  simp [part,diff,sub_mul]
theorem even_term (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) (i : ℕ) (p : i%2=0) (hi : 2*i ≤ l.sum) :
    fold l.sum (part l r u v) i = (diff l r i:ℂ)*y^i*
      (if l.sum-2*i = 0 then 1 else Coupon.cycle y (l.sum-2*i)) := by
  have f : diff l r (l.sum-i) = diff l r i := by
    unfold diff
    rw [mirror l i (by omega),← e,mirror r i (by omega)]
  unfold fold part
  rw [ite_eq_left hi,f,Nat.sub_sub_self (by omega : i ≤ l.sum)]
  by_cases z : 2*i = l.sum
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),show l.sum-i=i by omega]
    have q := Coupon.midpoint y u v b (i/2)
    rw [show i/2+i/2=i by omega] at q
    rw [q,add_zero,mul_one]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),← mul_add]
    have q := Coupon.paired y u v a b (i/2) (l.sum-2*i)
    rw [show i/2+i/2=i by omega, show l.sum-2*i+i=l.sum-i by omega,mul_comm (v^i)] at q
    rw [q,mul_assoc]
theorem vanish (l r : List ℕ) (k j : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0)
    (h : j < k ∨ j%2 ≠ 0) (hj : 2*j ≤ l.sum) (u v : ℂ) :
    fold l.sum (part l r u v) j = 0 := by
  have z : diff l r j = 0 := by
    unfold diff
    rcases h with h|h
    · by_cases p : 0 < j
      · rw [below l k j hl p h, below r k j hr p h]; simp
      · rw [show j=0 by omega, TailSubsets.empty l (fun i hi => hk.trans_le (hl i hi)),
          TailSubsets.empty r (fun i hi => hk.trans_le (hr i hi))]
        simp
    · rw [parity l el j h, parity r er j h]
      simp
  have z' : diff l r (l.sum-j) = 0 := by
    unfold diff
    rw [mirror l j (by omega),← e, mirror r j (by omega)]
    exact z
  simp [fold, part, z, z']
theorem restrict (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (u v : ℂ) :
    ∑ j ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) j =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), fold l.sum (part l r u v) (k+2*i) := by
  let s := Finset.range ((l.sum-2*k)/4+1)
  let f := fun i => k+2*i
  have inj : Set.InjOn f ↑s := by intro i _ j _ h; unfold f at h; omega
  have sub : s.image f ⊆ Finset.range (l.sum+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have := Finset.mem_range.mp hi
    unfold f
    omega
  rw [← Finset.sum_image (f := fold l.sum (part l r u v)) inj]
  symm
  apply Finset.sum_subset sub
  intro j _ hj
  by_cases h : 2*j ≤ l.sum
  · apply vanish l r k j e hk hl hr el er _ h
    by_contra! hn
    apply hj
    exact Finset.mem_image.mpr ⟨(j-k)/2,Finset.mem_range.mpr (by omega),by unfold f;omega⟩
  · simp [fold,h,show ¬2*j<l.sum by omega]
theorem coe_cycle (y : ℝ) (r : ℕ) : ((Coupon.cycle y r:ℝ):ℂ) = Coupon.cycle (y:ℂ) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [Coupon.cycle]
    | 1 => rfl
    | r+2 =>
      rw [Coupon.cycle,Coupon.cycle,Complex.ofReal_mul,Complex.ofReal_add,ih r (by omega),
        ih (r+1) (by omega)]
theorem coe_product (y : ℝ) (g : List ℕ) :
    ((Coupon.coverProduct y g:ℝ):ℂ) = Coupon.coverProduct (y:ℂ) g := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih =>
    rw [Coupon.coverProduct,Coupon.coverProduct,Complex.ofReal_mul,coe_cycle,ih]
theorem real_difference (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (y : ℝ) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * y^(k+2*i) *
          (if l.sum-2*(k+2*i) = 0 then 1 else Coupon.cycle y (l.sum-2*(k+2*i))) := by
  obtain ⟨u,v,a,b⟩ := roots y
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,coe_product,coe_product,signed l r e _ _ _ a b,
    restrict l r k e hk ek sk hl hr el er u v,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [even_term l r e _ _ _ a b _ (by omega) (by omega)]
  split <;> simp [coe_cycle]
end
end Coupon.TailPair
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
noncomputable section
theorem append (y : ℝ) (g a : List ℕ) :
    Coupon.coverProduct y (g++a) = Coupon.coverProduct y g * Coupon.coverProduct y a := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih => rw [List.cons_append,Coupon.coverProduct,ih,Coupon.coverProduct,mul_assoc]
theorem perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) :
    Coupon.coverProduct y g = Coupon.coverProduct y h := by
  rw [← TailWords.same_product,← TailWords.same_product]
  exact (e.map (LogSwitch.cycle y)).prod_eq
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) :=
  ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
    diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
theorem series (g l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k)
    (t : ℝ) :
    egf (sum g l r k) t (value g l r t) := by
  let M := Finset.range ((l.sum-2*k)/4+1)
  let a := fun i => diff l r (k+2*i)
  let j := fun i => k+2*i
  let z := fun i => l.sum-2*j i
  have h (i : ℕ) : HasSum
      (fun d => a i * TailSign.sequence g l.sum k d i * t^d / d.factorial)
      (a i * Bfun g (j i) (z i) t) := by
    have ht := TailKernel.series g (j i) (z i) t
    unfold egf at ht
    apply (ht.mul_left (a i)).congr_fun
    intro d
    simp only [TailSign.sequence,← coefficient,j,z]
    ring
  have hs := hasSum_sum (s:=M) (fun i _ => h i)
  have ev : value g l r t =
      ∑ i ∈ M, a i * Bfun g (j i) (z i) t := by
    dsimp only [value]
    rw [real_difference l r k e hk ek sk (fun i p => (hl i p).1) (fun i p => (hr i p).1)
      (fun i p => (hl i p).2) (fun i p => (hr i p).2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a,j,z,Bfun]
    ring
  rw [ev]
  apply hs.congr_fun
  intro d
  simp only [sum,Finset.sum_mul,Finset.sum_div,M,a]
theorem unique {U V : ℕ → ℝ} {f : ℝ → ℝ}
    (a : ∀ t, egf U t (f t)) (b : ∀ t, egf V t (f t)) (d : ℕ) : U d = V d := by
  have h (W : ℕ → ℝ) (e : ∀ t, egf W t (f t)) :
      iteratedDeriv d f 0 / d.factorial = W d/d.factorial := by
    exact SeriesCoefficient.taylor (a := fun j => W j/j.factorial) (f := f)
      (fun t => by simpa only [egf,div_mul_eq_mul_div] using e t) d
  exact (div_left_inj₀ (by positivity : (d.factorial:ℝ) ≠ 0)).mp ((h U a).symm.trans (h V b))
theorem actual (A B g l r : List ℕ) (k d : ℕ) (e : r.sum = l.sum)
    (ha : admissible A) (hb : admissible B)
    (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k) :
    (successes A d:ℝ) - successes B d = sum g l r k d := by
  refine unique (U := fun d => (successes A d : ℝ) - successes B d)
    (f := value g l r) ?_ (series g l r k e hk ek sk hl hr) d
  intro t
  have a := TailWords.series A (Unions.positive A ha) t
  have b := TailWords.series B (Unions.positive B hb) t
  rw [perm _ pa, append] at a
  rw [perm _ pb, append] at b
  unfold egf at *
  simpa only [value,mul_sub,sub_mul,sub_div] using a.sub b
end
end Coupon.TailDifference
namespace Coupon.Subset42
open Finset TailSubsets TailDifference TailKernel TailWords ProbabilityBridge Real
noncomputable section
def V (l : List ℕ) (z : ℝ) := (l.map (fun a => 1 + z^a)).prod
theorem V_cons (l : List ℕ) (a : ℕ) (z : ℝ) :
    V (a::l) z = (1 + z^a) * V l z := by simp [V]
theorem V_pairs (l : List ℕ) (z : ℝ) :
    (V l z : ℂ) = termSum (fun p => (1:ℂ)^p.1*(z:ℂ)^p.2) (pairs l) := by
  induction l with
  | nil => simp [V,pairs,termSum]
  | cons a l ih =>
    rw [V_cons,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
      ih,pairs,sum_append]
    rw [term_map _ _ 1 (by intro p; cases p; simp)]
    rw [term_map _ _ ((z:ℂ)^a) (by intro p; cases p; simp [pow_add])]
    ring
theorem V_choices (l : List ℕ) (z : ℝ) :
    V l z = ∑ j ∈ range (l.sum+1), (choices l j:ℝ) * z^j := by
  apply Complex.ofReal_injective
  rw [V_pairs,TailPair.group _ _ _ _ (TailPair.member l)]
  simp [choices]
theorem V_exp (l : List ℕ) (s : ℕ) (hl : good l s)
    (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    V l z ≤ exp ((l.length:ℝ) * z^s) := by
  induction l with
  | nil => simp [V]
  | cons a l ih =>
    have h := ih fun i hi => hl i (by simp [hi])
    have le := pow_le_pow_of_le_one hz hu (hl a (by simp)).1
    rw [V_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul (l.length:ℝ), one_mul, exp_add, mul_comm]
    exact mul_le_mul h (by linarith [Real.add_one_le_exp (z^s)]) (by positivity) (by positivity)
theorem budget (l : List ℕ) (s : ℕ) (hl : good l s) :
    s * l.count s ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih fun i hi => hl i (by simp [hi])
    by_cases e : a=s
    · subst a
      simp only [List.count_cons_self, List.sum_cons, Nat.mul_succ]
      omega
    · rw [List.count_cons_of_ne e,List.sum_cons]
      omega
theorem V_marked (l : List ℕ) (s : ℕ) (hs : s%2=0) (hl : good l s)
    (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    V l z - 1 - (l.count s:ℝ) * z^s ≤
      (((l.sum:ℝ) - s * (l.count s:ℝ)) * z^(s+2) + (l.count s:ℝ)^2 * z^(2*s)) *
      exp ((l.length:ℝ)*z^s) := by
  induction l with
  | nil => simp [V]
  | cons a l ih =>
    have ht : good l s := fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    have old := ih ht
    let E := exp ((l.length:ℝ) * z^s)
    let C := ((l.sum:ℝ) - s * (l.count s:ℝ)) * z^(s+2) + (l.count s:ℝ)^2 * z^(2*s)
    have e₁ : 1 ≤ E := Real.one_le_exp (by positivity)
    have c₀ : 0 ≤ C := by
      have b : 0 ≤ (l.sum:ℝ) - s * (l.count s:ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast budget l s ht)
      unfold C
      positivity
    have e₂ : 1 ≤ exp (z^s) := Real.one_le_exp (by positivity)
    rw [V_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      add_mul (l.length:ℝ),one_mul,exp_add]
    by_cases e : a=s
    · subst a
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one]
      have t := mul_le_mul_of_nonneg_left old (by positivity : 0 ≤ 1 + z^s)
      have u := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (z^s)] : 1 + z^s ≤ exp (z^s))
        (mul_nonneg c₀ (zero_le_one.trans e₁))
      have v := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le e₁ e₂)
        (by positivity : 0 ≤ (2 * (l.count s:ℝ) + 1) * z^(2*s))
      have w : (l.count s:ℝ) * z^(2*s) ≤ (2 * (l.count s:ℝ) + 1) * z^(2*s) :=
        mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α:=ℝ) (l.count s))]) (by positivity)
      dsimp only [E,C] at u v
      simp only [show 2*s = s+s by omega,pow_add z s s] at t u v w ⊢
      linarith only [t,u,v,w]
    · rw [List.count_cons_of_ne e]
      have p := pow_le_pow_of_le_one hz hu (show s+2 ≤ a by omega)
      have t := mul_le_mul (V_exp l s ht z hz hu) p (by positivity) (by positivity)
      have q : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have u := mul_le_mul_of_nonneg_right q (by unfold E; positivity : 0 ≤ E * z^(s+2))
      have v := mul_le_mul_of_nonneg_left e₂
        (by unfold E; positivity : 0 ≤ (C + (a:ℝ) * z^(s+2)) * E)
      dsimp only [E,C] at u v
      linarith only [old,t,u,v]
def T (n d : ℕ) (g : List ℕ) (N j : ℕ) := kernel g j (N-2*j) d / (n:ℝ)^d
theorem T_word (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i) :
    T n d g N j = (Unions.successes (blocks g j (N-2*j)) d:ℝ) / (n:ℝ)^d := by
  rw [T,count_kernel hg]
theorem T_draw (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (hn : n = g.sum+N) (hp : 0 < j) (hj : 2*j ≤ N) :
    T n d g N j = DrawBridge.term n g j (N-j) d := by
  rw [DrawBridge.term_eq_coefficient g j (N-j) n d hg hp (by omega) (by omega),
    show N-j-j=N-2*j by omega,T]
theorem single_zero (N j : ℕ) (hp : 0 < j) (hj : 2*j ≤ N) :
    choices [N] j = 0 := by
  exact below [N] N j (by simp) hp (by omega)
theorem even_sum (l : List ℕ) (s : ℕ) (hl : good l s) : l.sum%2=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := ih (fun i hi => hl i (by simp [hi]))
    have e := (hl a (by simp)).2
    rw [List.sum_cons]
    omega
theorem expansion (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g)
    (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum)
    (hN : 2*s ≤ l.sum) :
    probability (g++l) d - probability (g++[l.sum]) d =
      ∑ i ∈ range ((l.sum-2*s)/4+1),
        (choices l (s+2*i):ℝ) * T n d g l.sum (s+2*i) := by
  have e := even_sum l s hl
  have hr : good [l.sum] s := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact ⟨by omega,e⟩
  have adm (p : List ℕ) (h : good p s) : Unions.admissible (g++p) := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hg i hi
    · exact ⟨(h i hi).2,hs.trans (h i hi).1⟩
  have a := actual (g++l) (g++[l.sum]) g l [l.sum] s d (by simp)
    (adm l hl) (adm _ hr) (.refl _) (.refl _) (by omega) he hN hl hr
  unfold probability
  rw [(GraphVariation.space _ _).2,(GraphVariation.space _ _).2,Nat.cast_pow,Nat.cast_pow,
    List.sum_append,List.sum_append,List.sum_singleton,← hn,← sub_div,a,TailDifference.sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [diff,single_zero _ _ (by omega) (by omega),Nat.cast_zero,sub_zero,TailSign.sequence,
    T,mul_div_assoc]
def J (s i : ℕ) := s+2*(i+1)
def remainder (g l : List ℕ) (n d s : ℕ) :=
  ∑ i ∈ range ((l.sum-2*s)/4), (choices l (J s i):ℝ) * T n d g l.sum (J s i)
theorem H_exact (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g)
    (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum)
    (hN : 2*s ≤ l.sum) :
    probability (g++l) d - probability (g++[l.sum]) d =
      (l.count s:ℝ) * T n d g l.sum s + remainder g l n d s := by
  rw [expansion g l n d s hg hs he hl hn hN,sum_range_succ',Nat.mul_zero,Nat.add_zero,
    TailSubsets.first l s (by omega) (fun i hi => (hl i hi).1),add_comm]
  rfl
theorem G_exact (g : List ℕ) (n d r N : ℕ) (hg : Unions.admissible g)
    (hr : 0 < r) (he : r%2=0) (hn : n = g.sum+N) (hN : 2*r < N) :
    probability (g++[r,N-r]) d - probability (g++[N]) d = T n d g N r := by
  have p := Unions.positive g hg
  have h := DrawBridge.signed_probabilities n g (N-r) N [r] [] p
    (by simp;omega) (by simp;omega) (by simp;omega) (by simp)
    (by simp;omega) (by simp;omega) d
  have perm : (g++[r,N-r]).Perm (g++[N-r,r]) := List.Perm.append_left g (.swap _ _ _)
  have hp : ∀ i ∈ g++[r,N-r], 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact p i hi
    · simp at hi;omega
  rw [DrawBridge.probability_perm hp perm, h,
    T_draw n d g N r p hn hr (by omega)]
  have ev : Even r := ⟨r/2,by omega⟩
  simp [DrawBridge.comparison,DrawBridge.factor,ev.neg_one_pow,show r ≠ N-r by omega]
theorem difference (g l : List ℕ) (n d r s : ℕ) (hg : Unions.admissible g)
    (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2) (hl : good l s) (hn : n = g.sum+l.sum)
    (hN : 2*s ≤ l.sum) :
    probability (g++l) d - probability (g++[r,l.sum-r]) d =
      -T n d g l.sum r + (l.count s:ℝ) * T n d g l.sum s + remainder g l n d s := by
  linarith only [H_exact g l n d s hg (by omega) (by omega) hl hn hN,
    G_exact g n d r l.sum hg (by omega) he hn (by omega)]
def z (n d : ℕ) := exp (-(d:ℝ) / n)
theorem z_unit (n d : ℕ) : 0 < z n d ∧ z n d ≤ 1 := by
  exact ⟨exp_pos _,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by simp) (by positivity))⟩
theorem T_bound (n d : ℕ) (g : List ℕ) (N j : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (hn : n = g.sum+N) (hp : 0 < j) (hj : 2*j ≤ N) :
    0 ≤ T n d g N j ∧ T n d g N j ≤ z n d ^ j := by
  let A := blocks g j (N-2*j)
  have h : A.sum = n-j := by unfold A; rw [block_length]; omega
  have e : Unions.successes A d ≤ GraphVariation.denominator A d := by
    unfold Unions.successes Words.successes Words.count GraphVariation.denominator
    exact List.length_filter_le _ _
  rw [(GraphVariation.space _ _).2,h] at e
  have nh : 0 < n := by omega
  rw [T_word n d g N j hg]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (↑(n-j):ℝ)^d / (n:ℝ)^d :=
      div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)
    _ = ((↑(n-j):ℝ)/n)^d := (div_pow _ _ _).symm
    _ ≤ exp (-(j:ℝ)/n)^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Nat.cast_sub (by omega : j ≤ n),sub_div,div_self (by positivity)]
      rw [sub_eq_add_neg,add_comm,← neg_div]
      exact Real.add_one_le_exp _
    _ = z n d ^ j := by
      rw [z,← exp_natCast_mul,← exp_natCast_mul]
      congr 1
      ring
theorem truncate (l : List ℕ) (s : ℕ) (hs : 0 < s) (hl : good l s)
    (hN : 2*s ≤ l.sum) (w : ℝ) (hw : 0 ≤ w) :
    (∑ i ∈ range ((l.sum-2*s)/4), (choices l (J s i):ℝ) * w^(J s i)) ≤
      V l w - 1 - (l.count s:ℝ) * w^s := by
  let A := Finset.range ((l.sum-2*s)/4)
  let B := A.image (J s)
  let F := fun j => (choices l j:ℝ) * w^j
  have inj : Set.InjOn (J s) ↑A := by
    intro a _ b _ h
    unfold J at h
    omega
  have sub : insert s (insert 0 B) ⊆ range (l.sum+1) := by
    intro j hj
    rw [mem_range]
    rcases mem_insert.mp hj with rfl|hj
    · omega
    rcases mem_insert.mp hj with rfl|hj
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    unfold J
    omega
  have e : ∀ j ∈ B, s < j := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    unfold J
    omega
  have b₀ : 0 ∉ B := fun h => by have := e 0 h;omega
  have b₁ : s ∉ insert 0 B := by
    intro h
    rcases mem_insert.mp h with h|h
    · omega
    · exact lt_irrefl _ (e s h)
  have le := sum_le_sum_of_subset_of_nonneg (f:=F) sub
    (fun j _ _ => by unfold F; positivity)
  rw [sum_insert b₁,sum_insert b₀,show B = A.image (J s) from rfl,sum_image inj] at le
  have h₀ : F 0 = 1 := by
    simp [F,TailSubsets.empty l (fun i hi => hs.trans_le (hl i hi).1)]
  have h₁ : F s = (l.count s:ℝ) * w^s := by
    unfold F
    rw [TailSubsets.first l s hs (fun i hi => (hl i hi).1)]
  rw [h₀,h₁] at le
  rw [V_choices]
  change (∑ i ∈ A, F (J s i)) ≤ (∑ j ∈ range (l.sum+1), F j) - 1 - _
  linarith only [le]
def cost (n d s M h : ℕ) :=
  ((M:ℝ) * z n d ^ (s+2) + (h:ℝ)^2 * z n d ^ (2*s)) * exp ((n:ℝ) * z n d ^ s)
theorem remainder_bound (g l : List ℕ) (n d s : ℕ) (hg : Unions.admissible g)
    (hs : 4 ≤ s) (he : s%2=0) (hl : good l s) (hn : n = g.sum+l.sum)
    (hN : 2*s ≤ l.sum) :
    0 ≤ remainder g l n d s ∧
      remainder g l n d s ≤ cost n d s (n-s*l.count s) (l.count s) := by
  obtain ⟨hz,hu⟩ := z_unit n d
  have h (i : ℕ) (hi : i ∈ range ((l.sum-2*s)/4)) :=
    T_bound n d g l.sum (J s i) (Unions.positive g hg) hn
      (by unfold J;omega) (by rw [mem_range] at hi;unfold J;omega)
  refine ⟨sum_nonneg (fun i hi => mul_nonneg (by positivity) (h i hi).1),?_⟩
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).2
    (by positivity : 0 ≤ (choices l (J s i):ℝ))))
  apply (truncate l s (by omega) hl hN (z n d) hz.le).trans
  apply (V_marked l s he hl (z n d) hz.le hu).trans
  have b := budget l s hl
  have f := coarse l s hs (fun i hi => (hl i hi).1)
  unfold cost
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.cast_sub (by omega : s*l.count s ≤ n),Nat.cast_mul]
    gcongr
    omega
  · apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show l.length ≤ n by omega)) (by positivity)
theorem T_merge (n d r N j : ℕ) (g : List ℕ) (he : r%2=0) (hN : 2*j+r < N) :
    T n d (r::g) N j = T n d g (r+N) j + T n d g (r+N) (j+r) := by
  have identity (t : ℝ) :
      Bfun (r::g) j (N-2*j) t =
      Bfun g j (r+N-2*j) t + Bfun g (j+r) (r+N-2*(j+r)) t := by
    let y := exp t-1
    have ev : Even r := ⟨r/2,by omega⟩
    have e := Impact.merge y r (r+N-2*(j+r))
    rw [show r+(r+N-2*(j+r)) = N-2*j by omega,
      show r+(N-2*j) = r+N-2*j by omega,ev.neg_pow] at e
    simp only [Bfun,coverProduct,ite_eq_right (show N-2*j ≠ 0 by omega),
      ite_eq_right (show r+N-2*j ≠ 0 by omega),
      ite_eq_right (show r+N-2*(j+r) ≠ 0 by omega),pow_add]
    unfold y at e
    linear_combination (coverProduct (exp t-1) g * (exp t-1)^j) * e
  unfold T
  rw [← add_div,TailKernel.coefficient,TailKernel.coefficient,TailKernel.coefficient]
  congr 1
  refine DrawBridge.egf_equal (F := Bfun (r::g) j (N-2*j))
    (f := TailTrace.K (r::g) j (N-2*j))
    (g := fun i => TailTrace.K g j (r+N-2*j) i +
      TailTrace.K g (j+r) (r+N-2*(j+r)) i)
    (TailKernel.series _ _ _) ?_ d
  intro t
  rw [identity]
  exact TailKernel.add (TailKernel.series _ _ _ t) (TailKernel.series _ _ _ t)
def B (n d j : ℕ) := T n d [] n j
theorem common_bound (n d r N j : ℕ) (g : List ℕ) (hr : 0 < r) (he : r%2=0)
    (hj : 0 < j) (hg : ∀ a ∈ g, a=r) (hn : n = g.sum+N) (hN : 2*j+r < N) :
    0 ≤ T n d g N j - B n d j ∧
    T n d g N j - B n d j ≤ (g.length:ℝ) * z n d ^ (j+r) := by
  induction g generalizing N with
  | nil =>
    simp only [List.sum_nil,zero_add] at hn
    simp [B,← hn]
  | cons a g ih =>
    have e := hg a (by simp)
    subst a
    have h : ∀ a ∈ g, a=r := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons] at hn
    have eq : n = g.sum + (r+N) := by omega
    obtain ⟨l,u⟩ := ih (r+N) h eq (by omega)
    have p : ∀ i ∈ g, 0 < i := fun i hi => (h i hi).symm ▸ hr
    obtain ⟨a,b⟩ := T_bound n d g (r+N) (j+r) p eq (by omega) (by omega)
    rw [T_merge n d r N j g he hN,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [l,u,a,b]
theorem sharp (g l : List ℕ) (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0)
    (hs : s=r+2) (hg : ∀ a ∈ g, a=r) (hl : good l s)
    (hn : n = g.sum+l.sum) (hN : 2*s+r < l.sum) :
    |(probability (g++l) d - probability (g++[r,l.sum-r]) d) -
      (-B n d r + (l.count s:ℝ) * B n d s)| ≤
      cost n d s (n-s*l.count s) (l.count s) +
      (g.length:ℝ) * (z n d ^ (r+r) + (l.count s:ℝ) * z n d ^ (s+r)) := by
  have adm : Unions.admissible g := by
    intro i hi
    rw [hg i hi]
    exact ⟨he,hr⟩
  rw [difference g l n d r s adm hr he hs hl hn (by omega)]
  obtain ⟨a,b⟩ := common_bound n d r l.sum r g (by omega) he (by omega) hg hn (by omega)
  obtain ⟨c,e⟩ := common_bound n d r l.sum s g (by omega) he (by omega) hg hn hN
  obtain ⟨f,k⟩ := remainder_bound g l n d s adm (by omega) (by omega) hl hn (by omega)
  have p : 0 ≤ (l.count s:ℝ) := by positivity
  have v := mul_le_mul_of_nonneg_left c p
  have w := mul_le_mul_of_nonneg_left e p
  apply abs_le.mpr
  constructor <;> linarith only [a,b,f,k,v,w]
theorem z_lambda (n d : ℕ) : (n:ℝ) * z n d ^ 2 = (n:ℝ) * exp (-2*(d:ℝ)/n) := by
  rw [z,pow_two,← exp_add]
  congr 2
  ring
def constant (s : ℕ) (L : ℝ) :=
  L^((s+2)/2) * ((1+L^2) * exp L + (1+L))
theorem scaled_bound (n d r s h x M : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2)
    (hh : h ≤ n) (hx : x ≤ M) (L : ℝ) (hl : (n:ℝ) * z n d ^ 2 ≤ L) :
    (n:ℝ)^((s+2)/2) * (cost n d s M h +
      (x:ℝ) * (z n d ^ (r+r) + (h:ℝ) * z n d ^ (s+r))) ≤
      ((M:ℝ)+1) * constant s L := by
  obtain ⟨hz,hu⟩ := z_unit n d
  have lp : 0 ≤ L := le_trans (by positivity) hl
  have hw : (h:ℝ) * z n d ^ 2 ≤ L := by
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  have a : (h:ℝ)^2 * z n d ^ (2*s) ≤ L^2 * z n d ^ (s+2) := by
    calc
      _ ≤ (h:ℝ)^2 * z n d ^ (4+(s+2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one hz.le hu (by omega)
      _ = ((h:ℝ) * z n d ^ 2)^2 * z n d ^ (s+2) := by rw [pow_add];ring
      _ ≤ _ := by gcongr
  have b : exp ((n:ℝ) * z n d ^ s) ≤ exp L := by
    apply exp_le_exp.mpr
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hu (by omega)) (by positivity)
  have c : z n d ^ (r+r) ≤ z n d ^ (s+2) := pow_le_pow_of_le_one hz.le hu (by omega)
  have e : (h:ℝ) * z n d ^ (s+r) ≤ L * z n d ^ (s+2) := by
    calc
      _ ≤ (h:ℝ) * z n d ^ (2+(s+2)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hu (by omega)) (by positivity)
      _ = ((h:ℝ) * z n d ^ 2) * z n d ^ (s+2) := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
  have f : (n:ℝ)^((s+2)/2) * z n d ^ (s+2) ≤ L^((s+2)/2) := by
    have u := pow_le_pow_left₀ (by positivity) hl ((s+2)/2)
    rw [mul_pow,← pow_mul,show 2*((s+2)/2) = s+2 by omega] at u
    exact u
  have m : (M:ℝ)+L^2 ≤ ((M:ℝ)+1)*(1+L^2) := by
    linarith [show 0 ≤ (M:ℝ)*L^2 by positivity]
  have t : (x:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show x ≤ M+1 by omega)
  unfold cost constant
  calc
    _ ≤ (n:ℝ)^((s+2)/2) * ((((M:ℝ)+L^2) * z n d ^ (s+2)) * exp L +
        (x:ℝ)*(z n d ^ (s+2) + L * z n d ^ (s+2))) := by
      rw [add_mul (M:ℝ) (L^2)]
      gcongr
    _ ≤ (n:ℝ)^((s+2)/2) * (((((M:ℝ)+1)*(1+L^2)) * z n d ^ (s+2)) * exp L +
        ((M:ℝ)+1)*(z n d ^ (s+2) + L * z n d ^ (s+2))) := by gcongr
    _ = ((M:ℝ)+1) * (((n:ℝ)^((s+2)/2) * z n d ^ (s+2)) *
        ((1+L^2) * exp L + (1+L))) := by ring
    _ ≤ _ := by gcongr
theorem sharp_scaled (g l : List ℕ) (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0)
    (hs : s=r+2) (hg : ∀ a ∈ g, a=r) (hl : good l s)
    (hn : n = g.sum+l.sum) (hN : 2*s+r < l.sum)
    (L : ℝ) (hL : (n:ℝ) * exp (-2*(d:ℝ)/n) ≤ L) :
    (n:ℝ)^((s+2)/2) * |(probability (g++l) d - probability (g++[r,l.sum-r]) d) -
      (-B n d r + (l.count s:ℝ) * B n d s)| ≤
      ((↑(n-s*l.count s):ℝ)+1) * constant s L := by
  have hg' := coarse g r hr (fun i hi => (hg i hi).ge)
  have hl' := coarse l s (by omega) (fun i hi => (hl i hi).1)
  have b := budget l s hl
  have c := List.count_le_length (a:=s) (l:=l)
  have h := sharp g l n d r s hr he hs hg hl hn hN
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (scaled_bound n d r s (l.count s) g.length (n-s*l.count s) hr he hs
      (by omega) (by omega) L (by rw [z_lambda];exact hL))
end
end Coupon.Subset42
namespace Coupon.SubsetPriority
open Filter Real TailDifference TailKernel OmissionLimit ProbabilityBridge Subset42
open scoped Topology
noncomputable section
def traceB (n d s : ℕ) :=
  ((d.factorial:ℝ) * (iteratedDeriv d (fun t : ℝ =>
    (exp t - 1)^s * Coupon.cycle (exp t - 1) (n-2*s)) 0 / d.factorial)) / (n:ℝ)^d
theorem B_kernel (n d s : ℕ) :
    B n d s = kernel [] s (n-2*s) d / (n:ℝ)^d := rfl
theorem B_trace (n d s : ℕ) (hn : 2*s < n) : traceB n d s = B n d s := by
  have e : (fun t : ℝ => (exp t - 1)^s * Coupon.cycle (exp t - 1) (n-2*s)) =
      Bfun [] s (n-2*s) := by
    funext t
    simp [Bfun,Coupon.coverProduct,show n-2*s ≠ 0 by omega]
  rw [traceB,e,B_kernel,kernel]
theorem B_midpoint (d s : ℕ) : traceB (2*s) d s = 2 * B (2*s) d s := by
  have e : (fun t : ℝ => (exp t - 1)^s * Coupon.cycle (exp t - 1) (2*s-2*s)) =
      fun t => 2 * Bfun [] s (2*s-2*s) t := by
    funext t
    simp [Bfun,Coupon.coverProduct,Coupon.cycle,mul_comm]
  rw [traceB,e,iteratedDeriv_const_mul_field,B_kernel,kernel]
  ring
theorem B_pos (n d s : ℕ) (hn : 0 < n) (hs : 2*s ≤ n) (hd : n ≤ d) :
    0 < B n d s := by
  rw [B_kernel]
  exact div_pos (kernel_pos [] n s d (by simp [hn]) hs (by simpa using hd)) (by positivity)
theorem traceB_pos (n d s : ℕ) (hn : 0 < n) (hs : 2*s ≤ n) (hd : n ≤ d) :
    0 < traceB n d s := by
  have h := B_pos n d s hn hs hd
  rcases hs.eq_or_lt with e|e
  · subst n
    rw [B_midpoint]
    positivity
  · rwa [B_trace n d s e]
theorem B_term (n d s : ℕ) (hp : 0 < s) (hn : 2*s ≤ n) :
    B n d s = DrawBridge.term n [] s (n-s) d :=
  T_draw n d [] n s (by simp) (by simp) hp hn
theorem B_cut (n d s : ℕ) (hp : 0 < s) (hn : 2*s ≤ n) (hd : 2*d < n) :
    B n d s = 0 := by
  rw [B_term n d s hp hn]
  exact DrawBridge.term_cut [] s (n-s) n d (by simp) hp (by omega) (by simp;omega) hd
theorem lambda_eq (n d : ℕ) (hn : 0 < n) :
    exp (-center n d) = (n:ℝ) * exp (-2*(d:ℝ)/n) := by
  rw [center,neg_sub,sub_eq_add_neg,exp_add,exp_log (by positivity)]
  congr 2
  ring
theorem cast_half (s : ℕ) (he : s%2=0) (x : ℝ) :
    x^((s:ℝ)/2) = x^(s/2) := by
  have h : (s:ℝ)/2 = (↑(s/2):ℝ) := by
    rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show s = (s/2)*2 by omega)
  rw [h,Real.rpow_natCast]
variable {ι : Type*} {f : Filter ι} {n d : ι → ℕ} {u : ℝ}
theorem B_limit (s : ℕ) (hp : 0 < s) (he : s%2=0) (hn : Tendsto n f atTop)
    (hu : 0 < u)
    (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) :
    Tendsto (fun i => (n i:ℝ)^(s/2) * B (n i) (d i) s) f (𝓝 (u^(s/2) * exp (-u))) := by
  have v : Tendsto (fun i => exp (-center (n i) (d i))) f (𝓝 u) := by
    apply hw.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (lambda_eq _ _ hi).symm
  have c : Tendsto (fun i => center (n i) (d i)) f (𝓝 (-log u)) := by
    simpa only [log_exp,neg_neg] using (v.log hu.ne').neg
  have ok : ∀ᶠ i in f, s ≤ n i-s ∧ n i = s+(n i-s)+([] : List ℕ).sum ∧
      ∀ a ∈ ([] : List ℕ), 3 ≤ a := by
    filter_upwards [hn.eventually (eventually_ge_atTop (2*s))] with i hi
    exact ⟨by omega,by simp;omega,by simp⟩
  have main := Window42.scaled_term s n d (fun i => n i-s) (fun _ => []) hn c ok
    (Ends.normalized s hn c)
  simp only [neg_neg,exp_log hu,cast_half s he] at main
  apply main.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop (2*s))] with i hi
  rw [B_term _ _ _ hp hi]
theorem B_dominates (s : ℕ) (hp : 0 < s) (he : s%2=0) (hn : Tendsto n f atTop)
    (hu : 0 < u)
    (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) :
    Tendsto (fun i => (n i:ℝ)^((s+2)/2) * B (n i) (d i) s) f atTop := by
  have t := B_limit s hp he hn hu hw
  have p : 0 < u^(s/2) * exp (-u) := by positivity
  have v : Tendsto (fun i => (n i:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_atTop_mono' f ?_ (v.atTop_mul_const (half_pos p))
  filter_upwards [t.eventually_const_lt (half_lt_self p)] with i hi
  rw [show (s+2)/2=s/2+1 by omega,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)
theorem compare (r h k m a C p b t v w : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hp : 0 < p) (hk : 1 ≤ k-h) (ha : a ≤ 2*r) (hm : m = a+(r+2)*(k-h))
    (dom : (5*r+4)*C < p*t)
    (upper : p*|v-(-b+h*t)| ≤ (m+1)*C)
    (lower : p*|w-(-b+k*t)| ≤ (a+1)*C) : v < w := by
  rw [← abs_of_pos hp,← abs_mul] at upper lower
  have up := (abs_le.mp upper).2
  have lo := (abs_le.mp lower).1
  have budget : m+a+2 ≤ (5*r+4)*(k-h) := by
    linarith only [hm,ha,mul_le_mul_of_nonneg_left hk (show 0 ≤ 4*r+2 by linarith)]
  have gap := mul_lt_mul_of_pos_right dom (show 0 < k-h by linarith)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [up,lo,gap,mul_le_mul_of_nonneg_right budget hc]
def advantage (g l : List ℕ) (r d : ℕ) :=
  probability (g++l) d - probability (g++[r,l.sum-r]) d
def shape (g l : List ℕ) (n r s : ℕ) :=
  (∀ a ∈ g, a=r) ∧ good l s ∧ n=g.sum+l.sum
theorem priority (n d r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2)
    (L : ℝ) (hL : (n:ℝ) * exp (-2*(d:ℝ)/n) ≤ L)
    (dom : (5*(r:ℝ)+4) * constant s L < (n:ℝ)^((s+2)/2) * B n d s)
    (g l g' l' : List ℕ) (a : shape g l n r s) (a' : shape g' l' n r s)
    (large : 3 ≤ l.count s) (more : l.count s < l'.count s)
    (small : n-s*l'.count s ≤ 2*r) :
    advantage g l r d < advantage g' l' r d := by
  have h := budget l s a.2.1
  have k := budget l' s a'.2.1
  have hn := a.2.2
  have hn' := a'.2.2
  have b := Nat.mul_le_mul_left s large
  have c := Nat.mul_le_mul_left s (show 3 ≤ l'.count s by omega)
  have lo := sharp_scaled g l n d r s hr he hs a.1 a.2.1 hn (by omega) L hL
  have hi := sharp_scaled g' l' n d r s hr he hs a'.1 a'.2.1 hn' (by omega) L hL
  have lp : 0 ≤ L := le_trans (by positivity) hL
  have np : 0 < n := by omega
  refine compare (r:ℝ) (l.count s) (l'.count s) (n-s*l.count s:ℕ) (n-s*l'.count s:ℕ)
    (constant s L) ((n:ℝ)^((s+2)/2)) (B n d r) (B n d s)
    (advantage g l r d) (advantage g' l' r d) (by positivity) (by unfold constant; positivity)
    (by positivity) ?_ ?_ ?_ dom lo hi
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+l.count s ≤ l'.count s by omega)
  · exact_mod_cast small
  · rw [Nat.cast_sub (show s*l.count s ≤ n by omega),
      Nat.cast_sub (show s*l'.count s ≤ n by omega),Nat.cast_mul,Nat.cast_mul,hs]
    push_cast
    ring
theorem eventual_priority (r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2)
    (hn : Tendsto n f atTop) (hu : 0 < u)
    (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) :
    ∀ᶠ i in f, ∀ g l g' l', shape g l (n i) r s → shape g' l' (n i) r s →
      3 ≤ l.count s → l.count s < l'.count s → n i-s*l'.count s ≤ 2*r →
      advantage g l r (d i) < advantage g' l' r (d i) := by
  have w := B_dominates s (by omega) (by omega) hn hu hw
  filter_upwards [hw.eventually_lt_const (show u < u+1 by linarith),
    w.eventually (eventually_gt_atTop ((5*(r:ℝ)+4)*constant s (u+1)))] with i hi h
  exact priority (n i) (d i) r s hr he hs (u+1) hi.le h
theorem witness (n r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2)
    (hn : s ≤ n) (en : n%2=0) :
    ∃ g l, shape g l n r s ∧ n-s*l.count s ≤ 2*r := by
  subst s
  obtain ⟨k,a,e,ea,b⟩ := Impact.Girth.representative r n he hr en hn
  let t := List.replicate k (r+2)
  have good_t : good t (r+2) := by
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    omega
  have order : t.sum = (r+2)*k := by simp [t,Nat.mul_comm]
  have count : t.count (r+2) = k := List.count_replicate_self
  rcases b with b|b|b
  · refine ⟨[],t,⟨by simp,good_t,by simp only [List.sum_nil];omega⟩,?_⟩
    rw [count]
    omega
  · refine ⟨[r],t,⟨by simp,good_t,by simp only [List.sum_singleton];omega⟩,?_⟩
    rw [count]
    omega
  · refine ⟨[],a::t,⟨by simp,?_,by simp only [List.sum_nil,List.sum_cons];omega⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · exact good_t i hi
    · rw [List.count_cons_of_ne (show a ≠ r+2 by omega),count]
      omega
theorem eventual_improvement (r s : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hs : s=r+2)
    (hn : Tendsto n f atTop) (hu : 0 < u)
    (hw : Tendsto (fun i => (n i:ℝ) * exp (-2*(d i:ℝ)/n i)) f (𝓝 u)) :
    ∀ᶠ i in f, (n i)%2=0 → ∀ g l, shape g l (n i) r s → 3 ≤ l.count s →
      2*r < n i-s*l.count s →
      ∃ g' l', shape g' l' (n i) r s ∧ n i-s*l'.count s ≤ 2*r ∧
        l.count s < l'.count s ∧ advantage g l r (d i) < advantage g' l' r (d i) := by
  filter_upwards [hn.eventually (eventually_ge_atTop s),
    eventual_priority r s hr he hs hn hu hw] with i hn' h
  intro en g l a large excess
  obtain ⟨g',l',a',b⟩ := witness _ _ _ hr he hs hn' en
  have more : l.count s < l'.count s := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  exact ⟨g',l',a',b,more,h g l g' l' a a' large more b⟩
end
end Coupon.SubsetPriority
namespace Coupon.SubsetTie
open Filter Real ProbabilityBridge Subset42 SubsetPriority OmissionLimit
open MaxProfile (q u L profile)
open scoped Topology
noncomputable section
def order (r h : ℕ) := (r+2)*h+2*r
def copies (r h : ℕ) := List.replicate h (r+2)
def H (r h : ℕ) (two : Bool) := copies r h ++ if two then [r,r] else [2*r]
def G (r h : ℕ) (two : Bool) :=
  if two then [r,r,r,order r h-3*r] else [r,order r h-r]
def D (r h : ℕ) (two : Bool) (d : ℕ) :=
  probability (H r h two) d - probability (G r h two) d
def peak (r h : ℕ) (two : Bool) := Diameter.P (H r h two) (G r h two)
def window (r h d : ℕ) := exp (-center (order r h) d)
theorem size (r h : ℕ) : order r h = (copies r h).sum + 2*r := by
  simp [order,copies,Nat.mul_comm]
theorem copies_pos (r h : ℕ) : ∀ a ∈ copies r h, 0 < a := by
  intro a ha
  rw [(List.mem_replicate.mp ha).2]
  omega
theorem zero_term (n d N : ℕ) (g : List ℕ) (hg : ∀ i ∈ g, 0 < i)
    (hn : n=g.sum+N) (hp : 0 < N) :
    probability (g++[N]) d = T n d g N 0 := by
  have perm : (g++[N]).Perm (N::g) := List.perm_append_comm
  have pos : ∀ i ∈ g++[N], 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hg i hi
    · rw [List.mem_singleton.mp hi];exact hp
  rw [DrawBridge.probability_perm pos perm,probability,(GraphVariation.space _ _).2,
    List.sum_cons,Nat.add_comm N,← hn,Nat.cast_pow,T_word n d g N 0 hg]
  simp [TailWords.blocks,TailTrace.rest,hp.ne']
theorem first_identity (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 2*r < order r h) :
    D r h false d = T (order r h) d (copies r h) (2*r) 0 - B (order r h) d 0 -
      B (order r h) d r := by
  have a := G_exact [] (order r h) d r (order r h) (by intro i hi; simp at hi)
    (by omega) he (by simp) hn
  have b := zero_term (order r h) d (2*r) (copies r h) (copies_pos _ _) (size _ _) (by omega)
  have c := zero_term (order r h) d (order r h) [] (by simp) (by simp) (by omega)
  simp only [List.nil_append] at a c
  simp only [D,H,G,B,Bool.false_eq_true,ite_false]
  linarith only [a,b,c]
theorem H_difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) :
    probability (H r h true) d - probability (H r h false) d =
      2*T (order r h) d (copies r h) (2*r) r := by
  have e := size r h
  have a := DrawBridge.signed_probabilities (order r h) (copies r h) r (2*r) [r] []
    (copies_pos r h) (by simp;omega) (by simp;omega) (by simp) (by simp)
    (by simp;omega) (by simp;omega) d
  have ev : Even r := Nat.even_iff.mpr he
  rw [T_draw _ _ _ _ _ (copies_pos r h) e (by omega) le_rfl,Nat.two_mul, Nat.add_sub_cancel]
  simpa [H,DrawBridge.comparison,DrawBridge.factor,ev.neg_one_pow,two_mul] using a
theorem G_difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 5*r < order r h) :
    probability (G r h true) d - probability (G r h false) d =
      T (order r h) d [r] (order r h-r) r + T (order r h) d [r,r] (order r h-2*r) r := by
  let n := order r h
  have a : Unions.admissible [r] := by simpa [Unions.admissible] using And.intro he hr
  have b : Unions.admissible [r,r] := by simpa [Unions.admissible] using And.intro he hr
  change 5*r < n at hn
  have x := G_exact [r] n d r (n-r) a (by omega) he (by simp;omega) (by omega)
  have y := G_exact [r,r] n d r (n-2*r) b (by omega) he (by simp;omega) (by omega)
  simp only [List.cons_append,List.nil_append,show n-r-r=n-2*r by omega,
    show n-2*r-r=n-3*r by omega] at x y
  change probability [r,r,r,n-3*r] d - probability [r,n-r] d =
    T n d [r] (n-r) r + T n d [r,r] (n-2*r) r
  linarith only [x,y]
theorem difference (r h d : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hn : 5*r < order r h) :
    D r h true d - D r h false d =
      2*(T (order r h) d (copies r h) (2*r) r - B (order r h) d r) -
      2*B (order r h) d (2*r) - T (order r h) d [r] (order r h-r) (2*r) := by
  have g := G_difference r h d hr he hn
  have a := T_merge (order r h) d r (order r h-r) r [] he (by omega)
  have b := T_merge (order r h) d r (order r h-2*r) r [r] he (by omega)
  rw [show r+(order r h-r)=order r h by omega,show r+r=2*r by omega] at a
  rw [show r+(order r h-2*r)=order r h-r by omega,show r+r=2*r by omega] at b
  unfold D B
  linarith only [H_difference r h d hr he,g,a,b]
theorem double (n d j s : ℕ) (g : List ℕ) (hs : 0 < s) (he : s%2=0) :
    T n d (s::s::g) (2*j) j =
      T n d g (2*j+2*s) j + 2*T n d g (2*j+2*s) (j+s) := by
  have e (t : ℝ) :
      TailKernel.Bfun (s::s::g) j 0 t =
        TailKernel.Bfun g j (2*s) t + 2 * TailKernel.Bfun g (j+s) 0 t := by
    have a := Impact.Girth.square_even (exp t-1) s he
    simp only [TailKernel.Bfun,coverProduct,ite_true,ite_eq_right (show 2*s ≠ 0 by omega),
      mul_one,pow_add]
    linear_combination (coverProduct (exp t-1) g * (exp t-1)^j) * a
  unfold T
  rw [Nat.sub_self,show 2*j+2*s-2*j=2*s by omega,show 2*j+2*s-2*(j+s)=0 by omega,
    ← mul_div_assoc,← add_div,TailKernel.coefficient,TailKernel.coefficient,TailKernel.coefficient]
  congr 1
  refine DrawBridge.egf_equal (F := TailKernel.Bfun (s::s::g) j 0)
    (f := TailTrace.K (s::s::g) j 0)
    (g := fun i => TailTrace.K g j (2*s) i + 2*TailTrace.K g (j+s) 0 i)
    (TailKernel.series _ _ _) ?_ d
  intro t
  rw [e]
  exact TailKernel.add (TailKernel.series _ _ _ t) (DrawBridge.egf_mul _ (TailKernel.series _ _ _ t))
def Band (n d j p : ℕ) (ε : ℝ) :=
  ∀ g N, (∀ i ∈ g, 3 ≤ i) → n=g.sum+N → 2*j ≤ N →
    |(n:ℝ)^p * T n d g N j - q j (exp (-center n d))| ≤ ε
theorem band (j p : ℕ) (hp : 0 < j) (he : j=2*p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d, Band n d j p ε := by
  obtain ⟨K,hK⟩ := GapUniform.uniform j hε
  filter_upwards [eventually_ge_atTop K] with n hn
  intro d g N hg e u
  rw [T_draw _ _ _ _ _ (fun i hi => by have := hg i hi;omega) e hp u]
  have t := (hK n hn d (N-j) g (by omega) (by omega) hg).le
  rw [cast_half j (by omega),show j/2=p by omega] at t
  exact t
theorem telescope (n d j s p : ℕ) {ε : ℝ} (hs : 3 ≤ s) (he : s%2=0)
    (a : Band n d (j+s) p ε) (g : List ℕ) (N : ℕ) (hg : ∀ x ∈ g, x=s)
    (hn : n=g.sum+N) (b : 2*j+s < N) :
    |(n:ℝ)^p * (T n d g N j - B n d j) -
      (g.length:ℝ)*q (j+s) (exp (-center n d))| ≤ (g.length:ℝ)*ε := by
  induction g generalizing N with
  | nil =>
    simp only [List.sum_nil,zero_add] at hn
    simp [B,← hn]
  | cons x g ih =>
    have e := hg x (by simp)
    subst x
    rw [List.sum_cons] at hn
    have h : ∀ x ∈ g, x=s := fun i hi => hg i (by simp [hi])
    have e : n=g.sum+(s+N) := by omega
    have t := ih (s+N) h e (by omega)
    have w := a g (s+N) (fun i hi => by rw [h i hi];exact hs) e (by omega)
    rw [T_merge _ _ _ _ _ _ he b,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [abs_le] at t w ⊢
    constructor <;> linarith only [t.1,t.2,w.1,w.2]
theorem telescope_equal (n d j s p : ℕ) {ε : ℝ} (hs : 3 ≤ s) (he : s%2=0)
    (a : Band n d (j+s) p ε) (g : List ℕ) (hg : ∀ x ∈ g, x=s)
    (hn : n=g.sum+(2*j+2*s)) :
    |(n:ℝ)^p * (T n d (s::s::g) (2*j) j - B n d j) -
      ((g.length:ℝ)+2)*q (j+s) (exp (-center n d))| ≤ ((g.length:ℝ)+2)*ε := by
  have u := telescope n d j s p hs he a g (2*j+2*s) hg hn (by omega)
  have w := a g (2*j+2*s) (fun i hi => by rw [hg i hi];exact hs) hn (by omega)
  rw [double _ _ _ _ _ (by omega) he,abs_le]
  rw [abs_le] at u w
  constructor <;> linarith only [u.1,u.2,w.1,w.2]
theorem order_ge (r h : ℕ) : h ≤ order r h := by
  unfold order
  rw [Nat.add_mul]
  omega
theorem large (r : ℕ) : Tendsto (order r) atTop atTop :=
  tendsto_atTop_mono (order_ge r) tendsto_id
theorem normalize (h n p : ℕ) (hn : 0 < n) (hh : h ≤ n) (x Q ε : ℝ) (hε : 0 < ε)
    (a : |(n:ℝ)^(p+1)*x - (h:ℝ)*Q| ≤ (h:ℝ)*ε) :
    |(n:ℝ)^p*x - (h:ℝ)/n * Q| ≤ ε := by
  have u : (n:ℝ) * ((n:ℝ)^p*x - (h:ℝ)/n * Q) =
      (n:ℝ)^(p+1)*x - (h:ℝ)*Q := by
    field_simp
    ring
  have t : (h:ℝ)*ε ≤ (n:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hε.le
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  calc
    _ = |(n:ℝ) * ((n:ℝ)^p*x - (h:ℝ)/n * Q)| := by
      rw [abs_mul,abs_of_pos (show 0 < (n:ℝ) by positivity)]
    _ ≤ _ := by rw [u];exact a.trans t
theorem main_error (r j p : ℕ) (hr : 4 ≤ r) (he : r%2=0) (hj : j=0 ∨ j=r)
    (hp : j+(r+2)=2*(p+1)) (d : ℕ → ℕ) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^p *
      (T (order r h) (d h) (copies r h) (2*r) j - B (order r h) (d h) j)
      - (h:ℝ)/order r h * q (j+(r+2)) (window r h (d h))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(large r).eventually (band (j+(r+2)) (p+1) (by omega) hp (half_pos hε)),
    eventually_ge_atTop 2] with h hb hh
  rw [Real.dist_eq,sub_zero]
  have hn := order_ge r h
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply normalize h _ p (by omega) hn _ _ _ (half_pos hε)
  rcases hj with hj|hj
  · subst j
    have t := telescope _ (d h) 0 (r+2) _ (by omega) (by omega) (hb (d h))
      (copies r h) (2*r) (fun i hi => (List.mem_replicate.mp hi).2) (size r h) (by omega)
    rw [show (copies r h).length=h by simp [copies]] at t
    exact t
  · subst j
    obtain ⟨k,rfl⟩ : ∃ k, h=k+2 := ⟨h-2,by omega⟩
    have e := size r (k+2)
    have u : copies r (k+2) = (r+2)::(r+2)::copies r k := by
      simp only [copies,List.replicate_succ]
    rw [u,List.sum_cons,List.sum_cons] at e
    have t := telescope_equal _ (d (k+2)) r (r+2) _ (by omega) (by omega) (hb (d (k+2)))
      (copies r k) (fun i hi => (List.mem_replicate.mp hi).2) (by omega)
    rw [show (copies r k).length=k by simp [copies]] at t
    rw [u,Nat.cast_add,Nat.cast_ofNat]
    exact t
theorem term_error (r j p : ℕ) (hp : 0 < j) (he : j=2*p) (d : ℕ → ℕ)
    (g : ℕ → List ℕ) (N : ℕ → ℕ) (v : ∀ᶠ h in atTop,
      (∀ i ∈ g h, 3 ≤ i) ∧ order r h=(g h).sum+N h ∧ 2*j ≤ N h) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^p * T (order r h) (d h) (g h) (N h) j -
      q j (window r h (d h))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [v,(large r).eventually (band j p hp he (half_pos hε))] with h t b
  rw [Real.dist_eq,sub_zero]
  exact (b (d h) _ _ t.1 t.2.1 t.2.2).trans_lt (half_lt_self hε)
theorem B_error (r j p : ℕ) (hp : 0 < j) (he : j=2*p) (d : ℕ → ℕ) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^p * B (order r h) (d h) j -
      q j (window r h (d h))) atTop (𝓝 0) := by
  apply term_error r j p hp he d (fun _ => []) (order r)
  filter_upwards [(large r).eventually (eventually_ge_atTop (2*j))] with h hh
  exact ⟨by simp,by simp,hh⟩
theorem fraction (r : ℕ) :
    Tendsto (fun h : ℕ => (h:ℝ)/order r h) atTop (𝓝 (1/MaxProfile.s r)) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := 2*(r:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (large r)))
  rw [sub_zero] at t
  apply (t.div_const (MaxProfile.s r)).congr'
  filter_upwards [(large r).eventually (eventually_gt_atTop 0)] with h hh
  have a : (order r h:ℝ) = MaxProfile.s r * h + 2*r := by
    simp [order,MaxProfile.s]
  have b := MaxProfile.s_pos r
  have c : 0 < (order r h:ℝ) := by positivity
  simp only [Function.comp_apply]
  field_simp
  linarith only [a]
theorem weighted_error (r j : ℕ) (v : ℕ → ℝ) (hv : ∀ h, 0 ≤ v h) :
    Tendsto (fun h : ℕ => (h:ℝ)/order r h * q j (v h) - q j (v h)/MaxProfile.s r)
      atTop (𝓝 0) := by
  have t := ((fraction r).sub_const (1/MaxProfile.s r)).abs.mul_const (q j ((j:ℝ)/2))
  rw [sub_self,abs_zero,zero_mul] at t
  apply squeeze_zero_norm (fun h => ?_) t
  rw [Real.norm_eq_abs,show (h:ℝ)/order r h * q j (v h) - q j (v h)/MaxProfile.s r =
    ((h:ℝ)/order r h - 1/MaxProfile.s r)*q j (v h) by ring, abs_mul,
    abs_of_nonneg (MaxProfile.q_nonneg j (hv h))]
  exact mul_le_mul_of_nonneg_left (MaxProfile.q_max _ (hv h)) (abs_nonneg _)
theorem first_error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h false (d h) -
      profile r (window r h (d h))) atTop (𝓝 0) := by
  have a := main_error r 0 (r/2) hr he (.inl rfl) (by omega) d
  simp only [zero_add] at a
  have b := weighted_error r (r+2) (fun h => window r h (d h)) (fun _ => (exp_pos _).le)
  have c := B_error r r (r/2) (by omega) (by omega) d
  have t := (a.add b).sub c
  rw [zero_add,sub_zero] at t
  apply t.congr'
  filter_upwards [(large r).eventually (eventually_gt_atTop (2*r))] with h hh
  rw [first_identity r h (d h) hr he hh,MaxProfile.profile_eq r (show 0 ≤ window r h (d h)
    from (exp_pos _).le)]
  ring
theorem second_error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h true (d h) -
      profile r (window r h (d h))) atTop (𝓝 0) := by
  have a := term_error r r (r/2) (by omega) (by omega) d (copies r) (fun _ => 2*r)
    (Eventually.of_forall fun h =>
      ⟨fun i hi => by rw [(List.mem_replicate.mp hi).2];omega,size r h,le_rfl⟩)
  have ev := (large r).eventually (eventually_gt_atTop (5*r))
  have b := term_error r r (r/2) (by omega) (by omega) d (fun _ => [r]) (fun h => order r h-r)
    (ev.mono fun h hh => ⟨by simp;omega,by simp;omega,by omega⟩)
  have c := term_error r r (r/2) (by omega) (by omega) d (fun _ => [r,r])
    (fun h => order r h-2*r) (ev.mono fun h hh => ⟨by simp;omega,by simp;omega,by omega⟩)
  have t := ((first_error r hr he d).add (a.const_mul 2)).sub (b.add c)
  simp only [mul_zero,zero_add,sub_zero] at t
  apply t.congr'
  filter_upwards [ev] with h hh
  have e : D r h true (d h) - D r h false (d h) =
      2*T (order r h) (d h) (copies r h) (2*r) r -
      (T (order r h) (d h) [r] (order r h-r) r + T (order r h) (d h) [r,r] (order r h-2*r) r) := by
    unfold D
    linarith only [H_difference r h (d h) hr he,G_difference r h (d h) hr he hh]
  rw [sub_eq_iff_eq_add.mp e]
  ring
theorem day_limit (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (d : ℕ → ℕ)
    (hw : Tendsto (fun h => window r h (d h)) atTop (𝓝 (u r))) :
    Tendsto (fun h => (order r h:ℝ)^r * (D r h true (d h)-D r h false (d h))) atTop
      (𝓝 (q (2*r) (u r) * (2*u r / MaxProfile.s r - 3))) := by
  have a := main_error r r r hr he (.inr rfl) (by omega) d
  have b := B_error r (2*r) r (by omega) rfl d
  have ev := (large r).eventually (eventually_gt_atTop (5*r))
  have c := term_error r (2*r) r (by omega) rfl d (fun _ => [r]) (fun h => order r h-r)
    (ev.mono fun h hh => ⟨by simp;omega,by simp;omega,by omega⟩)
  have m := ((MaxProfile.continuous_q (r+(r+2))).tendsto _).comp hw
  have w := ((MaxProfile.continuous_q (2*r)).tendsto _).comp hw
  have t := (((a.add ((fraction r).mul m)).sub (b.add w)).const_mul 2).sub (c.add w)
  simp only [zero_add] at t
  rw [one_div,inv_mul_eq_div,MaxProfile.tie_difference] at t
  apply t.congr'
  filter_upwards [ev] with h hh
  rw [difference r h (d h) hr he hh]
  simp only [Function.comp_apply]
  ring
theorem error (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) (d : ℕ → ℕ) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h two (d h) -
      profile r (window r h (d h))) atTop (𝓝 0) := by
  cases two
  · exact first_error r hr he d
  · exact second_error r hr he d
theorem fixed_window (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun h : ℕ => (order r h:ℝ)^(r/2)*D r h two (Diameter.deadline x (order r h)))
      atTop (𝓝 (profile r x)) := by
  have l : Tendsto (fun h => window r h (Diameter.deadline x (order r h))) atTop (𝓝 x) :=
    (Diameter.lambda_approx x hx).comp (large r)
  have t := (error r hr he two (fun h => Diameter.deadline x (order r h))).add
    (((MaxProfile.continuous_profile r).tendsto x).comp l)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using t
theorem orders (r h : ℕ) (two : Bool) (hn : 3*r ≤ order r h) :
    (H r h two).sum=order r h ∧ (G r h two).sum=order r h := by
  have e := size r h
  cases two <;> simp [H,G] <;> omega
theorem maxima (r : ℕ) (two : Bool) :
    ∃ d : ℕ → ℕ, ∀ᶠ h in atTop, peak r h two = D r h two (d h) ∧
      ∀ j, D r h two j ≤ peak r h two := by
  have ex (h : ℕ) : ∃ d, 3*r < order r h →
      peak r h two = D r h two d ∧ ∀ j, D r h two j ≤ peak r h two := by
    by_cases hn : 3*r < order r h
    · obtain ⟨a,b⟩ := orders r h two hn.le
      have t := Diameter.P_greatest a b (by omega)
      obtain ⟨d,e⟩ := t.1
      exact ⟨d,fun _ => ⟨e,fun j => t.2 ⟨j,rfl⟩⟩⟩
    · exact ⟨0,by simp [hn]⟩
  choose d hd using ex
  exact ⟨d,((large r).eventually (eventually_gt_atTop (3*r))).mono fun h hh => hd h hh⟩
theorem localization (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool)
    (d : ℕ → ℕ) (hd : ∀ᶠ h in atTop, peak r h two = D r h two (d h) ∧
      ∀ j, D r h two j ≤ peak r h two) :
    Tendsto (fun h => (order r h:ℝ)^(r/2)*peak r h two) atTop (𝓝 (L r)) ∧
    Tendsto (fun h => window r h (d h)) atTop (𝓝 (u r)) := by
  have lo := fixed_window r hr he two (u r) (MaxProfile.u_pos r)
  have er := error r hr he two d
  have hi := (tendsto_const_nhds (x := L r)).add er
  rw [add_zero] at hi
  have m : Tendsto (fun h => (order r h:ℝ)^(r/2)*peak r h two) atTop (𝓝 (L r)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [hd] with h hh
      exact mul_le_mul_of_nonneg_left (hh.2 _) (by positivity)
    · filter_upwards [hd] with h hh
      rw [hh.1]
      linarith only [MaxProfile.profile_max r (show 0 ≤ window r h (d h) from (exp_pos _).le)]
  refine ⟨m,MaxProfile.tendsto_u r (Eventually.of_forall fun _ => (exp_pos _).le) ?_⟩
  have t := m.sub er
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [hd] with h hh
  rw [hh.1,sub_sub_cancel]
theorem peak_limit (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) :
    Tendsto (fun h => (order r h:ℝ)^r * (peak r h true - peak r h false)) atTop
      (𝓝 (q (2*r) (u r) * (2*u r / MaxProfile.s r - 3))) := by
  obtain ⟨d₀,a⟩ := maxima r false
  obtain ⟨d₂,b⟩ := maxima r true
  have x := day_limit r hr he d₀ (localization r hr he false d₀ a).2
  have y := day_limit r hr he d₂ (localization r hr he true d₂ b).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' x y ?_ ?_
  · filter_upwards [a,b] with h ah bh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← ah.1]
    exact sub_le_sub (bh.2 _) le_rfl
  · filter_upwards [a,b] with h ah bh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← bh.1]
    exact sub_le_sub le_rfl (ah.2 _)
theorem peak_strict (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) :
    ∀ᶠ h in atTop, peak r h true < peak r h false := by
  filter_upwards [(peak_limit r hr he).eventually_lt_const
    (MaxProfile.tie_negative (by omega : 0 < r))] with h hh
  apply sub_neg.mp
  exact neg_of_mul_neg_right hh (by positivity)
theorem reversal (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) (two : Bool) :
    ∀ᶠ h in atTop, Diameter.R (H r h two) (G r h two) = peak r h two := by
  obtain ⟨d,hd⟩ := maxima r two
  have a := (localization r hr he two d hd).1
  have b := (fixed_window r hr he two ((r:ℝ)/2) (by positivity)).neg
  have le : L r < -profile r ((r:ℝ)/2) := by
    apply lt_of_lt_of_eq (MaxProfile.opposite_larger (by omega : 0 < r))
    unfold profile
    ring
  filter_upwards [a.eventually_lt b le, (large r).eventually (eventually_gt_atTop (3*r))]
    with h hh hn
  obtain ⟨x,y⟩ := orders r h two hn.le
  have upper := (Diameter.P_greatest y x (by omega)).2
    (show probability (G r h two) (Diameter.deadline ((r:ℝ)/2) (order r h)) -
      probability (H r h two) (Diameter.deadline ((r:ℝ)/2) (order r h)) ∈ _ from ⟨_,rfl⟩)
  apply min_eq_left
  change peak r h two ≤ Diameter.P (G r h two) (H r h two)
  apply le_trans _ upper
  apply le_of_mul_le_mul_left _ (show 0 < (order r h:ℝ)^(r/2) by
    have : 0 < order r h := by omega
    positivity)
  unfold D at hh
  linarith only [hh]
theorem reversal_strict (r : ℕ) (hr : 4 ≤ r) (he : r%2=0) :
    ∀ᶠ h in atTop, Diameter.R (H r h true) (G r h true) <
      Diameter.R (H r h false) (G r h false) := by
  filter_upwards [reversal r hr he false,reversal r hr he true,peak_strict r hr he] with h a b c
  rwa [a,b]
end
end Coupon.SubsetTie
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
namespace Coupon.Diameter
open DrawBridge OmissionLimit MaxProfile Real Filter ProbabilityBridge
open scoped Topology
noncomputable section
def Uniform : Prop := ∀ (s : ℕ) {ε : ℝ}, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, ∀ (d b : ℕ) (g : List ℕ), s ≤ b → n = s+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) →
    |(n:ℝ)^((s:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) * term n g s b d - q s (exp (-center n d))| < ε
def Bounded : Prop := ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
  ∀ (d a b : ℕ) (g : List ℕ), s ≤ a → a ≤ b → n = a+b+g.sum →
    (∀ x ∈ g, 3 ≤ x) → (n:ℝ)^((s:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) * term n g a b d ≤ C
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
  (n:ℝ)^((m:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))-1) * |probability (pack m n) (deadline (m/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) n) -
    probability [n] (deadline (m/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) n)|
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
namespace Coupon.Consecutive
open Real Filter DrawBridge Diameter ProbabilityBridge MaxProfile OmissionLimit
open scoped Topology
noncomputable section
variable {g n d : ℕ} {ε : ℝ}
theorem common (G H : List ℕ) (h : H.count g ≤ G.count g) :
    ∃ shared xs ys, G.Perm (shared ++ xs) ∧ H.Perm (shared ++ ys) ∧ ys.count g = 0 := by
  generalize hN : H.count g = k at *
  induction k generalizing G H with
  | zero => exact ⟨[],G,H,List.Perm.refl _,List.Perm.refl _,hN⟩
  | succ k ih =>
    have hG : g ∈ G := List.count_pos_iff.mp (by omega)
    have hH : g ∈ H := List.count_pos_iff.mp (by omega)
    obtain ⟨sh,xs,ys,ex,ey,z⟩ := ih (G.erase g) (H.erase g)
      (by rw [List.count_erase_self]; omega) (by rw [List.count_erase_self]; omega)
    exact ⟨g::sh,xs,ys,(List.perm_cons_erase hG).trans (ex.cons g),
      (List.perm_cons_erase hH).trans (ey.cons g),z⟩
def W (g n : ℕ) := (-1:ℝ)^(g+1)*(n:ℝ)^(((g+1:ℕ):ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1)))
def main (_g n : ℕ) (c A Q : ℝ) := c * Q - Real.sqrt n * A
def repeatCount (g a b : ℕ) : ℕ := if a=g then (if a=b then 2 else 1) else 0
theorem sign_sq (g : ℕ) : (-1:ℝ)^g * (-1:ℝ)^g = 1 := by
  rw [← mul_pow]
  simp
theorem first_sign (g : ℕ) (hn : 0 < n) :
    W g n * (-1:ℝ)^g = -Real.sqrt n * (n:ℝ)^((g:ℝ)/2) := by
  have p : (0:ℝ) < n := by positivity
  rw [W,pow_succ,mul_right_comm, mul_right_comm _ (-1:ℝ), sign_sq, Real.sqrt_eq_rpow,
    show ((↑(g+1) : ℝ)/2) = 1/2 + g/2 by push_cast; ring, Real.rpow_add p]
  ring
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
        main g n (repeatCount (g+1) a b) A (q (g+1) (exp (-center n d)))| ≤ 2*ε := by
  have he := h.positive
  by_cases e : a = g
  · subst a
    let T := (n:ℝ)^((g:ℝ)/2) * term n x g b d
    have hp : 0 ≤ T := mul_nonneg (by positivity)
      (term_nonneg x g b n d (by omega) hab size)
    refine ⟨repeatCount g g b * T,mul_nonneg (by positivity) hp,?_,?_⟩
    · rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h.first b x hab size hx) (by positivity)
    · have eq : W g n * (factor g b * term n x g b d) =
          main g n (repeatCount (g+1) g b) (repeatCount g g b * T)
            (q (g+1) (exp (-center n d))) := by
        rw [factor,← mul_assoc,← mul_assoc,first_sign g h.order]
        unfold main T repeatCount
        simp only [show g ≠ g+1 by omega,ite_true,ite_false,Nat.cast_zero,zero_mul]
        split <;> push_cast <;> ring
      rw [eq,sub_self,abs_zero]
      positivity
  · refine ⟨0,le_rfl,by simp [repeatCount,e],?_⟩
    have err := head_error a b _ _ (h.next a b x (by omega) hab size hx)
    have eq := mul_le_mul_of_nonneg_left err (show 0 ≤ |(-1:ℝ)^(g+1)| from abs_nonneg _)
    rw [← abs_mul,mul_sub] at eq
    have sq (c z : ℝ) : (-1:ℝ)^(g+1) * (c * ((-1:ℝ)^(g+1) * z)) = c*z := by
      rw [mul_left_comm,← mul_assoc ((-1:ℝ)^(g+1)),sign_sq,one_mul]
    rw [sq,abs_pow,abs_neg,abs_one,one_pow,one_mul] at eq
    rw [main,mul_zero,sub_zero,repeatCount]
    convert eq using 3
    unfold W
    ring
theorem merges (hg : 3 ≤ g) (h : Bounds g n d ε)
    (sh : List ℕ) (b : ℕ) (xs : List ℕ)
    (hp : ∀ i ∈ sh, 3 ≤ i) (hx : ∀ i ∈ xs, g ≤ i) (hb : ∀ i ∈ xs, i ≤ b)
    (hn : n = sh.sum + (b+xs.sum)) :
    ∃ A : ℝ, 0 ≤ A ∧
      |A - DrawBridge.multiplicity g b xs * q g (exp (-center n d))| ≤ DrawBridge.multiplicity g b xs * ε ∧
      |W g n * comparison n sh d b xs -
        main g n (DrawBridge.multiplicity (g+1) b xs) A (q (g+1) (exp (-center n d)))| ≤
      xs.length * (2*ε) := by
  induction xs generalizing b with
  | nil => exact ⟨0,by simp [DrawBridge.multiplicity,comparison,main]⟩
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    have ht : ∀ i ∈ xs, g ≤ i := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    obtain ⟨A,pA,eA,tA⟩ := one hg h a b (sh ++ xs) (hx a List.mem_cons_self)
      (hb a List.mem_cons_self) (by rw [List.sum_append]; omega)
      (fun i hi => (List.mem_append.mp hi).elim (hp i) (fun hi => hg.trans (ht i hi)))
    obtain ⟨B,pB,eB,tB⟩ := ih (a+b) ht (fun i hi =>
      (hb i (List.mem_cons_of_mem _ hi)).trans (Nat.le_add_left _ _)) (by omega)
    refine ⟨A+B,add_nonneg pA pB,?_,?_⟩
    · rw [DrawBridge.multiplicity,Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add eA eB)
    · have add (c f Q : ℝ) : main g n (c+f) (A+B) Q =
          main g n c A Q + main g n f B Q := by unfold main; ring
      rw [comparison,mul_add,DrawBridge.multiplicity,Nat.cast_add,add,add_sub_add_comm,
        List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((xs.length:ℝ)*_)]
      exact (abs_add_le _ _).trans (add_le_add tA tB)
def reference (sh : List ℕ) (k d : ℕ) :=
  probability (sh ++ if k = 0 then [] else [k]) d
theorem count_error (k b : ℕ) (xs : List ℕ) (hx : ∀ i ∈ xs, 0 < i)
    (hb : ∀ i ∈ xs, i ≤ b) :
    0 ≤ ((b::xs).count k:ℝ) - DrawBridge.multiplicity k b xs ∧
      ((b::xs).count k:ℝ) - DrawBridge.multiplicity k b xs ≤ 1 := by
  obtain ⟨lo,hi⟩ := multiplicity_bound k b xs hx hb
  rw [sub_nonneg,sub_le_iff_le_add']
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
theorem side (hg : 3 ≤ g) (h : Bounds g n d ε) (sh xs : List ℕ)
    (hp : ∀ i ∈ sh, 3 ≤ i) (hx : ∀ i ∈ xs, g ≤ i) (hn : n = sh.sum + xs.sum) :
    ∃ A : ℝ, 0 ≤ A ∧ |A - xs.count g * q g (exp (-center n d))| ≤ xs.count g * ε ∧
      |W g n * (probability (sh ++ xs) d - reference sh xs.sum d) -
        main g n (xs.count (g+1)) A (q (g+1) (exp (-center n d)))| ≤
      n * (4*ε) := by
  have he := h.positive
  have p : (0:ℝ) < n := by exact_mod_cast h.order
  have pn := Real.sqrt_pos.mpr p
  by_cases nil : xs = []
  · subst xs
    exact ⟨0,by simp [reference,main]; positivity⟩
  obtain ⟨b,ys,e,hb⟩ := carrier xs nil
  have hh : ∀ i ∈ b::ys, g ≤ i := fun i hi => hx i (e.mem_iff.mpr hi)
  have ht : ∀ i ∈ ys, g ≤ i := fun i hi => hh i (List.mem_cons_of_mem _ hi)
  have hy : ∀ i ∈ ys, 0 < i := fun i hi => lt_of_lt_of_le (by omega : 0 < g) (ht i hi)
  have hb' := hh b List.mem_cons_self
  have u : xs.sum = b+ys.sum := by rw [e.sum_eq,List.sum_cons]
  have pos : 0 < xs.sum := by omega
  have eq : probability (sh ++ xs) d - reference sh xs.sum d = comparison n sh d b ys := by
    have r := signed_probabilities n sh b xs.sum ys [] (fun i hi =>
      lt_of_lt_of_le (by decide) (hp i hi))
      (fun i hi => lt_of_lt_of_le (by omega : 0 < g) (hh i hi))
      (by simpa using pos) hb (by simp) (by omega) (by simpa using hn) d
    have perm : (sh ++ xs).Perm (sh ++ b::ys) := e.append_left sh
    have pp : ∀ i ∈ sh ++ xs, 0 < i := fun i hi => (List.mem_append.mp hi).elim
      (fun a => lt_of_lt_of_le (by decide) (hp i a))
      (fun a => lt_of_lt_of_le (by omega : 0 < g) (hx i a))
    rw [reference,ite_eq_right pos.ne',probability_perm pp perm]
    simpa only [comparison,sub_zero] using r
  obtain ⟨A,pa,ea,ta⟩ := merges hg h sh b ys hp ht hb (by omega)
  let Q := q g (exp (-center n d))
  let R := q (g+1) (exp (-center n d))
  let c (j : ℕ) := ((b::ys).count j:ℝ) - DrawBridge.multiplicity j b ys
  have z (j : ℕ) : 0 ≤ c j ∧ c j ≤ 1 := count_error j b ys hy hb
  have qp : 0 ≤ Q := q_nonneg g (exp_pos _).le
  have rp : 0 ≤ R := q_nonneg (g+1) (exp_pos _).le
  have cq : c g * Q ≤ ε * Real.sqrt n :=
    (mul_le_of_le_one_left qp (z g).2).trans
      ((q_max g (exp_pos _).le).trans ((div_le_iff₀ pn).mp h.small))
  have cr : c (g+1) * R ≤ ε * n :=
    (mul_le_of_le_one_left rp (z _).2).trans
      ((q_max (g+1) (exp_pos _).le).trans ((div_le_iff₀ p).mp h.small'))
  have cq' : Real.sqrt n * (c g * Q) ≤ ε * n := by
    refine (mul_le_mul_of_nonneg_left cq pn.le).trans_eq ?_
    rw [mul_left_comm,Real.mul_self_sqrt p.le]
  have adj : |main g n (DrawBridge.multiplicity (g+1) b ys) A R -
      main g n ((b::ys).count (g+1)) (A+c g * Q) R| ≤ 2*ε*n := by
    have diff : main g n (DrawBridge.multiplicity (g+1) b ys) A R -
        main g n ((b::ys).count (g+1)) (A+c g * Q) R =
        Real.sqrt n * (c g * Q) - c (g+1) * R := by unfold main c; ring
    rw [diff]
    have t := mul_nonneg pn.le (mul_nonneg (z g).1 qp)
    have t' := mul_nonneg (z (g+1)).1 rp
    exact abs_le.mpr ⟨by linarith only [t,t',cq',cr],by linarith only [t,t',cq',cr]⟩
  rw [eq,e.count_eq,e.count_eq]
  refine ⟨A+c g*Q,add_nonneg pa (mul_nonneg (z g).1 qp),?_,?_⟩
  · change |A+c g*Q - _ * Q| ≤ _
    rw [show A+c g*Q - ((b::ys).count g:ℝ)*Q = A - DrawBridge.multiplicity g b ys * Q by
      unfold c; ring]
    exact ea.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp (z g).1) he.le)
  · have len : ys.length ≤ n := by
      have t := length_bound (m := 1) ys hy
      rw [Nat.mul_one] at t
      omega
    have le := mul_le_mul_of_nonneg_right (show (ys.length:ℝ) ≤ n by exact_mod_cast len)
      (show 0 ≤ 2*ε by positivity)
    refine (abs_sub_le _ (main g n (DrawBridge.multiplicity (g+1) b ys) A R) _).trans ?_
    exact (add_le_add (ta.trans le) adj).trans (by linarith)
theorem average {A Q : ℝ} {k : ℕ} (hp : 0 ≤ A) (hq : 0 ≤ Q) (he : 0 ≤ ε)
    (e : |A - k*Q| ≤ k*ε) :
    ∃ u : ℝ, 0 ≤ u ∧ |u-Q| ≤ ε ∧ A = (k:ℝ)*u := by
  by_cases h : k = 0
  · subst k
    simp at e
    exact ⟨Q,hq,by simp [he,e]⟩
  have p : (0:ℝ) < k := by positivity
  refine ⟨A/k,div_nonneg hp p.le,?_,(mul_div_cancel₀ _ p.ne').symm⟩
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm ε]
  exact e
theorem point (hg : 3 ≤ g) (h : Bounds g n d ε)
    (G H : List ℕ) (hG : admits g false n G) (hH : admits g false n H)
    (m : H.count g ≤ G.count g) :
    ∃ u : ℝ, 0 ≤ u ∧ |u - q g (exp (-center n d))| ≤ ε ∧
      |(-1:ℝ)^(g+1)*(n:ℝ)^(((g:ℝ)-1)/2)*(probability G d - probability H d) -
        (((G.count (g+1):ℝ)-H.count (g+1))/n * q (g+1) (exp (-center n d)) -
          ((G.count g:ℝ)-H.count g)/Real.sqrt n * u)| ≤ 8*ε := by
  obtain ⟨sh,xs,ys,e,f,z⟩ := common G H m
  have hx : ∀ i ∈ sh ++ xs, g ≤ i := fun i hi => (hG.2 i (e.mem_iff.mpr hi)).1
  have hy : ∀ i ∈ sh ++ ys, g ≤ i := fun i hi => (hH.2 i (f.mem_iff.mpr hi)).1
  have hp : ∀ i ∈ sh, 3 ≤ i := fun i hi => hg.trans (hx i (List.mem_append_left _ hi))
  have ex : n = sh.sum + xs.sum := by rw [← List.sum_append,← e.sum_eq,hG.1]
  have ey : n = sh.sum + ys.sum := by rw [← List.sum_append,← f.sum_eq,hH.1]
  obtain ⟨A,pa,ea,ta⟩ := side hg h sh xs hp (fun i hi => hx i (List.mem_append_right _ hi)) ex
  obtain ⟨B,_,eb,tb⟩ := side hg h sh ys hp (fun i hi => hy i (List.mem_append_right _ hi)) ey
  simp [z] at eb
  subst B
  obtain ⟨u,pu,eu,au⟩ := average pa (q_nonneg _ (exp_pos _).le) h.positive.le ea
  refine ⟨u,pu,eu,?_⟩
  have p : (0:ℝ) < n := by exact_mod_cast h.order
  have ps := Real.sqrt_pos.mpr p
  have sz : xs.sum = ys.sum := by omega
  rw [sz,au] at ta
  have le := (abs_sub _ _).trans (add_le_add ta tb)
  rw [sub_sub_sub_comm, ← mul_sub,sub_sub_sub_cancel_right] at le
  have eq (j : ℕ) : (G.count j:ℝ)-H.count j = (xs.count j:ℝ)-ys.count j := by
    rw [e.count_eq,f.count_eq,List.count_append,List.count_append]
    push_cast
    ring
  have scale : (-1:ℝ)^(g+1)*(n:ℝ)^(((g:ℝ)-1)/2) = W g n / n := by
    rw [W,show ((g:ℝ)-1)/2 = ((g+1:ℕ):ℝ)/2 - 1 by push_cast; ring,
      Real.rpow_sub_one p.ne', mul_div_assoc]
  rw [scale,probability_perm (fun i hi => lt_of_lt_of_le (by omega : 0 < g)
      (hG.2 i hi).1) e,probability_perm (fun i hi => lt_of_lt_of_le (by omega : 0 < g)
      (hH.2 i hi).1) f,eq,eq,z,Nat.cast_zero,sub_zero,div_mul_eq_mul_div]
  let R := q (g+1) (exp (-center n d))
  have correction : (((xs.count (g+1):ℝ)-ys.count (g+1))/n * R -
      (xs.count g:ℝ)/Real.sqrt n * u) =
      (main g n (xs.count (g+1)) (xs.count g * u) R -
        main g n (ys.count (g+1)) 0 R) / n := by
    have r : (xs.count g:ℝ)/Real.sqrt n = (xs.count g:ℝ)*Real.sqrt n/n := by
      rw [div_eq_div_iff ps.ne' p.ne',mul_assoc,Real.mul_self_sqrt p.le]
    rw [r]
    unfold main
    ring
  rw [correction,← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p]
  exact le.trans (by linarith)
theorem estimate (hg : 3 ≤ g) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G H : List ℕ,
      admits g false n G → admits g false n H → H.count g ≤ G.count g →
      ∀ d : ℕ, ∃ u : ℝ, 0 ≤ u ∧ |u - q g (exp (-center n d))| ≤ δ ∧
      |(-1:ℝ)^(g+1)*(n:ℝ)^(((g:ℝ)-1)/2)*(probability G d - probability H d) -
        (((G.count (g+1):ℝ)-H.count (g+1))/n * q (g+1) (exp (-center n d)) -
          ((G.count g:ℝ)-H.count g)/Real.sqrt n * u)| ≤ δ := by
  have he : 0 < δ/8 := by positivity
  obtain ⟨M,hM⟩ := GapUniform.uniform g he
  obtain ⟨N,hN⟩ := Diameter.single GapUniform.uniform GapUniform.bounded (g+1) he
  have k : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have f := (tendsto_const_nhds (x := q g (g/2))).div_atTop (Real.tendsto_sqrt_atTop.comp k)
  have t := (tendsto_const_nhds (x := q (g+1) (((g+1:ℕ):ℝ)/2))).div_atTop k
  obtain ⟨K,hK⟩ := eventually_atTop.1 (f.eventually_lt_const he)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (t.eventually_lt_const he)
  refine ⟨M+N+K+L+1,?_⟩
  intro n hn G H hG hH m d
  have h : Bounds g n d (δ/8) := ⟨by omega,he,fun b x u v w =>
    (hM n (by omega) d b x u v w).le, hN n (by omega) d,
    (hK n (by omega)).le, (hL n (by omega)).le⟩
  obtain ⟨u,p,a,b⟩ := point hg h G H hG hH m
  exact ⟨u,p,a.trans (by linarith),b.trans (by linarith)⟩
end
end Coupon.Consecutive
namespace Coupon.Strict
open Diameter ProbabilityBridge DrawBridge
noncomputable section
variable {n r d : ℕ} {G H : List ℕ}
theorem term_positive (p : List ℕ) (a b : ℕ)
    (hp : ∀ i ∈ p, 0 < i) (ha : 0 < a) (hb : a ≤ b)
    (hn : n = a+b+p.sum) (hd : n ≤ d) : 0 < term n p a b d := by
  have hp' := TailKernel.kernel_pos p (a+b) a d (by omega) (by omega) (by omega)
  rw [show a+b-2*a = b-a by omega] at hp'
  rw [term_eq_coefficient p a b n d hp ha hb hn]
  have : 0 < n := by omega
  exact div_pos hp' (by positivity)
theorem compare_even (p x : List ℕ) (b : ℕ) (hp : ∀ i ∈ p, 0 < i)
    (hx : ∀ i ∈ x, 0 < i ∧ Even i) (hb : ∀ i ∈ x, i ≤ b)
    (hn : n = p.sum + (b+x.sum)) (d : ℕ) :
    0 ≤ comparison n p d b x ∧ (n ≤ d → x ≠ [] → 0 < comparison n p d b x) := by
  induction x generalizing b with
  | nil => simp [comparison]
  | cons a x ih =>
    obtain ⟨ha,ea⟩ := hx a List.mem_cons_self
    have ab := hb a List.mem_cons_self
    have hxt : ∀ i ∈ x, 0 < i ∧ Even i := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    have hbt : ∀ i ∈ x, i ≤ a+b := by
      intro i hi
      have := hb i (List.mem_cons_of_mem _ hi)
      omega
    rw [List.sum_cons] at hn
    have tail := (ih (a+b) hxt hbt (by omega)).1
    have size : n = a+b+(p++x).sum := by rw [List.sum_append]; omega
    have coef : 0 < factor a b := by
      rw [factor, ea.neg_one_pow,one_mul]
      split <;> norm_num
    rw [comparison]
    refine ⟨add_nonneg (mul_nonneg coef.le
      (term_nonneg _ _ _ _ _ ha ab size)) tail, ?_⟩
    intro hd _
    have pos : ∀ i ∈ p++x, 0 < i := fun i hi =>
      (List.mem_append.mp hi).elim (hp i) (fun e => (hxt i e).1)
    exact add_pos_of_pos_of_nonneg (mul_pos coef
      (term_positive _ _ _ pos ha ab size hd)) tail
theorem contract (p x : List ℕ) (hp : ∀ i ∈ p, 0 < i)
    (hx : ∀ i ∈ x, 0 < i ∧ Even i) (hne : x ≠ []) (d : ℕ) :
    probability (p++[x.sum]) d ≤ probability (p++x) d ∧
    (p.sum+x.sum ≤ d → x ≠ [x.sum] →
      probability (p++[x.sum]) d < probability (p++x) d) := by
  have total : 0 < x.sum := by
    cases x with
    | nil => contradiction
    | cons i x =>
      rw [List.sum_cons]
      exact Nat.add_pos_left (hx i List.mem_cons_self).1 _
  have single : ∀ i ∈ [x.sum], 0 < i := by simpa using total
  obtain ⟨b,c,u,v,ex,ey,hb,_,diff⟩ := residual_pair p x [x.sum] hp
    (fun i hi => (hx i hi).1) single hne (by simp)
  have eq : c::v = [x.sum] := List.perm_singleton.mp ey.symm
  have ev := (List.cons.inj eq).2
  subst v
  have sub := compare_even (n:=p.sum+x.sum) p u b hp
    (fun i hi => hx i (ex.mem_iff.mpr (List.mem_cons_of_mem _ hi))) hb
    (by rw [ex.sum_eq,List.sum_cons]) d
  have difference := diff d
  rw [show comparison (p.sum+x.sum) p d c [] = 0 by rfl, sub_zero] at difference
  rw [← sub_nonneg, ← sub_pos, difference]
  refine ⟨sub.1, fun hd h => sub.2 hd ?_⟩
  intro e
  subst u
  apply h
  rw [List.perm_singleton.mp ex]
  simp
theorem copies (q : ℕ) (hq : q ≤ G.count r) :
    ∃ x : List ℕ, G.Perm (List.replicate q r ++ x) := by
  induction q generalizing G with
  | zero => exact ⟨G,by simp⟩
  | succ q ih =>
    have e := List.perm_cons_erase (List.count_pos_iff.mp (show 0 < G.count r by omega))
    rw [e.count_eq,List.count_cons_self] at hq
    obtain ⟨x,hx⟩ := ih (show q ≤ (G.erase r).count r by omega)
    exact ⟨x,by rw [List.replicate_succ,List.cons_append]; exact e.trans (hx.cons r)⟩
theorem split_short (hr : 4 ≤ r) (he : r%2=0)
    (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r) :
    ∃ p l x : List ℕ, p = List.replicate (H.count r) r ∧
      H.Perm (p++l) ∧ G.Perm ((p++[r])++x) ∧ x ≠ [] ∧
      (∀ i ∈ p, i = r) ∧ (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧
      n = p.sum+l.sum ∧ l.sum = r+x.sum ∧ l.count (r+2) = H.count (r+2) := by
  let p := List.replicate (H.count r) r
  obtain ⟨l,hl⟩ := copies (G:=H) (r:=r) (H.count r) le_rfl
  obtain ⟨z,hz⟩ := copies (G:=G) (r:=r) (H.count r) gt.le
  have tz : r ∈ z := by
    rw [hz.count_eq,List.count_append,List.count_replicate_self] at gt
    exact List.count_pos_iff.mp (by omega)
  let x := z.erase r
  have px : G.Perm ((p++[r])++x) := by
    rw [List.append_assoc,List.singleton_append]
    exact hz.trans ((List.perm_cons_erase tz).append_left p)
  have none : l.count r = 0 := by
    have e := hl.count_eq r
    rw [List.count_append,List.count_replicate_self] at e
    omega
  have legal : ∀ i ∈ l, r+2 ≤ i ∧ i%2=0 := by
    intro i hi
    obtain ⟨low,par⟩ := hh.2 i (hl.mem_iff.mpr (List.mem_append_right _ hi))
    have ei := Nat.even_iff.mp (par rfl)
    have ne : i ≠ r := fun e => (List.count_pos_iff.mpr (e ▸ hi : r ∈ l)).ne' none
    omega
  have sz : n = p.sum+l.sum := by rw [← List.sum_append,← hl.sum_eq,hh.1]
  have sx : l.sum = r+x.sum := by
    have e := hg.1
    rw [px.sum_eq,List.sum_append,List.sum_append,List.sum_singleton] at e
    omega
  have nz : x ≠ [] := by
    intro e
    rw [e,List.sum_nil,add_zero] at sx
    cases l with
    | nil => rw [List.sum_nil] at sx; omega
    | cons i l =>
      have low := (legal i List.mem_cons_self).1
      rw [List.sum_cons] at sx
      omega
  refine ⟨p,l,x,rfl,hl,px,nz,fun i hi => (List.mem_replicate.mp hi).2,legal,sz,sx,?_⟩
  rw [hl.count_eq,List.count_append]
  simp [List.count_replicate]
theorem optimal_shape (hr : 4 ≤ r) (he : r%2=0)
    (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r)
    (hd : n ≤ d)
    (best : ∀ U, admits r true n U → H.count r < U.count r → probability G d ≤ probability U d) :
    ∃ p l : List ℕ, p=List.replicate (H.count r) r ∧ H.Perm (p++l) ∧
      G.Perm (p++[r,l.sum-r]) ∧ (∀ i ∈ p, i=r) ∧
      (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧ n=p.sum+l.sum ∧ l.count (r+2)=H.count (r+2) ∧
      ∀ t, probability H t - probability G t =
        probability (p++l) t - probability (p++[r,l.sum-r]) t := by
  obtain ⟨p,l,x,ep,eh,eg,nx,sp,sl,sz,sx,cnt⟩ := split_short hr he hg hh gt
  have gp : ∀ i ∈ G, 0 < i := fun i hi => (show 0 < r by omega).trans_le (hg.2 i hi).1
  have hp : ∀ i ∈ H, 0 < i := fun i hi => (show 0 < r by omega).trans_le (hh.2 i hi).1
  have pre : ∀ i ∈ p++[r], 0 < i := fun i hi =>
    gp i (eg.mem_iff.mpr (List.mem_append_left _ hi))
  have suf : ∀ i ∈ x, r ≤ i ∧ Even i := by
    intro i hi
    have q := hg.2 i (eg.mem_iff.mpr (List.mem_append_right _ hi))
    exact ⟨q.1,q.2 rfl⟩
  have low : r ≤ x.sum := by
    cases x with
    | nil => contradiction
    | cons a x =>
      have := (suf a List.mem_cons_self).1
      rw [List.sum_cons]
      omega
  have parity : Even x.sum := by
    suffices ∀ z : List ℕ, (∀ i ∈ z, Even i) → Even z.sum from
      this x (fun i hi => (suf i hi).2)
    intro z hz
    induction z with
    | nil => exact ⟨0,rfl⟩
    | cons i z ih =>
      rw [List.sum_cons]
      exact (hz i List.mem_cons_self).add (ih (fun j hj => hz j (List.mem_cons_of_mem _ hj)))
  have total : (p++[r]).sum + x.sum = n := by
    rw [← List.sum_append,← eg.sum_eq,hg.1]
  have legal : admits r true n ((p++[r])++[x.sum]) := by
    refine ⟨by rw [List.sum_append,List.sum_singleton,total],?_⟩
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · exact hg.2 i (eg.mem_iff.mpr (List.mem_append_left _ a))
    · rw [List.mem_singleton] at a
      subst i
      exact ⟨low,fun _ => parity⟩
  have extra : H.count r < ((p++[r])++[x.sum]).count r := by
    rw [ep,List.count_append,List.count_append,List.count_replicate_self]
    simp
    omega
  have one : x = [x.sum] := by
    by_contra ne
    have less := (contract _ x pre
      (fun i hi => ⟨(show 0 < r by omega).trans_le (suf i hi).1,(suf i hi).2⟩) nx d).2
      (total.trans_le hd) ne
    have b := best _ legal extra
    rw [probability_perm gp eg] at b
    exact less.not_ge b
  have e : G.Perm (p++[r,l.sum-r]) := by
    rw [sx,Nat.add_sub_cancel_left]
    rw [one,List.append_assoc,List.singleton_append] at eg
    exact eg
  refine ⟨p,l,ep,eh,e,sp,sl,sz,cnt,fun t => ?_⟩
  rw [probability_perm gp e,probability_perm hp eh]
theorem global_shape (hr : 4 ≤ r) (he : r%2=0)
    (hg : admits r true n G) (hh : admits r true n H) (gt : H.count r < G.count r)
    (hd : n ≤ d)
    (global : ∀ g h, admits r true n g → admits r true n h → h.count r < g.count r →
      P h g ≤ P H G)
    (peak : P H G = probability H d - probability G d) :
    ∃ p l : List ℕ, p=List.replicate (H.count r) r ∧ H.Perm (p++l) ∧
      G.Perm (p++[r,l.sum-r]) ∧ (∀ i ∈ p, i=r) ∧
      (∀ i ∈ l, r+2 ≤ i ∧ i%2=0) ∧ n=p.sum+l.sum ∧ l.count (r+2)=H.count (r+2) ∧
      ∀ t, probability H t - probability G t =
        probability (p++l) t - probability (p++[r,l.sum-r]) t := by
  refine optimal_shape hr he hg hh gt hd ?_
  intro u hu qu
  have pn : 0 < n := by
    have h : r ∈ G := List.count_pos_iff.mp (by omega)
    obtain ⟨a,b,e⟩ := List.append_of_mem h
    rw [← hg.1,e,List.sum_append,List.sum_cons]
    omega
  have lower : probability H d - probability u d ≤ P H u :=
    (P_greatest hh.1 hu.1 pn).2 ⟨d,rfl⟩
  have upper := global u H hu hh qu
  linarith
end
end Coupon.Strict
