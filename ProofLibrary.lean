module
public import ProofDependencies1
@[expose] public section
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
section
open Filter Set Topology
namespace Coupon.MaxProfile
noncomputable def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j : ℝ) / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) * Real.exp (-x)
noncomputable def s (r : ℕ) : ℝ := (r : ℝ) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))
noncomputable def u (r : ℕ) : ℝ := (3 * s r + Real.sqrt (s r * (s r + 16))) / (@OfNat.ofNat ℝ (nat_lit 4) (@instOfNatAtLeastTwo ℝ (nat_lit 4) Real.instNatCast Coupon.LogSwitch.U._proof_1))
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
namespace Coupon.EvenGap
open DrawBridge Diameter MaxProfile Real ProbabilityBridge OmissionLimit Filter
open scoped Topology
noncomputable section
variable {r n d b : ℕ} {g h p xs ys : List ℕ}
theorem cut (a k : ℕ) (hk : k ≤ g.count a) :
    ∃ xs : List ℕ, g.Perm (List.replicate k a ++ xs) := by
  induction k generalizing g with
  | zero => exact ⟨g, by simp⟩
  | succ k ih =>
    have e := List.perm_cons_erase (List.count_pos_iff.mp (show 0 < g.count a by omega))
    rw [e.count_eq, List.count_cons_self] at hk
    obtain ⟨xs, hxs⟩ := ih (show k ≤ (g.erase a).count a by omega)
    exact ⟨xs, by rw [List.replicate_succ, List.cons_append]; exact e.trans (hxs.cons a)⟩
theorem shortest_exact (hr : 0 < r) (big : r < b + xs.sum)
    (hx : ∀ i ∈ b::xs, r ≤ i) (hb : ∀ i ∈ xs, i ≤ b) :
    DrawBridge.multiplicity r b xs = (b::xs).count r := by
  have hp : ∀ i ∈ xs, 0 < i := fun i hi => hr.trans_le (hx i (List.mem_cons_of_mem _ hi))
  have hbr := hx b List.mem_cons_self
  cases xs with
  | nil =>
    rw [List.sum_nil, add_zero] at big
    simp [DrawBridge.multiplicity, big.ne']
  | cons a xs =>
    have ha := hp a List.mem_cons_self
    have hlt : ∀ i ∈ xs, i < a + b := by
      intro i hi
      have := hb i (List.mem_cons_of_mem _ hi)
      omega
    have h₁ := hx a (by simp)
    have h₂ := hb a List.mem_cons_self
    rw [DrawBridge.multiplicity, strict_carrier r (a+b) xs hlt, List.count_cons, List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> omega
theorem split_pair (hr : 4 ≤ r) (hg : admits r true n g) (hh : admits r true n h)
    (hpg : g.Perm (p ++ xs)) (hph : h.Perm (p ++ ys)) (ne : ys ≠ []) :
    ∃ b c x y, xs.Perm (b::x) ∧ ys.Perm (c::y) ∧
      (∀ i ∈ x, i ≤ b) ∧ (∀ i ∈ y, i ≤ c) ∧
      n = p.sum + (b + x.sum) ∧ n = p.sum + (c + y.sum) ∧
      ∀ d, probability h d - probability g d =
        comparison n p d c y - comparison n p d b x := by
  have gp : ∀ i ∈ g, 0 < i := fun i hi => (show 0 < r by omega).trans_le (hg.2 i hi).1
  have hp : ∀ i ∈ h, 0 < i := fun i hi => (show 0 < r by omega).trans_le (hh.2 i hi).1
  have eqg := hg.1
  have eqh := hh.1
  rw [hpg.sum_eq, List.sum_append] at eqg
  rw [hph.sum_eq, List.sum_append] at eqh
  obtain ⟨c,b,y,x,ey,ex,cy,bx,H⟩ := residual_pair p ys xs
    (fun i hi => hp i (hph.mem_iff.mpr (List.mem_append_left _ hi)))
    (fun i hi => hp i (hph.mem_iff.mpr (List.mem_append_right _ hi)))
    (fun i hi => gp i (hpg.mem_iff.mpr (List.mem_append_right _ hi))) ne (by omega)
  refine ⟨b,c,x,y,ex,ey,bx,cy,?_,?_,?_⟩
  · rw [← List.sum_cons, ← ex.sum_eq, eqg]
  · rw [← List.sum_cons, ← ey.sum_eq, eqh]
  intro d
  rw [probability_perm hp hph, probability_perm gp hpg, H, eqh]
def good (r : ℕ) (xs : List ℕ) : Prop := ∀ i ∈ xs, r ≤ i ∧ Even i
theorem good_of_perm (hg : admits r true n g) (e : g.Perm (p ++ xs)) : good r xs := by
  intro i hi
  have ha := hg.2 i (e.mem_iff.mpr (List.mem_append_right _ hi))
  exact ⟨ha.1, ha.2 rfl⟩
theorem good_next (he : Even r) (hg : good r xs) (h : xs.count r = 0) : good (r+2) xs := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := hg i hi
  have hn : r ≠ i := by
    intro eq
    subst i
    exact (List.count_pos_iff.mpr hi).ne' h
  exact ⟨by rw [Nat.even_iff] at he h₂; omega,h₂⟩
theorem good_pos (hr : 4 ≤ r) (hx : good r xs) : ∀ i ∈ xs, 3 ≤ i :=
  fun i hi => (show 3 ≤ r by omega).trans (hx i hi).1
theorem len (hr : 4 ≤ r) (hx : good r xs) (hn : n = p.sum + (b + xs.sum)) :
    xs.length ≤ n := by
  have h := length_bound (m:=1) xs (fun i hi => (show 1 ≤ r by omega).trans (hx i hi).1)
  rw [Nat.mul_one] at h
  omega
variable {X A B Q e : ℝ}
def band (r n d : ℕ) (X A B Q e : ℝ) : Prop :=
  ∀ (a b : ℕ) (z : List ℕ), r ≤ a → Even a → a ≤ b → n = a+b+z.sum →
    (∀ i ∈ z, 3 ≤ i) →
    (if a=r then A else 0) + (if a=r+2 then Q else 0) - e ≤ X * term n z a b d ∧
    X * term n z a b d ≤ (if a=r then B else 0) + (if a=r+2 then Q else 0) + e
theorem weight (a b : ℕ) (ha : Even a) (he : 0 ≤ e) {T : ℝ}
    (h : (if a=r then A else 0) + (if a=r+2 then Q else 0) - e ≤ T ∧
      T ≤ (if a=r then B else 0) + (if a=r+2 then Q else 0) + e) :
    let k := fun i => (↑(if a=i then (if a=b then 2 else 1) else 0 : ℕ) : ℝ)
    k r * A + k (r+2) * Q - 2*e ≤ factor a b * T ∧
    factor a b * T ≤ k r * B + k (r+2) * Q + 2*e := by
  dsimp only [factor]
  rw [ha.neg_one_pow, one_mul]
  split_ifs at h ⊢ <;> push_cast <;> constructor <;> linarith
theorem sum_band (hr : 4 ≤ r) (he : 0 ≤ e) (H : band r n d X A B Q e)
    (hp : ∀ i ∈ p, 3 ≤ i) (hx : good r xs) (hb : ∀ i ∈ xs, i ≤ b)
    (hn : n = p.sum + (b + xs.sum)) :
    (DrawBridge.multiplicity r b xs : ℝ) * A + (DrawBridge.multiplicity (r+2) b xs : ℝ) * Q -
        xs.length * (2*e) ≤ X * comparison n p d b xs ∧
    X * comparison n p d b xs ≤ (DrawBridge.multiplicity r b xs : ℝ) * B +
        (DrawBridge.multiplicity (r+2) b xs : ℝ) * Q + xs.length * (2*e) := by
  induction xs generalizing b with
  | nil => simp [comparison, DrawBridge.multiplicity]
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    have ha := hx a List.mem_cons_self
    have ht : good r xs := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    have h₁ := weight a b ha.2 he (H a b (p ++ xs) ha.1 ha.2 (hb a List.mem_cons_self)
      (by rw [List.sum_append]; omega)
      (fun i hi => (List.mem_append.mp hi).elim (hp i) (good_pos hr ht i)))
    have h₂ := ih (b:=a+b) ht (fun i hi =>
      (hb i (List.mem_cons_of_mem _ hi)).trans (Nat.le_add_left _ _)) (by omega)
    rw [comparison, mul_add, mul_left_comm X (factor _ _), DrawBridge.multiplicity, DrawBridge.multiplicity,
      List.length_cons]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
theorem shift (r : ℕ) (hn : 0 < n) :
    (n:ℝ)^((↑(r+2) : ℝ)/2) = (n:ℝ)^((r:ℝ)/2) * n := by
  rw [show (↑(r + 2) : ℝ) / 2 = (r:ℝ)/2 + 1 by push_cast; ring, Real.rpow_add_one (by positivity)]
def base (n d : ℕ) := exp (-center n d)
def scale (r n : ℕ) := (n:ℝ)^((r:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1)))
theorem asymptotic_band (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d,
      band r n d (scale r n) (max (q r (base n d) - δ) 0) (q r (base n d) + δ)
        (q (r+2) (base n d) / n) (δ / n) := by
  obtain ⟨M,hM⟩ := hu r hd
  obtain ⟨K,hK⟩ := single hu hb (r+2) hd
  refine ⟨M+K+1, ?_⟩
  intro n hn d a b z ha ea hab hsum hz
  have np : 0 < n := by omega
  have pn : (0:ℝ) < n := by positivity
  have de : 0 ≤ δ / n := by positivity
  unfold scale base
  by_cases eq : a = r
  · subst a
    simp only [ite_true, ite_eq_right (by omega : r ≠ r+2), add_zero]
    have hh := abs_lt.mp (hM n (by omega) d b z hab hsum hz)
    have h0 := mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^((r:ℝ)/2))
      (term_nonneg z r b n d (by omega) hab hsum)
    constructor
    · apply sub_le_iff_le_add.mpr
      exact max_le (by linarith) (by linarith)
    linarith
  have ha' : r+2 ≤ a := by rw [Nat.even_iff] at ea he; omega
  have h := hK n (by omega) d a b z ha' hab hsum hz
  rw [shift r np, mul_right_comm, abs_le] at h
  simp only [ite_eq_right eq, zero_add]
  split_ifs at h ⊢ <;> constructor <;> field_simp <;> linarith
theorem carrier_band (hr : 4 ≤ r) (he : 0 ≤ e) (hq : 0 ≤ Q) (H : band r n d X A B Q e)
    (hp : ∀ i ∈ p, 3 ≤ i) (hx : good r (b::xs)) (hb : ∀ i ∈ xs, i ≤ b)
    (hn : n = p.sum + (b + xs.sum)) (big : r < b + xs.sum) :
    ((b::xs).count r : ℝ)*A + ((b::xs).count (r+2) : ℝ)*Q - (Q+2*n*e) ≤
      X * comparison n p d b xs ∧
    X * comparison n p d b xs ≤
      ((b::xs).count r : ℝ)*B + ((b::xs).count (r+2) : ℝ)*Q + 2*n*e := by
  have ht : good r xs := fun i hi => hx i (List.mem_cons_of_mem _ hi)
  have h := sum_band hr he H hp ht hb hn
  rw [shortest_exact (by omega : 0 < r) big (fun i hi => (hx i hi).1) hb] at h
  obtain ⟨lo,hi⟩ := multiplicity_bound (r+2) b xs
    (fun i hi => (show 0 < r by omega).trans_le (ht i hi).1) hb
  have u : (DrawBridge.multiplicity (r+2) b xs : ℝ) ≤ (b::xs).count (r+2) := by exact_mod_cast lo
  have v : ((b::xs).count (r+2) : ℝ) ≤ (DrawBridge.multiplicity (r+2) b xs : ℝ) + 1 := by exact_mod_cast hi
  have t := mul_le_mul_of_nonneg_right
    (show (xs.length : ℝ) ≤ n by exact_mod_cast len hr ht hn) he
  constructor
  · linarith only [h.1,t,mul_le_mul_of_nonneg_right v hq]
  · linarith only [h.2,t,mul_le_mul_of_nonneg_right u hq]
def delta (r : ℕ) (g h : List ℕ) : ℕ := g.count r - h.count r
def signedNext (r : ℕ) (g h : List ℕ) : ℝ :=
  (h.count (r+2) : ℝ) - (g.count (r+2) : ℝ)
theorem oriented_band (hr : 4 ≤ r) (he : 0 ≤ e) (hq : 0 ≤ Q) (H : band r n d X A B Q e)
    (hg : admits r true n g) (hh : admits r true n h) (gt : h.count r < g.count r) :
    signedNext r g h * Q - (delta r g h : ℝ)*B - (Q+4*n*e) ≤
      X * (probability h d - probability g d) ∧
    X * (probability h d - probability g d) ≤
      signedNext r g h * Q - (delta r g h : ℝ)*A + (Q+4*n*e) := by
  let t := List.replicate (h.count r) r
  obtain ⟨u,eu⟩ := cut r _ gt.le
  obtain ⟨v,ev⟩ := cut r _ (le_refl (h.count r))
  change g.Perm (t ++ u) at eu
  change h.Perm (t ++ v) at ev
  have ct : t.count r = h.count r := List.count_replicate_self
  have cs : t.count (r+2) = 0 := by simp [t,List.count_replicate]
  have cr : v.count r = 0 := by
    have e' := ev.count_eq r
    rw [List.count_append,ct] at e'
    omega
  have cu : u.count r = delta r g h := by
    rw [delta,eu.count_eq,List.count_append,ct]
    omega
  have uv : u.sum = v.sum := by
    have h' := hg.1.trans hh.1.symm
    rw [eu.sum_eq,ev.sum_eq,List.sum_append,List.sum_append] at h'
    omega
  have up : 0 < u.sum := by
    have pos : 0 < u.count r := by rw [cu, delta]; omega
    obtain ⟨l,z,hz⟩ := List.append_of_mem (List.count_pos_iff.mp pos)
    rw [hz,List.sum_append,List.sum_cons]
    omega
  have ne : v ≠ [] := by intro h'; rw [h',List.sum_nil] at uv; omega
  obtain ⟨b,c,x,y,ex,ey,hx,hy,nx,ny,eq⟩ := split_pair hr hg hh eu ev ne
  have eg := eu.trans (ex.append_left t)
  have eh := ev.trans (ey.append_left t)
  have gx := good_of_perm hg eg
  have gy := good_of_perm hh eh
  have hp : ∀ i ∈ t, 3 ≤ i := by
    intro i hi
    have := (hg.2 i (eg.mem_iff.mpr (List.mem_append_left _ hi))).1
    omega
  have hcy : r < c + y.sum := by
    have hc := (gy c List.mem_cons_self).1
    have hne : c ≠ r := by
      intro h'
      subst c
      rw [ey.count_eq,List.count_cons_self] at cr
      omega
    omega
  have hbx : r < b + x.sum := by omega
  have G := carrier_band hr he hq H hp gx hx nx hbx
  have J := carrier_band hr he hq H hp gy hy ny hcy
  have cg : (b::x).count (r+2) = g.count (r+2) := by
    rw [eg.count_eq,List.count_append,cs,zero_add]
  have ch : (c::y).count (r+2) = h.count (r+2) := by
    rw [eh.count_eq,List.count_append,cs,zero_add]
  rw [← ex.count_eq r,cu,cg] at G
  rw [← ey.count_eq r,cr,ch,Nat.cast_zero,zero_mul,zero_add,zero_mul,zero_add] at J
  rw [eq d, mul_sub,signedNext]
  constructor <;> linarith only [G.1,G.2,J.1,J.2]
def value (r n d : ℕ) (g h : List ℕ) :=
  scale r n * (probability h d - probability g d)
def model (r n d : ℕ) (g h : List ℕ) (k : ℕ) :=
  (signedNext r g h / n) * q (r+2) (base n d) - (k:ℝ) * q r (base n d)
theorem two_counts (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ),
      admits r true n g → admits r true n h → h.count r < g.count r →
      value r n d g h ≤ model r n d g h (min (delta r g h) 2) + ε ∧
      (delta r g h = 1 → model r n d g h 1 - ε ≤ value r n d g h) := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := asymptotic_band hu hb hr he hd
  have ht := (tendsto_const_nhds (x := q (r+2) ((↑(r+2):ℝ)/2))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually_lt_const hd)
  refine ⟨M+K+1, ?_⟩
  intro n hn d g h hg hh gt
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < base n d := exp_pos _
  have hq := q_nonneg (r+2) hpos.le
  have qsmall : q (r+2) (base n d) / n < δ :=
    (div_le_div_of_nonneg_right (q_max _ hpos.le) pn.le).trans_lt (hK n (by omega))
  obtain ⟨lo,hi⟩ := oriented_band hr (div_nonneg hd.le pn.le)
    (div_nonneg hq pn.le) (hM n (by omega) d) hg hh gt
  have hfour : 4 * (n:ℝ) * (δ / n) = 4 * δ := by field_simp
  have hnext : signedNext r g h * (q (r+2) (base n d) / n) =
      (signedNext r g h / n) * q (r+2) (base n d) := by ring
  rw [hfour, hnext] at lo hi
  have hs : 7*δ ≤ ε := by unfold δ; linarith
  unfold value model
  constructor
  · let k := min (delta r g h) 2
    have h1 : (k:ℝ) ≤ delta r g h := by exact_mod_cast min_le_left _ _
    have h2 : (k:ℝ) ≤ 2 := by exact_mod_cast min_le_right _ _
    have h3 := mul_le_mul_of_nonneg_right h1 (le_max_right (q r (base n d) - δ) 0)
    have h4 := mul_le_mul_of_nonneg_left (le_max_left (q r (base n d) - δ) 0)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    linarith only [hi,h3,h4,qsmall,hs,mul_le_mul_of_nonneg_right h2 hd.le]
  · intro eq
    rw [eq,Nat.cast_one] at lo
    rw [Nat.cast_one]
    linarith only [lo,qsmall,hs,hd]
theorem envelope (hu : Uniform) (hb : Bounded) (hr : 4 ≤ r) (he : Even r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ),
      admits r true n g → admits r true n h → h.count r < g.count r →
      value r n d g h ≤ ((h.count (r+2):ℝ) / n) * q (r+2) (base n d)
        - q r (base n d) + ε := by
  obtain ⟨N,hN⟩ := two_counts hu hb hr he hε
  refine ⟨N, ?_⟩
  intro n hn d g h hg hh gt
  apply (hN n hn d g h hg hh gt).1.trans
  have hq : 0 < base n d := exp_pos _
  have h1 : (1:ℝ) ≤ (min (delta r g h) 2 : ℕ) := by
    exact_mod_cast (show 1 ≤ min (delta r g h) 2 by unfold delta; omega)
  have h2 : signedNext r g h ≤ h.count (r+2) :=
    sub_le_self _ (Nat.cast_nonneg _)
  unfold model
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)) (q_nonneg _ hq.le))
    (le_mul_of_one_le_left (q_nonneg _ hq.le) h1)) le_rfl
theorem comparison_nonneg (hr : 4 ≤ r) (hx : good r xs) (hb : ∀ i ∈ xs, i ≤ b)
    (hn : n = p.sum + (b + xs.sum)) : 0 ≤ comparison n p d b xs := by
  induction xs generalizing b with
  | nil => rw [comparison]
  | cons a xs ih =>
    rw [List.sum_cons] at hn
    obtain ⟨ha,ea⟩ := hx a List.mem_cons_self
    have h0 := term_nonneg (p ++ xs) a b n d (by omega) (hb _ List.mem_cons_self)
      (by rw [List.sum_append]; omega)
    rw [comparison,factor,ea.neg_one_pow,one_mul]
    apply add_nonneg (mul_nonneg (by split <;> norm_num) h0)
    exact ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))
      (fun i hi => (hb i (List.mem_cons_of_mem _ hi)).trans (Nat.le_add_left _ _)) (by omega)
theorem cut_two (eq : g.count r = h.count r) (le : h.count (r+2) ≤ g.count (r+2)) :
    ∃ p u v : List ℕ, g.Perm (p ++ u) ∧ h.Perm (p ++ v) ∧
      v.count r = 0 ∧ v.count (r+2) = 0 := by
  obtain ⟨x,ex⟩ := cut r _ eq.ge
  obtain ⟨y,ey⟩ := cut r _ (le_refl (h.count r))
  have zx : (List.replicate (h.count r) r).count (r+2) = 0 := by simp [List.count_replicate]
  rw [ex.count_eq,ey.count_eq,List.count_append,List.count_append,zx,zero_add,zero_add] at le
  obtain ⟨u,eu⟩ := cut (r+2) _ le
  obtain ⟨v,ev⟩ := cut (r+2) _ (le_refl (y.count (r+2)))
  let p := List.replicate (h.count r) r ++ List.replicate (y.count (r+2)) (r+2)
  refine ⟨p,u,v,?_,?_,?_,?_⟩
  · unfold p
    rw [List.append_assoc]
    exact ex.trans (eu.append_left _)
  · unfold p
    rw [List.append_assoc]
    exact ey.trans (ev.append_left _)
  · have count := ey.count_eq r
    rw [List.count_append,List.count_replicate_self,ev.count_eq,List.count_append] at count
    omega
  · have count := ev.count_eq (r+2)
    rw [List.count_append,List.count_replicate_self] at count
    omega
theorem equal_shortest (hb : Bounded) (hr : 4 ≤ r) (he : Even r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ),
      admits r true n g → admits r true n h → g.count r = h.count r →
      h.count (r+2) ≤ g.count (r+2) →
      scale (r+2) n * (probability h d - probability g d) ≤ C := by
  obtain ⟨C,hC,N,hN⟩ := hb (r+4)
  refine ⟨2*C,by positivity,N+1,?_⟩
  intro n hn d g h hg hh eq le
  have np : 0 < n := by omega
  have pn : (0:ℝ) < n := by positivity
  obtain ⟨p,u,v,eu,ev,cr,cs⟩ := cut_two eq le
  have hp : ∀ i ∈ p, 3 ≤ i := by
    intro i hi
    have := (hg.2 i (eu.mem_iff.mpr (List.mem_append_left _ hi))).1
    omega
  by_cases hv : v = []
  · subst v
    have eqn := hg.1.trans hh.1.symm
    rw [eu.sum_eq,ev.sum_eq,List.sum_append,List.sum_append,List.sum_nil] at eqn
    have hu : u = [] := by
      by_contra ne
      obtain ⟨a,x,ex⟩ := List.exists_cons_of_ne_nil ne
      have hh' := good_of_perm hg eu
      rw [ex] at hh' eqn
      rw [List.sum_cons] at eqn
      have := (hh' a List.mem_cons_self).1
      omega
    subst u
    have pg : ∀ i ∈ g, 0 < i := fun i hi => (show 0 < r by omega).trans_le (hg.2 i hi).1
    rw [probability_perm pg (eu.trans ev.symm), sub_self, mul_zero]
    positivity
  obtain ⟨b,c,x,y,ex,ey,hx,hy,nx,ny,E⟩ := split_pair hr hg hh eu ev hv
  have gx := good_of_perm hg (eu.trans (ex.append_left p))
  have gy := good_of_perm hh (ev.trans (ey.append_left p))
  rw [ey.count_eq] at cr cs
  have gt := good_next (he.add (by decide : Even (2:ℕ))) (good_next he gy cr) cs
  have low := comparison_nonneg (d:=d) hr (xs:=x) (fun i hi => gx i (List.mem_cons_of_mem _ hi)) hx nx
  have H : band (r+4) n d (scale (r+4) n) 0 0 0 C := by
    intro a k z ha _ hk eqz hz
    simp only [ite_self, add_zero, zero_add, zero_sub]
    exact ⟨(neg_nonpos.mpr hC.le).trans (mul_nonneg (by unfold scale; positivity)
      (term_nonneg z a k n d (by omega) hk eqz)), hN n (by omega) d a k z ha hk eqz hz⟩
  have hy' : good (r+4) y := fun i hi => gt i (List.mem_cons_of_mem _ hi)
  have high := (sum_band (by omega : 4 ≤ r+4) hC.le H hp hy' hy ny).2
  simp only [mul_zero, zero_add] at high
  have len' : (y.length:ℝ) ≤ n := by exact_mod_cast len (by omega : 4 ≤ r+4) hy' ny
  rw [E]
  apply le_of_mul_le_mul_right _ pn
  unfold scale
  rw [mul_right_comm, ← shift (r+2) np, show r+2+2=r+4 by omega, mul_sub]
  unfold scale at high
  exact (sub_le_self _ (mul_nonneg (by positivity) low)).trans
    (high.trans (by rw [mul_comm (2*C)]; exact mul_le_mul_of_nonneg_right len' (by positivity)))
end
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
noncomputable section
variable {r n : ℕ} {g h : List ℕ}
theorem signed_bound (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ),
      admits r true n g → admits r true n h → h.count r < g.count r →
      value r n d g h ≤ model r n d g h (min (delta r g h) 2) + ε ∧
      (delta r g h = 1 → model r n d g h 1 - ε ≤ value r n d g h) :=
  two_counts GapUniform.uniform GapUniform.bounded hr he hε
theorem fraction_next (hn : 0 < n) (hh : admits r true n h) :
    (h.count (r+2):ℝ) / n ≤ 1 / s r := by
  obtain ⟨xs,hx⟩ := cut (r+2) _ (le_refl (h.count (r+2)))
  have eq := hh.1
  rw [hx.sum_eq,List.sum_append,List.sum_replicate_nat] at eq
  rw [div_le_div_iff₀ (by positivity) (s_pos r), one_mul, s]
  exact_mod_cast (show h.count (r+2)*(r+2) ≤ n by omega)
theorem positive_envelope (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (g h : List ℕ),
      admits r true n g → admits r true n h → h.count r < g.count r →
      value r n d g h ≤ ((h.count (r+2):ℝ) / n) * q (r+2) (base n d)
        - q r (base n d) + ε ∧
      ((h.count (r+2):ℝ) / n) * q (r+2) (base n d) - q r (base n d) ≤
        MaxProfile.profile r (base n d) :=
  by
    obtain ⟨M,hM⟩ := envelope GapUniform.uniform GapUniform.bounded hr he hε
    refine ⟨M+1, ?_⟩
    intro n hn d g h hg hh gt
    exact ⟨hM n (by omega) d g h hg hh gt, envelope_le r (exp_pos _).le
      (fraction_next (by omega) hh)⟩
theorem equal_peak (hr : 4 ≤ r) (he : Even r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ),
      admits r true n g → admits r true n h → g.count r = h.count r →
      h.count (r+2) ≤ g.count (r+2) → scale (r+2) n * P h g ≤ C := by
  obtain ⟨C,hC,M,hM⟩ := equal_shortest GapUniform.bounded hr he
  refine ⟨C,hC,M+1,?_⟩
  intro n hn g h hg hh eq le
  obtain ⟨d,hd⟩ := P_attained hh.1 hg.1 (by omega)
  rw [hd]
  exact hM n (by omega) d g h hg hh eq le
theorem equal_reversal (hr : 4 ≤ r) (he : Even r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ),
      admits r true n g → admits r true n h → g.count r = h.count r →
      scale (r+2) n * R g h ≤ C := by
  obtain ⟨C,hC,M,hM⟩ := equal_peak hr he
  refine ⟨C,hC,M,?_⟩
  intro n hn g h hg hh eq
  have np : 0 ≤ scale (r+2) n := by unfold scale; positivity
  rcases le_total (g.count (r+2)) (h.count (r+2)) with hg'|hh'
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) np).trans (hM n hn h g hh hg eq.symm hg')
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) np).trans (hM n hn g h hg hh eq hh')
theorem positive_peak (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ),
      admits r true n g → admits r true n h → h.count r < g.count r →
      scale r n * P h g ≤ L r + ε := by
  obtain ⟨M,hM⟩ := positive_envelope hr he hε
  refine ⟨M+1,?_⟩
  intro n hn g h hg hh gt
  obtain ⟨d,hd⟩ := P_attained hh.1 hg.1 (by omega)
  rw [hd]
  obtain ⟨lo,hi⟩ := hM n (by omega) d g h hg hh gt
  exact lo.trans (add_le_add (hi.trans (profile_max r (exp_pos _).le)) le_rfl)
theorem reversal_upper (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (g h : List ℕ), admits r true n g → admits r true n h →
      scale r n * R g h ≤ L r + ε := by
  obtain ⟨M,hM⟩ := positive_peak hr he hε
  obtain ⟨C,_,K,hK⟩ := equal_reversal hr he
  have ht := (tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (ht.eventually_lt_const (L_pos r))
  refine ⟨M+K+J+1,?_⟩
  intro n hn g h hg hh
  have np : 0 < n := by omega
  have pn : (0:ℝ) < n := by positivity
  have ns : 0 ≤ scale r n := by unfold scale; positivity
  rcases lt_trichotomy (g.count r) (h.count r) with lt|eq|gt
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ns).trans (hM n (by omega) h g hh hg lt)
  · have bound := hK n (by omega) g h hg hh eq
    unfold scale at bound ⊢
    rw [shift r np,mul_right_comm] at bound
    exact ((le_div_iff₀ pn).mpr bound).trans ((hJ n (by omega)).le.trans (le_add_of_nonneg_right hε.le))
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ns).trans (hM n (by omega) g h hg hh gt)
theorem max_upper (hr : 4 ≤ r) (he : Even r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Even n → scale r n * Rmax r true n ≤ L r + ε := by
  obtain ⟨M,hM⟩ := reversal_upper hr he hε
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop r] with n hn hn' en
  obtain ⟨g,h,hg,hh,eq⟩ := Rmax_attained (evenOnly:=true) (by omega : 0 < r) hn' (fun _ => en)
  rw [eq]
  exact hM n hn g h hg hh
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
theorem necessary (hr : 4 ≤ r) (he : Even r)
    (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r)
    (hp : Tendsto (fun i => value r (m i) (d i) (G i) (H i)) atTop (𝓝 (L r))) :
    Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧
      Tendsto (fun i => signedNext r (G i) (H i) / m i) atTop (𝓝 (1 / s r)) ∧
      ∀ᶠ i in atTop, delta r (G i) (H i) = 1 := by
  let a := fun i => min (delta r (G i) (H i)) 2
  let p := fun i => value r (m i) (d i) (G i) (H i)
  let e := fun i => max (p i - model r (m i) (d i) (G i) (H i) (a i)) 0
  have he' : Tendsto e atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      exact Eventually.of_forall fun i => hz.trans_le (le_max_right _ _)
    intro z hz
    obtain ⟨N,hN⟩ := signed_bound hr he (show 0 < z/2 by positivity)
    filter_upwards [had,hm.eventually (eventually_ge_atTop N)] with i hi hn
    refine max_lt ?_ hz
    unfold p a
    linarith only [(hN _ hn (d i) _ _ hi.1 hi.2.1 hi.2.2).1,hz]
  have ha : ∀ᶠ i in atTop, 1 ≤ a i := by
    filter_upwards [had] with i hi
    have := hi.2.2
    unfold a delta
    omega
  have ht : ∀ᶠ i in atTop, signedNext r (G i) (H i) / m i ≤ 1 / s r := by
    filter_upwards [had,hm.eventually (eventually_gt_atTop 0)] with i hi hn
    exact (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans (fraction_next hn hi.2.1)
  have hv : ∀ᶠ i in atTop, 0 ≤ base (m i) (d i) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  have hbound : ∀ᶠ i in atTop, p i ≤ model r (m i) (d i) (G i) (H i) (a i) + e i :=
    Eventually.of_forall fun _ => sub_le_iff_le_add'.mp (le_max_left _ _)
  obtain ⟨h₁,h₂,h₃⟩ := count_localization r hv ht ha hp he' hbound
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [h₃] with i hi
  unfold a at hi
  omega
end
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter OmissionLimit
open scoped Topology
noncomputable section
variable {r : ℕ} {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
def near (r : ℕ) (m : ℕ → ℕ) (G H : ℕ → List ℕ) : Prop :=
  (∀ᶠ i in atTop, (G i).count r = (H i).count r + 1) ∧
    Tendsto (fun i => signedNext r (G i) (H i) / m i) atTop (𝓝 (1 / s r))
theorem value_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i))
    (hc : near r m G H) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => value r (m i) (deadline x (m i)) (G i) (H i))
      atTop (𝓝 (MaxProfile.profile r x)) := by
  let f := fun i => model r (m i) (deadline x (m i)) (G i) (H i) 1
  have h₀ : Tendsto f atTop (𝓝 (MaxProfile.profile r x)) := by
    have ht := (lambda_approx x hx).comp hm
    have hs := ((continuous_q (r+2)).tendsto x).comp ht
    have hq := ((continuous_q r).tendsto x).comp ht
    unfold f model base
    simp only [Nat.cast_one,one_mul]
    rw [profile_eq r hx.le,div_eq_mul_one_div,mul_comm (q (r+2) x)]
    exact (hc.2.mul hs).sub hq
  have h₁ : Tendsto (fun i => value r (m i) (deadline x (m i)) (G i) (H i) - f i)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := signed_bound hr he (show 0 < ε/2 by positivity)
    filter_upwards [had,hc.1,hm.eventually (eventually_ge_atTop N)] with i hi hi' hn
    have eq : delta r (G i) (H i) = 1 := by unfold delta; omega
    obtain ⟨lo,up⟩ := hN _ hn (deadline x (m i)) _ _ hi.1 hi.2 (by omega)
    rw [eq,show min 1 2 = (1 : ℕ) by decide] at lo
    rw [Real.dist_eq,sub_zero,abs_lt]
    unfold f
    constructor <;> linarith only [lo,up eq,hε]
  simpa only [zero_add,sub_add_cancel] using h₁.add h₀
theorem opposite_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i))
    (hc : near r m G H) :
    Tendsto (fun i => -value r (m i) (deadline ((r:ℝ)/2) (m i)) (G i) (H i))
      atTop (𝓝 (q r ((r:ℝ)/2) * (1 - (r:ℝ) / (2 * s r)))) := by
  have hp : 0 < r := by omega
  have h := (value_limit hr he hm had hc (show 0 < (r:ℝ)/2 by positivity)).neg
  rw [MaxProfile.profile, show -(q r ((r:ℝ)/2) * ((r:ℝ)/2 / s r - 1)) =
    q r ((r:ℝ)/2) * (1 - (r:ℝ) / (2 * s r)) by ring] at h
  exact h
theorem sufficient (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i))
    (hc : near r m G H) :
    Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r)) := by
  have hu := value_limit hr he hm had hc (u_pos r)
  have hv := opposite_limit hr he hm had hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hb := ha.trans (opposite_larger (show 0 < r by omega))
    filter_upwards [had,hm.eventually (eventually_gt_atTop 0),
      hu.eventually_const_lt ha,hv.eventually_const_lt hb] with i hi np hu' hv'
    have hs : 0 ≤ scale r (m i) := by unfold scale; positivity
    have h : min (probability (G i) (deadline ((r:ℝ)/2) (m i)) -
        probability (H i) (deadline ((r:ℝ)/2) (m i)))
        (probability (H i) (deadline (u r) (m i)) - probability (G i) (deadline (u r) (m i))) ≤ R (G i) (H i) :=
      (R_greatest hi.1.1 hi.2.1 np).2 ⟨deadline ((r:ℝ)/2) (m i),deadline (u r) (m i),rfl⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h hs)
    rw [mul_min_of_nonneg _ _ hs]
    apply lt_min
    · unfold value at hv'
      rwa [← mul_neg,neg_sub] at hv'
    exact hu'
  intro a ha
  obtain ⟨N,hN⟩ := reversal_upper hr he (show 0 < (a-L r)/2 by linarith)
  filter_upwards [had,hm.eventually (eventually_ge_atTop N)] with i hi hn
  exact (hN _ hn _ _ hi.1 hi.2).trans_lt (by linarith)
theorem positive_eventually (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r ≤ (G i).count r)
    (hp : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r))) :
    ∀ᶠ i in atTop, (H i).count r < (G i).count r := by
  obtain ⟨C,_,N,hN⟩ := equal_reversal hr he
  have t := (tendsto_const_nhds (x:=C)).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
  filter_upwards [had,hm.eventually (eventually_ge_atTop N),
    hm.eventually (eventually_gt_atTop 0),t.eventually_lt hp (L_pos r)] with i hi hn np hlt
  apply lt_of_le_of_ne hi.2.2
  intro eq
  have u := hN _ hn _ _ hi.1 hi.2.1 eq.symm
  unfold scale at u hlt
  rw [shift r np,mul_right_comm] at u
  exact hlt.not_ge ((le_div_iff₀ (by positivity : (0:ℝ) < m i)).mpr u)
theorem peak_of_near (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r ≤ (G i).count r)
    (hp : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r))) :
    Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hp.eventually_const_lt ha] with i hi
    exact hi.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by unfold scale; positivity))
  intro a ha
  obtain ⟨N,hN⟩ := positive_peak hr he (show 0 < (a-L r)/2 by linarith)
  filter_upwards [had,positive_eventually hr he hm had hp,
    hm.eventually (eventually_ge_atTop N)] with i hi gt hn
  exact (hN _ hn _ _ hi.1 hi.2.1 gt).trans_lt (by linarith)
theorem deadline_parameters (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r)
    (hp : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r)))
    (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) :
    near r m G H ∧ Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧
      ∀ᶠ i in atTop, m i ≤ d i := by
  have hv : Tendsto (fun i => value r (m i) (d i) (G i) (H i)) atTop (𝓝 (L r)) := by
    apply hp.congr'
    filter_upwards [hd] with i hi
    rw [hi,value]
  obtain ⟨hx,hs,ha⟩ := necessary hr he hm had hv
  refine ⟨⟨ha.mono (fun i hi => by unfold delta at hi; omega),hs⟩,hx,?_⟩
  have hc : Tendsto (fun i => center (m i) (d i)) atTop (𝓝 (-log (u r))) := by
    simpa only [base,log_exp,neg_neg] using (hx.log (u_pos r).ne').neg
  have hl := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hc.eventually_const_lt (show -log (u r) - 1 < -log (u r) by linarith),
    hl.eventually (eventually_ge_atTop (log (u r) + 3))] with i hi h₁ h₂
  change log (u r) + 3 ≤ log (m i) at h₂
  unfold center at h₁
  have h : (2:ℝ) ≤ 2*(d i:ℝ)/m i := by linarith
  have h' := (le_div_iff₀ (by positivity : (0:ℝ) < m i)).mp h
  exact_mod_cast (show (m i:ℝ) ≤ d i by linarith)
theorem near_of_peak (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hg : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r)
    (ht : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r))) :
    near r m G H := by
  have pick (i : ℕ) : ∃ t, (G i).sum = m i → (H i).sum = m i → 0 < m i →
      P (H i) (G i) = probability (H i) t - probability (G i) t := by
    by_cases h : (G i).sum = m i ∧ (H i).sum = m i ∧ 0 < m i
    · obtain ⟨t,ht⟩ := P_attained h.2.1 h.1 h.2.2
      exact ⟨t,fun _ _ _ => ht⟩
    exact ⟨0,fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose D hD using pick
  refine (deadline_parameters (d:=D) hr he hm hg ht ?_).1
  filter_upwards [hg,hm.eventually (eventually_gt_atTop 0)] with i hi np
  exact hD i hi.1.1 hi.2.1.1 np
theorem opposite_strict (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r)
    (hp : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r))) :
    ∀ᶠ i in atTop, P (H i) (G i) < P (G i) (H i) := by
  have hc := near_of_peak hr he hm had hp
  have ho := opposite_limit hr he hm (had.mono fun _ h => ⟨h.1,h.2.1⟩) hc
  have hlt := hp.eventually_lt ho (opposite_larger (by omega : 0 < r))
  filter_upwards [had,hm.eventually (eventually_gt_atTop 0),hlt] with i hi hn h
  have hs : 0 < scale r (m i) := by unfold scale; positivity
  unfold value at h
  rw [← mul_neg,neg_sub] at h
  exact (lt_of_mul_lt_mul_left h hs.le).trans_le
    ((P_greatest hi.1.1 hi.2.1.1 hn).2 ⟨deadline ((r:ℝ)/2) (m i),rfl⟩)
theorem near_iff (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r ≤ (G i).count r) :
    Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r)) ↔ near r m G H := by
  refine ⟨?_, sufficient hr he hm (had.mono fun _ hi => ⟨hi.1,hi.2.1⟩)⟩
  intro hp
  have ht := peak_of_near hr he hm had hp
  have hg : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r := by
    filter_upwards [had, positive_eventually hr he hm had hp] with i hi gt
    exact ⟨hi.1,hi.2.1,gt⟩
  exact near_of_peak hr he hm hg ht
end
end Coupon.EvenGap
namespace Coupon.EvenGap
open Diameter MaxProfile Real ProbabilityBridge Filter
open scoped Topology
noncomputable section
variable {r n : ℕ} {g h : List ℕ}
def U (r n : ℕ) := sSup {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧
    h.count r < g.count r ∧ x = P h g}
def first (r n : ℕ) := [r,n-r]
theorem witness (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n) :
    admits r true n (first r n) ∧ admits r true n (pack (r+2) n) ∧
    (first r n).count r = (pack (r+2) n).count r + 1 ∧
    signedNext r (first r n) (pack (r+2) n) = ((pack (r+2) n).count (r+2) : ℝ) := by
  have h := pack_admits (evenOnly:=true) (by omega : 0 < r+2) (by omega : r+2 ≤ n)
    (fun _ => en) (fun _ => he.add (by decide : Even (2:ℕ)))
  have zero : (pack (r+2) n).count r = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro hi
    have := (h.2 r hi).1
    omega
  refine ⟨?_,⟨h.1,?_⟩,?_,?_⟩
  · constructor
    · simp only [first,List.sum_cons,List.sum_nil,add_zero]; omega
    intro i hi
    simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact ⟨le_rfl,fun _ => he⟩
    exact ⟨by omega,fun _ => by rw [Nat.even_iff] at he en ⊢; omega⟩
  · intro i hi
    have ht := h.2 i hi
    exact ⟨by omega,ht.2⟩
  · simp [first,zero,show n-r ≠ r by omega]
  simp [signedNext,first,show n-r ≠ r+2 by omega]
theorem U_greatest (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n) :
    IsGreatest {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧
      h.count r < g.count r ∧ x = P h g} (U r n) := by
  let T := {p : List ℕ × List ℕ | admits r true n p.1 ∧ admits r true n p.2 ∧
    p.2.count r < p.1.count r}
  have fin := finite_class (n:=n) (evenOnly:=true) (by omega : 0 < r)
  have ft : T.Finite := (fin.prod fin).subset fun _ hi => ⟨hi.1,hi.2.1⟩
  obtain ⟨hg,hh,e,_⟩ := witness hr he hn en
  have non : T.Nonempty := ⟨(first r n,pack (r+2) n),hg,hh,by dsimp; omega⟩
  obtain ⟨⟨a,b⟩,ha,best⟩ := Set.exists_max_image T (fun p => P p.2 p.1) ft non
  have htop : IsGreatest {x : ℝ | ∃ g h, admits r true n g ∧ admits r true n h ∧
      h.count r < g.count r ∧ x = P h g} (P b a) := by
    refine ⟨⟨a,b,ha.1,ha.2.1,ha.2.2,rfl⟩,?_⟩
    rintro x ⟨g,h,hg,hh,gt,rfl⟩
    exact best (g,h) ⟨hg,hh,gt⟩
  rwa [U,htop.csSup_eq]
theorem global_of_U (hr : 4 ≤ r) (he : Even r) (hn : 2*r+2 < n) (en : Even n)
    (hit : U r n = P h g) :
    ∀ a b, admits r true n a → admits r true n b → b.count r < a.count r → P b a ≤ P h g := by
  intro a b ha hb gt
  exact ((U_greatest hr he hn en).2 ⟨a,b,ha,hb,gt,rfl⟩).trans_eq hit
variable {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
theorem witness_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => scale r (m i) * R (first r (m i)) (pack (r+2) (m i)))
      atTop (𝓝 (L r)) := by
  have ok := (hm.eventually (eventually_gt_atTop (2*r+2))).and hen
  refine sufficient hr he hm ?_ ⟨?_,?_⟩
  · filter_upwards [ok] with i hi
    have h := witness hr he hi.1 hi.2
    exact ⟨h.1,h.2.1⟩
  · exact ok.mono fun _ hi => (witness hr he hi.1 hi.2).2.2.1
  have hs := (pack_limit (by omega : 0 < r+2)).comp hm
  rw [show ((↑(r+2)):ℝ) = s r by unfold s; push_cast; rfl] at hs
  apply hs.congr'
  filter_upwards [ok] with i hi
  rw [(witness hr he hi.1 hi.2).2.2.2]
  rfl
theorem U_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => scale r (m i) * U r (m i)) atTop (𝓝 (L r)) := by
  have ok := (hm.eventually (eventually_gt_atTop (2*r+2))).and hen
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [ok,(witness_limit hr he hm hen).eventually_const_lt ha] with i hi hlt
    obtain ⟨hg,hh,eq,_⟩ := witness hr he hi.1 hi.2
    apply hlt.trans_le
    apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
    exact (min_le_right _ _).trans ((U_greatest hr he hi.1 hi.2).2
      ⟨_,_,hg,hh,by omega,rfl⟩)
  intro a ha
  obtain ⟨N,hN⟩ := positive_peak hr he (show 0 < (a-L r)/2 by linarith)
  filter_upwards [ok,hm.eventually (eventually_ge_atTop N)] with i hi hn
  obtain ⟨g,h,hg,hh,gt,eq⟩ := (U_greatest hr he hi.1 hi.2).1
  rw [eq]
  exact (hN _ hn _ _ hg hh gt).trans_lt (by linarith)
theorem reversal_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => scale r (m i) * Rmax r true (m i)) atTop (𝓝 (L r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hm.eventually (eventually_gt_atTop (2*r+2)),hen,
      (witness_limit hr he hm hen).eventually_const_lt ha] with i hn hi hlt
    obtain ⟨hg,hh,_⟩ := witness hr he hn hi
    apply hlt.trans_le
    exact mul_le_mul_of_nonneg_left ((Rmax_greatest (by omega : 0 < r)
      (by omega : r ≤ m i) (evenOnly:=true) (fun _ => hi)).2 ⟨_,_,hg,hh,rfl⟩)
      (by unfold scale; positivity)
  intro a ha
  have up := max_upper hr he (show 0 < (a-L r)/2 by linarith)
  filter_upwards [hen,hm.eventually up] with i hi h
  exact (h hi).trans_lt (by linarith)
theorem reversal_equivalent (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => Rmax r true (m i) / (L r * (m i:ℝ)^(-((r:ℝ)/2)))) atTop (𝓝 1) := by
  have h := (reversal_limit hr he hm hen).div_const (L r)
  rw [div_self (L_pos r).ne'] at h
  apply h.congr'
  filter_upwards with i
  unfold scale
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_mul_eq_div_div,div_inv_eq_mul]
  ring
theorem U_pair (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i))
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r < (G i).count r ∧ U r (m i) = P (H i) (G i)) :
    ∀ᶠ i in atTop, P (H i) (G i) < P (G i) (H i) ∧ U r (m i) = R (G i) (H i) := by
  have hp : Tendsto (fun i => scale r (m i) * P (H i) (G i)) atTop (𝓝 (L r)) := by
    apply (U_limit hr he hm hen).congr'
    filter_upwards [had] with i hi
    rw [hi.2.2.2]
  have lt := opposite_strict hr he hm (had.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hp
  filter_upwards [had,lt] with i hi hlt
  exact ⟨hlt,by rw [R,min_eq_right hlt.le,hi.2.2.2]⟩
theorem U_eq_Rmax (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    ∀ᶠ i in atTop, U r (m i) = Rmax r true (m i) := by
  have pick (i : ℕ) : ∃ a b, 2*r+2 < m i → Even (m i) →
      admits r true (m i) a ∧ admits r true (m i) b ∧ b.count r < a.count r ∧
        U r (m i) = P b a := by
    by_cases ok : 2*r+2 < m i ∧ Even (m i)
    · obtain ⟨a,b,w⟩ := (U_greatest hr he ok.1 ok.2).1
      exact ⟨a,b,fun _ _ => w⟩
    exact ⟨[],[],fun h₁ h₂ => (ok ⟨h₁,h₂⟩).elim⟩
  choose G H chooseU using pick
  have ok := (hm.eventually (eventually_gt_atTop (2*r+2))).and hen
  have had := ok.mono fun i hi => chooseU i hi.1 hi.2
  obtain ⟨C,_,N,hN⟩ := equal_reversal hr he
  have small := (tendsto_const_nhds (x:=C)).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
  have low := small.eventually_lt (U_limit hr he hm hen) (L_pos r)
  filter_upwards [ok,had,U_pair hr he hm hen had,hm.eventually (eventually_ge_atTop N),low]
    with i hi hg hu hn hlo
  have top := Rmax_greatest (evenOnly:=true) (by omega : 0 < r)
    (show r ≤ m i from by have := hi.1; omega) (fun _ => hi.2)
  refine le_antisymm (top.2 ⟨_,_,hg.1,hg.2.1,hu.2⟩) ?_
  obtain ⟨a,b,ha,hb,eq⟩ := top.1
  rw [eq]
  have bound := (U_greatest hr he hi.1 hi.2).2
  rcases lt_trichotomy (a.count r) (b.count r) with lt|same|gt
  · exact (min_le_left _ _).trans (bound ⟨b,a,hb,ha,lt,rfl⟩)
  · have np : 0 < m i := by have := hi.1; omega
    have h := hN _ hn _ _ ha hb same
    unfold scale at h
    rw [shift r np,mul_right_comm] at h
    have h' : scale r (m i) * R a b ≤ C / m i := (le_div_iff₀ (by positivity)).mpr h
    exact le_of_mul_le_mul_left (h'.trans hlo.le) (by unfold scale; positivity)
  exact (min_le_right _ _).trans (bound ⟨a,b,ha,hb,gt,rfl⟩)
theorem Rmax_parameters (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i))
    (had : ∀ᶠ i in atTop, admits r true (m i) (G i) ∧ admits r true (m i) (H i) ∧
      (H i).count r ≤ (G i).count r ∧ Rmax r true (m i) = R (G i) (H i))
    (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) :
    near r m G H ∧ Tendsto (fun i => base (m i) (d i)) atTop (𝓝 (u r)) ∧
      ∀ᶠ i in atTop, m i ≤ d i ∧ (H i).count r < (G i).count r ∧
        P (H i) (G i) < P (G i) (H i) ∧ U r (m i) = P (H i) (G i) := by
  have hv : Tendsto (fun i => scale r (m i) * R (G i) (H i)) atTop (𝓝 (L r)) := by
    apply (reversal_limit hr he hm hen).congr'
    filter_upwards [had] with i hi
    rw [hi.2.2.2]
  have had' := had.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have ht := peak_of_near hr he hm had' hv
  have hpos := positive_eventually hr he hm had' hv
  have hh := (had.and hpos).mono fun _ h => And.intro h.1.1 (And.intro h.1.2.1 h.2)
  obtain ⟨hc,hx,hbig⟩ := deadline_parameters hr he hm hh ht hd
  refine ⟨hc,hx,?_⟩
  filter_upwards [had,hbig,hpos,opposite_strict hr he hm hh ht,U_eq_Rmax hr he hm hen]
    with i hi hn gt lt hU
  exact ⟨hn,gt,lt,by rw [hU,hi.2.2.2,R,min_eq_right lt.le]⟩
theorem two_lengths (hh : admits r true n h) :
    h.count r * r + h.count (r+2) * (r+2) ≤ n := by
  obtain ⟨xs,hx⟩ := cut r _ (le_refl (h.count r))
  have hcount : h.count (r+2) = xs.count (r+2) := by
    rw [hx.count_eq,List.count_append]
    simp [List.count_replicate]
  obtain ⟨ys,hy⟩ := cut (r+2) _ (le_refl (xs.count (r+2)))
  have eq := hh.1
  rw [hx.sum_eq,List.sum_append,hy.sum_eq,List.sum_append,
    List.sum_replicate_nat,List.sum_replicate_nat] at eq
  rw [hcount]
  omega
theorem fraction_limits (hr : 4 ≤ r) (hm : Tendsto m atTop atTop)
    (hh : ∀ᶠ i in atTop, admits r true (m i) (H i)) (hc : near r m G H) :
    Tendsto (fun i => ((H i).count (r+2):ℝ) / m i) atTop (𝓝 (1 / s r)) ∧
    Tendsto (fun i => ((H i).count r:ℝ) / m i) atTop (𝓝 0) := by
  have hp := hm.eventually (eventually_gt_atTop 0)
  have h₁ : Tendsto (fun i => ((H i).count (r+2):ℝ) / m i) atTop (𝓝 (1 / s r)) := by
    apply hc.2.squeeze' tendsto_const_nhds
    · exact Eventually.of_forall fun _ => div_le_div_of_nonneg_right
        (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    filter_upwards [hh,hp] with i hi hn
    exact fraction_next hn hi
  refine ⟨h₁,?_⟩
  have h₂ := ((tendsto_const_nhds (x:=(1:ℝ))).sub (h₁.mul_const (s r))).div_const (r:ℝ)
  rw [div_mul_cancel₀ _ (s_pos r).ne',sub_self,zero_div] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [hh,hp] with i hi hn
  have nr : 0 < r := by omega
  have hu : ((H i).count r:ℝ)*r + ((H i).count (r+2):ℝ) * s r ≤ m i := by
    unfold s
    exact_mod_cast two_lengths hi
  field_simp
  linarith only [hu]
end
end Coupon.EvenGap
