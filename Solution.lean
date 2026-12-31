module
public import ProofLibrary
@[expose] public section
namespace Coupon.Packing
open Diameter
def reprOrder (r n h M : ℕ) : Prop :=
  n = (r+2)*h + M ∧ M%2 = 0 ∧ (M=0 ∨ M=r ∨ (r+4 ≤ M ∧ M ≤ 2*r))
def proposed (r n : ℕ) (G H : List ℕ) : Prop :=
  ∃ h M, reprOrder r n h M ∧
    G.Perm (if M=r then [r,r,n-2*r] else [r,n-r]) ∧
    H.Perm (List.replicate h (r+2) ++ if M=0 then [] else [M])
variable {r n h M k m : ℕ} {p l G H : List ℕ}
theorem no_extra (hr : 4 ≤ r) (a : reprOrder r n h M) (b : reprOrder r n k m) : h ≤ k := by
  by_contra! gt
  have sm := Nat.mul_le_mul_left (r+2) gt
  rw [Nat.mul_succ] at sm
  have ne : m ≠ r+2 := by unfold reprOrder at b; omega
  have t : (r+2)*h ≠ (r+2)*k + (r+2) → (r+2)*k + 2*(r+2) ≤ (r+2)*h := by
    intro bad
    have hk : k+2 ≤ h := by
      by_contra! u
      rw [show h=k+1 by omega,Nat.mul_succ] at bad
      contradiction
    rw [Nat.mul_comm 2, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hk
  unfold reprOrder at a b
  omega
theorem unique_order (hr : 4 ≤ r) (a : reprOrder r n h M) (b : reprOrder r n k m) :
    h=k ∧ M=m := by
  obtain rfl := Nat.le_antisymm (no_extra hr a b) (no_extra hr b a)
  exact ⟨rfl, Nat.add_left_cancel (a.1.symm.trans b.1)⟩
theorem unique_pair {G' H' : List ℕ} (hr : 4 ≤ r)
    (a : proposed r n G H) (b : proposed r n G' H') :
    G.Perm G' ∧ H.Perm H' := by
  obtain ⟨_,_,ha,ga,xa⟩ := a
  obtain ⟨_,_,hb,gb,xb⟩ := b
  obtain ⟨rfl,rfl⟩ := unique_order hr ha hb
  exact ⟨ga.trans gb.symm,xa.trans xb.symm⟩
theorem peel (hl : ∀ i ∈ l, r+2 ≤ i ∧ i%2=0) :
    ∃ t, l.Perm (List.replicate (l.count (r+2)) (r+2) ++ t) ∧
      ∀ i ∈ t, r+4 ≤ i ∧ i%2=0 ∨ i=r+3 ∧ i%2=0 := by
  have f := (List.filter_append_perm (· == r+2) l).symm
  have e := List.eq_replicate_of_mem (l:=l.filter (· == r+2))
    (a:=r+2) (fun _ hi => beq_iff_eq.mp (List.mem_filter.mp hi).2)
  rw [← List.count_eq_length_filter] at e
  rw [e] at f
  refine ⟨_,f,?_⟩
  intro i hi
  obtain ⟨u,v⟩ := List.mem_filter.mp hi
  have h := hl i u
  have : i ≠ r+2 := by simpa using v
  omega
theorem classify (hr : 4 ≤ r) (he : r%2=0)
    (hp : ∀ i ∈ p, i=r) (hl : ∀ i ∈ l, r+2 ≤ i ∧ i%2=0)
    (size : n=p.sum+l.sum) (small : n-(r+2)*l.count (r+2) ≤ 2*r)
    (hH : H.Perm (p++l)) (hG : G.Perm (p++[r,l.sum-r])) :
    proposed r n G H ∨
      ∃ k, n=(r+2)*k+2*r ∧ G.Perm [r,r,r,n-3*r] ∧
        H.Perm (List.replicate k (r+2) ++ [r,r]) := by
  obtain ⟨t,perm,long⟩ := peel hl
  let k := l.count (r+2)
  have total : H.Perm (List.replicate k (r+2) ++ (p++t)) :=
    (hH.trans (perm.append_left p)).trans (List.perm_append_comm_assoc _ _ _)
  have sz : n = (r+2)*k + (p++t).sum := by
    rw [size,perm.sum_eq,List.sum_append,List.sum_append,List.sum_replicate_nat,
      Nat.mul_comm k]
    omega
  have sm : (p++t).sum ≤ 2*r := by change n-(r+2)*k ≤ 2*r at small; omega
  have ht : ∀ i ∈ t, r+4 ≤ i ∧ i%2=0 := by
    intro i hi
    have := long i hi
    omega
  have large : ∀ i ∈ p++t, r ≤ i := by
    intro i hi
    rcases List.mem_append.mp hi with u|u
    · exact (hp i u).ge
    · have := ht i u; omega
  rcases Impact.Girth.small_remainder r (by omega) _ large sm with a|a|⟨e,a⟩
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp a
    left
    refine ⟨k,0,⟨sz,rfl,Or.inl rfl⟩,?_,?_⟩
    · simpa [size,show 0 ≠ r by omega] using hG
    · simpa using total
  · have single : ∃ m, p++t = [m] := ⟨_,a⟩
    obtain ⟨i,f⟩ := single
    rw [f,List.sum_singleton] at sz sm
    rw [f] at total
    cases p with
    | nil =>
      simp only [List.nil_append] at f
      subst t
      have hi := ht i List.mem_cons_self
      left
      refine ⟨k,i,⟨sz,hi.2,Or.inr (Or.inr ⟨hi.1,sm⟩)⟩,?_,?_⟩
      · simpa [size,show i ≠ r by omega] using hG
      · simpa [show i ≠ 0 by omega] using total
    | cons x xs =>
      have hx := hp x List.mem_cons_self
      simp only [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at f
      obtain ⟨rfl,rfl,rfl⟩ := f
      subst x
      left
      refine ⟨k,r,⟨sz,he,Or.inr (Or.inl rfl)⟩,?_,?_⟩
      · have y : n-2*r = l.sum-r := by simp at size; omega
        simpa [y] using hG
      · simpa [show r ≠ 0 by omega] using total
  · have u : t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have z := List.mem_append_right p hi
      rw [a] at z
      have := ht i hi
      simp at z
      omega
    subst t
    rw [List.append_nil] at a
    subst p
    have y : n-3*r = l.sum-r := by simp at size; omega
    exact Or.inr ⟨k,by rw [e] at sz; exact sz,by simpa [y] using hG,by simpa using total⟩
theorem table (k : ℕ) :
    proposed 4 (6*k) [4,6*k-4] (List.replicate k 6) ∧
    (0 < k → proposed 4 (6*k+2) [4,6*k+2-4] (List.replicate (k-1) 6 ++ [8])) ∧
    proposed 4 (6*k+4) [4,4,6*k+4-8] (List.replicate k 6 ++ [4]) := by
  refine ⟨⟨k,0,?_,?_,?_⟩,fun hk => ⟨k-1,8,?_,?_,?_⟩,⟨k,4,?_,?_,?_⟩⟩ <;>
    norm_num [reprOrder]
  omega
end Coupon.Packing
namespace Coupon.Packing
open Filter Real Diameter ProbabilityBridge SubsetPriority
open scoped Topology
variable {r n d : ℕ} {p l G H : List ℕ}
theorem competitor (hr : 4 ≤ r) (he : r%2=0) (e : shape p l n r (r+2))
    (large : 3 ≤ l.count (r+2)) :
    admits r true n (p++[r,l.sum-r]) ∧ admits r true n (p++l) ∧
      (p++l).count r < (p++[r,l.sum-r]).count r := by
  obtain ⟨hp,hl,sz⟩ := e
  have bound := (Nat.mul_le_mul_left (r+2) large).trans (Subset42.budget l (r+2) hl)
  have even : Even l.sum := by
    clear bound large sz
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons]
      exact (Nat.even_iff.mpr (hl a List.mem_cons_self).2).add
        (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  rw [Nat.even_iff] at even
  have z : l.count r = 0 := List.count_eq_zero.mpr fun h => by have := (hl r h).1; omega
  refine ⟨⟨?_,?_⟩,⟨by rw [List.sum_append,sz],?_⟩,?_⟩
  · rw [List.sum_append,List.sum_cons,List.sum_singleton]
    omega
  · intro i hi
    rcases List.mem_append.mp hi with a|a
    · rw [hp _ a]
      exact ⟨le_rfl,fun _ => Nat.even_iff.mpr he⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    exact ⟨by omega,fun _ => Nat.even_iff.mpr (by omega)⟩
  · intro i hi
    rcases List.mem_append.mp hi with a|a
    · rw [hp _ a]
      exact ⟨le_rfl,fun _ => Nat.even_iff.mpr he⟩
    have := hl i a
    exact ⟨by omega,fun _ => Nat.even_iff.mpr this.2⟩
  rw [List.count_append,z,List.count_append,List.count_cons_self]
  omega
def optimalAt (r n d : ℕ) (G H : List ℕ) : Prop :=
  admits r true n G ∧ admits r true n H ∧ H.count r < G.count r ∧
  (∀ g h, admits r true n g → admits r true n h → h.count r < g.count r →
    P h g ≤ P H G) ∧ P H G = probability H d - probability G d
theorem dense (hr : 4 ≤ r) (he : r%2=0) (hd : n ≤ d) (best : optimalAt r n d G H)
    (big : 3 ≤ H.count (r+2))
    (improve : ∀ a b, shape a b n r (r+2) → 3 ≤ b.count (r+2) →
      2*r < n-(r+2)*b.count (r+2) →
      ∃ a' b', shape a' b' n r (r+2) ∧ n-(r+2)*b'.count (r+2) ≤ 2*r ∧
        b.count (r+2) < b'.count (r+2) ∧ advantage a b r d < advantage a' b' r d) :
    proposed r n G H ∨
      ∃ k, n=(r+2)*k+2*r ∧ G.Perm [r,r,r,n-3*r] ∧
        H.Perm (List.replicate k (r+2) ++ [r,r]) := by
  obtain ⟨hg,hh,gt,global,peak⟩ := best
  obtain ⟨p,l,_,hH,hG,hp,hl,sz,eq,delta⟩ :=
    Strict.global_shape hr he hg hh gt hd global peak
  apply classify hr he hp hl sz _ hH hG
  by_contra! bad
  obtain ⟨a,b,h,_,more,gain⟩ := improve p l ⟨hp,hl,sz⟩ (by omega) bad
  obtain ⟨ha,hb,g⟩ := competitor hr he h (by omega)
  have bound := (P_greatest hb.1 ha.1
    (show 0 < n by omega)).2 (show advantage a b r d ∈ _ from ⟨d,rfl⟩)
  exact gain.not_ge ((bound.trans (global _ _ ha hb g)).trans_eq (peak.trans (delta d)))
theorem eventual_dense {m t : ℕ → ℕ} {A B : ℕ → List ℕ} {u : ℝ}
    (hr : 4 ≤ r) (he : r%2=0) (hm : Tendsto m atTop atTop) (hu : 0 < u)
    (hl : Tendsto (fun i => exp (-OmissionLimit.center (m i) (t i))) atTop (𝓝 u))
    (hb : ∀ᶠ i in atTop, (m i)%2 = 0 ∧ m i ≤ t i ∧ 3 ≤ (B i).count (r+2) ∧
      optimalAt r (m i) (t i) (A i) (B i)) :
    ∀ᶠ i in atTop, proposed r (m i) (A i) (B i) ∨
      ∃ k, m i=(r+2)*k+2*r ∧ (A i).Perm [r,r,r,m i-3*r] ∧
        (B i).Perm (List.replicate k (r+2) ++ [r,r]) := by
  have hw : Tendsto (fun i => (m i:ℝ) * exp (-2*(t i:ℝ)/m i)) atTop (𝓝 u) := by
    apply hl.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    exact lambda_eq _ _ hi
  filter_upwards [hb,eventual_improvement r _ hr he rfl hm hu hw] with i hi h
  exact dense hr he hi.2.1 hi.2.2.2 hi.2.2.1 (h hi.1)
end Coupon.Packing
namespace Coupon.Packing
open Filter Real Diameter ProbabilityBridge EvenGap MaxProfile
open scoped Topology
variable {r n k : ℕ} {g h a b : List ℕ} {m d : ℕ → ℕ} {G H : ℕ → List ℕ}
def wins (r n : ℕ) (g h : List ℕ) : Prop :=
  admits r true n g ∧ admits r true n h ∧ h.count r ≤ g.count r ∧
    Rmax r true n = R g h
theorem peak_perm (hr : 4 ≤ r) (hg : admits r true n g) (hh : admits r true n h)
    (ga : g.Perm a) (hb : h.Perm b) : P g h = P a b := by
  have e := DrawBridge.probability_perm (g:=g) (fun i hi => lt_of_lt_of_le (by omega) (hg.2 i hi).1) ga
  have f := DrawBridge.probability_perm (g:=h) (fun i hi => lt_of_lt_of_le (by omega) (hh.2 i hi).1) hb
  unfold P
  simp_rw [e,f]
theorem ordinary_tie (he : r%2=0) (hk : 3*r ≤ SubsetTie.order r k) :
    admits r true (SubsetTie.order r k) (SubsetTie.H r k false) ∧
    admits r true (SubsetTie.order r k) (SubsetTie.G r k false) := by
  have oe : SubsetTie.order r k % 2 = 0 := by
    exact Nat.even_iff.mp
      (((Nat.even_iff.mpr (by omega : (r+2)%2=0)).mul_right k).add (even_two_mul r))
  have e := SubsetTie.orders r k false hk
  refine ⟨⟨e.1,?_⟩,⟨e.2,?_⟩⟩
  · intro i hi
    rcases List.mem_append.mp hi with u|u
    · rw [(List.mem_replicate.mp u).2]
      exact ⟨by omega,fun _ => Nat.even_iff.mpr (by omega)⟩
    simp at u
    exact ⟨by omega,fun _ => Nat.even_iff.mpr (by omega)⟩
  · intro i hi
    simp only [SubsetTie.G,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hi
    exact ⟨by omega,fun _ => Nat.even_iff.mpr (by omega)⟩
theorem exclude_tie (hr : 4 ≤ r) (he : r%2=0) :
    ∃ N, ∀ n ≥ N, ∀ g h, wins r n g h →
    ∀ k, n=(r+2)*k+2*r → g.Perm [r,r,r,n-3*r] →
      h.Perm (List.replicate k (r+2) ++ [r,r]) → False := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (SubsetTie.reversal_strict r hr he)
  refine ⟨max (3*r) ((r+2)*K+2*r),?_⟩
  rintro n hn g h ⟨hg,hh,_,hit⟩ k rfl ga hb
  have hk : K ≤ k := by
    by_contra! lt
    have : (r+2)*k < (r+2)*K := Nat.mul_lt_mul_of_pos_left lt (by omega)
    omega
  have big : 3*r ≤ SubsetTie.order r k := by unfold SubsetTie.order; omega
  obtain ⟨oh,og⟩ := ordinary_tie he big
  have en : Even (SubsetTie.order r k) := by
    exact ((Nat.even_iff.mpr (by omega : (r+2)%2=0)).mul_right k).add (even_two_mul r)
  have bound := (Rmax_greatest (by omega : 0 < r) (show r ≤ SubsetTie.order r k by omega)
    (evenOnly:=true) (fun _ => en)).2
    (show R (SubsetTie.H r k false) (SubsetTie.G r k false) ∈ _ from ⟨_,_,oh,og,rfl⟩)
  have u : R g h = R (SubsetTie.H r k true) (SubsetTie.G r k true) := by
    unfold R
    rw [peak_perm hr hg hh ga hb,peak_perm hr hh hg hb ga]
    exact min_comm _ _
  exact (hK _ hk).not_ge (bound.trans_eq (hit.trans u))
theorem optimal_sequence (hr : 4 ≤ r) (he : Even r)
    (hm : Tendsto m atTop atTop) (hen : ∀ᶠ i in atTop, Even (m i))
    (had : ∀ᶠ i in atTop, wins r (m i) (G i) (H i))
    (hd : ∀ᶠ i in atTop, P (H i) (G i) = probability (H i) (d i) - probability (G i) (d i)) :
    (∀ᶠ i in atTop, proposed r (m i) (G i) (H i) ∧ P (H i) (G i) < P (G i) (H i)) ∧
    Tendsto (fun i => OmissionLimit.center (m i) (d i)) atTop (𝓝 (-log (u r))) := by
  obtain ⟨near',lim,par⟩ := Rmax_parameters (G:=G) (H:=H) hr he hm hen had hd
  have count := (fraction_limits (G:=G) (H:=H) hr hm (had.mono fun _ h => h.2.1) near').1
  have many : Tendsto (fun i => ((H i).count (r+2):ℝ)) atTop atTop := by
    have div := count.pos_mul_atTop (one_div_pos.mpr (s_pos r))
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
    apply div.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ (by exact_mod_cast hi.ne')
  have even := Nat.even_iff.mp he
  have full := eventual_dense (A:=G) (B:=H) (t:=d) hr even hm (u_pos r) lim
    (by
      filter_upwards [had,hd,hen,par,hm.eventually (eventually_gt_atTop (2*r+2)),
        many.eventually (eventually_ge_atTop 3)] with i a b e c n v
      exact ⟨Nat.even_iff.mp e,c.1,by exact_mod_cast v,a.1,a.2.1,c.2.1,
        global_of_U hr he n e c.2.2.2,b⟩)
  constructor
  · obtain ⟨N,ex⟩ := exclude_tie hr even
    filter_upwards [full,par,had,hm.eventually (eventually_ge_atTop N)] with i f p best hi
    exact ⟨f.resolve_right (by rintro ⟨k,eq,a,b⟩; exact ex _ hi _ _ best k eq a b),p.2.2.1⟩
  simpa only [base,log_exp,neg_neg] using (lim.log (u_pos r).ne').neg
theorem eventually_proposed (hr : 4 ≤ r) (he : Even r) :
    ∃ N, ∀ n ≥ N, Even n → ∀ g h, wins r n g h →
      proposed r n g h ∧ P h g < P g h := by
  by_contra! bad
  choose m hm en G H hw fail using bad
  have tm : Tendsto (fun i => m (i+1)) atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (hm (i+1))) tendsto_id
  have attained (i : ℕ) :=
    P_attained (hw (i+1)).2.1.1 (hw (i+1)).1.1 (Nat.lt_of_lt_of_le (Nat.succ_pos i) (hm (i+1)))
  choose d hd using attained
  obtain ⟨i,good⟩ := (optimal_sequence (m:=fun i => m (i+1))
    (G:=fun i => G (i+1)) (H:=fun i => H (i+1)) (d:=d) hr he tm
    (Eventually.of_forall fun i => en (i+1)) (Eventually.of_forall fun i => hw (i+1))
    (Eventually.of_forall hd)).1.exists
  exact (fail (i+1) good.1).not_gt good.2
theorem exchange {u : ℝ} : u = R g h → u = R h g := by
  simp only [R,min_comm (P h g)]
  exact id
theorem orient (hg : admits r true n g) (hh : admits r true n h) (eq : Rmax r true n = R g h) :
    wins r n g h ∨ wins r n h g := by
  rcases le_total (h.count r) (g.count r) with le|le
  · exact Or.inl ⟨hg,hh,le,eq⟩
  · exact Or.inr ⟨hh,hg,le,exchange eq⟩
theorem transfer (hr : 4 ≤ r) (hw : wins r n g h) (p : g.Perm a) (q : h.Perm b) :
    wins r n a b := by
  obtain ⟨hg,hh,le,eq⟩ := hw
  refine ⟨⟨p.sum_eq.symm.trans hg.1,fun i hi => hg.2 i (p.mem_iff.mpr hi)⟩,
    ⟨q.sum_eq.symm.trans hh.1,fun i hi => hh.2 i (q.mem_iff.mpr hi)⟩,?_,?_⟩
  · rwa [← p.count_eq,← q.count_eq]
  · rw [eq,R,R,peak_perm hr hg hh p q,peak_perm hr hh hg q p]
theorem unique_maximum (hr : 4 ≤ r) (he : Even r) :
    ∃ N, ∀ n ≥ N, Even n →
       (∃ g h, proposed r n g h) ∧
       ∀ a b, (admits r true n a ∧ admits r true n b ∧ Rmax r true n = R a b) ↔
          proposed r n a b ∨ proposed r n b a := by
  obtain ⟨N,hN⟩ := eventually_proposed hr he
  refine ⟨max N r,?_⟩
  intro n hn en
  have v := hN n (by omega) en
  obtain ⟨g,h,hg,hh,eq⟩ := Rmax_attained (show 0 < r by omega)
    (show r ≤ n by omega) (evenOnly:=true) (fun _ => en)
  have winner : ∃ g h, wins r n g h := by
    rcases orient hg hh eq with u|u
    · exact ⟨_,_,u⟩
    · exact ⟨_,_,u⟩
  obtain ⟨x,y,w⟩ := winner
  have p := (v x y w).1
  have reverse {a b} (z : proposed r n a b) : wins r n a b :=
    transfer hr w (unique_pair hr p z).1 (unique_pair hr p z).2
  refine ⟨⟨x,y,p⟩,?_⟩
  intro a b
  constructor
  · rintro ⟨ha,hb,t⟩
    exact (orient ha hb t).imp (fun u => (v _ _ u).1) (fun u => (v _ _ u).1)
  · rintro (z|z)
    · obtain ⟨ha,hb,_,t⟩ := reverse z
      exact ⟨ha,hb,t⟩
    · obtain ⟨hb,ha,_,t⟩ := reverse z
      exact ⟨ha,hb,exchange t⟩
end Coupon.Packing
namespace Coupon.Four
open Diameter ProbabilityBridge DrawBridge TailWords Real
noncomputable section
theorem local_identity (y : ℝ) (a j : ℕ) (ha : a%2=0) :
    Coupon.cycle y a * Coupon.cycle y (a+(j+4)) -
      Coupon.cycle y (a+2) * Coupon.cycle y (a+2+j) =
      y^(a+1)*Coupon.cycle y (j+3) + y^(a+2)*Coupon.cycle y (j+1) := by
  have p := Impact.merge y a (j+4)
  have q := Impact.merge y (a+2) j
  have ev : Even a := Nat.even_iff.mpr ha
  have ew : Even (a+2) := Nat.even_iff.mpr (by omega)
  rw [ev.neg_pow] at p
  rw [ew.neg_pow,show a+2+(a+2+j)=a+(a+(j+4)) by omega] at q
  have u : Coupon.cycle y (j+4) = y*(Coupon.cycle y (j+3) + Coupon.cycle y (j+2)) :=
    by rw [Coupon.cycle]
  have v : Coupon.cycle y (j+2) = y*(Coupon.cycle y (j+1) + Coupon.cycle y j) :=
    by rw [Coupon.cycle]
  linear_combination p - q + y^a * u + y^(a+1) * v
theorem shift_counts (g : List ℕ) (a j d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a)
    (he : a%2=0) :
    (Unions.successes (g++[a,a+(j+4)]) d:ℝ) - Unions.successes (g++[a+2,a+2+j]) d =
      (Unions.successes (blocks g (a+1) (j+3)) d:ℝ) +
        Unions.successes (blocks g (a+2) (j+1)) d := by
  have pos (i k : ℕ) (p : 0 < i) (q : 0 < k) : ∀ x ∈ g++[i,k], 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hg x hx
    · simp at hx;omega
  let F (t : ℝ) := coverProduct (exp t-1) (g++[a,a+(j+4)]) -
    coverProduct (exp t-1) (g++[a+2,a+2+j])
  refine egf_equal (F:=F) (f:=fun d =>
    (Unions.successes (g++[a,a+(j+4)]) d:ℝ) - Unions.successes (g++[a+2,a+2+j]) d)
    (g:=fun d => (Unions.successes (blocks g (a+1) (j+3)) d:ℝ) +
      Unions.successes (blocks g (a+2) (j+1)) d) ?_ ?_ d
  · intro t
    exact egf_sub (TailWords.series _ (pos _ _ ha (by omega)) t)
      (TailWords.series _ (pos _ _ (by omega) (by omega)) t)
  · intro t
    have b := TailKernel.add
      (TailWords.series _ (block_pos hg (a+1) (j+3)) t)
      (TailWords.series _ (block_pos hg (a+2) (j+1)) t)
    rw [block_product,block_product] at b
    unfold F
    rw [append_product,append_product,← mul_sub]
    simp only [coverProduct,mul_one,local_identity _ _ _ he]
    convert b using 1
    simp [TailKernel.Bfun]
    ring
theorem shift (g : List ℕ) (a j d : ℕ) (hg : ∀ i ∈ g, 0 < i) (ha : 0 < a) (he : a%2=0) :
    probability (g++[a+2,a+2+j]) d ≤ probability (g++[a,a+(j+4)]) d := by
  have h := shift_counts g a j d hg ha he
  have size : (g++[a+2,a+2+j]).sum = (g++[a,a+(j+4)]).sum := by simp;omega
  unfold probability
  rw [(GraphVariation.space _ _).2,(GraphVariation.space _ _).2,size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sub_nonneg,h]
  positivity
theorem to_four (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (ha : 4 ≤ a) (he : a%2=0) (hb : a ≤ b) :
    probability (g++[a,b]) d ≤ probability (g++[4,a+b-4]) d := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases eq : a=4
    · rw [eq,show 4+b-4=b by omega]
    have h := shift g (a-2) (b-a) d hg (by omega) (by omega)
    rw [show a-2+2=a by omega,show a+(b-a)=b by omega,show a-2+(b-a+4)=b+2 by omega] at h
    apply h.trans
    have p := ih (a-2) (by omega) (b+2) (by omega) (by omega) (by omega)
    rw [show a-2+(b+2)=a+b by omega] at p
    exact p
theorem signed_pair (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (ha : 0 < a) (hb : a ≤ b) :
    probability (g++[a,b]) d - probability (g++[a+b]) d =
      factor a b * term (g.sum+(a+b)) g a b d := by
  have pos : ∀ i ∈ g++[a,b], 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hg i hi
    · simp at hi;omega
  have h := signed_probabilities (g.sum+(a+b)) g b (a+b) [a] [] hg
    (by simp;omega) (by simp;omega) (by simp [hb]) (by simp)
    (by simp;omega) (by simp) d
  rw [probability_perm pos (List.Perm.append_left g (.swap _ _ _)),h]
  simp [comparison]
theorem odd_merge (g : List ℕ) (a b d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (ha : 0 < a) (he : a%2 ≠ 0) (hb : a ≤ b) :
    probability (g++[a,b]) d ≤ probability (g++[a+b]) d := by
  rw [← sub_nonpos,signed_pair g a b d hg ha hb]
  have e : Odd a := Nat.odd_iff.mpr (by omega)
  apply mul_nonpos_of_nonpos_of_nonneg _ (term_nonneg _ _ _ _ _ ha hb (by omega))
  rw [factor,e.neg_one_pow]
  split <;> norm_num
theorem split_four (g : List ℕ) (n d : ℕ) (hg : ∀ i ∈ g, 0 < i) (hn : 8 ≤ n) :
    probability (g++[n]) d ≤ probability (g++[4,n-4]) d := by
  have h := signed_pair g 4 (n-4) d hg (by decide) (by omega)
  rw [show 4+(n-4)=n by omega] at h
  rw [← sub_nonneg,h]
  apply mul_nonneg _ (term_nonneg _ _ _ _ _ (by omega) (by omega) (by omega))
  unfold factor
  split <;> norm_num
theorem reduce_pair (p x : List ℕ) (a b d : ℕ)
    (hp : ∀ i ∈ p, 0 < i) (hx : ∀ i ∈ x, 3 ≤ i) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    probability (p++a::b::x) d ≤ probability (p++(a+b)::x) d ∨
    (8 ≤ a+b ∧ probability (p++a::b::x) d ≤ probability (p++4::(a+b-4)::x) d) := by
  have pos : ∀ i ∈ p++x, 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hp i hi
    · have := hx i hi;omega
  have rotate (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
      probability (p++(l++x)) d = probability ((p++x)++l) d := by
    rw [List.append_assoc]
    have hp' : ∀ i ∈ (p++x)++l, 0 < i := fun i hi =>
      (List.mem_append.mp hi).elim (pos i) (hl i)
    rw [List.append_assoc] at hp'
    exact (probability_perm hp' (List.Perm.append_left p List.perm_append_comm) d).symm
  have u : [a,b].Perm [min a b,max a b] := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]
      exact .swap _ _ _
  have ab : ∀ i ∈ (p++x)++[a,b], 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact pos i hi
    · simp at hi;omega
  have start : probability (p++a::b::x) d =
      probability ((p++x)++[min a b,max a b]) d :=
    (rotate [a,b] (by simp;omega)).trans (probability_perm ab (u.append_left _) d)
  have e := min_add_max a b
  by_cases ev : min a b%2=0
  · have h := to_four (p++x) (min a b) (max a b) d pos (by omega) ev (by omega)
    rw [e,← start,← rotate [4,a+b-4] (by simp;omega)] at h
    exact Or.inr ⟨by omega,h⟩
  · have h := odd_merge (p++x) (min a b) (max a b) d pos (by omega) ev (by omega)
    rw [e,← start,← rotate [a+b] (by simp;omega)] at h
    exact Or.inl h
theorem pack_step (n : ℕ) (hn : 4 ≤ n) :
    (4::pack 4 n).Perm (pack 4 (4+n)) := by
  unfold pack
  rw [show (4+n)%4=n%4 by omega,show (4+n)/4-1=n/4-1+1 by omega,List.replicate_succ]
  exact .swap _ _ _
theorem pack_pos (n : ℕ) (hn : 4 ≤ n) : ∀ i ∈ pack 4 n, 0 < i := by
  intro i hi
  have := ((pack_admits (evenOnly:=false) (by decide) hn (by simp) (by simp)).2 i hi).1
  omega
theorem common (d k : ℕ) (p g : List ℕ) (hp : ∀ i ∈ p, 0 < i)
    (hg : ∀ i ∈ g, 3 ≤ i) (hn : 4 ≤ g.sum) (hk : g.sum+g.length < k) :
    probability (p++g) d ≤ probability (p++pack 4 g.sum) d := by
  induction k generalizing p g with
  | zero => omega
  | succ k ih =>
    have keep (l : List ℕ) (hl : ∀ i ∈ l, 3 ≤ i) (hn' : 4 ≤ l.sum)
        (size : g.sum=4+l.sum) (len : l.sum+l.length < k)
        (h : probability (p++g) d ≤ probability (p++4::l) d) :
        probability (p++g) d ≤ probability (p++pack 4 g.sum) d := by
      have pos : ∀ i ∈ p++[4], 0 < i := by
        intro i hi
        rcases List.mem_append.mp hi with hi|hi
        · exact hp i hi
        · simp at hi;omega
      have step := ih (p++[4]) l pos hl hn' len
      have pos' : ∀ i ∈ (p++[4])++pack 4 l.sum, 0 < i := fun i hi =>
        (List.mem_append.mp hi).elim (pos i) (pack_pos _ hn' i)
      rw [List.append_assoc,List.append_assoc] at step
      rw [List.append_assoc] at pos'
      rw [size]
      exact h.trans (step.trans_eq (probability_perm pos'
        (List.Perm.append_left p (pack_step l.sum hn')) d))
    match g with
    | [] => simp at hn
    | [n] =>
      simp only [List.sum_singleton,List.length_singleton] at hn hk ⊢
      by_cases h : 8 ≤ n
      · exact keep [n-4] (by simp;omega) (by simp;omega) (by simp;omega)
          (by simp;omega) (split_four p n d hp h)
      · have e : pack 4 n = [n] := by
          rw [pack,show n/4-1=0 by omega,show 4+n%4=n by omega,List.replicate_zero]
        rw [e]
    | a::b::x =>
      have ha := hg a (by simp)
      have hb := hg b (by simp)
      have hx : ∀ i ∈ x, 3 ≤ i := fun i hi => hg i (by simp [hi])
      simp only [List.sum_cons,List.length_cons] at hk
      rcases reduce_pair p x a b d hp hx ha hb with h|⟨u,h⟩
      · have h' : ∀ i ∈ (a+b)::x, 3 ≤ i := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · omega
          · exact hx i hi
        have m := ih p ((a+b)::x) hp h' (by rw [List.sum_cons];omega)
          (by rw [List.sum_cons,List.length_cons];omega)
        rw [show ((a+b)::x).sum=(a::b::x).sum by simp [add_assoc]] at m
        exact h.trans m
      · refine keep ((a+b-4)::x) ?_ (by rw [List.sum_cons];omega)
          (by simp only [List.sum_cons];omega) (by rw [List.sum_cons,List.length_cons];omega) h
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · omega
        · exact hx i hi
theorem simultaneous (n : ℕ) (hn : 4 ≤ n) :
    admits 3 false n (pack 4 n) ∧
      ∀ g, admits 3 false n g → ∀ d, probability g d ≤ probability (pack 4 n) d := by
  have h := pack_admits (evenOnly:=false) (by decide) hn (by simp) (by simp)
  refine ⟨⟨h.1,fun i hi => ⟨le_trans (by decide : 3 ≤ 4) (h.2 i hi).1,by simp⟩⟩,?_⟩
  intro g hg d
  have e := hg.1
  have t := common d (g.sum+g.length+1) [] g (by simp) (fun i hi => (hg.2 i hi).1)
    (by omega) (by omega)
  simpa only [List.nil_append,e] using t
end
end Coupon.Four
namespace Coupon.Boundary
open Filter Real Unions OmissionLimit ProbabilityBridge
open scoped Classical Topology
noncomputable section
theorem term_eq_word_count (g : List ℕ) (a b n d : ℕ)
    (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) :
    DrawBridge.term n g a b d =
      (successes (TailWords.blocks g a (b-a)) d : ℝ) / (n:ℝ)^d := by
  have hnz : (n:ℝ) ≠ 0 := by positivity
  have hp : (0:ℝ) < ↑(n-a) := by exact_mod_cast (show 0 < n-a by omega)
  have eq : 1 - (a:ℝ)/n = (↑(n-a):ℝ)/n := by
    rw [Nat.cast_sub (by omega : a ≤ n),sub_div,div_self hnz]
  rw [DrawBridge.term, probability, (GraphVariation.space _ _).2,
    DrawBridge.reduced_size g a b n h he, Nat.cast_pow, eq, div_pow]
  rw [mul_comm]
  exact div_mul_div_cancel₀ (pow_pos hp d).ne'
theorem term_eq_coefficient (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) :
    DrawBridge.term n g a b d = TailKernel.kernel g a (b-a) d / (n:ℝ)^d := by
  rw [TailWords.count_kernel hg, term_eq_word_count g a b n d hn h he]
theorem term_cut (g : List ℕ) (a b n d : ℕ) (hg : ∀ i ∈ g, 0 < i)
    (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) (hd : 2*d < n) :
    DrawBridge.term n g a b d = 0 := by
  rw [term_eq_coefficient g a b n d hg hn h he, TailKernel.coefficient, TailTrace.K,
      DrawBridge.product_cut _ _ _ (by rw [TailTrace.rest_sum]; omega), zero_div]
def T (n : ℕ) (S : List ℕ) (j d : ℕ) : ℝ :=
  (d.factorial:ℝ) * (iteratedDeriv d
    (fun t : ℝ => (exp t-1)^j * coverProduct (exp t-1) S) 0 / d.factorial) / (n:ℝ)^d
def short (S : List ℕ) := S.filter (fun x => decide (x < 3))
def long (S : List ℕ) := S.filter (fun x => !(decide (x < 3)))
def valid (n j : ℕ) (S : List ℕ) : Prop :=
  n = 2*j+S.sum ∧ (∀ i ∈ S, 0 < i) ∧ (short S).length ≤ 1
def alphabet (j : ℕ) (S : List ℕ) := List.replicate j 1 ++ S
theorem alphabet_size (n j : ℕ) (S : List ℕ) (he : n = 2*j+S.sum) :
    (alphabet j S).sum = n-j := by
  simp [alphabet]
  omega
theorem direct (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) :
    T n S j d = DrawBridge.term n S j j d := by
  rw [term_eq_coefficient S j j n d h.2.1 hn le_rfl (by have := h.1; omega), Nat.sub_self]
  have f : (fun t : ℝ => (exp t-1)^j * coverProduct (exp t-1) S) =
      TailKernel.Bfun S j 0 := by
    funext t
    simp [TailKernel.Bfun,mul_comm]
  rw [T,f,TailKernel.kernel]
theorem kernelword (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) :
    T n S j d = ((↑(n-j):ℝ)/n)^d * probability (alphabet j S) d := by
  have hj := h.1
  rw [direct n j d S hn h, DrawBridge.term, Nat.cast_sub (by omega : j ≤ n),
    sub_div, div_self (by positivity)]
  simp [alphabet,TailWords.blocks,TailTrace.rest]
theorem word_count (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) :
    T n S j d = (successes (alphabet j S) d : ℝ) / (n:ℝ)^d := by
  rw [direct n j d S hn h, term_eq_word_count S j j n d hn le_rfl (by have := h.1; omega)]
  simp [alphabet,TailWords.blocks,TailTrace.rest]
theorem cutoff (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) (hd : 2*d < n) :
    T n S j d = 0 := by
  rw [direct n j d S hn h]
  exact term_cut _ _ _ _ _ h.2.1 hn le_rfl (by have := h.1; omega) hd
theorem decompose (n j : ℕ) (S : List ℕ) (h : valid n j S) :
    (short S).sum ≤ 2 ∧ S.Perm (TailTrace.rest (long S) (short S).sum) ∧
    (∀ i ∈ long S, 3 ≤ i) ∧ n = j+(j+(short S).sum)+(long S).sum := by
  have rel : S.Perm (short S ++ long S) := (List.filter_append_perm _ S).symm
  have hl : ∀ i ∈ long S, 3 ≤ i := by
    intro i hi
    simp [long] at hi
    omega
  have hs : (short S).sum ≤ 2 ∧ TailTrace.rest (long S) (short S).sum = short S ++ long S := by
    have c := h.2.2
    cases e : short S with
    | nil => simp [TailTrace.rest]
    | cons a t =>
      rw [e,List.length_cons] at c
      have z : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst t
      have am : a ∈ short S := by rw [e]; simp
      simp [short] at am
      have pos := h.2.1 a am.1
      simp [TailTrace.rest, pos.ne', show a ≤ 2 by omega]
  have sz := rel.sum_eq
  rw [List.sum_append] at sz
  refine ⟨hs.1, by rw [hs.2]; exact rel, hl, ?_⟩
  have := h.1
  omega
theorem as_term (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) :
    T n S j d = DrawBridge.term n (long S) j (j+(short S).sum) d := by
  obtain ⟨_,perm,_,_⟩ := decompose n j S h
  have pos : ∀ i ∈ alphabet j S, 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · rw [(List.mem_replicate.mp a).2]; omega
    · exact h.2.1 i a
  rw [direct n j d S hn h, DrawBridge.term,DrawBridge.term, Nat.add_sub_cancel_left]
  simp only [Nat.sub_self,TailWords.blocks,TailTrace.rest,ite_true]
  exact congrArg ((1-(j:ℝ)/n)^d * ·)
    (DrawBridge.probability_perm pos (perm.append_left _) d)
theorem from_term (g : List ℕ) (a b n : ℕ) (hg : ∀ i ∈ g, 3 ≤ i)
    (hn : 0 < n) (h : a ≤ b) (he : n = a+b+g.sum) :
    valid n a (TailTrace.rest g (b-a)) ∧
      ∀ d, T n (TailTrace.rest g (b-a)) a d = DrawBridge.term n g a b d := by
  have no : short g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [hg x hx]
  have pos : ∀ i ∈ g, 0 < i := fun i hi => lt_of_lt_of_le (by decide : 0 < 3) (hg i hi)
  have ok : valid n a (TailTrace.rest g (b-a)) := by
    refine ⟨by rw [TailTrace.rest_sum]; omega,?_,?_⟩
    · intro i hi
      unfold TailTrace.rest at hi
      split at hi
      · exact pos i hi
      · rcases List.mem_cons.mp hi with rfl|e
        · omega
        · exact pos i e
    · unfold TailTrace.rest
      split
      · simp [no]
      · unfold short at no ⊢
        rw [List.filter_cons,no]
        split <;> simp
  refine ⟨ok,fun d => ?_⟩
  rw [direct n a d _ hn ok,DrawBridge.term,DrawBridge.term]
  simp [TailWords.blocks,TailTrace.rest]
theorem uniform (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (d : ℕ) (S : List ℕ), valid n s S →
      |(n:ℝ)^((s:ℝ)/2) * T n S s d - MaxProfile.q s (exp (-center n d))| < ε := by
  obtain ⟨N,hN⟩ := GapUniform.uniform s he
  refine ⟨N+1,fun n hn d S h => ?_⟩
  obtain ⟨_,_,hl,sz⟩ := decompose n s S h
  rw [as_term n s d S (by omega) h]
  exact hN n (by omega) d _ _ (by omega) sz hl
theorem bounded (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (d j : ℕ) (S : List ℕ), s ≤ j →
      valid n j S → (n:ℝ)^((s:ℝ)/2) * T n S j d ≤ C := by
  obtain ⟨C,p,N,hN⟩ := GapUniform.bounded s
  refine ⟨C,p,N+1,fun n hn d j S hs h => ?_⟩
  obtain ⟨_,_,hl,sz⟩ := decompose n j S h
  rw [as_term n j d S (by omega) h]
  exact hN n (by omega) d _ _ _ hs (by omega) sz hl
def ignored : List ℕ → List ℕ
  | [] => []
  | a::g => (if a < 3 then List.range a else []) ++ (ignored g).map (a+·)
theorem ignored_length (g : List ℕ) : (ignored g).length = (short g).sum := by
  induction g with
  | nil => simp [ignored,short]
  | cons a g ih =>
    unfold short at *
    by_cases ha : a < 3 <;> simp [ignored,ha,ih]
theorem ignored_mem (g : List ℕ) (i : ℕ) :
    i ∈ ignored g ↔ ∃ p a t, g = p ++ a::t ∧ a < 3 ∧ p.sum ≤ i ∧ i < p.sum+a := by
  induction g generalizing i with
  | nil =>
    simp [ignored]
  | cons a g ih =>
    rw [ignored,List.mem_append,List.mem_map]
    constructor
    · rintro (hit|⟨q,hq,rfl⟩)
      · split at hit
        · exact ⟨[],a,g,rfl,by assumption,by simp,by simpa using List.mem_range.mp hit⟩
        · contradiction
      · obtain ⟨p,b,t,e,b3,lo,up⟩ := (ih q).mp hq
        exact ⟨a::p,b,t,by simp [e],b3,by rw [List.sum_cons]; omega,
          by rw [List.sum_cons]; omega⟩
    · rintro ⟨p,b,t,e,b3,lo,up⟩
      cases p with
      | nil =>
        simp at e
        left
        simp [e.1,b3]
        simpa using up
      | cons c p =>
        rw [List.cons_append,List.cons.injEq] at e
        rw [List.sum_cons] at lo up
        right
        exact ⟨i-a,(ih _).mpr ⟨p,b,t,e.2,b3,by omega,by omega⟩,by omega⟩
theorem ignored_lt (g : List ℕ) (i : ℕ) (hi : i ∈ ignored g) : i < g.sum := by
  obtain ⟨p,a,t,rfl,_,_,up⟩ := (ignored_mem g i).mp hi
  rw [List.sum_append,List.sum_cons]
  omega
theorem ignored_size (n j : ℕ) (S : List ℕ) (h : valid n j S) :
    (ignored (alphabet j S)).length ≤ j+2 := by
  rw [ignored_length]
  have hs := (decompose n j S h).1
  simp [alphabet,short,List.filter_append] at hs ⊢
  omega
open WordMoment Window42
def relaxed {n : ℕ} (g : List ℕ) (w : List (Fin n)) : Prop :=
  ∀ v : Fin g.sum, v.val ∉ ignored g →
    left g v ∈ w.map Fin.val ∨ right g v ∈ w.map Fin.val
def loose (g : List ℕ) (n d : ℕ) : ℝ :=
  ∑ w, weight n d w * (if relaxed g w.val then 1 else 0)
theorem drop_tests (g : List ℕ) (m d : ℕ) (sz : g.sum = m) :
    0 ≤ loose g m d - probability g d ∧
    loose g m d - probability g d ≤ ((ignored g).length:ℝ) * miss m d 1 := by
  rw [empirical_cover g m d sz, loose, ← Finset.sum_sub_distrib]
  let f : Fin (ignored g).length → Fin m := fun i =>
    ⟨(ignored g).get i,by rw [← sz]; exact ignored_lt _ _ (List.get_mem _ i)⟩
  have eq : ((ignored g).length:ℝ) * miss m d 1 =
      ∑ w, ∑ i : Fin (ignored g).length, weight m d w * (if f i ∉ w.val then 1 else 0) := by
    rw [Finset.sum_comm]
    simp_rw [empirical_miss]
    simp
  rw [eq]
  constructor
  · apply Finset.sum_nonneg
    intro w _
    have hw : 0 ≤ weight m d w := by unfold weight; positivity
    have imp : covers g w.val → relaxed g w.val := fun a v _ => a v
    by_cases h : covers g w.val
    · simp [h,imp h]
    · split_ifs <;> simp_all
  · refine Finset.sum_le_sum ?_
    intro w _
    have hw : 0 ≤ weight m d w := by unfold weight; positivity
    have nn (i) : 0 ≤ weight m d w * (if f i ∉ w.val then (1:ℝ) else 0) := by
      split <;> simp [hw]
    by_cases hs : ∀ i, f i ∈ w.val
    · have imp : relaxed g w.val → covers g w.val := by
        intro ok v
        by_cases hv : v.val ∈ ignored g
        · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
          exact Or.inl (List.mem_map.mpr ⟨f i,hs i,hi⟩)
        · exact ok v hv
      apply le_trans _ (Finset.sum_nonneg (fun i _ => nn i))
      by_cases h : relaxed g w.val
      · simp [h,imp h]
      · simp [h]
        split <;> simp [hw]
    · push Not at hs
      obtain ⟨i,hi⟩ := hs
      apply le_trans _ (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i))
      rw [ite_eq_left hi, mul_one]
      split_ifs <;> simp [hw]
theorem omission_error (n j d : ℕ) (S : List ℕ) (hn : 0 < n) (h : valid n j S) :
    0 ≤ loose (alphabet j S) (n-j) d - probability (alphabet j S) d ∧
    loose (alphabet j S) (n-j) d - probability (alphabet j S) d ≤
      ((j:ℝ)+2) * (1-1/(↑(n-j):ℝ))^d := by
  obtain ⟨lo,up⟩ := drop_tests _ _ d (alphabet_size n j S h.1)
  have he := h.1
  have hm : 0 < n-j := by omega
  refine ⟨lo,?_⟩
  have le : ((ignored (alphabet j S)).length:ℝ) ≤ (j:ℝ)+2 := by
    exact_mod_cast ignored_size n j S h
  simpa [miss] using up.trans (mul_le_mul_of_nonneg_right le (basic hm hm d).1)
variable {ι : Type*} {l : Filter ι} {n d j : ι → ℕ} {S : ι → List ℕ}
theorem omission_limit (s : ℕ) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, valid (n i) s (S i)) {L : ℝ}
    (hw : Tendsto (fun i => center (n i) (d i)) l (𝓝 L)) :
    Tendsto (fun i => loose (alphabet s (S i)) (n i-s) (d i) -
      probability (alphabet s (S i)) (d i)) l (𝓝 0) := by
  have hm := (tendsto_sub_atTop_nat s).comp hn
  have z := (miss_one_zero (fun i => n i-s) d hm (shift_center s n d hn hw)).const_mul ((s:ℝ)+2)
  rw [mul_zero] at z
  refine squeeze_zero' ?_ ?_ z
  · filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with i hi hp
    exact (omission_error (n i) s (d i) (S i) hp hi).1
  · filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with i hi hp
    simpa only [miss,Nat.cast_one] using (omission_error (n i) s (d i) (S i) hp hi).2
theorem early (s : ℕ) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, s ≤ j i ∧ valid (n i) (j i) (S i))
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l atTop) :
    Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * T (n i) (S i) (j i) (d i)) l (𝓝 0) := by
  refine (Ends.early (a:=j) (b:=fun i => j i+(short (S i)).sum) (g:=fun i => long (S i))
    s hn ?_ hw).congr' ?_
  · filter_upwards [h] with i hi
    obtain ⟨_,_,hl,he⟩ := decompose _ _ _ hi.2
    exact ⟨hi.1,Nat.le_add_right _ _,he,hl⟩
  · filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with i hi hp
    rw [as_term _ _ _ _ hp hi.2]
theorem late {s : ℕ} (hs : 0 < s) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, s ≤ j i ∧ valid (n i) (j i) (S i))
    (hw : Tendsto (fun i => exp (-center (n i) (d i))) l (𝓝 0)) :
    Tendsto (fun i => (n i:ℝ)^((s:ℝ)/2) * T (n i) (S i) (j i) (d i)) l (𝓝 0) := by
  refine (Ends.late (a:=j) (b:=fun i => j i+(short (S i)).sum) (g:=fun i => long (S i))
    hs hn ?_ hw).congr' ?_
  · filter_upwards [h] with i hi
    exact ⟨hi.1,Nat.le_add_right _ _,(decompose _ _ _ hi.2).2.2.2⟩
  · filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with i hi hp
    rw [as_term _ _ _ _ hp hi.2]
end
end Coupon.Boundary
namespace Coupon.Coloring
open Unions Isolated Diameter
variable {g : List ℕ} {n : ℕ}
def adjacent (g : List ℕ) (i j : Fin g.sum) : Prop :=
  after g i = j ∨ after g j = i
def bipartite (g : List ℕ) : Prop :=
  ∃ c : Fin g.sum → Bool, ∀ i, c i ≠ c (after g i)
def triangle (g : List ℕ) : Prop :=
  ∃ x y z : Fin g.sum, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
    adjacent g x y ∧ adjacent g y z ∧ adjacent g z x
theorem adjacent_coloring (g : List ℕ) :
    bipartite g ↔ ∃ c : Fin g.sum → Bool, ∀ i j, adjacent g i j → c i ≠ c j := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,?_⟩
    rintro i j (rfl|rfl)
    · exact h _
    exact (h _).symm
  rintro ⟨c,h⟩
  exact ⟨c,fun i => h i _ (.inl rfl)⟩
theorem alternating (c : ℕ → Bool) (h : ∀ i < (n::g).sum, c i ≠ c (following (n::g) i))
    (i : ℕ) (hi : i < n) : c i = c 0 ↔ i % 2 = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have diff := h i (by rw [List.sum_cons]; omega)
    rw [following_head _ _ _ (by omega),ite_eq_right (by omega : i+1 ≠ n)] at diff
    have aux : c (i+1) = c 0 ↔ c i ≠ c 0 := by
      generalize c i = a at diff ⊢
      generalize c (i+1) = b at diff ⊢
      generalize c 0 = z
      cases a <;> cases b <;> cases z <;> simp_all
    rw [aux,ne_eq,ih (by omega)]
    omega
theorem coloring_forces_even (g : List ℕ) (c : ℕ → Bool)
    (h : ∀ i < g.sum, c i ≠ c (following g i)) : ∀ j ∈ g, Even j := by
  induction g generalizing c with
  | nil => simp
  | cons n g ih =>
    intro j hj
    rcases List.mem_cons.mp hj with eq|ht
    · subst n
      rw [Nat.even_iff]
      by_cases hn : j = 0
      · simp [hn]
      have hlast := h (j-1) (by rw [List.sum_cons]; omega)
      rw [following_head _ _ _ (by omega),ite_eq_left (show j-1+1=j by omega)] at hlast
      have hp := (alternating c h (j-1) (by omega)).not.mp hlast
      omega
    apply ih (fun i => c (n+i)) _ j ht
    intro i hi
    have hu := h (n+i) (by rw [List.sum_cons]; omega)
    rw [following_tail] at hu
    exact hu
theorem successor_parity (g : List ℕ) (he : ∀ j ∈ g, Even j) (i : ℕ) (hi : i < g.sum) :
    i % 2 ≠ following g i % 2 := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have hn := Nat.even_iff.mp (he n List.mem_cons_self)
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · rw [following_head n g i h]
      split <;> omega
    obtain ⟨k,rfl⟩ : ∃ k, i = n + k := ⟨i-n,by omega⟩
    have ht := ih (fun j hj => he j (List.mem_cons_of_mem _ hj)) k (by omega)
    rw [following_tail]
    omega
theorem bipartite_iff (g : List ℕ) : bipartite g ↔ ∀ j ∈ g, Even j := by
  constructor
  · rintro ⟨c,hc⟩
    let C (i : ℕ) := if hi : i < g.sum then c ⟨i,hi⟩ else false
    apply coloring_forces_even g C
    intro i hi
    unfold C
    rw [dite_eq_left hi,dite_eq_left (following_lt g i hi)]
    exact hc ⟨i,hi⟩
  intro he
  refine ⟨fun i => decide (i.val % 2 = 0),?_⟩
  intro i h
  have hi := successor_parity g he i.val i.isLt
  change decide (i.val % 2 = 0) = decide (following g i.val % 2 = 0) at h
  have h' : i.val % 2 = 0 ↔ following g i.val % 2 = 0 := by simpa using h
  omega
theorem close_triangle {x y z : Fin g.sum} (xy : after g x = y)
    (yz : adjacent g y z) (zx : adjacent g z x) (hyz : y ≠ z) (hzx : z ≠ x) :
    after g (after g (after g x)) = x := by
  rcases yz with a|a
  · rcases zx with b|b
    · rw [xy,a,b]
    exact (hyz (xy.symm.trans b)).elim
  exact (hzx (Isolated.injective g (a.trans xy.symm))).elim
def returns (g : List ℕ) : Prop :=
  ∃ i < g.sum, following g i ≠ i ∧ following g (following g (following g i)) = i
theorem triangle_iff_returns (g : List ℕ) : triangle g ↔ returns g := by
  constructor
  · rintro ⟨x,y,z,nxy,nyz,nzx,hxy,hyz,hzx⟩
    refine ⟨x.val,x.isLt,?_,?_⟩
    · intro eq
      have hx : after g x = x := Fin.ext eq
      rcases hxy with a|a
      · exact nxy (hx.symm.trans a)
      exact nxy (Isolated.injective g (hx.trans a.symm))
    have hx : after g (after g (after g x)) = x := by
      rcases hxy with a|a
      · exact close_triangle a hyz hzx nyz nzx
      rcases hzx with b|b
      · exact (nyz (Isolated.injective g (a.trans b.symm))).elim
      have hzy : adjacent g z y := Or.symm hyz
      exact close_triangle b hzy (Or.inl a) nyz.symm nxy.symm
    exact congrArg Fin.val hx
  rintro ⟨i,hi,ne,eq⟩
  let x : Fin g.sum := ⟨i,hi⟩
  have hn : after g x ≠ x := fun e => ne (congrArg Fin.val e)
  have he : after g (after g (after g x)) = x := Fin.ext eq
  have h₂ : after g (after g x) ≠ x := by
    intro h
    rw [h] at he
    exact hn he
  exact ⟨x,after g x,after g (after g x),hn.symm,
    fun h => hn.symm (Isolated.injective g h),h₂,.inl rfl,.inl rfl,.inl he⟩
theorem head_return {i : ℕ} (hi : i < n)
    (hne : following (n::g) i ≠ i)
    (h : following (n::g) (following (n::g) (following (n::g) i)) = i) : n = 3 := by
  let j := following (n::g) i
  let k := following (n::g) j
  have e₁ : j = if i+1 = n then 0 else i+1 := following_head n g i hi
  have hj : j < n := by split at e₁ <;> omega
  have e₂ : k = if j+1 = n then 0 else j+1 := following_head n g j hj
  have hk : k < n := by split at e₂ <;> omega
  have e₃ := following_head n g k hk
  change following (n::g) k = i at h
  change j ≠ i at hne
  rw [h] at e₃
  split at e₁ <;> split at e₂ <;> split at e₃ <;> omega
theorem returns_iff (g : List ℕ) : returns g ↔ 3 ∈ g := by
  induction g with
  | nil => simp [returns]
  | cons n g ih =>
    rw [List.mem_cons,← ih]
    constructor
    · rintro ⟨i,hi,ne,eq⟩
      by_cases h : i < n
      · exact Or.inl (head_return h ne eq).symm
      obtain ⟨k,rfl⟩ : ∃ k, i = n+k := ⟨i-n,by omega⟩
      rw [List.sum_cons] at hi
      simp only [following_tail,ne_eq,Nat.add_right_inj] at ne eq
      exact Or.inr ⟨k,by omega,ne,eq⟩
    rintro (rfl | ⟨i,hi,ne,eq⟩)
    · refine ⟨0,by rw [List.sum_cons]; omega,?_,?_⟩ <;>
        simp [following]
    refine ⟨n+i,by rw [List.sum_cons]; omega,?_,?_⟩
    · simpa only [following_tail,ne_eq,Nat.add_right_inj] using ne
    simp only [following_tail,eq]
theorem triangle_iff (g : List ℕ) : triangle g ↔ 3 ∈ g :=
  (triangle_iff_returns g).trans (returns_iff g)
theorem bipartite_class (n : ℕ) (g : List ℕ) :
    admits 3 false n g ∧ bipartite g ↔ admits 4 true n g := by
  rw [bipartite_iff]
  constructor
  · rintro ⟨⟨size,h⟩,he⟩
    refine ⟨size,?_⟩
    intro i hi
    have p := (h i hi).1
    have q := Nat.even_iff.mp (he i hi)
    exact ⟨by omega,fun _ => he i hi⟩
  rintro ⟨size,h⟩
  exact ⟨⟨size,fun i hi => ⟨(by decide : 3 ≤ 4).trans (h i hi).1,by simp⟩⟩,
    fun i hi => (h i hi).2 rfl⟩
theorem triangle_free_class (n : ℕ) (g : List ℕ) :
    admits 3 false n g ∧ ¬triangle g ↔ admits 4 false n g := by
  rw [triangle_iff]
  constructor
  · rintro ⟨⟨size,h⟩,hne⟩
    refine ⟨size,?_⟩
    intro i hi
    have h₁ := (h i hi).1
    have h₂ : i ≠ 3 := fun e => hne (e ▸ hi)
    exact ⟨by omega,by simp⟩
  rintro ⟨size,h⟩
  exact ⟨⟨size,fun i hi => ⟨(by decide : 3 ≤ 4).trans (h i hi).1,by simp⟩⟩,
    fun hi => (by have := (h 3 hi).1; omega)⟩
end Coupon.Coloring
namespace Coupon.ContextTail
open Real Filter ProbabilityBridge OmissionLimit
open scoped Topology
noncomputable section
variable {g h : List ℕ} {n d : ℕ} {b η ε : ℝ}
theorem density (hn : 15 ≤ n) (size : g.sum = n) (hg : ∀ i ∈ g, 3 ≤ i)
    (hd : (d:ℝ)/n ≤ b) :
    probability g d ≤ exp (-(n:ℝ) * exp (-4*b) / 5) := by
  obtain ⟨k,hk,p⟩ := Ends.pair_bound (g := g) (a := 0) (b := 0) d hn
    (by omega) le_rfl (by omega) hg
  change probability g d ≤ exp (-(k:ℝ) * miss n d 2) at p
  have l : (15:ℝ) ≤ n := by exact_mod_cast hn
  have t : (0:ℝ) < n := by linarith
  have hb := (show 0 ≤ (d:ℝ)/n by positivity).trans hd
  have e : exp (-4*b) ≤ miss n d 2 := by
    refine le_trans ?_ (Ends.miss_lower n d 2 (by omega))
    rw [exp_le_exp,Nat.cast_ofNat,le_div_iff₀ (by linarith : 0 < (n:ℝ)-2)]
    linarith [(div_le_iff₀ t).mp hd,mul_nonneg hb (show 0 ≤ (n:ℝ)-4 by linarith)]
  have c : (n:ℝ) ≤ 5*k := by exact_mod_cast hk
  have r := mul_le_mul c e (exp_pos _).le (by positivity)
  exact p.trans (exp_le_exp.mpr (by linarith))
theorem larger (hn : 15 ≤ n) (sg : g.sum = n) (sh : h.sum = n)
    (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i) (hd : (d:ℝ)/n ≤ b) :
    max (probability g d) (probability h d) ≤ exp (-(n:ℝ)*exp (-4*b)/5) :=
  max_le (density hn sg hg hd) (density hn sh hh hd)
theorem cdf (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) →
      ∀ d : ℕ, |probability g d - exp (-exp (-center n d))| < ε := by
  obtain ⟨N,hN⟩ := GapUniform.uniform 0 he
  refine ⟨N,?_⟩
  intro n hn g e hg d
  have r := hN n hn d 0 g le_rfl (by omega) hg
  simpa [DrawBridge.term,TailWords.blocks,TailTrace.rest,MaxProfile.q] using r
theorem concentration (hη : 0 < η) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) →
      ∀ d : ℕ,
      ((d:ℝ) ≤ (1-η)*((n:ℝ)*log n/2) → probability g d < ε) ∧
      ((1+η)*((n:ℝ)*log n/2) ≤ d → 1-ε < probability g d) := by
  have t : Tendsto (fun n : ℕ => η*log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
  have a : Tendsto (fun n : ℕ => exp (-exp (η*log n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp t))
  have z : Tendsto (fun n : ℕ => exp (-(η*log n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
  obtain ⟨A,hA⟩ := eventually_atTop.1 (a.eventually_lt_const (half_pos he))
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (z.eventually_lt_const (half_pos he))
  obtain ⟨M,hM⟩ := cdf (half_pos he)
  refine ⟨A+Z+M+1,?_⟩
  intro n hn g e hg d
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨lo,hi⟩ := abs_lt.mp (hM n (by omega) g e hg d)
  constructor
  · intro hd
    have w : center n d ≤ -(η*log n) := by
      rw [center,sub_le_iff_le_add,div_le_iff₀ p]
      linarith
    have le : exp (-exp (-center n d)) ≤ exp (-exp (η*log n)) :=
      exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (by linarith)))
    linarith only [hi,le,hA n (by omega)]
  · intro hd
    have w : η*log n ≤ center n d := by
      rw [center,le_sub_iff_add_le,le_div_iff₀ p]
      linarith
    have le := exp_le_exp.mpr (neg_le_neg w)
    linarith only [lo,le,add_one_le_exp (-exp (-center n d)),hZ n (by omega)]
theorem interval (hη : 0 < η) (hη' : η ≤ 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : List ℕ, g.sum = n → (∀ i ∈ g, 3 ≤ i) →
      1-ε < probability g ⌊(1+η)*((n:ℝ)*log n/2)⌋₊ -
        probability g ⌊(1-η)*((n:ℝ)*log n/2)⌋₊ := by
  obtain ⟨A,hA⟩ := concentration (half_pos hη) (half_pos he)
  have t : Tendsto (fun n : ℕ => η*log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
  obtain ⟨M,hM⟩ := eventually_atTop.1 (t.eventually (eventually_ge_atTop 4))
  refine ⟨A+M+1,?_⟩
  intro n hn g e hg
  have p : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have u : 4 ≤ (n:ℝ)*(η*log n) := by
    have z : 4 ≤ η*log n := hM n (by omega)
    exact z.trans (le_mul_of_one_le_left (by linarith) p)
  have low := (hA n (by omega) g e hg ⌊(1-η)*((n:ℝ)*log n/2)⌋₊).1
  have high := (hA n (by omega) g e hg ⌊(1+η)*((n:ℝ)*log n/2)⌋₊).2
  have left := low ((Nat.floor_le (mul_nonneg (sub_nonneg.mpr hη')
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (log_nonneg p)) (by norm_num)))).trans
      (by linarith only [u]))
  have right := high (by linarith only [u,Nat.lt_floor_add_one ((1+η)*((n:ℝ)*log n/2))])
  linarith only [left,right]
theorem interval_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ} {G : ι → List ℕ}
    (hη : 0 < η) (hη' : η ≤ 1) (hn : Tendsto n l atTop)
    (hg : ∀ᶠ i in l, (G i).sum = n i ∧ ∀ x ∈ G i, 3 ≤ x) :
    Tendsto (fun i => probability (G i) ⌊(1+η)*((n i:ℝ)*log (n i)/2)⌋₊ -
        probability (G i) ⌊(1-η)*((n i:ℝ)*log (n i)/2)⌋₊) l (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨N,hN⟩ := interval hη hη' (sub_pos.mpr hy)
    filter_upwards [hg,hn.eventually (eventually_ge_atTop N)] with i h hi
    simpa only [sub_sub_cancel] using hN (n i) hi (G i) h.1 h.2
  · intro y hy
    filter_upwards [hg,hn.eventually (eventually_gt_atTop 0)] with i h hi
    have p : 0 < (G i).sum := by rw [h.1]; exact hi
    exact lt_of_le_of_lt ((sub_le_self _ (Ends.probability_unit (G i) _ p).1).trans
      (Ends.probability_unit (G i) _ p).2) hy
end
end Coupon.ContextTail
