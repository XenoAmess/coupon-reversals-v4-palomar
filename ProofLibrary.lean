module
public import ProofDependencies1
@[expose] public section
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
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
noncomputable section
variable {g : ℕ} {x y t z : ℝ}
def w (g : ℕ) (z : ℝ) : ℝ := z ^ g * exp (-(z ^ 2))
def A (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (t - z)) '' Ici 0)
def B (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (z - t)) '' Ici 0)
def W (g : ℕ) : ℝ := sSup (w g '' Ici 0)
theorem w_zero (hg : 0 < g) : w g 0 = 0 := by
  simp [w, zero_pow hg.ne']
theorem w_pos (g : ℕ) (hz : 0 < z) : 0 < w g z := by
  unfold w
  positivity
theorem w_nonneg (g : ℕ) (hz : 0 ≤ z) : 0 ≤ w g z := by
  unfold w
  positivity
theorem w_continuous (g : ℕ) : Continuous (w g) := by
  unfold w
  fun_prop
theorem w_next (g : ℕ) (z : ℝ) : w (g+1) z = w g z * z := by
  simp only [w, pow_succ]
  ring
theorem w_decay (g : ℕ) : Tendsto (w g) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero g)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz using w_nonneg g hz
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith))
      (pow_nonneg (by linarith : 0 ≤ z) g)
theorem decay_max {f : ℝ → ℝ} (hc : Continuous f) (hd : Tendsto f atTop (𝓝 0))
    (h0 : 0 ≤ f 0) : IsGreatest (f '' Ici 0) (sSup (f '' Ici 0)) := by
  suffices ∃ v, IsGreatest (f '' Ici 0) v by
    obtain ⟨v, hv⟩ := this
    rwa [hv.csSup_eq]
  by_cases h : ∃ u, 0 ≤ u ∧ 0 < f u
  · obtain ⟨u, hu, hfu⟩ := h
    obtain ⟨M, hm⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hfu))
    have hut : u ∈ Icc 0 (max M u) := ⟨hu, le_max_right _ _⟩
    obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hut⟩ hc.continuousOn
    refine ⟨f a, ⟨a, ha.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases le_total z (max M u) with hle|hle
    · exact hmax ⟨hz, hle⟩
    · exact (hm z ((le_max_left _ _).trans hle)).le.trans (hmax hut)
  · refine ⟨f 0, ⟨0, self_mem_Ici, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (le_of_not_gt fun hp => h ⟨z, hz, hp⟩).trans h0
theorem W_max (g : ℕ) : IsGreatest (w g '' Ici 0) (W g) :=
  decay_max (w_continuous g) (w_decay g) (w_nonneg g le_rfl)
theorem le_W (g : ℕ) (hz : 0 ≤ z) : w g z ≤ W g :=
  (W_max g).2 ⟨z, hz, rfl⟩
theorem W_pos (g : ℕ) : 0 < W g :=
  (w_pos g zero_lt_one).trans_le (le_W g zero_le_one)
theorem A_max (hg : 0 < g) (t : ℝ) :
    IsGreatest ((fun z => w g z * (t-z)) '' Ici 0) (A g t) := by
  apply decay_max (f := fun z => w g z * (t-z)) (by unfold w; fun_prop)
  · have h := ((w_decay g).mul_const t).sub (w_decay (g+1))
    simpa only [zero_mul, sub_zero, w_next, mul_sub] using h
  · simp [w_zero hg]
theorem B_max (hg : 0 < g) (t : ℝ) :
    IsGreatest ((fun z => w g z * (z-t)) '' Ici 0) (B g t) := by
  apply decay_max (f := fun z => w g z * (z-t)) (by unfold w; fun_prop)
  · have h := (w_decay (g+1)).sub ((w_decay g).mul_const t)
    simpa only [zero_mul, sub_zero, w_next, mul_sub] using h
  · simp [w_zero hg]
theorem le_A (hg : 0 < g) (t : ℝ) (hz : 0 ≤ z) : w g z * (t-z) ≤ A g t :=
  (A_max hg t).2 ⟨z, hz, rfl⟩
theorem le_B (hg : 0 < g) (t : ℝ) (hz : 0 ≤ z) : w g z * (z-t) ≤ B g t :=
  (B_max hg t).2 ⟨z, hz, rfl⟩
theorem A_zero (hg : 0 < g) : A g 0 = 0 := by
  obtain ⟨z, hz, h⟩ := (A_max hg 0).1
  exact le_antisymm (h ▸ mul_nonpos_of_nonneg_of_nonpos (w_nonneg g hz)
    (sub_nonpos.2 hz)) (by simpa using le_A hg 0 (le_refl 0))
theorem A_pos (hg : 0 < g) (ht : 0 < t) : 0 < A g t :=
  (mul_pos (w_pos g (half_pos ht)) (sub_pos.mpr (half_lt_self ht))).trans_le
    (le_A hg t (half_pos ht).le)
theorem B_pos (hg : 0 < g) (ht : 0 ≤ t) : 0 < B g t :=
  (mul_pos (w_pos g (by linarith : 0 < t+1)) (by linarith : 0 < t+1-t)).trans_le
    (le_B hg t (by linarith))
theorem left_interval (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z)
    (h : w g z * (t-z) = A g t) : z ∈ Ioo 0 t := by
  have hp := h.symm ▸ A_pos hg ht
  constructor
  · exact hz.lt_of_ne (by rintro rfl; simp [w_zero hg] at hp)
  · exact lt_of_not_ge fun hn => (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos (w_nonneg g hz) (sub_nonpos.mpr hn))) hp
theorem right_interval (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : w g z * (z-t) = B g t) : t < z := by
  have hp := h.symm ▸ B_pos hg ht
  exact lt_of_not_ge fun hn => (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos (w_nonneg g hz) (sub_nonpos.mpr hn))) hp
theorem A_increasing (hg : 0 < g) : StrictMonoOn (A g) (Ici 0) := by
  intro x hx y _ hxy
  rcases (show 0 ≤ x from hx).eq_or_lt with h|h
  · subst x
    rw [A_zero hg]
    exact A_pos hg hxy
  obtain ⟨z, hz, e⟩ := (A_max hg x).1
  have hp := w_pos g (left_interval hg h hz e).1
  exact e.symm.trans_lt ((mul_lt_mul_of_pos_left (show x-z < y-z by linarith)
    hp).trans_le (le_A hg y hz))
theorem B_decreasing (hg : 0 < g) : StrictAntiOn (B g) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨z, hz, e⟩ := (B_max hg y).1
  have hp := w_pos g (lt_of_le_of_lt hy (right_interval hg hy hz e))
  exact e.symm.trans_lt ((mul_lt_mul_of_pos_left (show z-y < z-x by linarith)
    hp).trans_le (le_B hg x hz))
theorem A_diff (hg : 0 < g) (x y : ℝ) :
    A g x - A g y ≤ W g * |x-y| := by
  obtain ⟨z, hz, e⟩ := (A_max hg x).1
  calc
    _ ≤ w g z * (x-z) - w g z * (y-z) := sub_le_sub e.ge (le_A hg y hz)
    _ = w g z * (x-y) := by ring
    _ ≤ w g z * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (w_nonneg g hz)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_W g hz) (abs_nonneg _)
theorem B_diff (hg : 0 < g) (x y : ℝ) :
    B g x - B g y ≤ W g * |x-y| := by
  obtain ⟨z, hz, e⟩ := (B_max hg x).1
  calc
    _ ≤ w g z * (z-x) - w g z * (z-y) := sub_le_sub e.ge (le_B hg y hz)
    _ = w g z * (y-x) := by ring
    _ ≤ w g z * |x-y| := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans_eq (abs_sub_comm y x)) (w_nonneg g hz)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_W g hz) (abs_nonneg _)
theorem peak_lipschitz {f : ℝ → ℝ}
    (h : ∀ x y, f x - f y ≤ W g * |x-y|) : LipschitzWith ⟨W g, (W_pos g).le⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h' := h y x
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by change -(W g * |x-y|) ≤ _; linarith, h x y⟩
theorem A_lipschitz (hg : 0 < g) : LipschitzWith ⟨W g, (W_pos g).le⟩ (A g) :=
  peak_lipschitz (A_diff hg)
theorem B_lipschitz (hg : 0 < g) : LipschitzWith ⟨W g, (W_pos g).le⟩ (B g) :=
  peak_lipschitz (B_diff hg)
theorem A_limit (hg : 0 < g) : Tendsto (A g) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop (M / w g 1 + 1)] with t ht
  apply le_trans _ (le_A hg t zero_le_one)
  rw [mul_comm, ← div_le_iff₀ (w_pos g zero_lt_one)]
  linarith
theorem B_limit (hg : 0 < g) : Tendsto (B g) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using ha.trans (B_pos hg ht)
  · obtain ⟨M, hm⟩ := eventually_atTop.1 ((w_decay (g+1)).eventually (gt_mem_nhds hb))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    obtain ⟨z, hz, h⟩ := (B_max hg t).1
    have hb' := hm z (ht.trans (right_interval hg ht0 hz h).le)
    rw [w_next] at hb'
    exact h.symm.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (sub_le_self _ ht0) (w_nonneg g hz)) hb')
theorem unique_balance (hg : 0 < g) : ∃! t, 0 < t ∧ A g t = B g t := by
  obtain ⟨T, hT, hbig⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((A_limit hg).eventually (eventually_ge_atTop (B g 0)))).exists
  have hc := (A_lipschitz hg).continuous.sub (B_lipschitz hg).continuous
  have hlo : A g 0 - B g 0 < 0 := by rw [A_zero hg]; linarith [B_pos hg le_rfl]
  have hhi : 0 ≤ A g T - B g T := sub_nonneg.2
    (((B_decreasing hg).antitoneOn self_mem_Ici hT hT).trans hbig)
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hT hc.continuousOn
    (show 0 ∈ Icc (A g 0 - B g 0) (A g T - B g T) from ⟨hlo.le, hhi⟩)
  change A g t - B g t = 0 at h
  refine ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; linarith), sub_eq_zero.mp h⟩, ?_⟩
  rintro y ⟨hy, eq⟩
  rcases lt_trichotomy y t with hyt|e|hty
  · linarith [(A_increasing hg hy.le ht.1 hyt), (B_decreasing hg hy.le ht.1 hyt)]
  · exact e
  · linarith [(A_increasing hg ht.1 hy.le hty), (B_decreasing hg ht.1 hy.le hty)]
def tStar (g : ℕ) : ℝ := if h : 0 < g then (unique_balance h).exists.choose else 0
def K (g : ℕ) : ℝ := A g (tStar g) / (g+1 : ℝ)
theorem balanced (hg : 0 < g) : 0 < tStar g ∧ A g (tStar g) = B g (tStar g) := by
  rw [tStar, dite_eq_left hg]
  exact (unique_balance hg).exists.choose_spec
theorem K_pos (hg : 0 < g) : 0 < K g :=
  div_pos (A_pos hg (balanced hg).1) (by positivity)
theorem below_balance (hg : 0 < g) (ht : 0 ≤ t) (h : t < tStar g) :
    A g t < A g (tStar g) ∧ A g t < B g t := by
  have h1 := A_increasing hg ht (balanced hg).1.le h
  have h2 := B_decreasing hg ht (balanced hg).1.le h
  exact ⟨h1, h1.trans ((balanced hg).2.trans_lt h2)⟩
theorem above_balance (hg : 0 < g) (h : tStar g < t) :
    B g t < A g (tStar g) ∧ B g t < A g t := by
  have h1 := A_increasing hg (balanced hg).1.le ((balanced hg).1.trans h).le h
  have h2 := B_decreasing hg (balanced hg).1.le ((balanced hg).1.trans h).le h
  exact ⟨h2.trans_eq (balanced hg).2.symm, (h2.trans_eq (balanced hg).2.symm).trans h1⟩
theorem min_optimal (hg : 0 < g) (ht : 0 ≤ t) :
    min (A g t) (B g t) ≤ A g (tStar g) ∧
      (min (A g t) (B g t) = A g (tStar g) ↔ t = tStar g) := by
  rcases lt_trichotomy t (tStar g) with h|h|h
  · have hlt := (min_le_left (A g t) (B g t)).trans_lt (below_balance hg ht h).1
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne⟩
  · subst t
    simp [(balanced hg).2]
  · have hlt := (min_le_right (A g t) (B g t)).trans_lt (above_balance hg h).1
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne'⟩
theorem scaled_optimal {a b : ℝ} (hg : 0 < g) (ha : 0 ≤ a)
    (hb : 0 < b) (hcap : b ≤ 1 / (g+1 : ℝ)) :
    b * min (A g (a/b)) (B g (a/b)) ≤ K g ∧
    (b * min (A g (a/b)) (B g (a/b)) = K g ↔
      a = tStar g / (g+1 : ℝ) ∧ b = 1 / (g+1 : ℝ)) := by
  obtain ⟨hmax, heq⟩ := min_optimal hg (div_nonneg ha hb.le)
  have h1 := mul_le_mul_of_nonneg_left hmax hb.le
  have h2 := mul_le_mul_of_nonneg_right hcap (A_pos hg (balanced hg).1).le
  have hk : K g = (1 / (g+1 : ℝ)) * A g (tStar g) := by unfold K; ring
  rw [hk]
  refine ⟨h1.trans h2, ?_⟩
  constructor
  · intro h
    have hb' := mul_right_cancel₀ (A_pos hg (balanced hg).1).ne'
      (le_antisymm h2 (h.ge.trans h1))
    have ha' := heq.mp (mul_left_cancel₀ hb.ne' (le_antisymm h1 (h2.trans h.ge)))
    refine ⟨?_, hb'⟩
    rw [(div_eq_iff hb.ne').mp ha', hb']
    ring
  · rintro ⟨ha', hb'⟩
    have ha'' : a / b = tStar g := by
      rw [div_eq_iff hb.ne', ha', hb']
      ring
    rw [heq.mpr ha'', hb']
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
noncomputable section
variable {g : ℕ} {a b z v : ℝ}
def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j:ℝ)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))) * exp (-x)
def profile (g : ℕ) (a b z : ℝ) : ℝ := w g z * (b*z-a)
def peak (g : ℕ) (a b : ℝ) : ℝ := sSup (profile g a b '' Ici 0)
def gap (g : ℕ) (a b : ℝ) : ℝ := min (peak g a b) (peak g (-a) (-b))
theorem q_square (g : ℕ) (hz : 0 ≤ z) : q g (z^2) = w g z := by
  unfold q w
  rw [← rpow_natCast_mul hz, show (↑(2 : ℕ):ℝ) * (g/2 : ℝ) = g by push_cast; ring,
    rpow_natCast]
theorem q_sqrt (g : ℕ) (hv : 0 ≤ v) : q g v = w g (Real.sqrt v) := by
  simpa only [Real.sq_sqrt hv] using q_square g (Real.sqrt_nonneg v)
theorem profile_eq (g : ℕ) (a b z : ℝ) :
    profile g a b z = b * w (g+1) z - a * w g z := by
  rw [profile, w_next]
  ring
theorem profile_sqrt (g : ℕ) (a b : ℝ) (hv : 0 ≤ v) :
    -a * q g v + b * q (g+1) v = profile g a b (Real.sqrt v) := by
  rw [profile_eq, q_sqrt g hv, q_sqrt (g+1) hv]
  ring
theorem profile_neg (g : ℕ) (a b z : ℝ) :
    profile g (-a) (-b) z = -profile g a b z := by
  unfold profile
  ring
theorem profile_continuous (g : ℕ) (a b : ℝ) : Continuous (profile g a b) := by
  unfold profile w
  fun_prop
theorem profile_decay (g : ℕ) (a b : ℝ) : Tendsto (profile g a b) atTop (𝓝 0) := by
  have h := ((w_decay (g+1)).const_mul b).sub ((w_decay g).const_mul a)
  change Tendsto (fun z => profile g a b z) atTop (𝓝 0)
  simpa only [mul_zero, sub_zero, profile_eq] using h
theorem peak_max (hg : 0 < g) (a b : ℝ) :
    IsGreatest (profile g a b '' Ici 0) (peak g a b) :=
  decay_max (profile_continuous g a b) (profile_decay g a b) (by simp [profile, w_zero hg])
theorem le_peak (hg : 0 < g) (a b : ℝ) (hz : 0 ≤ z) :
    profile g a b z ≤ peak g a b :=
  (peak_max hg a b).2 ⟨z, hz, rfl⟩
theorem peak_nonneg (hg : 0 < g) (a b : ℝ) : 0 ≤ peak g a b := by
  simpa [profile, w_zero hg] using le_peak hg a b (le_refl 0)
theorem gap_nonneg (hg : 0 < g) (a b : ℝ) : 0 ≤ gap g a b :=
  le_min (peak_nonneg hg _ _) (peak_nonneg hg _ _)
theorem peak_zero (hg : 0 < g) (ha : 0 ≤ a) (hb : b ≤ 0) : peak g a b = 0 := by
  obtain ⟨z, hz, e⟩ := (peak_max hg a b).1
  exact le_antisymm (e.ge.trans (mul_nonpos_of_nonneg_of_nonpos (w_nonneg g hz)
    (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hb hz).trans ha)))) (peak_nonneg hg a b)
theorem gap_zero (hg : 0 < g) (ha : 0 ≤ a) (h : a = 0 ∨ b ≤ 0) : gap g a b = 0 := by
  refine le_antisymm ?_ (gap_nonneg hg a b)
  rcases h with rfl|hb
  · rcases le_total 0 b with hb|hb
    · exact (min_le_right _ _).trans_eq (peak_zero hg (by simp) (neg_nonpos.mpr hb))
    · exact (min_le_left _ _).trans_eq (peak_zero hg ha hb)
  · exact (min_le_left _ _).trans_eq (peak_zero hg ha hb)
theorem peak_scaled (hg : 0 < g) (a : ℝ) (hb : 0 < b) : peak g a b = b * B g (a/b) := by
  have e (z : ℝ) : profile g a b z = b * (w g z * (z-a/b)) := by
    unfold profile
    field_simp
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := (peak_max hg a b).1
    rw [← he, e]
    exact mul_le_mul_of_nonneg_left (le_B hg _ hz) hb.le
  · obtain ⟨z, hz, he⟩ := (B_max hg (a/b)).1
    change w g z * (z-a/b) = B g (a/b) at he
    rw [← he, ← e]
    exact le_peak hg _ _ hz
theorem peak_scaled_neg (hg : 0 < g) (a : ℝ) (hb : 0 < b) :
    peak g (-a) (-b) = b * A g (a/b) := by
  have e (z : ℝ) : profile g (-a) (-b) z = b * (w g z * (a/b-z)) := by
    unfold profile
    field_simp
    ring
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := (peak_max hg (-a) (-b)).1
    rw [← he, e]
    exact mul_le_mul_of_nonneg_left (le_A hg _ hz) hb.le
  · obtain ⟨z, hz, he⟩ := (A_max hg (a/b)).1
    change w g z * (a/b-z) = A g (a/b) at he
    rw [← he, ← e]
    exact le_peak hg _ _ hz
theorem gap_scaled (hg : 0 < g) (a : ℝ) (hb : 0 < b) :
    gap g a b = b * min (A g (a/b)) (B g (a/b)) := by
  rw [gap, peak_scaled hg a hb, peak_scaled_neg hg a hb, min_comm,
    mul_min_of_nonneg _ _ hb.le]
theorem gap_optimal (hg : 0 < g) (ha : 0 ≤ a) (hcap : b ≤ 1 / (g+1 : ℝ)) :
    gap g a b ≤ K g ∧
    (gap g a b = K g ↔ a = tStar g / (g+1 : ℝ) ∧ b = 1 / (g+1 : ℝ)) := by
  rcases le_or_gt b 0 with hb|hb
  · rw [gap_zero hg ha (.inr hb)]
    have hb' : b < 1 / (g+1 : ℝ) := lt_of_le_of_lt hb (by positivity)
    exact ⟨(K_pos hg).le, iff_of_false (K_pos hg).ne (fun h => hb'.ne h.2)⟩
  · rw [gap_scaled hg a hb]
    exact scaled_optimal hg ha hb hcap
theorem peak_escape {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (hg : 0 < g)
    (ha : Tendsto a l atTop) (hb : ∀ᶠ i in l, b i ≤ 1) :
    Tendsto (fun i => peak g (a i) (b i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall (fun _ =>
    hr.trans_le (peak_nonneg hg _ _)), fun r hr => ?_⟩
  obtain ⟨M, hm⟩ := eventually_atTop.1 ((w_decay (g+1)).eventually (gt_mem_nhds hr))
  filter_upwards [ha.eventually (eventually_ge_atTop M),
    ha.eventually (eventually_ge_atTop 0), hb] with i hM ha0 hbi
  obtain ⟨z, hz, he⟩ := (peak_max hg (a i) (b i)).1
  have hbz : b i * z ≤ z := mul_le_of_le_one_left hz hbi
  rw [← he, profile]
  rcases le_total z (a i) with h|h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (w_nonneg g hz)
      (sub_nonpos.2 (hbz.trans h))) hr
  · have hlt := hm z (hM.trans h)
    rw [w_next] at hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((sub_le_self _ ha0).trans hbz) (w_nonneg g hz)) hlt
theorem gap_escape {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (hg : 0 < g)
    (ha : Tendsto a l atTop) (hb : ∀ᶠ i in l, b i ≤ 1) :
    Tendsto (fun i => gap g (a i) (b i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (peak_escape hg ha hb)
    (fun _ => gap_nonneg hg _ _) (fun _ => min_le_left _ _)
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
noncomputable section
variable {g : ℕ} {ι : Type*} {l : Filter ι} {a b t : ι → ℝ}
theorem ratio_limit (hg : 0 < g) (ht : ∀ᶠ i in l, 0 ≤ t i)
    (h : Tendsto (fun i => min (A g (t i)) (B g (t i))) l (𝓝 (A g (tStar g)))) :
    Tendsto t l (𝓝 (tStar g)) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases lt_or_ge r 0 with hr0|hr0
    · filter_upwards [ht] with i hi using hr0.trans_le hi
    filter_upwards [ht, h.eventually (lt_mem_nhds (below_balance hg hr0 hr).1)] with i hi hi'
    exact lt_of_not_ge fun hn => hi'.not_ge ((min_le_left _ _).trans
      ((A_increasing hg).monotoneOn hi hr0 hn))
  · have hr0 := (balanced hg).1.trans hr
    filter_upwards [ht, h.eventually (lt_mem_nhds (above_balance hg hr).1)] with i hi hi'
    exact lt_of_not_ge fun hn => hi'.not_ge ((min_le_right _ _).trans
      ((B_decreasing hg).antitoneOn hr0.le hi hn))
theorem gap_near (hg : 0 < g) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : ∀ᶠ i in l, b i ≤ 1 / (g+1 : ℝ))
    (h : Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g))) :
    Tendsto a l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto b l (𝓝 (1 / (g+1 : ℝ))) := by
  have hbp : ∀ᶠ i in l, 0 < b i := by
    filter_upwards [ha, h.eventually (lt_mem_nhds (K_pos hg))] with i hi hi'
    exact lt_of_not_ge fun hn => hi'.ne' (gap_zero hg hi (.inr hn))
  have hQ := A_pos hg (balanced hg).1
  have hC : 0 < 1 / (g+1 : ℝ) := by positivity
  have hK : K g = (1 / (g+1 : ℝ)) * A g (tStar g) := by unfold K; ring
  have h1 := h.div_const (A g (tStar g))
  rw [hK, mul_div_cancel_right₀ _ hQ.ne'] at h1
  have h2 : Tendsto b l (𝓝 (1 / (g+1 : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ hb
    filter_upwards [ha, hbp] with i hi hi'
    rw [div_le_iff₀ hQ, gap_scaled hg _ hi']
    exact mul_le_mul_of_nonneg_left (min_optimal hg (div_nonneg hi hi'.le)).1 hi'.le
  have h3 := h.div h2 hC.ne'
  rw [hK, mul_div_cancel_left₀ _ hC.ne'] at h3
  have h4 : Tendsto (fun i => a i / b i) l (𝓝 (tStar g)) := by
    refine ratio_limit hg ?_ (h3.congr' ?_)
    · filter_upwards [ha, hbp] with i hi hi' using div_nonneg hi hi'.le
    · filter_upwards [hbp] with i hi
      change gap g (a i) (b i) / b i = _
      rw [gap_scaled hg _ hi, mul_div_cancel_left₀ _ hi.ne']
  refine ⟨?_, h2⟩
  rw [show tStar g / (g+1 : ℝ) = tStar g * (1 / (g+1 : ℝ)) by ring]
  refine (h4.mul h2).congr' ?_
  filter_upwards [hbp] with i hi using div_mul_cancel₀ _ hi.ne'
theorem gap_target (hg : 0 < g) (ha : Tendsto a l (𝓝 (tStar g / (g+1 : ℝ))))
    (hb : Tendsto b l (𝓝 (1 / (g+1 : ℝ)))) :
    Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g)) := by
  have hC : 0 < 1 / (g+1 : ℝ) := by positivity
  have hratio := ha.div hb hC.ne'
  rw [show tStar g / (g+1 : ℝ) / (1 / (g+1 : ℝ)) = tStar g by
    field_simp] at hratio
  have hA := ((A_lipschitz hg).continuous.tendsto _).comp hratio
  have hB := ((B_lipschitz hg).continuous.tendsto _).comp hratio
  have h := hb.mul (hA.min hB)
  rw [← (balanced hg).2, min_self,
    show 1 / (g+1 : ℝ) * A g (tStar g) = K g by unfold K; ring] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (lt_mem_nhds hC)] with i hi using (gap_scaled hg _ hi).symm
theorem gap_tendsto_iff (hg : 0 < g) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hb : ∀ᶠ i in l, b i ≤ 1 / (g+1 : ℝ)) :
    Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g)) ↔
    Tendsto a l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto b l (𝓝 (1 / (g+1 : ℝ))) :=
  ⟨gap_near hg ha hb, fun h => gap_target hg h.1 h.2⟩
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
noncomputable section
variable {g : ℕ} {x y t z : ℝ}
def slope (g : ℕ) (t z : ℝ) : ℝ := g / z + 1 / (z-t) - (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))*z
theorem w_deriv (hg : 0 < g) (hz : 0 < z) :
    HasDerivAt (w g) (w g z * (g / z - 2*z)) z := by
  have he : HasDerivAt (fun x : ℝ => exp (-(x^2))) (exp (-(z^2)) * (-(2*z))) z := by
    simpa using (hasDerivAt_pow 2 z).neg.exp
  have h := (hasDerivAt_pow g z).mul he
  have hp : z ^ (g-1) = z^g/z := (eq_div_iff hz.ne').mpr (pow_sub_one_mul hg.ne' z)
  rw [hp] at h
  convert h using 1
  · rfl
  · unfold w
    ring
theorem left_deriv (hg : 0 < g) (hz : z ∈ Ioo 0 t) :
    HasDerivAt (fun x => w g x * (t-x)) (w g z * (t-z) * slope g t z) z := by
  have h := (w_deriv hg hz.1).mul ((hasDerivAt_id' z).const_sub t)
  convert h using 1
  unfold slope
  have hne : z-t ≠ 0 := sub_ne_zero.mpr hz.2.ne
  have hp := hz.1
  field_simp
  ring
theorem right_deriv (hg : 0 < g) (ht : 0 ≤ t) (hz : t < z) :
    HasDerivAt (fun x => w g x * (x-t)) (w g z * (z-t) * slope g t z) z := by
  have hp := ht.trans_lt hz
  have h := (w_deriv hg hp).mul ((hasDerivAt_id' z).sub_const t)
  convert h using 1
  unfold slope
  have hne : z-t ≠ 0 := sub_ne_zero.mpr hz.ne'
  field_simp
  ring
theorem left_stationary (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z)
    (e : w g z * (t-z) = A g t) : z ∈ Ioo 0 t ∧ slope g t z = 0 := by
  have hin := left_interval hg ht hz e
  have hm : IsMaxOn (fun x => w g x * (t-x)) (Ici 0) z :=
    fun _ hx => (le_A hg t hx).trans_eq e.symm
  have hd := (hm.isLocalMax (Ici_mem_nhds hin.1)).hasDerivAt_eq_zero (left_deriv hg hin)
  rw [e] at hd
  exact ⟨hin, (mul_eq_zero.mp hd).resolve_left (A_pos hg ht).ne'⟩
theorem right_stationary (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (e : w g z * (z-t) = B g t) : t < z ∧ slope g t z = 0 := by
  have hin := right_interval hg ht hz e
  have hm : IsMaxOn (fun x => w g x * (x-t)) (Ici 0) z :=
    fun _ hx => (le_B hg t hx).trans_eq e.symm
  have hd := (hm.isLocalMax (Ici_mem_nhds (ht.trans_lt hin))).hasDerivAt_eq_zero
    (right_deriv hg ht hin)
  rw [e] at hd
  exact ⟨hin, (mul_eq_zero.mp hd).resolve_left (B_pos hg ht).ne'⟩
theorem slope_lt (g : ℕ) (hx : 0 < x) (hxy : x < y) (h : y < t ∨ t < x) :
    slope g t y < slope g t x := by
  have h1 : (g:ℝ) / y ≤ g / x := div_le_div_of_nonneg_left (Nat.cast_nonneg g) hx hxy.le
  have h2 : 1 / (y-t) ≤ 1 / (x-t) := by
    rcases h with h|h
    · exact one_div_le_one_div_of_neg_of_le (sub_neg.2 h) (by linarith)
    · exact one_div_le_one_div_of_le (sub_pos.2 h) (by linarith)
  unfold slope
  linarith
theorem slope_left (g : ℕ) (t : ℝ) : StrictAntiOn (slope g t) (Ioo 0 t) :=
  fun _ hx _ hy hxy => slope_lt g hx.1 hxy (.inl hy.2)
theorem slope_right (g : ℕ) (ht : 0 ≤ t) : StrictAntiOn (slope g t) (Ioi t) :=
  fun _ hx _ _ hxy => slope_lt g (ht.trans_lt hx) hxy (.inr hx)
theorem unique_left_root (hg : 0 < g) (ht : 0 < t) :
    ∃! z, z ∈ Ioo 0 t ∧ slope g t z = 0 := by
  obtain ⟨z, hz, he⟩ := (A_max hg t).1
  have h := left_stationary hg ht hz he
  exact ⟨z, h, fun _ hy => (slope_left g t).injOn hy.1 h.1 (hy.2.trans h.2.symm)⟩
theorem unique_right_root (hg : 0 < g) (ht : 0 ≤ t) :
    ∃! z, t < z ∧ slope g t z = 0 := by
  obtain ⟨z, hz, he⟩ := (B_max hg t).1
  have h := right_stationary hg ht hz he
  exact ⟨z, h, fun _ hy => (slope_right g ht).injOn hy.1 h.1 (hy.2.trans h.2.symm)⟩
theorem left_optimum_iff (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z) :
    w g z * (t-z) = A g t ↔ z ∈ Ioo 0 t ∧ slope g t z = 0 := by
  refine ⟨left_stationary hg ht hz, fun h => ?_⟩
  obtain ⟨y, hy, he⟩ := (A_max hg t).1
  rw [(unique_left_root hg ht).unique h (left_stationary hg ht hy he)]
  exact he
theorem right_optimum_iff (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    w g z * (z-t) = B g t ↔ t < z ∧ slope g t z = 0 := by
  refine ⟨right_stationary hg ht hz, fun h => ?_⟩
  obtain ⟨y, hy, he⟩ := (B_max hg t).1
  rw [(unique_right_root hg ht).unique h (right_stationary hg ht hy he)]
  exact he
theorem root_signs {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f s)
    (hz : z ∈ s) (hr : f z = 0) (hx : x ∈ s) :
    (0 < f x ↔ x < z) ∧ (f x < 0 ↔ z < x) := by
  rw [← hr]
  exact ⟨⟨fun h => lt_of_not_ge fun hn => h.not_ge (hf.antitoneOn hz hx hn),
    hf hx hz⟩, ⟨fun h => lt_of_not_ge fun hn => h.not_ge (hf.antitoneOn hx hz hn),
    hf hz hx⟩⟩
theorem bisection (hg : 0 < g) (ht : 0 ≤ t) :
    (A g t < B g t ↔ t < tStar g) ∧ (B g t < A g t ↔ tStar g < t) := by
  rcases lt_trichotomy t (tStar g) with h|h|h
  · exact ⟨iff_of_true (below_balance hg ht h).2 h,
      iff_of_false (below_balance hg ht h).2.not_gt h.not_gt⟩
  · subst t
    simp [(balanced hg).2]
  · exact ⟨iff_of_false (above_balance hg h).2.not_gt h.not_gt,
      iff_of_true (above_balance hg h).2 h⟩
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
noncomputable section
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
theorem sample_nonneg (s : Sample g a b δ P Q Z V) : 0 ≤ min P Q := by
  obtain ⟨d, h⟩ := s.zero
  exact le_min (s.high.2 ⟨d, h⟩) (s.low.2 ⟨d, by simp [h]⟩)
theorem clipped (s : Sample g a b δ P Q Z V) (ht : 0 ≤ t) (hta : t ≤ a) (d : D) :
    V d ≤ profile g t b (Z d) + (t+1)*δ := by
  obtain ⟨u, hu, h1, h2⟩ := s.estimate d
  have h3 := mul_le_mul_of_nonneg_right hta hu
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 ht
  rw [profile_eq]
  linarith only [h3, h4, (abs_le.mp h2).2]
theorem sample_approx (s : Sample g a b δ P Q Z V) (d : D) :
    |V d - profile g a b (Z d)| ≤ (a+1)*δ := by
  refine abs_le.mpr ⟨?_, by linarith only [clipped s s.first le_rfl d]⟩
  obtain ⟨u, _, h1, h2⟩ := s.estimate d
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 s.first
  rw [profile_eq]
  linarith only [h3, (abs_le.mp h2).1]
theorem peak_mono (hg : 0 < g) (a : ℝ) {B : ℝ} (h : b ≤ B) :
    peak g a b ≤ peak g a B := by
  obtain ⟨z, hz, he⟩ := (peak_max hg a b).1
  rw [← he]
  refine le_trans ?_ (le_peak hg a B hz)
  rw [profile_eq, profile_eq]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h (w_nonneg _ hz)) le_rfl
theorem clipped_peak (hg : 0 < g) (s : Sample g a b δ P Q Z V)
    (ht : 0 ≤ t) (hta : t ≤ a) :
    P ≤ peak g t 1 + (t+1)*δ := by
  obtain ⟨d, hd⟩ := s.high.1
  have h1 : b ≤ 1 := s.second.trans (div_le_self zero_le_one (by simp))
  rw [← hd]
  exact (clipped s ht hta d).trans (add_le_add
    ((le_peak hg t b (s.point d)).trans (peak_mono hg t h1)) le_rfl)
theorem sample_gap_le (hg : 0 < g) (s : Sample g a b δ P Q Z V) :
    min P Q ≤ gap g a b + (a+1)*δ := by
  obtain ⟨d, hd⟩ := s.high.1
  obtain ⟨e, he⟩ := s.low.1
  unfold gap
  rw [← min_add_add_right]
  apply le_min
  · apply (min_le_left P Q).trans
    rw [← hd]
    exact (clipped s s.first le_rfl d).trans
      (add_le_add (le_peak hg a b (s.point d)) le_rfl)
  · apply (min_le_right P Q).trans
    change -V e = Q at he
    rw [← he]
    have h1 := le_peak hg (-a) (-b) (s.point e)
    rw [profile_neg] at h1
    linarith only [h1, (abs_le.mp (sample_approx s e)).1]
theorem cutoff (hg : 0 < g) :
    ∃ t, 0 < t ∧ peak g t 1 < K g := by
  have h := peak_escape (b := fun _ : ℝ => 1) hg tendsto_id
    (Eventually.of_forall fun _ => le_rfl)
  exact ((eventually_gt_atTop (0:ℝ)).and (h.eventually (gt_mem_nhds (K_pos hg)))).exists
theorem sample_upper (hg : 0 < g) (s : Sample g a b δ P Q Z V)
    (ht : 0 ≤ t) (hcut : peak g t 1 ≤ K g) :
    min P Q ≤ K g + (t+1)*δ := by
  rcases le_total t a with h|h
  · have h1 := clipped_peak hg s ht h
    linarith only [h1, hcut, min_le_left P Q]
  · have h1 := (gap_optimal hg s.first s.second).1
    have h2 := mul_le_mul_of_nonneg_right h s.err
    linarith only [h1, h2, sample_gap_le hg s]
theorem sample_fixed (s : Sample g a b δ P Q Z V) (x y : ℝ) (d : D) :
    |V d - profile g x y (Z d)| ≤
      (a+1)*δ + (|b-y| * W (g+1) + |a-x| * W g) := by
  have h1 (j : ℕ) (r : ℝ) : |r * w j (Z d)| ≤ |r| * W j := by
    rw [abs_mul, abs_of_nonneg (w_nonneg j (s.point d))]
    exact mul_le_mul_of_nonneg_left (le_W j (s.point d)) (abs_nonneg _)
  have h2 : profile g a b (Z d) - profile g x y (Z d) =
      (b-y) * w (g+1) (Z d) - (a-x) * w g (Z d) := by
    rw [profile_eq, profile_eq]
    ring
  refine (abs_sub_le _ (profile g a b (Z d)) _).trans (add_le_add (sample_approx s d) ?_)
  rw [h2]
  exact (abs_sub _ _).trans (add_le_add (h1 _ _) (h1 _ _))
variable {ι : Type*} {l : Filter ι} {z v : ι → D → ℝ} {p m e x y : ι → ℝ}
theorem discrete_peak_limit (hg : 0 < g) (a b : ℝ) (he : Tendsto e l (𝓝 0))
    (hZ : ∀ᶠ i in l, ∀ d, 0 ≤ z i d)
    (happrox : ∀ᶠ i in l, ∀ d, |v i d - profile g a b (z i d)| ≤ e i)
    (hP : ∀ᶠ i in l, IsGreatest (range (v i)) (p i))
    (h0 : ∀ᶠ i in l, 0 ≤ p i)
    (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) :
    Tendsto p l (𝓝 (peak g a b)) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases lt_or_ge r 0 with hr0|hr0
    · filter_upwards [h0] with i hi using hr0.trans_le hi
    obtain ⟨u, hu, hpu⟩ := (peak_max hg a b).1
    have hu' : 0 < u := (show 0 ≤ u from hu).lt_of_ne (by
      rintro rfl
      simp [profile, w_zero hg] at hpu
      linarith)
    obtain ⟨d, hd'⟩ := hd u hu'
    have ht := (((profile_continuous g a b).tendsto u).comp hd').sub he
    rw [sub_zero, hpu] at ht
    filter_upwards [hP, happrox, ht.eventually (lt_mem_nhds hr)] with i hi hi' hir
    change r < profile g a b (z i (d i)) - e i at hir
    have hle : v i (d i) ≤ p i := hi.2 (mem_range_self _)
    linarith only [hle, hir, (abs_le.mp (hi' (d i))).1]
  · filter_upwards [hP, happrox, hZ,
      he.eventually (gt_mem_nhds (sub_pos.mpr hr))] with i hi hi' hzi hir
    obtain ⟨d, hd'⟩ := hi.1
    rw [← hd']
    linarith only [hir, (abs_le.mp (hi' d)).2, le_peak hg a b (hzi d)]
theorem sample_finite (hg : 0 < g)
    (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i))
    (he : Tendsto e l (𝓝 0)) (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) :
    Tendsto p l (𝓝 (peak g a b)) ∧ Tendsto m l (𝓝 (peak g (-a) (-b))) := by
  let E i := (x i+1)*e i + (|y i-b| * W (g+1) + |x i-a| * W g)
  have hE : Tendsto E l (𝓝 0) := by
    have ht := ((hx.add_const 1).mul he).add
      (((hy.sub_const b).abs.mul_const (W (g+1))).add ((hx.sub_const a).abs.mul_const (W g)))
    simpa only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] using ht
  have hZ := s.mono fun _ hi => hi.point
  constructor
  · exact discrete_peak_limit hg a b hE hZ (s.mono fun _ hi => sample_fixed hi a b)
      (s.mono fun _ hi => hi.high) (s.mono fun _ hi => (sample_nonneg hi).trans
        (min_le_left _ _)) hd
  · refine discrete_peak_limit (v := fun i d => -v i d) hg (-a) (-b) hE hZ ?_
      (s.mono fun _ hi => hi.low) (s.mono fun _ hi => (sample_nonneg hi).trans
        (min_le_right _ _)) hd
    filter_upwards [s] with i hi d
    rw [profile_neg, neg_sub_neg, abs_sub_comm]
    exact sample_fixed hi a b d
theorem sample_escape (hg : 0 < g)
    (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i))
    (he : Tendsto e l (𝓝 0)) (hx : Tendsto x l atTop) :
    Tendsto p l (𝓝 0) ∧ Tendsto (fun i => min (p i) (m i)) l (𝓝 0) := by
  have hp : Tendsto p l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · filter_upwards [s] with i hi
      exact hr.trans_le ((sample_nonneg hi).trans (min_le_left _ _))
    · have h := peak_escape (b := fun _ : ℝ => 1) hg tendsto_id
        (Eventually.of_forall fun _ => le_rfl)
      obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
        (h.eventually (gt_mem_nhds hr))).exists
      change peak g t 1 < r at ht'
      have hlim : Tendsto (fun i => peak g t 1 + (t+1)*e i) l (𝓝 (peak g t 1)) := by
        simpa using (he.const_mul (t+1)).const_add (peak g t 1)
      filter_upwards [s, hx.eventually (eventually_ge_atTop t),
        hlim.eventually (gt_mem_nhds ht')] with i hi hxi hri
      exact lt_of_le_of_lt (clipped_peak hg hi ht.le hxi) hri
  exact ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (s.mono fun _ hi => sample_nonneg hi) (Eventually.of_forall fun _ => min_le_left _ _)⟩
theorem sample_near (hg : 0 < g)
    (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i))
    (he : Tendsto e l (𝓝 0))
    (hr : Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g))) :
    Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by
  obtain ⟨t, ht, ht'⟩ := cutoff hg
  have hlim : Tendsto (fun i => min (p i) (m i) - (t+1)*e i) l (𝓝 (K g)) := by
    simpa using hr.sub (he.const_mul (t+1))
  apply gap_near hg (s.mono fun _ hi => hi.first) (s.mono fun _ hi => hi.second)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [s, hlim.eventually (lt_mem_nhds ht')] with i hi hi'
    have hxi : x i < t := by
      by_contra! hn
      linarith only [hi', clipped_peak hg hi ht.le hn, min_le_left (p i) (m i)]
    linarith only [sample_gap_le hg hi, mul_le_mul_of_nonneg_right hxi.le hi.err]
  · exact s.mono fun _ hi => (gap_optimal hg hi.first hi.second).1
theorem sample_tendsto_iff (hg : 0 < g)
    (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i))
    (he : Tendsto e l (𝓝 0))
    (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) :
    Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g)) ↔
    Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by
  refine ⟨sample_near hg s he, ?_⟩
  rintro ⟨hx, hy⟩
  obtain ⟨hp, hm⟩ := sample_finite hg s he hx hy hd
  have h := hp.min hm
  have h0 := (balanced hg).1
  have hg' := (gap_optimal hg
    (by positivity : 0 ≤ tStar g / (g+1 : ℝ))
    (le_refl (1 / (g+1 : ℝ)))).2.mpr ⟨rfl, rfl⟩
  rw [← hg']
  exact h
theorem choose_error {n : ι → ℕ} (hn : Tendsto n l atTop) {F : ι → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, F i ε) :
    ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, F i (e i) := by
  let u i := 1 / ((n i : ℝ)+1)
  have hu : Tendsto u l (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  let S i := {ε : ℝ | 0 < ε ∧ F i ε}
  have hsel (i : ι) : ∃ ε, (S i).Nonempty → ε ∈ S i ∧ ε < sInf (S i) + u i := by
    by_cases hi : (S i).Nonempty
    · obtain ⟨ε, h1, h2⟩ := exists_lt_of_csInf_lt hi
        (lt_add_of_pos_right (sInf (S i)) (by unfold u; positivity : 0 < u i))
      exact ⟨ε, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose e hε using hsel
  have hmem : ∀ᶠ i in l, e i ∈ S i := by
    filter_upwards [h 1 zero_lt_one] with i hi
    exact (hε i ⟨1, zero_lt_one, hi⟩).1
  refine ⟨e, tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩, hmem.mono fun _ hi => hi.2⟩
  · exact hmem.mono fun _ hi => hr.trans hi.1
  · filter_upwards [h _ (half_pos hr), hu.eventually (gt_mem_nhds (half_pos hr))] with i hi hi'
    have hm : r/2 ∈ S i := ⟨half_pos hr, hi⟩
    have hs := csInf_le (s := S i) (show BddBelow (S i) from ⟨0, fun _ hf => hf.1.le⟩) hm
    linarith only [hi', hs, (hε i ⟨_, hm⟩).2]
theorem sample_iff_of_uniform (hg : 0 < g) {n : ι → ℕ} (hn : Tendsto n l atTop)
    (s : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, Sample g (x i) (y i) δ (p i) (m i) (z i) (v i))
    (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) :
    Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g)) ↔
    Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by
  obtain ⟨_, he, h⟩ := choose_error hn
    (F := fun i δ => Sample g (x i) (y i) δ (p i) (m i) (z i) (v i)) s
  exact sample_tendsto_iff hg h he hd
end
end Coupon.Impact.Balance
