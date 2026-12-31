module
public import ProofLibrary
@[expose] public section
namespace Coupon.Orbit
open Function Isolated Unions
noncomputable section
variable {V : Type*} {m : ℕ}
def advance (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem extract [Finite V] (σ : Equiv.Perm V)
    (h : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) (v : V) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ f : Fin m → V, Injective f ∧
      ∀ i, σ (f i) = f (advance i) := by
  have pos := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
  have long : 3 ≤ minimalPeriod σ v := by
    have ret := iterate_minimalPeriod (f := σ) (x := v)
    by_contra bad
    rcases (show minimalPeriod σ v = 1 ∨ minimalPeriod σ v = 2 by omega) with hv | hv
    · rw [hv] at ret
      exact (h v).1 ret
    · rw [hv] at ret
      exact (h v).2 ret
  refine ⟨minimalPeriod σ v, long, fun i => σ^[i.val] v, ?_, ?_⟩
  · intro i j he
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp he)
  · intro i
    change σ (σ^[i.val] v) = σ^[(i.val+1) % minimalPeriod σ v] v
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
theorem restrict_complement [Finite V] (σ : Equiv.Perm V)
    (s : Set V) (hs : ∀ x ∈ s, σ x ∈ s) :
    ∃ τ : Equiv.Perm ↥(sᶜ : Set V), ∀ x, (τ x).val = σ x.val := by
  let f : s → s := fun x => ⟨σ x.val,hs x.val x.property⟩
  have fi : Injective f := fun _ _ e => Subtype.ext (σ.injective (congrArg Subtype.val e))
  have hc : ∀ x ∈ sᶜ, σ x ∈ sᶜ := by
    intro x hx hy
    obtain ⟨y,ey⟩ := Finite.surjective_of_injective fi ⟨σ x,hy⟩
    have ye : y.val = x := σ.injective (congrArg Subtype.val ey)
    exact hx (ye ▸ y.property)
  let g : ↥(sᶜ : Set V) → ↥(sᶜ : Set V) := fun x => ⟨σ x.val,hc x.val x.property⟩
  have gi : Injective g := fun _ _ e => Subtype.ext (σ.injective (congrArg Subtype.val e))
  exact ⟨Equiv.ofBijective g ⟨gi,Finite.surjective_of_injective gi⟩, fun _ => rfl⟩
theorem prepend (σ : Equiv.Perm V) (f : Fin m → V) (hf : Injective f)
    (step : ∀ i, σ (f i) = f (advance i)) (g : List ℕ)
    (e : Fin g.sum ≃ ↥((Set.range f)ᶜ : Set V))
    (tail : ∀ j, σ (e j).val = (e (after g j)).val) :
    ∃ t : Fin (m::g).sum ≃ V, ∀ i, σ (t i) = t (after (m::g) i) := by
  classical
  let q : Fin m ⊕ Fin g.sum ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) e).trans (Equiv.Set.sumCompl (Set.range f))
  let b : Fin m ⊕ Fin g.sum ≃ Fin (m::g).sum := finSumFinEquiv
  let t := b.symm.trans q
  have head (i : Fin m) : t (b (.inl i)) = f i := by
    change q (b.symm (b _)) = _
    rw [b.symm_apply_apply]
    rfl
  have rest (j : Fin g.sum) : t (b (.inr j)) = (e j).val := by
    change q (b.symm (b _)) = _
    rw [b.symm_apply_apply]
    rfl
  refine ⟨t, fun i => ?_⟩
  obtain ⟨j,rfl⟩ := b.surjective i
  cases j with
  | inl a =>
    have eq : after (m::g) (b (.inl a)) = b (.inl (advance a)) := by
      apply Fin.ext
      change following (m::g) a.val = (a.val+1) % m
      rw [following,ite_eq_left a.isLt]
    rw [eq,head,head,step]
  | inr a =>
    have eq : after (m::g) (b (.inr a)) = b (.inr (after g a)) := by
      apply Fin.ext
      exact following_tail m g a.val
    rw [eq,rest,rest,tail]
theorem decomposition_aux (n : ℕ) :
    ∀ {W : Type*} [Fintype W], Fintype.card W ≤ n →
      ∀ (σ : Equiv.Perm W), (∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) →
      ∃ (g : List ℕ) (e : Fin g.sum ≃ W), (∀ i ∈ g, 3 ≤ i) ∧
        ∀ i, σ (e i) = e (after g i) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W inst hb σ h
    cases isEmpty_or_nonempty W with
    | inl hempty =>
      refine ⟨[],Equiv.equivOfIsEmpty (Fin 0) W,by simp,?_⟩
      exact fun i => Fin.elim0 i
    | inr hne =>
      obtain ⟨v⟩ := hne
      obtain ⟨m,hm,f,hf,step⟩ := extract σ h v
      let s := Set.range f
      have hs : ∀ x ∈ s, σ x ∈ s := by
        rintro _ ⟨i,rfl⟩
        exact ⟨advance i,(step i).symm⟩
      obtain ⟨τ,ht⟩ := restrict_complement σ s hs
      have lt : Fintype.card ↥(sᶜ : Set W) < n := by
        refine lt_of_lt_of_le (Fintype.card_lt_of_injective_of_notMem
          (b := f ⟨0,by omega⟩) Subtype.val Subtype.val_injective ?_) hb
        rintro ⟨x,ex⟩
        exact x.property ⟨⟨0,by omega⟩,ex.symm⟩
      have ht' : ∀ x, τ x ≠ x ∧ τ (τ x) ≠ x := by
        intro x
        constructor
        · intro he
          exact (h x.val).1 ((ht x).symm.trans (congrArg Subtype.val he))
        · intro he
          apply (h x.val).2
          rw [← ht, ← ht,he]
      obtain ⟨g,e,hg,he⟩ := ih _ lt le_rfl τ ht'
      obtain ⟨t,st⟩ := prepend σ f hf step g e
        (fun j => (ht (e j)).symm.trans (congrArg Subtype.val (he j)))
      exact ⟨m::g,t,List.forall_mem_cons.mpr ⟨hm,hg⟩,st⟩
theorem decomposition [Finite V] (σ : Equiv.Perm V)
    (h : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) :
    ∃ (g : List ℕ) (e : Fin g.sum ≃ V), (∀ i ∈ g, 3 ≤ i) ∧
      ∀ i, σ (e i) = e (after g i) := by
  let _ := Fintype.ofFinite V
  exact decomposition_aux (Fintype.card V) le_rfl σ h
end
end Coupon.Orbit
namespace Coupon.Orbit
open Function Isolated Unions
theorem period_map {U V : Type*} {s : U → U} {t : V → V} (f : U → V)
    (hinj : Injective f) (hf : Semiconj f s t) (i : U) :
    minimalPeriod t (f i) = minimalPeriod s i := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change t^[n] (f i) = f i ↔ s^[n] i = i
  rw [← hf.iterate_right n i,hinj.eq_iff]
theorem advance_val {m : ℕ} (i : Fin m) (k : ℕ) :
    (advance^[k] i).val = (i.val + k) % m := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    rw [iterate_succ_apply']
    change ((advance^[k] i).val + 1) % m = _
    rw [ih,Nat.mod_add_mod,Nat.add_assoc]
theorem advance_period {m : ℕ} (i : Fin m) : minimalPeriod advance i = m := by
  have ret (k : ℕ) : IsPeriodicPt advance k i ↔ m ∣ k := by
    change advance^[k] i = i ↔ _
    rw [Fin.ext_iff,advance_val]
    constructor
    · intro h
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_left_cancel' i.val
      rw [Nat.ModEq,h,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
    · intro h
      have e := (Nat.modEq_zero_iff_dvd.mpr h).add_left i.val
      simpa only [Nat.ModEq,Nat.add_zero,Nat.mod_eq_of_lt i.isLt] using e
  exact Nat.dvd_antisymm ((ret m).mpr (dvd_refl m)).minimalPeriod_dvd
    ((ret _).mp (isPeriodicPt_minimalPeriod advance i))
theorem head_period {m : ℕ} (g : List ℕ) (i : Fin m) :
    minimalPeriod (after (m::g)) (Fin.castAdd g.sum i) = m := by
  refine (period_map (s := advance) (t := after (m::g))
    (Fin.castAdd g.sum) (Fin.castAdd_injective m g.sum) ?_ i).trans (advance_period i)
  intro j
  apply Fin.ext
  change (j.val+1) % m = following (m::g) j.val
  rw [following,ite_eq_left j.isLt]
theorem tail_period (m : ℕ) (g : List ℕ) (i : Fin g.sum) :
    minimalPeriod (after (m::g)) (Fin.natAdd m i) = minimalPeriod (after g) i := by
  refine period_map (Fin.natAdd m) ?_ ?_ i
  · intro x y e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  · intro j
    apply Fin.ext
    exact (following_tail m g j.val).symm
theorem points (g : List ℕ) (k : ℕ) :
    (∑ i : Fin g.sum, if minimalPeriod (after g) i = k then 1 else 0) = g.count k * k := by
  induction g with
  | nil => simp
  | cons m g ih =>
    let v := fun i : Fin (m+g.sum) => if minimalPeriod (after (m::g)) i = k then 1 else 0
    have tail : (∑ i : Fin g.sum, v (Fin.natAdd m i)) = g.count k * k := by
      refine Eq.trans (Finset.sum_congr rfl ?_) ih
      intro i _
      exact congrArg (fun a : ℕ => if a = k then (1:ℕ) else 0) (tail_period m g i)
    change (∑ i, v i) = _
    rw [Fin.sum_univ_add v,tail]
    dsimp only [v]
    simp only [head_period,Fin.sum_const,smul_eq_mul,List.count_cons,beq_iff_eq]
    split_ifs with hm
    · subst m
      simp [Nat.add_mul,Nat.add_comm]
    · simp
theorem perm_of_period {g h : List ℕ}
    (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i)
    (f : Fin g.sum ≃ Fin h.sum)
    (hf : ∀ i, minimalPeriod (after h) (f i) = minimalPeriod (after g) i) :
    g.Perm h := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases hk : 0 < k
  · apply Nat.eq_of_mul_eq_mul_right hk
    rw [← points,← points]
    apply Fintype.sum_equiv f
    intro i
    rw [hf i]
  · rw [List.count_eq_zero.mpr (fun he => hk (hg k he)),
      List.count_eq_zero.mpr (fun he => hk (hh k he))]
theorem perm_of_conjugate {g h : List ℕ}
    (hg : ∀ i ∈ g, 0 < i) (hh : ∀ i ∈ h, 0 < i)
    (f : Fin g.sum ≃ Fin h.sum) (hf : ∀ i, f (after g i) = after h (f i)) :
    g.Perm h :=
  perm_of_period hg hh f (period_map f f.injective hf)
theorem period_adjacent {U V : Type*} {s : U → U} {t : V → V} (f : U → V)
    (hi : Injective f) (ht : Injective t) (hs : ∀ i, s (s i) ≠ i)
    (hf : ∀ i, t (f i) = f (s i) ∨ t (f (s i)) = f i) (i : U) :
    minimalPeriod t (f i) = minimalPeriod s i := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change t^[n] (f i) = f i ↔ s^[n] i = i
  rcases hf i with forward|backward
  · have walk (k : ℕ) : t^[k] (f i) = f (s^[k] i) ∧
        t (f (s^[k] i)) = f (s (s^[k] i)) := by
      induction k with
      | zero => exact ⟨rfl,forward⟩
      | succ k ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih.1]
        refine ⟨ih.2,(hf _).resolve_right ?_⟩
        intro e
        exact hs _ (hi (ht (e.trans ih.2.symm)))
    rw [(walk n).1,hi.eq_iff]
  · have walk (k : ℕ) : t^[k] (f (s^[k] i)) = f i ∧
        t (f (s (s^[k] i))) = f (s^[k] i) := by
      induction k with
      | zero => exact ⟨rfl,backward⟩
      | succ k ih =>
        rw [iterate_succ_apply' s,iterate_succ_apply t,ih.2]
        refine ⟨ih.1,(hf _).resolve_left ?_⟩
        intro e
        exact hs _ (hi (e.symm.trans ih.2))
    constructor
    · intro h
      exact hi (ht.iterate n ((walk n).1.trans h.symm))
    · intro h
      simpa only [h] using (walk n).1
theorem perm_of_adjacent {g h : List ℕ}
    (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i)
    (f : Fin g.sum ≃ Fin h.sum)
    (hf : ∀ i, after h (f i) = f (after g i) ∨ after h (f (after g i)) = f i) :
    g.Perm h := by
  refine perm_of_period (fun i hi => lt_of_lt_of_le (by decide : 0 < 3) (hg i hi))
    (fun i hi => lt_of_lt_of_le (by decide : 0 < 3) (hh i hi)) f
    (period_adjacent f f.injective (Isolated.injective h) ?_ hf)
  intro i he
  exact (DrawBridge.simple_successors g hg _ i.isLt).2 (congrArg Fin.val he)
end Coupon.Orbit
namespace Coupon.Orbit
open Function Isolated Unions
noncomputable section
theorem join_step (m : ℕ) (g : List ℕ) :
    Semiconj (finSumFinEquiv : Fin m ⊕ Fin g.sum ≃ Fin (m::g).sum)
      (Sum.map advance (after g)) (after (m::g)) := by
  rintro (i|j)
  · apply Fin.ext
    change (i.val+1) % m = following (m::g) i.val
    rw [following,ite_eq_left i.isLt]
  · apply Fin.ext
    exact (following_tail m g j.val).symm
theorem split_step (m : ℕ) (g : List ℕ) :
    Semiconj (finSumFinEquiv : Fin m ⊕ Fin g.sum ≃ Fin (m::g).sum).symm
      (after (m::g)) (Sum.map advance (after g)) :=
  (join_step m g).inverse_left finSumFinEquiv.symm_apply_apply finSumFinEquiv.apply_symm_apply
def swap_first (a b : ℕ) (g : List ℕ) :
    Fin a ⊕ (Fin b ⊕ Fin g.sum) ≃ Fin b ⊕ (Fin a ⊕ Fin g.sum) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
theorem swap_step (a b : ℕ) (g : List ℕ) :
    Semiconj (swap_first a b g)
      (Sum.map advance (Sum.map advance (after g)))
      (Sum.map advance (Sum.map advance (after g))) := by
  rintro (i|j|k) <;> rfl
theorem lift_step {A B : Type} {s : A → A} {t : B → B}
    (a : ℕ) (e : A ≃ B) (he : Semiconj e s t) :
    Semiconj (Equiv.sumCongr (Equiv.refl (Fin a)) e)
      (Sum.map advance s) (Sum.map advance t) := by
  rintro (i|j)
  · rfl
  · exact congrArg Sum.inr (he j)
theorem conjugate_of_perm {g h : List ℕ} (p : g.Perm h) :
    ∃ e : Fin g.sum ≃ Fin h.sum, ∀ i, e (after g i) = after h (e i) := by
  induction p with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin a)) e).trans finSumFinEquiv),?_⟩
    exact ((split_step a _).trans (lift_step a e he)).trans (join_step a _)
  | swap a b g =>
    let left := Equiv.sumCongr (Equiv.refl (Fin b))
      (finSumFinEquiv : Fin a ⊕ Fin g.sum ≃ Fin (a::g).sum).symm
    let right := Equiv.sumCongr (Equiv.refl (Fin a))
      (finSumFinEquiv : Fin b ⊕ Fin g.sum ≃ Fin (b::g).sum)
    refine ⟨finSumFinEquiv.symm.trans
      (left.trans ((swap_first b a g).trans (right.trans finSumFinEquiv))),?_⟩
    exact (split_step b (a::g)).trans ((lift_step b _ (split_step a g)).trans
      ((swap_step b a g).trans ((lift_step a _ (join_step b g)).trans (join_step a (b::g)))))
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e,he⟩ := ih₁
    obtain ⟨f,hf⟩ := ih₂
    refine ⟨e.trans f,fun i => ?_⟩
    rw [Equiv.trans_apply,he,hf,Equiv.trans_apply]
theorem incidence_step (g : List ℕ) (i j : Fin g.sum) :
    incident g i.val j ↔ j = i ∨ after g j = i := by
  rw [Fin.ext_iff,Fin.ext_iff]
  rfl
theorem relabel_of_perm {g h : List ℕ} {E V E' V' : Type*}
    {I : E → V → Prop} {J : E' → V' → Prop}
    (e : Fin g.sum ≃ E) (f : Fin g.sum ≃ V)
    (e' : Fin h.sum ≃ E') (f' : Fin h.sum ≃ V') (p : g.Perm h)
    (a : ∀ i j, I (e i) (f j) ↔ incident g i.val j)
    (b : ∀ i j, J (e' i) (f' j) ↔ incident h i.val j) :
    ∃ (u : E ≃ E') (v : V ≃ V'), ∀ i j, I i j ↔ J (u i) (v j) := by
  obtain ⟨q,hq⟩ := conjugate_of_perm p
  refine ⟨e.symm.trans (q.trans e'),f.symm.trans (q.trans f'),fun i j => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := f.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,a,b,incidence_step,
    ← hq,q.injective.eq_iff]
end
end Coupon.Orbit
namespace Coupon.Relabel
open Unions Words
open scoped Classical
noncomputable section
variable {V E : Type*} {I : E → V → Prop} {d n : ℕ}
def full (incident : E → V → Prop) (w : Fin d → E) : Prop :=
  ∀ v, ∃ t, incident (w t) v
def favorable (incident : E → V → Prop) (d : ℕ) : ℕ :=
  Nat.card {w : Fin d → E // full incident w}
def P (incident : E → V → Prop) (d : ℕ) : ℝ :=
  (favorable incident d : ℝ) / Nat.card (Fin d → E)
def encode (e : Fin n ≃ E) (w : Fin d → E) := List.ofFn fun t => (e.symm (w t)).val
theorem encode_mem (e : Fin n ≃ E) (w : Fin d → E) :
    encode e w ∈ words (List.range n) d := by
  rw [mem_words]
  refine ⟨List.length_ofFn,?_⟩
  intro i hi
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_range.mpr (e.symm (w t)).isLt
theorem encode_injective (e : Fin n ≃ E) :
    Function.Injective (encode (d := d) e) := by
  intro w x h
  have eq := List.ofFn_injective h
  funext i
  exact e.symm.injective (Fin.ext (congrFun eq i))
theorem encode_onto (e : Fin n ≃ E) (x : List ℕ)
    (hx : x ∈ words (List.range n) d) : ∃ w : Fin d → E, encode e w = x := by
  obtain ⟨rfl,sub⟩ := (mem_words _ _ _).mp hx
  let v (i : Fin x.length) : Fin n :=
    ⟨x.get i, List.mem_range.mp (sub (List.get_mem x i))⟩
  refine ⟨fun i => e (v i),?_⟩
  simp only [encode,Equiv.symm_apply_apply]
  exact List.ofFn_get x
theorem transport (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E)
    (h : ∀ i j : Fin g.sum, I (e i) (f j) ↔ incident g i.val j) (w : Fin d → E) :
    full I w ↔ covered (left g) (right g) (seen (encode e w)) := by
  have step (t : Fin d) (j : Fin g.sum) :
      I (w t) (f j) ↔ incident g (e.symm (w t)).val j := by
    simpa only [Equiv.apply_symm_apply] using h (e.symm (w t)) j
  constructor
  · intro hw j
    obtain ⟨t,ht⟩ := hw (f j)
    rcases (step t j).mp ht with eq | eq
    · exact Or.inl (List.mem_ofFn.mpr ⟨t,eq.symm⟩)
    · exact Or.inr (List.mem_ofFn.mpr ⟨t,eq.symm⟩)
  · intro hc v
    obtain ⟨j,rfl⟩ := f.surjective v
    rcases hc j with a | b
    · obtain ⟨t,ht⟩ := List.mem_ofFn.mp a
      exact ⟨t,(step t j).mpr (Or.inl ht.symm)⟩
    · obtain ⟨t,ht⟩ := List.mem_ofFn.mp b
      exact ⟨t,(step t j).mpr (Or.inr ht.symm)⟩
def accepted (g : List ℕ) (d : ℕ) :=
  (words (List.range g.sum) d).filter fun x =>
    decide (covered (left g) (right g) (seen x))
theorem favorable_count (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E)
    (h : ∀ i j : Fin g.sum, I (e i) (f j) ↔ incident g i.val j) (d : ℕ) :
    favorable I d = Unions.successes g d := by
  let T := (accepted g d).toFinset
  have ht (x : List ℕ) : x ∈ T ↔ x ∈ words (List.range g.sum) d ∧
      covered (left g) (right g) (seen x) := by simp [T,accepted]
  let F : {w : Fin d → E // full I w} → ↥T := fun w =>
    ⟨encode e w.val,(ht _).mpr ⟨encode_mem e w.val,(transport g f e h w.val).mp w.property⟩⟩
  have inj : Function.Injective F := fun _ _ z =>
    Subtype.ext (encode_injective e (congrArg Subtype.val z))
  have onto : Function.Surjective F := by
    intro x
    obtain ⟨hx,c⟩ := (ht x.val).mp x.property
    obtain ⟨w,hw⟩ := encode_onto e x.val hx
    refine ⟨⟨w,(transport g f e h w).mpr (by rw [hw]; exact c)⟩,Subtype.ext hw⟩
  have nodup : (accepted g d).Nodup := (nodup_words List.nodup_range d).filter _
  rw [favorable, Nat.card_congr (Equiv.ofBijective F ⟨inj,onto⟩),
    Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup nodup]
  rfl
theorem total (e : Fin n ≃ E) (d : ℕ) : Nat.card (Fin d → E) = n^d := by
  rw [Nat.card_fun, ← Nat.card_congr e]
  simp
theorem equal {incident : E → V → Prop} (g : List ℕ) (f : Fin g.sum ≃ V) (e : Fin g.sum ≃ E)
    (h : ∀ i j : Fin g.sum, incident (e i) (f j) ↔ Unions.incident g i.val j) (d : ℕ) :
    P incident d = ProbabilityBridge.probability g d := by
  rw [P,favorable_count g f e h,total e,ProbabilityBridge.probability,
    (GraphVariation.space g d).2]
end
end Coupon.Relabel
namespace Coupon.Sides
open Function
noncomputable section
variable {X B : Type*}
def pairs (f : X → B) : Prop :=
  ∀ b, ∃ u v, u ≠ v ∧ ∀ x, f x = b ↔ x = u ∨ x = v
theorem other_unique {f : X → B} (h : pairs f) (x : X) :
    ∃! y, f y = f x ∧ y ≠ x := by
  obtain ⟨u,v,huv,e⟩ := h (f x)
  have hu := (e u).mpr (Or.inl rfl)
  have hv := (e v).mpr (Or.inr rfl)
  rcases (e x).mp rfl with xu | xv
  · refine ⟨v,⟨hv, fun eq => huv (xu.symm.trans eq.symm)⟩,?_⟩
    rintro y ⟨hy,ny⟩
    exact ((e y).mp hy).resolve_left fun yu => ny (yu.trans xu.symm)
  refine ⟨u,⟨hu,fun eq => huv (eq.trans xv)⟩,?_⟩
  rintro y ⟨hy,ny⟩
  exact ((e y).mp hy).resolve_right fun yv => ny (yv.trans xv.symm)
def other {f : X → B} (h : pairs f) (x : X) : X :=
  Classical.choose (other_unique h x)
theorem same {f : X → B} (h : pairs f) (x : X) : f (other h x) = f x :=
  (Classical.choose_spec (other_unique h x)).1.1
theorem different {f : X → B} (h : pairs f) (x : X) : other h x ≠ x :=
  (Classical.choose_spec (other_unique h x)).1.2
theorem other_iff {f : X → B} (h : pairs f) (x y : X) :
    f y = f x ↔ y = x ∨ y = other h x := by
  constructor
  · intro e
    by_cases u : y = x
    · exact Or.inl u
    exact Or.inr ((Classical.choose_spec (other_unique h x)).2 y ⟨e,u⟩)
  rintro (rfl | rfl)
  · rfl
  exact same h _
theorem twice {f : X → B} (h : pairs f) : Involutive (other h) := by
  intro x
  exact (((other_iff h (other h x) x).mp (same h x).symm).resolve_left
    (different h x).symm).symm
theorem transversal {f : X → B} (h : pairs f) {pick : X → Prop}
    (hp : ∀ x, pick (other h x) ↔ ¬ pick x) (b : B) :
    ∃! x, f x = b ∧ pick x := by
  obtain ⟨x,_,_,e⟩ := h b
  have he := (e x).mpr (Or.inl rfl)
  have choice : ∃ y, f y = b ∧ pick y := by
    by_cases p : pick x
    · exact ⟨x,he,p⟩
    exact ⟨other h x,(same h x).trans he,(hp x).mpr p⟩
  obtain ⟨y,hy,py⟩ := choice
  refine ⟨y,⟨hy,py⟩,?_⟩
  rintro z ⟨hz,pz⟩
  exact ((other_iff h y z).mp (hz.trans hy.symm)).resolve_right fun eq =>
    (hp y).mp (eq ▸ pz) py
theorem no_reflection {a b : X → X} (ha : Involutive a) (hb : Involutive b)
    (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) (x : X) (k : ℕ) :
    (b ∘ a)^[k] x ≠ a x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => exact (na x).symm
  | one => exact nb (a x)
  | more k ih _ =>
    intro eq
    rw [iterate_succ_apply, iterate_succ_apply'] at eq
    have h' := congrArg b eq
    rw [comp_apply, hb] at h'
    apply ih (b (a x))
    exact ha.injective (h'.trans (ha _).symm)
def orbit (f : X → X) (x : X) : Set X := Set.range fun k : ℕ => f^[k] x
theorem orbit_step [Finite X] {f : X → X} (hf : Injective f) (x : X) :
    orbit f (f x) = orbit f x := by
  have hx : x ∈ orbit f (f x) := by
    obtain ⟨k,hk,e⟩ := mem_periodicPts.mp (hf.mem_periodicPts x)
    cases k with
    | zero => exact False.elim ((lt_irrefl _) hk)
    | succ k => exact ⟨k, e⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨k,rfl⟩
    exact ⟨k+1,rfl⟩
  rintro _ ⟨k,rfl⟩
  cases k with
  | zero => exact hx
  | succ k => exact ⟨k,rfl⟩
def select (s t : Set X) : Set X := Classical.choose
  (show ({s,t} : Set (Set X)).Nonempty from ⟨s,Set.mem_insert _ _⟩)
theorem select_flip {s t : Set X} (h : s ≠ t) :
    select t s = t ↔ ¬ select s t = s := by
  have swap : select t s = select s t := by
    unfold select
    simp only [Set.pair_comm t s]
  have member : select s t = s ∨ select s t = t := by
    have e : select s t ∈ ({s,t} : Set (Set X)) := Classical.choose_spec _
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using e
  rw [swap]
  constructor
  · intro e f
    exact h (f.symm.trans e)
  exact member.resolve_left
theorem orientation [Finite X] {a b : X → X} (ha : Involutive a) (hb : Involutive b)
    (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) :
    ∃ pick : X → Prop, (∀ x, pick (a x) ↔ ¬pick x) ∧ (∀ x, pick (b x) ↔ ¬pick x) := by
  let O := orbit (b ∘ a)
  let pick := fun x => select (O x) (O (a x)) = O x
  have first (x : X) : pick (a x) ↔ ¬pick x := by
    have ne : O x ≠ O (a x) := by
      intro e
      have h : a x ∈ O x := e.symm ▸ (show a x ∈ O (a x) from ⟨0,rfl⟩)
      obtain ⟨k,hk⟩ := h
      exact no_reflection ha hb na nb x k hk
    unfold pick
    rw [ha]
    exact select_flip ne
  have step (x : X) : O (b (a x)) = O x := orbit_step (hb.injective.comp ha.injective) x
  refine ⟨pick,first,?_⟩
  intro x
  have u := step (a x)
  rw [ha] at u
  have v := step (a (b x))
  rw [ha,hb] at v
  have eq : pick (b x) = pick (a x) := by unfold pick; rw [u,← v,ha]
  rw [eq]
  exact first x
end
end Coupon.Sides
namespace Coupon.Packets
open Sides
noncomputable section
variable {V E : Type*} {I : E → V → Prop}
structure Valid (I : E → V → Prop) : Prop where
  packet : ∀ e, ∃ u v, u ≠ v ∧ ∀ w, I e w ↔ w = u ∨ w = v
  coupon : ∀ v, ∃ e f, e ≠ f ∧ ∀ a, I a v ↔ a = e ∨ a = f
  distinct : ∀ e f, (∀ v, I e v ↔ I f v) → e = f
abbrev Inc (I : E → V → Prop) := {p : E × V // I p.1 p.2}
def edge (x : Inc I) : E := x.val.1
def vertex (x : Inc I) : V := x.val.2
theorem inc_eq {x y : Inc I} (e : edge x = edge y) (v : vertex x = vertex y) : x = y :=
  Subtype.ext (Prod.ext e v)
theorem edge_pairs (h : Valid I) : Sides.pairs (edge (I := I)) := by
  intro e
  obtain ⟨u,v,ne,cover⟩ := h.packet e
  let a : Inc I := ⟨(e,u),(cover u).mpr (Or.inl rfl)⟩
  let b : Inc I := ⟨(e,v),(cover v).mpr (Or.inr rfl)⟩
  refine ⟨a,b,fun he => ne (congrArg vertex he),?_⟩
  intro x
  constructor
  · intro he
    have iv : I e (vertex x) := he ▸ (show I (edge x) (vertex x) from x.property)
    exact ((cover _).mp iv).imp (fun u => inc_eq he u) (fun v => inc_eq he v)
  rintro (rfl|rfl) <;> rfl
theorem vertex_pairs (h : Valid I) : Sides.pairs (vertex (I := I)) := by
  intro v
  obtain ⟨e,f,ne,cover⟩ := h.coupon v
  let a : Inc I := ⟨(e,v),(cover e).mpr (Or.inl rfl)⟩
  let b : Inc I := ⟨(f,v),(cover f).mpr (Or.inr rfl)⟩
  refine ⟨a,b,fun he => ne (congrArg edge he),?_⟩
  intro x
  constructor
  · intro hv
    have ie : I (edge x) v := hv ▸ (show I (edge x) (vertex x) from x.property)
    exact ((cover _).mp ie).imp (fun e => inc_eq e hv) (fun f => inc_eq f hv)
  rintro (rfl|rfl) <;> rfl
theorem endpoints (h : Valid I) (x : Inc I) (v : V) :
    I (edge x) v ↔ v = vertex x ∨ v = vertex (other (edge_pairs h) x) := by
  constructor
  · intro i
    let y : Inc I := ⟨(edge x,v),i⟩
    change vertex y = vertex x ∨ vertex y = vertex (other (edge_pairs h) x)
    exact ((other_iff (edge_pairs h) x y).mp rfl).imp
      (fun eq => congrArg vertex eq) (fun eq => congrArg vertex eq)
  rintro (rfl|rfl)
  · exact x.property
  let y := other (edge_pairs h) x
  have he : edge y = edge x := same _ _
  rw [← he]
  exact y.property
theorem orient [Finite V] [Finite E] (h : Valid I) :
    ∃ (σ : Equiv.Perm V) (p : V ≃ E),
      (∀ v, σ v ≠ v ∧ σ (σ v) ≠ v) ∧
      ∀ v w, I (p v) w ↔ w = v ∨ w = σ v := by
  let A := edge_pairs h
  let B := vertex_pairs h
  obtain ⟨pick,pa,pb⟩ := orientation (twice A) (twice B) (different A) (different B)
  have chosen := transversal B pb
  let c : V → Inc I := fun v => Classical.choose (chosen v)
  have vc (v : V) : vertex (c v) = v := (Classical.choose_spec (chosen v)).1.1
  have pc (v : V) : pick (c v) := (Classical.choose_spec (chosen v)).1.2
  have eqc {x : Inc I} (hx : pick x) : x = c (vertex x) :=
    (Classical.choose_spec (chosen (vertex x))).2 x ⟨rfl,hx⟩
  have inj : Function.Injective c := Function.LeftInverse.injective vc
  have bi : Function.Bijective (fun v => edge (c v)) := by
    constructor
    · intro u v he
      apply inj
      exact (transversal A pa (edge (c u))).unique
        ⟨rfl,pc u⟩ ⟨he.symm,pc v⟩
    intro e
    obtain ⟨x,⟨hx,px⟩,_⟩ := transversal A pa e
    exact ⟨vertex x,(congrArg edge (eqc px).symm).trans hx⟩
  let p : V ≃ E := Equiv.ofBijective _ bi
  let t := fun v => other A (c v)
  have np (v : V) : ¬pick (t v) := by
    intro ht
    exact (pa _).mp ht (pc v)
  have un : ∀ x, (¬pick (other B x)) ↔ ¬(¬pick x) :=
    fun x => not_congr (pb x)
  have vi : Function.Injective (fun v => vertex (t v)) := by
    intro u v he
    apply inj
    apply (twice A).injective
    exact (transversal (pick := fun x => ¬pick x) B un (vertex (t u))).unique ⟨rfl,np u⟩ ⟨he.symm,np v⟩
  let σ : Equiv.Perm V := Equiv.ofBijective _ ⟨vi,Finite.injective_iff_surjective.mp vi⟩
  have cover (v w : V) : I (p v) w ↔ w = v ∨ w = σ v := by
    have e := endpoints h (c v) w
    rw [vc] at e
    exact e
  have no (v : V) : σ v ≠ v := by
    intro hv
    apply different A (c v)
    exact inc_eq (same A _) (hv.trans (vc v).symm)
  refine ⟨σ,p,fun v => ⟨no v,?_⟩,cover⟩
  intro eq
  apply no v
  apply p.injective
  apply h.distinct
  intro w
  rw [cover,cover,eq,or_comm]
end
end Coupon.Packets
namespace Coupon.Packets
open Isolated Unions Diameter
noncomputable section
variable {V E : Type*} {I : E → V → Prop}
def model (g : List ℕ) (i j : Fin g.sum) : Prop := incident g i.val j
theorem model_adj (g : List ℕ) (i j : Fin g.sum) :
    model g i j ↔ j = i ∨ after g j = i :=
  by
    change (j.val = i.val ∨ (after g j).val = i.val) ↔ _
    exact or_congr Fin.ext_iff.symm Fin.ext_iff.symm
theorem model_valid (g : List ℕ) (hg : ∀ i ∈ g, 3 ≤ i) : Valid (model g) := by
  obtain ⟨a,b,c⟩ := DrawBridge.packet_model g hg
  constructor
  · intro i
    exact b i.val i.isLt
  · intro j
    refine ⟨j,after g j,fun h => a j (congrArg Fin.val h),?_⟩
    intro i
    rw [model_adj, eq_comm (a := j), eq_comm (a := after g j)]
  intro i j h
  exact Fin.ext (c i.val i.isLt j.val j.isLt h)
theorem model_probability (g : List ℕ) :
    Relabel.P (model g) = ProbabilityBridge.probability g := by
  funext d
  exact Relabel.equal g (Equiv.refl _) (Equiv.refl _) (fun _ _ => Iff.rfl) d
def represents (I : E → V → Prop) (g : List ℕ) : Prop :=
  ∃ (f : Fin g.sum ≃ V) (p : Fin g.sum ≃ E), ∀ i j, I (p i) (f j) ↔ model g i j
theorem transfer {g : List ℕ} (h : represents I g) :
    Relabel.P I = ProbabilityBridge.probability g := by
  obtain ⟨f,p,e⟩ := h
  exact funext (Relabel.equal g f p e)
theorem decompose [Finite V] [Finite E] (h : Valid I) :
    ∃ g : List ℕ, (∀ i ∈ g, 3 ≤ i) ∧ represents I g := by
  obtain ⟨σ,p,ne,adj⟩ := orient h
  obtain ⟨g,f,hg,cyc⟩ := Orbit.decomposition σ ne
  refine ⟨g,hg,f,f.trans (σ.symm.trans p),?_⟩
  intro i j
  rw [Equiv.trans_apply, Equiv.trans_apply, adj, σ.apply_symm_apply, model_adj]
  have e : f j = σ.symm (f i) ↔ after g j = i := by
    rw [← σ.injective.eq_iff, σ.apply_symm_apply, cyc, f.injective.eq_iff]
  rw [e, f.injective.eq_iff, or_comm]
theorem sizes {g : List ℕ} (h : represents I g) : Nat.card E = g.sum ∧ Nat.card V = g.sum := by
  obtain ⟨f,p,_⟩ := h
  rw [← Nat.card_congr p, ← Nat.card_congr f, Nat.card_fin]
  exact ⟨rfl,rfl⟩
theorem all_draws [Finite V] [Finite E] (h : Valid I) :
    ∃ g, admits 3 false (Nat.card V) g ∧ Nat.card E = Nat.card V ∧
      represents I g ∧ ∀ d, Relabel.P I d = ProbabilityBridge.probability g d := by
  obtain ⟨g,hg,e⟩ := decompose h
  obtain ⟨a,b⟩ := sizes e
  exact ⟨g,⟨b.symm,fun i hi => ⟨hg i hi,by simp⟩⟩,a.trans b.symm,e,congrFun (transfer e)⟩
theorem marginal [Finite V] [Finite E] (h : Valid I) (v : V) :
    (Nat.card {e // I e v} : ℝ) / Nat.card E = 2 / (Nat.card V:ℝ) := by
  obtain ⟨_,_,sz,_,_⟩ := all_draws h
  obtain ⟨a,b,ne,hv⟩ := h.coupon v
  have cnt : Nat.card {e // I e v} = 2 := by
    change Set.ncard {e | I e v} = 2
    refine Set.ncard_eq_two.mpr ⟨a,b,ne,?_⟩
    ext i
    exact hv i
  rw [cnt,sz,Nat.cast_ofNat]
theorem full_class (n : ℕ) (q : ℕ → ℝ) :
    (∃ I : Fin n → Fin n → Prop, Valid I ∧ q = Relabel.P I) ↔
      ∃ g, admits 3 false n g ∧ q = ProbabilityBridge.probability g := by
  constructor
  · rintro ⟨I,h,rfl⟩
    obtain ⟨g,hg,_,e,_⟩ := all_draws h
    rw [Nat.card_fin] at hg
    exact ⟨g,hg,transfer e⟩
  rintro ⟨g,⟨rfl,hg⟩,rfl⟩
  exact ⟨model g,model_valid g (fun i hi => (hg i hi).1),(model_probability g).symm⟩
theorem permitted_class (m n : ℕ) (evenOnly : Bool) (hm : 3 ≤ m) (q : ℕ → ℝ) :
    (∃ I : Fin n → Fin n → Prop, Valid I ∧ q = Relabel.P I ∧
      ∃ g, represents I g ∧ ∀ i ∈ g, m ≤ i ∧ (evenOnly = true → Even i)) ↔
      ∃ g, admits m evenOnly n g ∧ q = ProbabilityBridge.probability g := by
  constructor
  · rintro ⟨I,_,rfl,g,e,hg⟩
    have h := (sizes e).2
    rw [Nat.card_fin] at h
    exact ⟨g,⟨h.symm,hg⟩,transfer e⟩
  rintro ⟨g,⟨rfl,hg⟩,rfl⟩
  refine ⟨model g,model_valid g (fun i hi => hm.trans (hg i hi).1),
    (model_probability g).symm,g,?_,hg⟩
  exact ⟨Equiv.refl _,Equiv.refl _,fun _ _ => Iff.rfl⟩
end
end Coupon.Packets
namespace Coupon.Packets
open Isolated Diameter
noncomputable section
variable {V E : Type*} {I : E → V → Prop} {g h : List ℕ}
theorem adjacent (hg : ∀ i ∈ g, 3 ≤ i) (eg : represents I g) (eh : represents I h) :
    ∃ f : Fin g.sum ≃ Fin h.sum, ∀ i,
      after h (f i) = f (after g i) ∨ after h (f (after g i)) = f i := by
  obtain ⟨u,p,hu⟩ := eg
  obtain ⟨v,q,hv⟩ := eh
  let f := u.trans v.symm
  have lab (i : Fin g.sum) : v (f i) = u i := v.apply_symm_apply _
  refine ⟨f,?_⟩
  intro i
  let k := q.symm (p (after g i))
  have packet : q k = p (after g i) := q.apply_symm_apply _
  have both (j : Fin g.sum) (hj : j = after g i ∨ after g j = after g i) :
      f j = k ∨ after h (f j) = k := by
    rw [← model_adj, ← hv, packet, lab, hu, model_adj]
    exact hj
  have ne : f i ≠ f (after g i) := by
    intro e
    exact (DrawBridge.simple_successors g hg _ i.isLt).1
      (congrArg Fin.val (f.injective e).symm)
  rcases both i (Or.inr rfl) with a|a <;>
    rcases both (after g i) (Or.inl rfl) with b|b
  · exact False.elim (ne (a.trans b.symm))
  · exact Or.inr (b.trans a.symm)
  · exact Or.inl (a.trans b.symm)
  exact False.elim (ne (Isolated.injective h (a.trans b.symm)))
theorem unique (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i)
    (eg : represents I g) (eh : represents I h) : g.Perm h := by
  obtain ⟨f,hf⟩ := adjacent hg eg eh
  exact Orbit.perm_of_adjacent hg hh f hf
theorem invariant (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i)
    (eg : represents I g) (eh : represents I h) :
    (∀ i, g.count i = h.count i) ∧
      (∀ m evenOnly n, admits m evenOnly n g ↔ admits m evenOnly n h) := by
  have p := unique hg hh eg eh
  refine ⟨fun i => p.count_eq i,?_⟩
  intro m evenOnly n
  simp only [admits,p.sum_eq,p.mem_iff]
theorem relabel_iff {V' E' : Type*} {J : E' → V' → Prop}
    (hg : ∀ i ∈ g, 3 ≤ i) (hh : ∀ i ∈ h, 3 ≤ i)
    (eg : represents I g) (eh : represents J h) :
    (∃ (u : E ≃ E') (v : V ≃ V'), ∀ i j, I i j ↔ J (u i) (v j)) ↔ g.Perm h := by
  constructor
  · rintro ⟨u,v,hv⟩
    obtain ⟨f,p,eq⟩ := eg
    refine unique hg hh ?_ eh
    refine ⟨f.trans v,p.trans u,?_⟩
    intro i j
    exact (hv _ _).symm.trans (eq i j)
  intro perm
  obtain ⟨f,p,a⟩ := eg
  obtain ⟨f',p',b⟩ := eh
  exact Orbit.relabel_of_perm (I := I) (J := J) p f p' f' perm a b
end
end Coupon.Packets
namespace Coupon.Packets
open Diameter ProbabilityBridge Filter
open scoped Topology
noncomputable section
variable {m n : ℕ} {evenOnly : Bool}
def allowed (m : ℕ) (evenOnly : Bool) {n : ℕ} (I : Fin n → Fin n → Prop) : Prop :=
  Valid I ∧ ∃ g, represents I g ∧ ∀ i ∈ g, m ≤ i ∧ (evenOnly = true → Even i)
theorem profile_sets (hm : 3 ≤ m) :
    {q | ∃ I : Fin n → Fin n → Prop, allowed m evenOnly I ∧ q = Relabel.P I} =
      {q | ∃ g, admits m evenOnly n g ∧ q = probability g} := by
  ext q
  change (∃ I : Fin n → Fin n → Prop, allowed m evenOnly I ∧ q = Relabel.P I) ↔
    ∃ g, admits m evenOnly n g ∧ q = probability g
  rw [← permitted_class m n evenOnly hm q]
  constructor
  · rintro ⟨I,⟨hi,rep⟩,eq⟩
    exact ⟨I,hi,eq,rep⟩
  rintro ⟨I,hi,eq,rep⟩
  exact ⟨I,⟨hi,rep⟩,eq⟩
theorem allowed_all (I : Fin n → Fin n → Prop) : allowed 3 false I ↔ Valid I := by
  refine ⟨And.left,fun h => ?_⟩
  obtain ⟨g,hg,rep⟩ := decompose h
  exact ⟨h,g,rep,fun i hi => ⟨hg i hi,by simp⟩⟩
theorem D_packets (hm : 3 ≤ m) (n : ℕ) (evenOnly : Bool) :
    D m evenOnly n = sSup {x : ℝ | ∃ (I J : Fin n → Fin n → Prop) (d : ℕ),
      allowed m evenOnly I ∧ allowed m evenOnly J ∧ x = Relabel.P I d - Relabel.P J d} := by
  have sets := Set.ext_iff.mp (profile_sets (n := n) (evenOnly := evenOnly) hm)
  unfold D
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨g,h,d,hg,hh,rfl⟩
    obtain ⟨I,hi,eq⟩ := (sets (probability g)).mpr ⟨g,hg,rfl⟩
    obtain ⟨J,hj,e⟩ := (sets (probability h)).mpr ⟨h,hh,rfl⟩
    exact ⟨I,J,d,hi,hj,by rw [eq,e]⟩
  rintro ⟨I,J,d,hi,hj,rfl⟩
  obtain ⟨g,hg,eq⟩ := (sets (Relabel.P I)).mp ⟨I,hi,rfl⟩
  obtain ⟨h,hh,e⟩ := (sets (Relabel.P J)).mp ⟨J,hj,rfl⟩
  exact ⟨g,h,d,hg,hh,by rw [eq,e]⟩
def directed (p q : ℕ → ℝ) : ℝ := sSup {x : ℝ | ∃ d, x = p d - q d}
def reversal (p q : ℕ → ℝ) : ℝ := min (directed p q) (directed q p)
theorem R_packets (hm : 3 ≤ m) (n : ℕ) (evenOnly : Bool) :
    Rmax m evenOnly n = sSup {x : ℝ | ∃ I J : Fin n → Fin n → Prop,
      allowed m evenOnly I ∧ allowed m evenOnly J ∧ x = reversal (Relabel.P I) (Relabel.P J)} := by
  have sets := Set.ext_iff.mp (profile_sets (n := n) (evenOnly := evenOnly) hm)
  unfold Rmax
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨g,h,hg,hh,rfl⟩
    obtain ⟨I,hi,eq⟩ := (sets (probability g)).mpr ⟨g,hg,rfl⟩
    obtain ⟨J,hj,e⟩ := (sets (probability h)).mpr ⟨h,hh,rfl⟩
    exact ⟨I,J,hi,hj,congrArg₂ reversal eq e⟩
  rintro ⟨I,J,hi,hj,rfl⟩
  obtain ⟨g,hg,eq⟩ := (sets (Relabel.P I)).mp ⟨I,hi,rfl⟩
  obtain ⟨h,hh,e⟩ := (sets (Relabel.P J)).mp ⟨J,hj,rfl⟩
  exact ⟨g,h,hg,hh,congrArg₂ reversal eq e⟩
def coefficients (m : ℕ) (evenOnly : Bool) (n : ℕ) : Set ℝ :=
  {x | ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧
    x = (g.count m:ℝ)/n - (h.count m:ℝ)/n}
theorem coefficient_max (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    IsGreatest (coefficients m evenOnly n) (sSup (coefficients m evenOnly n)) := by
  obtain ⟨g,h,hg,hh,best⟩ := pair_peak hm hn he
    (fun g h => (g.count m:ℝ)/n - (h.count m:ℝ)/n)
  have top : IsGreatest (coefficients m evenOnly n) ((g.count m:ℝ)/n - (h.count m:ℝ)/n) := by
    refine ⟨⟨g,h,hg,hh,rfl⟩,?_⟩
    rintro x ⟨u,v,hu,hv,rfl⟩
    exact best u v hu hv
  rwa [top.csSup_eq]
theorem coefficient_limit {ι : Type*} {l : Filter ι} {order : ι → ℕ}
    (hm : 0 < m) (hp : evenOnly = true → Even m)
    (hn : Tendsto order l atTop) (he : ∀ᶠ i in l, evenOnly = true → Even (order i)) :
    Tendsto (fun i => sSup (coefficients m evenOnly (order i))) l (𝓝 (1 / (m:ℝ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((pack_limit hm).comp hn) tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop m), he] with i hi hi'
    refine (coefficient_max hm hi.le hi').2 ⟨pack m (order i), [order i],
      pack_admits hm hi.le hi' hp, Diameter.cycle hi.le hi', ?_⟩
    have hz : [order i].count m = 0 :=
      List.count_eq_zero_of_not_mem (fun h => hi.ne (List.mem_singleton.mp h))
    rw [Function.comp_apply,hz,Nat.cast_zero,zero_div,sub_zero]
  filter_upwards [hn.eventually (eventually_gt_atTop m), he] with i hi hi'
  obtain ⟨g,h,hg,_,eq⟩ := (coefficient_max hm hi.le hi').1
  rw [eq]
  exact (sub_le_self _ (by positivity)).trans
    (count_fraction hm (hm.trans hi) hg.1 (fun i hi => (hg.2 i hi).1))
end
end Coupon.Packets
