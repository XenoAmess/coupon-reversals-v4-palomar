module
public import ProofLibrary
@[expose] public section
namespace Coupon.Impact.Balance
open Real Set Filter Diameter ProbabilityBridge OmissionLimit
open scoped Topology
noncomputable section
variable {g n : ℕ} {G H : List ℕ} {δ : ℝ}
def firstCount (g n : ℕ) (G H : List ℕ) : ℝ :=
  ((G.count g : ℝ) - H.count g) / Real.sqrt n
def secondCount (g n : ℕ) (G H : List ℕ) : ℝ :=
  ((G.count (g+1) : ℝ) - H.count (g+1)) / n
def scale (g n : ℕ) : ℝ := (n:ℝ)^(((g:ℝ)-1)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1)))
def Z (n d : ℕ) : ℝ := Real.sqrt (exp (-center n d))
def V (g n : ℕ) (G H : List ℕ) (d : ℕ) : ℝ :=
  (-1:ℝ)^(g+1) * scale g n * (probability G d - probability H d)
def topV (g n : ℕ) (G H : List ℕ) : ℝ := sSup (range (V g n G H))
def botV (g n : ℕ) (G H : List ℕ) : ℝ := sSup (range fun d => -V g n G H d)
theorem scale_nonneg (g n : ℕ) : 0 ≤ scale g n := by
  unfold scale
  positivity
theorem cycle_count (G : List ℕ) (j : ℕ) : G.count j * j ≤ G.sum := by
  induction G with
  | nil => simp
  | cons a G ih =>
    rw [List.count_cons, List.sum_cons]
    by_cases h : a = j
    · subst a
      simp [Nat.add_mul]
      omega
    · simp [h]
      omega
theorem second_le (g : ℕ) (hn : 0 < n) (hs : G.sum = n) (H : List ℕ) :
    secondCount g n G H ≤ 1 / (g+1 : ℝ) := by
  unfold secondCount
  refine le_trans (div_le_div_of_nonneg_right
    (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (cycle_count G (g+1)).trans_eq hs
theorem rescaled_peak (g : ℕ) (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n) :
    IsGreatest (range (fun d => scale g n * (probability G d - probability H d)))
      (scale g n * P G H) := by
  obtain ⟨⟨d, hd⟩, hu⟩ := P_greatest hG hH hn
  refine ⟨⟨d, by rw [hd]⟩, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact mul_le_mul_of_nonneg_left (hu ⟨e, rfl⟩) (scale_nonneg g n)
theorem graph_peaks (g : ℕ) (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n) :
    IsGreatest (range (V g n G H)) (topV g n G H) ∧
      IsGreatest (range fun d => -V g n G H d) (botV g n G H) ∧
      min (topV g n G H) (botV g n G H) = scale g n * R G H := by
  have p := rescaled_peak g hn hG hH
  have m := rescaled_peak g hn hH hG
  unfold topV botV R
  rw [mul_min_of_nonneg _ _ (scale_nonneg g n)]
  rcases neg_one_pow_eq_or ℝ (g+1) with hp|hp
  · have e1 : V g n G H = fun d => scale g n * (probability G d - probability H d) := by
      ext d
      simp [V, hp]
    have e2 : (fun d => -V g n G H d) =
        fun d => scale g n * (probability H d - probability G d) := by
      ext d
      rw [e1]
      ring
    rw [e2, e1, p.csSup_eq, m.csSup_eq]
    exact ⟨p, m, rfl⟩
  · have e1 : V g n G H = fun d => scale g n * (probability H d - probability G d) := by
      ext d
      unfold V
      rw [hp]
      ring
    have e2 : (fun d => -V g n G H d) =
        fun d => scale g n * (probability G d - probability H d) := by
      ext d
      rw [e1]
      ring
    rw [e2, e1, p.csSup_eq, m.csSup_eq]
    exact ⟨m, p, min_comm _ _⟩
theorem graph_sample (hn : 0 < n) (hG : G.sum = n) (hH : H.sum = n)
    (hm : H.count g ≤ G.count g) (hd : 0 < δ)
    (h : ∀ d, ∃ u : ℝ, 0 ≤ u ∧ |u - w g (Z n d)| ≤ δ ∧
      |V g n G H d - (secondCount g n G H * w (g+1) (Z n d) - firstCount g n G H * u)| ≤ δ) :
    Sample g (firstCount g n G H) (secondCount g n G H) δ
      (topV g n G H) (botV g n G H) (Z n) (V g n G H) := by
  obtain ⟨hp, hq, _⟩ := graph_peaks g hn hG hH
  refine ⟨div_nonneg (sub_nonneg.2 (by exact_mod_cast hm)) (Real.sqrt_nonneg _),
    second_le g hn hG H, hd.le, fun _ => Real.sqrt_nonneg _, ⟨0, ?_⟩, hp, hq, h⟩
  rw [V, zero_draw (show 0 < G.sum by omega), zero_draw (show 0 < H.sum by omega),
    sub_zero, mul_zero]
theorem approximate_Z {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) (r : ℝ) (hr : 0 < r) :
    ∃ d : ι → ℕ, Tendsto (fun i => Z (n i) (d i)) l (𝓝 r) := by
  refine ⟨fun i => deadline (r^2) (n i), ?_⟩
  have h := ((lambda_approx (r^2) (by positivity)).comp hn).sqrt
  rw [Real.sqrt_sq hr.le] at h
  exact h
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Filter Diameter
open scoped Topology
noncomputable section
def nearest (a : ℝ) (n : ℕ) := ⌊a * Real.sqrt n + 1/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))⌋₊
theorem nearest_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (nearest a n : ℝ) / Real.sqrt n) atTop (𝓝 a) := by
  have small := (tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have bot := (tendsto_const_nhds (x := a)).sub small
  have top := (tendsto_const_nhds (x := a)).add small
  rw [sub_zero] at bot
  rw [add_zero] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change a - 1/2 / Real.sqrt n ≤ _ / Real.sqrt n
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    unfold nearest
    linarith only [Nat.lt_floor_add_one (a * Real.sqrt n + 1/2)]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change _ / Real.sqrt n ≤ a + 1/2 / Real.sqrt n
  rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
  unfold nearest
  linarith only [Nat.floor_le (show 0 ≤ a * Real.sqrt n + 1/2 by positivity)]
theorem remaining {a : ℝ} (ha : 0 ≤ a) (g : ℕ) :
    Tendsto (fun n : ℕ => ((n - nearest a n * g : ℕ) : ℝ) / n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => n - nearest a n * g) atTop atTop := by
  have small := ((nearest_limit ha).mul_const (g:ℝ)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have sm : Tendsto (fun n : ℕ => (nearest a n:ℝ) * g / n) atTop (𝓝 0) := by
    apply small.congr'
    filter_upwards with n
    change ((nearest a n:ℝ) / Real.sqrt n * g) / Real.sqrt n = _
    rw [div_mul_eq_mul_div, ← div_mul_eq_div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have half : ∀ᶠ n : ℕ in atTop, nearest a n * g * 2 ≤ n := by
    filter_upwards [sm.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
      eventually_gt_atTop (0:ℕ)] with n h hn
    have j := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h
    exact_mod_cast (show (nearest a n : ℝ)*g*2 ≤ n by linarith)
  constructor
  · have lim := (tendsto_const_nhds (x := (1:ℝ))).sub sm
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [half,eventually_gt_atTop (0:ℕ)] with n h hn
    rw [Nat.cast_sub (by omega), Nat.cast_mul, sub_div, div_self (by positivity)]
  rw [tendsto_atTop]
  intro k
  filter_upwards [half, eventually_ge_atTop (k*2)] with n h hn
  omega
theorem witness {g : ℕ} (hg : 3 ≤ g) :
    ∃ G H : ℕ → List ℕ, (∀ᶠ n in atTop,
      Diameter.admits g false n (G n) ∧ Diameter.admits g false n (H n) ∧
        (H n).count g ≤ (G n).count g) ∧
    Tendsto (fun n => (((G n).count g : ℝ) - (H n).count g) / Real.sqrt n)
      atTop (𝓝 (tStar g / (g+1 : ℝ))) ∧
    Tendsto (fun n => (((G n).count (g+1) : ℝ) - (H n).count (g+1)) / n)
      atTop (𝓝 (1 / (g+1 : ℝ))) := by
  let a := tStar g / (g+1 : ℝ)
  have ha : 0 ≤ a := div_nonneg (balanced (show 0 < g by omega)).1.le (by positivity)
  let k := nearest a
  let m := fun n => n - k n * g
  let G := fun n => List.replicate (k n) g ++ pack (g+1) (m n)
  have rem : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 1) ∧ Tendsto m atTop atTop :=
    remaining ha g
  have h : ∀ᶠ n in atTop, g+1 ≤ m n ∧ g+1 < n :=
    (rem.2.eventually (eventually_ge_atTop _)).and (eventually_gt_atTop _)
  have hp {n} (hn : g+1 ≤ m n) : admits (g+1) false (m n) (pack (g+1) (m n)) :=
    pack_admits (by omega) hn (by simp) (by simp)
  refine ⟨G,fun n => [n],?_,?_,?_⟩
  · filter_upwards [h] with n hn
    refine ⟨⟨?_,?_⟩,Diameter.cycle (by omega) (by simp),?_⟩
    · unfold G
      rw [List.sum_append, List.sum_replicate_nat,(hp hn.1).1]
      unfold m at hn ⊢
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [(List.mem_replicate.mp hx).2]
        simp
      · exact ⟨(Nat.le_succ g).trans ((hp hn.1).2 x hx).1,by simp⟩
    · simp [show n ≠ g by omega]
  · apply (nearest_limit ha).congr'
    filter_upwards [h] with n hn
    have z : (pack (g+1) (m n)).count g = 0 :=
      List.count_eq_zero.mpr (fun hm => by have := ((hp hn.1).2 g hm).1; omega)
    simp [G,k,List.count_replicate_self,z,show n ≠ g by omega]
  · have lim := ((pack_limit (Nat.succ_pos g)).comp rem.2).mul rem.1
    rw [mul_one,Nat.cast_succ] at lim
    apply lim.congr'
    filter_upwards [h] with n hn
    have hm : (m n:ℝ) ≠ 0 := by exact_mod_cast (show m n ≠ 0 by omega)
    simp only [Function.comp_def,G,List.count_append]
    rw [div_mul_div_cancel₀ hm]
    simp [List.count_replicate,show n ≠ g+1 by omega]
end
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter Diameter ProbabilityBridge OmissionLimit
open scoped Topology
noncomputable section
variable {g n : ℕ} {G H : List ℕ} {δ : ℝ}
theorem all_samples (hg : 3 ≤ g) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G H : List ℕ,
      admits g false n G → admits g false n H → H.count g ≤ G.count g →
      Sample g (firstCount g n G H) (secondCount g n G H) δ
        (topV g n G H) (botV g n G H) (Z n) (V g n G H) := by
  obtain ⟨N, hN⟩ := Coupon.Consecutive.estimate hg hd
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hp G H hG hH hm
  apply graph_sample hp hG.1 hH.1 hm hd
  intro d
  obtain ⟨u, hu, h1, h2⟩ := hN n hn G H hG hH hm d
  refine ⟨u, hu, ?_, ?_⟩
  · unfold Z
    rw [← q_sqrt g (exp_pos _).le]
    exact h1
  · unfold Z
    rw [← q_sqrt (g+1) (exp_pos _).le]
    exact h2
theorem reversal_upper (hg : 3 ≤ g) {r : ℝ} (hr : K g < r) :
    ∀ᶠ n : ℕ in atTop, scale g n * Rmax g false n < r := by
  have hg' : 0 < g := by omega
  obtain ⟨t, ht, ht'⟩ := cutoff hg'
  let δ := (r-K g)/(2*(t+1))
  have hd : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  have hlt : K g + (t+1)*δ < r := by
    have hi : (t+1)*δ = (r-K g)/2 := by
      unfold δ
      field_simp
    linarith
  filter_upwards [eventually_ge_atTop g, all_samples hg hd] with n hn hs
  have hub (G H : List ℕ) (hG : admits g false n G) (hH : admits g false n H)
      (hm : H.count g ≤ G.count g) : scale g n * R G H < r := by
    rw [← (graph_peaks g (hg'.trans_le hn) hG.1 hH.1).2.2]
    exact lt_of_le_of_lt (sample_upper hg' (hs G H hG hH hm) ht.le ht'.le) hlt
  obtain ⟨G, H, hG, hH, e⟩ := Rmax_attained (evenOnly := false) hg' hn (by simp)
  rw [e]
  rcases le_total (H.count g) (G.count g) with h|h
  · exact hub G H hG hH h
  · rw [show R G H = R H G by unfold R; rw [min_comm]]
    exact hub H G hH hG h
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {A₁ A₂ : ι → List ℕ}
theorem reversal_iff (hg : 3 ≤ g) (hn : Tendsto N l atTop)
    (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧
      (A₂ i).count g ≤ (A₁ i).count g) :
    Tendsto (fun i => (N i : ℝ)^(((g:ℝ)-1)/2) * R (A₁ i) (A₂ i)) l (𝓝 (K g)) ↔
    Tendsto (fun i => (((A₁ i).count g : ℝ) - (A₂ i).count g) / Real.sqrt (N i)) l
        (𝓝 (tStar g / (g+1 : ℝ))) ∧
      Tendsto (fun i => (((A₁ i).count (g+1) : ℝ) - (A₂ i).count (g+1)) / N i) l
        (𝓝 (1 / (g+1 : ℝ))) := by
  have hs (δ : ℝ) (hd : 0 < δ) : ∀ᶠ i in l, Sample g
      (firstCount g (N i) (A₁ i) (A₂ i)) (secondCount g (N i) (A₁ i) (A₂ i)) δ
      (topV g (N i) (A₁ i) (A₂ i)) (botV g (N i) (A₁ i) (A₂ i))
      (Z (N i)) (V g (N i) (A₁ i) (A₂ i)) := by
    filter_upwards [had, hn.eventually (all_samples hg hd)] with i hi hi'
    exact hi' _ _ hi.1 hi.2.1 hi.2.2
  have eq : (fun i => min (topV g (N i) (A₁ i) (A₂ i)) (botV g (N i) (A₁ i) (A₂ i))) =ᶠ[l]
      (fun i => scale g (N i) * R (A₁ i) (A₂ i)) := by
    filter_upwards [had, hn.eventually (eventually_gt_atTop 0)] with i hi hp
    exact (graph_peaks g hp hi.1.1 hi.2.1.1).2.2
  exact (tendsto_congr' eq).symm.trans
    (sample_iff_of_uniform (by omega : 0 < g) hn hs (approximate_Z hn))
theorem reversal_limit (hg : 3 ≤ g) :
    Tendsto (fun n : ℕ => (n : ℝ)^(((g:ℝ)-1)/2) * Rmax g false n) atTop (𝓝 (K g)) := by
  obtain ⟨G, H, had, ha, hb⟩ := witness hg
  have hw := (reversal_iff (N := fun n => n) (A₁ := G) (A₂ := H) hg tendsto_id had).2 ⟨ha, hb⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => reversal_upper hg hr⟩
  filter_upwards [had, hw.eventually (lt_mem_nhds hr), eventually_ge_atTop g] with n hi hh hn
  have hmax := Rmax_greatest (evenOnly := false) (by omega : 0 < g) hn (by simp)
  exact hh.trans_le (mul_le_mul_of_nonneg_left
    (hmax.2 ⟨G n, H n, hi.1, hi.2.1, rfl⟩) (scale_nonneg g n))
theorem sequence_sample (hg : 3 ≤ g) (hn : Tendsto N l atTop)
    (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧
      (A₂ i).count g ≤ (A₁ i).count g) :
    ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, Sample g
      (firstCount g (N i) (A₁ i) (A₂ i)) (secondCount g (N i) (A₁ i) (A₂ i)) (e i)
      (topV g (N i) (A₁ i) (A₂ i)) (botV g (N i) (A₁ i) (A₂ i))
      (Z (N i)) (V g (N i) (A₁ i) (A₂ i)) := by
  apply choose_error hn (F := fun i δ => Sample g
    (firstCount g (N i) (A₁ i) (A₂ i)) (secondCount g (N i) (A₁ i) (A₂ i)) δ
    (topV g (N i) (A₁ i) (A₂ i)) (botV g (N i) (A₁ i) (A₂ i))
    (Z (N i)) (V g (N i) (A₁ i) (A₂ i)))
  intro δ hd
  filter_upwards [had, hn.eventually (all_samples hg hd)] with i hi hi'
  exact hi' _ _ hi.1 hi.2.1 hi.2.2
theorem uniform_actual (hg : 3 ≤ g) (hn : Tendsto N l atTop)
    (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧
      (A₂ i).count g ≤ (A₁ i).count g)
    {a b : ℝ} (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l (𝓝 a))
    (hb : Tendsto (fun i => secondCount g (N i) (A₁ i) (A₂ i)) l (𝓝 b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ d : ℕ, |V g (N i) (A₁ i) (A₂ i) d -
      (-a * q g (exp (-center (N i) d)) + b * q (g+1) (exp (-center (N i) d)))| < ε := by
  obtain ⟨e, he, hs⟩ := sequence_sample hg hn had
  have h := ((ha.add_const 1).mul he).add
    (((hb.sub_const b).abs.mul_const (W (g+1))).add ((ha.sub_const a).abs.mul_const (W g)))
  simp only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at h
  filter_upwards [hs, h.eventually (gt_mem_nhds hε)] with i hi hi' d
  rw [profile_sqrt g a b (exp_pos _).le]
  exact lt_of_le_of_lt (sample_fixed hi a b d) hi'
theorem actual_finite (hg : 3 ≤ g) (hn : Tendsto N l atTop)
    (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧
      (A₂ i).count g ≤ (A₁ i).count g)
    {a b : ℝ} (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l (𝓝 a))
    (hb : Tendsto (fun i => secondCount g (N i) (A₁ i) (A₂ i)) l (𝓝 b)) :
    Tendsto (fun i => topV g (N i) (A₁ i) (A₂ i)) l (𝓝 (peak g a b)) ∧
    Tendsto (fun i => botV g (N i) (A₁ i) (A₂ i)) l (𝓝 (peak g (-a) (-b))) ∧
    Tendsto (fun i => scale g (N i) * R (A₁ i) (A₂ i)) l (𝓝 (gap g a b)) := by
  obtain ⟨e, he, hs⟩ := sequence_sample hg hn had
  obtain ⟨hp, hm⟩ := sample_finite (by omega : 0 < g) hs he ha hb (approximate_Z hn)
  refine ⟨hp, hm, (hp.min hm).congr' ?_⟩
  filter_upwards [had, hn.eventually (eventually_gt_atTop 0)] with i hi hn'
  exact (graph_peaks g hn' hi.1.1 hi.2.1.1).2.2
theorem actual_escape (hg : 3 ≤ g) (hn : Tendsto N l atTop)
    (had : ∀ᶠ i in l, admits g false (N i) (A₁ i) ∧ admits g false (N i) (A₂ i) ∧
      (A₂ i).count g ≤ (A₁ i).count g)
    (ha : Tendsto (fun i => firstCount g (N i) (A₁ i) (A₂ i)) l atTop) :
    Tendsto (fun i => topV g (N i) (A₁ i) (A₂ i)) l (𝓝 0) ∧
    Tendsto (fun i => scale g (N i) * R (A₁ i) (A₂ i)) l (𝓝 0) := by
  obtain ⟨e, he, hs⟩ := sequence_sample hg hn had
  obtain ⟨hp, hm⟩ := sample_escape (by omega : 0 < g) hs he ha
  refine ⟨hp, hm.congr' ?_⟩
  filter_upwards [had, hn.eventually (eventually_gt_atTop 0)] with i hi hn'
  exact (graph_peaks g hn' hi.1.1 hi.2.1.1).2.2
theorem reversal_equivalent (hg : 3 ≤ g) :
    Tendsto (fun n : ℕ => Rmax g false n / (K g * (n:ℝ)^((1-(g:ℝ))/2))) atTop (𝓝 1) := by
  have h := (reversal_limit hg).div_const (K g)
  rw [div_self (K_pos (by omega : 0 < g)).ne'] at h
  apply h.congr'
  filter_upwards with n
  rw [show (1-(g:ℝ))/2 = -(((g:ℝ)-1)/2) by ring,
    Real.rpow_neg (Nat.cast_nonneg _), div_mul_eq_div_div, div_inv_eq_mul]
  ring
theorem relative_constant_pos (hg : 3 ≤ g) : 0 < K g / (q g (g/2) / g) :=
  div_pos (K_pos (by omega)) (Diameter.diameter_constant_pos (by omega : 0 < g))
theorem relative_gap (hg : 3 ≤ g) :
    Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/2) * (Rmax g false n / D g false n))
      atTop (𝓝 (K g / (q g (g/2) / g))) := by
  have h := reversal_limit hg
  have he : (↑(g+1 : ℕ) : ℝ)/2 - 1 = ((g:ℝ)-1)/2 := by push_cast; ring
  have h' := Diameter.ratio_limit (evenOnly := false) (order := fun n : ℕ => n)
    hg (by simp) tendsto_id (by simp) (g+1) (L := K g) (by simpa only [he] using h)
  rw [show (↑(g+1 : ℕ) - (g:ℝ))/2 = (1:ℝ)/2 by push_cast; ring] at h'
  exact h'
theorem triangles :
    Tendsto (fun n : ℕ => (n:ℝ) * Rmax 3 false n) atTop (𝓝 (K 3)) := by
  have h := reversal_limit (by decide : 3 ≤ 3)
  norm_num at h
  exact h
theorem triangle_free :
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/2) * Rmax 4 false n) atTop (𝓝 (K 4)) := by
  have h := reversal_limit (by decide : 3 ≤ 4)
  norm_num at h
  exact h
end
end Coupon.Impact.Balance
namespace Coupon.Numeric
open Real Set Impact.Balance MaxProfile
noncomputable section
def poly (x : ℝ) : ℝ := 1 + (-x) + (-x)^2/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1)) + (-x)^3/6 + (-x)^4/24 +
    (-x)^5/120 + (-x)^6/720
theorem exp_box {x a b lo hi : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 32)
    (ha : 0 ≤ a) (h1 : a ≤ poly (x/32) - (x/32)^7 * (8/(5040*7)))
    (h2 : poly (x/32) + (x/32)^7 * (8/(5040*7)) ≤ b)
    (h3 : lo ≤ a^32) (h4 : b^32 ≤ hi) :
    lo ≤ exp (-x) ∧ exp (-x) ≤ hi := by
  let y := x/32
  have yy : |(-y)| = y := by rw [abs_neg,abs_of_nonneg (by unfold y; linarith)]
  have hp := Real.exp_bound (x := -y) (by rw [yy]; unfold y; linarith) (n:=7) (by decide)
  rw [yy] at hp
  have hsum : ∑ m ∈ Finset.range 7, (-y)^m / (m.factorial : ℝ) = poly y := by
    norm_num [Finset.sum_range_succ,Nat.factorial,poly]
  rw [hsum] at hp
  have hr : |exp (-y) - poly y| ≤ y^7 * (8/(5040*7)) := by
    norm_num [Nat.factorial] at hp ⊢
    exact hp
  change a ≤ poly y - y^7 * (8/(5040*7)) at h1
  change poly y + y^7 * (8/(5040*7)) ≤ b at h2
  have ea : a ≤ exp (-y) := h1.trans (by linarith only [(abs_le.mp hr).1])
  have eb : exp (-y) ≤ b := le_trans (by linarith only [(abs_le.mp hr).2]) h2
  have p : exp (-x) = exp (-y)^32 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    unfold y
    push_cast
    ring
  rw [p]
  exact ⟨h3.trans (pow_le_pow_left₀ ha ea _),
    (pow_le_pow_left₀ (exp_pos _).le eb _).trans h4⟩
theorem exp_left : 0.52960517 ≤ exp (-(0.79726^2)) ∧ exp (-(0.79726^2)) ≤ 0.52960518 := by
  apply exp_box (a:=0.9803327397) (b:=0.9803327398) <;> norm_num [poly]
theorem exp_right : 0.04110824 ≤ exp (-(1.78649^2)) ∧ exp (-(1.78649^2)) ≤ 0.04110825 := by
  apply exp_box (a:=0.9050764816) (b:=0.9050764817) <;> norm_num [poly]
theorem exp_even : 0.000628433 ≤ exp (-7.37228) ∧ exp (-7.37228) ≤ 0.000628435 := by
  apply exp_box (a:=0.79422875) (b:=0.79422878) <;> norm_num [poly]
theorem tangent {q : ℝ} (hq : 0 < q) (p : ℝ) :
    p ≤ q * exp ((p-q)/q) := by
  rw [mul_comm, ← div_le_iff₀ hq]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [sub_div,div_self hq.ne',sub_add_cancel]
theorem upper {x z p q v : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hq : 0 < q) (hp : 0 ≤ p)
    (hv : (p-q)/q = v*(z-x)) (hs : (3/x + v - 2*x)^2 / 4 ≤ 0.00000001) :
    w 3 z * p ≤ w 3 x * q * 1.00000002 := by
  have he : 3*((z-x)/x) - z^2 + (p-q)/q ≤ -(x^2) + 0.00000001 := by
    rw [hv, show 3*((z-x)/x) = 3/x*(z-x) by ring]
    linear_combination hs + sq_nonneg (z-x-(3/x+v-2*x)/2)
  have hsmall : exp 0.00000001 ≤ 1.00000002 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  unfold w
  calc
    _ ≤ (x * exp ((z-x)/x))^3 * exp (-(z^2)) * (q * exp ((p-q)/q)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hz (tangent hx z) _) (exp_pos _).le) (tangent hq p) hp (by positivity)
    _ = x^3 * q * exp (3*((z-x)/x) - z^2 + (p-q)/q) := by
      rw [Real.exp_add, sub_eq_add_neg _ (z^2), Real.exp_add,
        show exp (3*((z-x)/x)) = exp ((z-x)/x)^3 by
          simpa using (Real.exp_natCast_mul 3 ((z-x)/x))]
      ring
    _ ≤ x^3 * q * exp (-(x^2) + 0.00000001) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = x^3 * exp (-(x^2)) * q * exp 0.00000001 := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
theorem left_upper {t : ℝ} (ht : 0.79726 < t)
    (hs : (3/0.79726 - 1/(t-0.79726) - 2*0.79726)^2/4 ≤ 0.00000001) :
    A 3 t ≤ 0.79726^3 * 0.52960518 * (t-0.79726) * 1.00000002 := by
  obtain ⟨z,hz,h⟩ := (A_max (g:=3) (by decide) t).1
  have hzt := (left_interval (by decide) (by linarith) hz h).2
  rw [← h]
  refine (upper (x:=0.79726) (q:=t-0.79726) (v:=-(1/(t-0.79726))) (by norm_num)
    hz (by linarith) (by linarith) (by ring) (by simpa only [sub_eq_add_neg] using hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exp_left.2 (by norm_num)) (by linarith)) (by norm_num)
theorem right_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1.78649)
    (hs : (3/1.78649 + 1/(1.78649-t) - 2*1.78649)^2/4 ≤ 0.00000001) :
    B 3 t ≤ 1.78649^3 * 0.04110825 * (1.78649-t) * 1.00000002 := by
  obtain ⟨z,hz,h⟩ := (B_max (g:=3) (by decide) t).1
  have hzt := right_interval (by decide) ht hz h
  rw [← h]
  refine (upper (x:=1.78649) (q:=1.78649-t) (v:=1/(1.78649-t)) (by norm_num)
    hz (by linarith) (by linarith) (by ring) hs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exp_right.2 (by norm_num)) (by linarith)) (by norm_num)
theorem left_lower {t : ℝ} (ht : 0.79726 ≤ t) :
    0.79726^3 * 0.52960517 * (t-0.79726) ≤ A 3 t :=
  le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exp_left.1 (by norm_num)) (sub_nonneg.mpr ht))
    (le_A (z:=0.79726) (by decide) _ (by norm_num))
theorem right_lower {t : ℝ} (ht : t ≤ 1.78649) :
    1.78649^3 * 0.04110824 * (1.78649-t) ≤ B 3 t :=
  le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exp_right.1 (by norm_num)) (sub_nonneg.mpr ht))
    (le_B (z:=1.78649) (by decide) _ (by norm_num))
theorem t_three : 1.258425 < tStar 3 ∧ tStar 3 < 1.258435 := by
  constructor
  · apply (bisection (by decide) (by norm_num)).1.mp
    exact lt_of_le_of_lt (left_upper (by norm_num) (by norm_num))
      (lt_of_lt_of_le (by norm_num) (right_lower (by norm_num)))
  · apply (bisection (by decide) (by norm_num)).2.mp
    exact lt_of_le_of_lt (right_upper (by norm_num) (by norm_num) (by norm_num))
      (lt_of_lt_of_le (by norm_num) (left_lower (by norm_num)))
theorem K_three : 0.030935 < K 3 ∧ K 3 < 0.030945 := by
  unfold K
  have h : 0.79726 < tStar 3 := lt_trans (by norm_num) t_three.1
  have h' := A_increasing (g:=3) (by decide) (mem_Ici.mpr (by linarith))
    (mem_Ici.mpr (by norm_num)) t_three.2
  constructor
  · exact (lt_div_iff₀ (by positivity)).mpr (lt_of_lt_of_le (by norm_num)
      ((left_lower (t:=1.258425) (by norm_num)).trans
        ((A_increasing (g:=3) (by decide) (mem_Ici.mpr (by norm_num))
          (mem_Ici.mpr (by linarith)) t_three.1).le)))
  · exact (div_lt_iff₀ (by positivity)).mpr ((h'.trans_le
      (left_upper (by norm_num) (by norm_num))).trans (by norm_num))
theorem u_four : 7.37228 < u 4 ∧ u 4 < 7.37229 := by
  have a : 11.48912 < Real.sqrt 132 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 132 < 11.48916 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num [u,s]
  constructor <;> linarith
theorem L_four : 0.0078115 < L 4 ∧ L 4 < 0.0078125 := by
  have hl : 0.000628433 * 0.99999 ≤ exp (-(u 4)) := by
    have hp : 0.99999 ≤ exp (-0.00001) :=
      le_trans (by norm_num) (Real.add_one_le_exp _)
    apply le_trans (mul_le_mul exp_even.1 hp (by norm_num) (exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [u_four.2])
  have hu : exp (-(u 4)) ≤ 0.000628435 :=
    (Real.exp_le_exp.mpr (neg_le_neg u_four.1.le)).trans exp_even.2
  have fmt : L 4 = u 4 ^ 2 * exp (-(u 4)) * (u 4 / 6 - 1) := by
    rw [L,MaxProfile.profile,MaxProfile.q, show ((4:ℕ):ℝ)/2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show s 4 = 6 by norm_num [s]]
  rw [fmt]
  have hd : 0 ≤ u 4 / 6 - 1 := by linarith [u_four.1]
  have hp : 0 ≤ u 4 := (u_pos 4).le
  have lo : 7.37228^2 * (0.000628433 * 0.99999) * (7.37228/6-1) ≤
      u 4 ^ 2 * exp (-(u 4)) * (u 4 / 6 - 1) :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) u_four.1.le _) hl
      (by norm_num) (sq_nonneg _)) (by linarith [u_four.1]) (by norm_num) (by positivity)
  have hi : u 4 ^ 2 * exp (-(u 4)) * (u 4 / 6 - 1) ≤
      7.37229^2 * 0.000628435 * (7.37229/6-1) :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ hp u_four.2.le _) hu
      (exp_pos _).le (by norm_num)) (by linarith [u_four.2]) hd (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) lo,lt_of_le_of_lt hi (by norm_num)⟩
theorem rounded_example :
    let k := ⌊tStar 3 / 4 * Real.sqrt 120 + 1/2⌋₊
    k = 3 ∧ (120 - k*3)/4 - 1 = 26 ∧ 4 + (120 - k*3)%4 = 7 := by
  have lo : 10 < Real.sqrt 120 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : Real.sqrt 120 < 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h : ⌊tStar 3 / 4 * Real.sqrt 120 + 1/2⌋₊ = 3 := by
    apply (Nat.floor_eq_iff' (by decide)).mpr
    have a := mul_lt_mul_of_pos_left lo (balanced (g:=3) (by decide)).1
    have b := mul_lt_mul_of_pos_right t_three.2 (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<120))
    constructor <;> push_cast <;> linarith [t_three.1]
  simp only [h]
  decide
theorem example_lengths :
    let k := ⌊tStar 3 / 4 * Real.sqrt 120 + 1/2⌋₊
    let n := 120 - k*3
    (List.replicate k 3 ++ ((4 + n%4) :: List.replicate (n/4-1) 4)).Perm
      (List.replicate 3 3 ++ List.replicate 26 4 ++ [7]) := by
  dsimp only
  rw [rounded_example.1, List.append_assoc]
  have h : (List.replicate 26 4 ++ [7]).Perm (7 :: List.replicate 26 4) :=
    List.perm_append_comm
  exact List.Perm.append_left _ h.symm
end
end Coupon.Numeric
namespace Coupon.Decision
open Diameter ProbabilityBridge
noncomputable section
variable {g h : List ℕ} {n m : ℕ} {evenOnly : Bool}
theorem P_range (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    0 ≤ P g h ∧ P g h ≤ 1 := by
  have pg : 0 < g.sum := by omega
  have ph : 0 < h.sum := by omega
  constructor
  · have h0 : probability g 0 - probability h 0 ≤ P g h := (P_greatest hg hh hn).2 ⟨0,rfl⟩
    simpa only [zero_draw pg, zero_draw ph, sub_zero] using h0
  obtain ⟨d,hd⟩ := P_attained hg hh hn
  rw [hd]
  exact (sub_le_self _ (Ends.probability_unit h d ph).1).trans (Ends.probability_unit g d pg).2
theorem P_self (g : List ℕ) : P g g = 0 := by
  have h : IsGreatest {x : ℝ | ∃ d, x = probability g d - probability g d} 0 := by
    refine ⟨⟨0,(sub_self _).symm⟩,?_⟩
    rintro x ⟨d,rfl⟩
    exact (sub_self _).le
  exact h.csSup_eq
theorem R_self (g : List ℕ) : R g g = 0 := by rw [R, P_self, min_self]
theorem R_swap (g h : List ℕ) : R h g = R g h := min_comm _ _
theorem R_range (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    0 ≤ R g h ∧ R g h ≤ 1 := by
  exact ⟨le_min (P_range hg hh hn).1 (P_range hh hg hn).1,
    (min_le_left _ _).trans (P_range hg hh hn).2⟩
theorem P_pos (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    0 < P g h ↔ ∃ d, probability h d < probability g d := by
  constructor
  · intro hP
    obtain ⟨d,e⟩ := P_attained hg hh hn
    rw [e] at hP
    exact ⟨d,sub_pos.mp hP⟩
  rintro ⟨d,hd⟩
  exact (sub_pos.mpr hd).trans_le ((P_greatest hg hh hn).2 ⟨d,rfl⟩)
theorem bound_zero {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 :=
  ⟨fun h => le_antisymm h hx, Eq.le⟩
theorem P_zero (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    P g h = 0 ↔ ∀ d, probability g d ≤ probability h d := by
  rw [← bound_zero (P_range hg hh hn).1, ← not_lt, P_pos hg hh hn]
  simp
def reverses (g h : List ℕ) : Prop :=
  ∃ d e : ℕ, d < e ∧
    ((probability g d < probability h d ∧ probability h e < probability g e) ∨
     (probability h d < probability g d ∧ probability g e < probability h e))
theorem strict_reversal (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    0 < R g h ↔ reverses g h := by
  rw [R, lt_min_iff, P_pos hg hh hn, P_pos hh hg hn]
  constructor
  · rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
    rcases lt_trichotomy d e with h | rfl | h
    · exact ⟨d,e,h,Or.inr ⟨hd,he⟩⟩
    · exact False.elim (hd.not_ge he.le)
    · exact ⟨e,d,h,Or.inl ⟨he,hd⟩⟩
  rintro ⟨d,e,_,⟨hd,he⟩|⟨hd,he⟩⟩
  · exact ⟨⟨e,he⟩,⟨d,hd⟩⟩
  · exact ⟨⟨d,hd⟩,⟨e,he⟩⟩
theorem R_zero (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    R g h = 0 ↔ (∀ d, probability g d ≤ probability h d) ∨
      (∀ d, probability h d ≤ probability g d) := by
  rw [← bound_zero (R_range hg hh hn).1, R, min_le_iff,
    bound_zero (P_range hg hh hn).1, bound_zero (P_range hh hg hn).1,
    P_zero hg hh hn, P_zero hh hg hn]
def loss (g h : List ℕ) (d : ℕ) : ℝ :=
  max (probability g d) (probability h d) - probability g d
theorem loss_eq (g h : List ℕ) (d : ℕ) :
    loss g h d = max 0 (probability h d - probability g d) := by
  rw [loss, ← max_sub_sub_right, sub_self]
theorem worst_loss (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    IsGreatest (Set.range (loss h g)) (P g h) := by
  have p := (P_range hg hh hn).1
  obtain ⟨d,e⟩ := P_attained hg hh hn
  refine ⟨⟨d,?_⟩,?_⟩
  · rw [loss_eq, ← e, max_eq_right p]
  rintro _ ⟨k,rfl⟩
  rw [loss_eq]
  exact max_le p ((P_greatest hg hh hn).2 ⟨k,rfl⟩)
theorem minimax (hg : g.sum = n) (hh : h.sum = n) (hn : 0 < n) :
    IsLeast {x : ℝ | ∃ b : Bool,
      IsGreatest (Set.range (if b then loss g h else loss h g)) x} (R g h) := by
  have gh := worst_loss hg hh hn
  have hg' := worst_loss hh hg hn
  rw [R]
  constructor
  · rcases le_total (P g h) (P h g) with u | u
    · rw [min_eq_left u]
      exact ⟨false,gh⟩
    rw [min_eq_right u]
    exact ⟨true,hg'⟩
  rintro x ⟨b,hb⟩
  cases b with
  | false => exact (min_le_left _ _).trans (hb.2 gh.1)
  | true => exact (min_le_right _ _).trans (hb.2 hg'.1)
theorem class_range (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    0 ≤ Rmax m evenOnly n ∧ Rmax m evenOnly n ≤ D m evenOnly n ∧ D m evenOnly n ≤ 1 := by
  have p := hm.trans_le hn
  obtain ⟨g,h,hg,hh,eq⟩ := Rmax_attained hm hn he
  obtain ⟨d,hd⟩ := P_attained hg.1 hh.1 p
  rw [eq]
  refine ⟨(R_range hg.1 hh.1 p).1, (min_le_left _ _).trans
    ((D_greatest hm hn he).2 ⟨g,h,d,hg,hh,hd⟩), ?_⟩
  obtain ⟨u,v,t,hu,hv,et⟩ := D_attained hm hn he
  rw [et]
  exact ((P_greatest hu.1 hv.1 p).2 ⟨t,rfl⟩).trans (P_range hu.1 hv.1 p).2
theorem class_reversal (hm : 0 < m) (hn : m ≤ n) (he : evenOnly = true → Even n) :
    0 < Rmax m evenOnly n ↔ ∃ g h, admits m evenOnly n g ∧ admits m evenOnly n h ∧
      reverses g h := by
  have p := hm.trans_le hn
  constructor
  · intro hR
    obtain ⟨g,h,hg,hh,eq⟩ := Rmax_attained hm hn he
    rw [eq] at hR
    exact ⟨g,h,hg,hh,(strict_reversal hg.1 hh.1 p).mp hR⟩
  rintro ⟨g,h,hg,hh,hr⟩
  exact ((strict_reversal hg.1 hh.1 p).mpr hr).trans_le
    ((Rmax_greatest hm hn he).2 ⟨g,h,hg,hh,rfl⟩)
end
end Coupon.Decision
namespace Coupon.Decision
open Filter Real OmissionLimit
open scoped Topology
noncomputable section
def location (x : ℝ) (n : ℕ) : ℝ := (log n - log x) * n / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))
def nearest (x : ℝ) (n : ℕ) : ℕ := ⌊location x n + 1/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coupon.LogSwitch.f._proof_1))⌋₊
theorem nearest_error {x : ℝ} {n : ℕ} (h : 0 ≤ location x n) :
    |(nearest x n:ℝ) - location x n| ≤ 1 / 2 := by
  rw [nearest, abs_le]
  have e := Nat.floor_le (show 0 ≤ location x n + 1/2 by linarith)
  have u := Nat.lt_floor_add_one (location x n + 1/2)
  constructor <;> linarith
theorem nearest_min (x : ℝ) (n d : ℕ) :
    |(nearest x n:ℝ) - location x n| ≤ |(d:ℝ) - location x n| := by
  by_cases h : 0 ≤ location x n
  · have hi := nearest_error h
    rcases lt_trichotomy d (nearest x n) with l|rfl|r
    · have hd : (d:ℝ) + 1 ≤ nearest x n := by exact_mod_cast l
      linarith only [hi, (abs_le.mp hi).2, hd, neg_le_abs ((d:ℝ)-location x n)]
    · exact le_rfl
    have hd : (nearest x n:ℝ) + 1 ≤ d := by exact_mod_cast r
    linarith only [hi, (abs_le.mp hi).1, hd, le_abs_self ((d:ℝ)-location x n)]
  have hz : nearest x n = 0 := Nat.floor_eq_zero.mpr (by linarith)
  rw [hz, Nat.cast_zero, abs_of_nonneg (by linarith : 0 ≤ 0 - location x n)]
  exact (sub_le_sub (Nat.cast_nonneg d) le_rfl).trans (le_abs_self _)
theorem nearest_center_error (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, |center n (nearest x n) - (-log x)| ≤ 1/(n:ℝ) := by
  have tl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, tl.eventually (eventually_ge_atTop (log x))]
    with n hn hx
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have he := nearest_error (show 0 ≤ location x n by
    have h := sub_nonneg.mpr hx
    unfold location
    positivity)
  rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul,
    show (center n (nearest x n) - -log x) * n =
      2 * ((nearest x n:ℝ) - location x n) by
        rw [center, location, sub_mul, sub_mul, div_mul_cancel₀ _ p.ne']
        ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [he]
theorem nearest_center (x : ℝ) :
    Tendsto (fun n => center n (nearest x n)) atTop (𝓝 (-log x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [nearest_center_error x, small.eventually_lt_const hε] with n h he
  rw [Real.dist_eq]
  exact h.trans_lt he
theorem nearest_parameter (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => exp (-center n (nearest x n))) atTop (𝓝 x) := by
  simpa only [neg_neg, exp_log hx] using (nearest_center x).neg.rexp
end
end Coupon.Decision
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
namespace Coupon.EvenGap
open Diameter MaxProfile Filter
open scoped Topology
noncomputable section
variable {r : ℕ} {m : ℕ → ℕ}
theorem ratio_constant_pos (hr : 4 ≤ r) :
    0 < L r / (q r ((r:ℝ)/2) / r) :=
  div_pos (L_pos r) (diameter_constant_pos (by omega))
theorem even_ratio_limit (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => (m i:ℝ) * (Rmax r true (m i) / D r true (m i)))
      atTop (𝓝 (L r / (q r ((r:ℝ)/2) / r))) := by
  have h := ratio_limit (evenOnly:=true) (by omega : 3 ≤ r) (fun _ => he)
    hm (hen.mono fun _ hi _ => hi) (r+2) (L:=L r) (by
      rw [show ((↑(r+2):ℝ)/2-1) = (r:ℝ)/2 by push_cast; ring]
      exact reversal_limit hr he hm hen)
  simpa only [show ((↑(r+2):ℝ)-r)/2 = 1 by push_cast; ring, Real.rpow_one] using h
theorem even_ratio_equivalent (hr : 4 ≤ r) (he : Even r) (hm : Tendsto m atTop atTop)
    (hen : ∀ᶠ i in atTop, Even (m i)) :
    Tendsto (fun i => (Rmax r true (m i) / D r true (m i)) /
      ((L r / (q r ((r:ℝ)/2) / r)) / m i)) atTop (𝓝 1) := by
  have h := (even_ratio_limit hr he hm hen).div_const (L r / (q r ((r:ℝ)/2) / r))
  rw [div_self (ratio_constant_pos hr).ne'] at h
  apply h.congr'
  filter_upwards with i
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem bipartite_reversal :
    Tendsto (fun k : ℕ => ((↑(2*k):ℝ)^2) * Rmax 4 true (2*k)) atTop (𝓝 (L 4)) := by
  have h := reversal_limit (r:=4) (m:=fun k => 2*k) (by decide) (by decide)
    (tendsto_atTop_mono (fun k => (show k ≤ 2*k by omega)) tendsto_id)
    (Eventually.of_forall fun k => ⟨k,by omega⟩)
  simpa only [scale,show (↑(4:ℕ):ℝ)/2 = 2 by norm_num,Real.rpow_two] using h
theorem bipartite_ratio :
    Tendsto (fun k : ℕ => (↑(2*k):ℝ) * (Rmax 4 true (2*k) / D 4 true (2*k)))
      atTop (𝓝 (L 4 / (q 4 2 / 4))) := by
  have h := even_ratio_limit (r:=4) (m:=fun k => 2*k) (by decide) (by decide)
    (tendsto_atTop_mono (fun k => (show k ≤ 2*k by omega)) tendsto_id)
    (Eventually.of_forall fun k => ⟨k,by omega⟩)
  rw [show (↑(4:ℕ):ℝ)/2 = 2 by norm_num, Nat.cast_ofNat] at h
  exact h
end
end Coupon.EvenGap
