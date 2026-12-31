module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section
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
def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j:ℝ)/2) * exp (-x)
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
def slope (g : ℕ) (t z : ℝ) : ℝ := g / z + 1 / (z-t) - 2*z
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
