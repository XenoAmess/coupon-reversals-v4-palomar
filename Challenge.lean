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
noncomputable section
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {x y t z : ℝ}
def w (g : ℕ) (z : ℝ) : ℝ := z ^ g * exp (-(z ^ 2))
def A (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (t - z)) '' Ici 0)
def B (g : ℕ) (t : ℝ) : ℝ := sSup ((fun z => w g z * (z - t)) '' Ici 0)
def W (g : ℕ) : ℝ := sSup (w g '' Ici 0)
theorem w_zero (hg : 0 < g) : w g 0 = 0 := by sorry
theorem w_pos (g : ℕ) (hz : 0 < z) : 0 < w g z := by sorry
theorem w_nonneg (g : ℕ) (hz : 0 ≤ z) : 0 ≤ w g z := by sorry
theorem w_continuous (g : ℕ) : Continuous (w g) := by sorry
theorem w_next (g : ℕ) (z : ℝ) : w (g+1) z = w g z * z := by sorry
theorem w_decay (g : ℕ) : Tendsto (w g) atTop (𝓝 0) := by sorry
theorem decay_max {f : ℝ → ℝ} (hc : Continuous f) (hd : Tendsto f atTop (𝓝 0)) (h0 : 0 ≤ f 0) : IsGreatest (f '' Ici 0) (sSup (f '' Ici 0)) := by sorry
theorem W_max (g : ℕ) : IsGreatest (w g '' Ici 0) (W g) := by sorry
theorem le_W (g : ℕ) (hz : 0 ≤ z) : w g z ≤ W g := by sorry
theorem W_pos (g : ℕ) : 0 < W g := by sorry
theorem A_max (hg : 0 < g) (t : ℝ) : IsGreatest ((fun z => w g z * (t-z)) '' Ici 0) (A g t) := by sorry
theorem B_max (hg : 0 < g) (t : ℝ) : IsGreatest ((fun z => w g z * (z-t)) '' Ici 0) (B g t) := by sorry
theorem le_A (hg : 0 < g) (t : ℝ) (hz : 0 ≤ z) : w g z * (t-z) ≤ A g t := by sorry
theorem le_B (hg : 0 < g) (t : ℝ) (hz : 0 ≤ z) : w g z * (z-t) ≤ B g t := by sorry
theorem A_zero (hg : 0 < g) : A g 0 = 0 := by sorry
theorem A_pos (hg : 0 < g) (ht : 0 < t) : 0 < A g t := by sorry
theorem B_pos (hg : 0 < g) (ht : 0 ≤ t) : 0 < B g t := by sorry
theorem left_interval (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z) (h : w g z * (t-z) = A g t) : z ∈ Ioo 0 t := by sorry
theorem right_interval (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z) (h : w g z * (z-t) = B g t) : t < z := by sorry
theorem A_increasing (hg : 0 < g) : StrictMonoOn (A g) (Ici 0) := by sorry
theorem B_decreasing (hg : 0 < g) : StrictAntiOn (B g) (Ici 0) := by sorry
theorem A_diff (hg : 0 < g) (x y : ℝ) : A g x - A g y ≤ W g * |x-y| := by sorry
theorem B_diff (hg : 0 < g) (x y : ℝ) : B g x - B g y ≤ W g * |x-y| := by sorry
theorem peak_lipschitz {f : ℝ → ℝ} (h : ∀ x y, f x - f y ≤ W g * |x-y|) : LipschitzWith ⟨W g, (W_pos g).le⟩ f := by sorry
theorem A_lipschitz (hg : 0 < g) : LipschitzWith ⟨W g, (W_pos g).le⟩ (A g) := by sorry
theorem B_lipschitz (hg : 0 < g) : LipschitzWith ⟨W g, (W_pos g).le⟩ (B g) := by sorry
theorem A_limit (hg : 0 < g) : Tendsto (A g) atTop atTop := by sorry
theorem B_limit (hg : 0 < g) : Tendsto (B g) atTop (𝓝 0) := by sorry
theorem unique_balance (hg : 0 < g) : ∃! t, 0 < t ∧ A g t = B g t := by sorry
def tStar (g : ℕ) : ℝ := if h : 0 < g then (unique_balance h).exists.choose else 0
def K (g : ℕ) : ℝ := A g (tStar g) / (g+1 : ℝ)
theorem balanced (hg : 0 < g) : 0 < tStar g ∧ A g (tStar g) = B g (tStar g) := by sorry
theorem K_pos (hg : 0 < g) : 0 < K g := by sorry
theorem below_balance (hg : 0 < g) (ht : 0 ≤ t) (h : t < tStar g) : A g t < A g (tStar g) ∧ A g t < B g t := by sorry
theorem above_balance (hg : 0 < g) (h : tStar g < t) : B g t < A g (tStar g) ∧ B g t < A g t := by sorry
theorem min_optimal (hg : 0 < g) (ht : 0 ≤ t) : min (A g t) (B g t) ≤ A g (tStar g) ∧ (min (A g t) (B g t) = A g (tStar g) ↔ t = tStar g) := by sorry
theorem scaled_optimal {a b : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hb : 0 < b) (hcap : b ≤ 1 / (g+1 : ℝ)) : b * min (A g (a/b)) (B g (a/b)) ≤ K g ∧ (b * min (A g (a/b)) (B g (a/b)) = K g ↔ a = tStar g / (g+1 : ℝ) ∧ b = 1 / (g+1 : ℝ)) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {a b z v : ℝ}
def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j:ℝ)/2) * exp (-x)
def profile (g : ℕ) (a b z : ℝ) : ℝ := w g z * (b*z-a)
def peak (g : ℕ) (a b : ℝ) : ℝ := sSup (profile g a b '' Ici 0)
def gap (g : ℕ) (a b : ℝ) : ℝ := min (peak g a b) (peak g (-a) (-b))
theorem q_square (g : ℕ) (hz : 0 ≤ z) : q g (z^2) = w g z := by sorry
theorem q_sqrt (g : ℕ) (hv : 0 ≤ v) : q g v = w g (Real.sqrt v) := by sorry
theorem profile_eq (g : ℕ) (a b z : ℝ) : profile g a b z = b * w (g+1) z - a * w g z := by sorry
theorem profile_sqrt (g : ℕ) (a b : ℝ) (hv : 0 ≤ v) : -a * q g v + b * q (g+1) v = profile g a b (Real.sqrt v) := by sorry
theorem profile_neg (g : ℕ) (a b z : ℝ) : profile g (-a) (-b) z = -profile g a b z := by sorry
theorem profile_continuous (g : ℕ) (a b : ℝ) : Continuous (profile g a b) := by sorry
theorem profile_decay (g : ℕ) (a b : ℝ) : Tendsto (profile g a b) atTop (𝓝 0) := by sorry
theorem peak_max (hg : 0 < g) (a b : ℝ) : IsGreatest (profile g a b '' Ici 0) (peak g a b) := by sorry
theorem le_peak (hg : 0 < g) (a b : ℝ) (hz : 0 ≤ z) : profile g a b z ≤ peak g a b := by sorry
theorem peak_nonneg (hg : 0 < g) (a b : ℝ) : 0 ≤ peak g a b := by sorry
theorem gap_nonneg (hg : 0 < g) (a b : ℝ) : 0 ≤ gap g a b := by sorry
theorem peak_zero (hg : 0 < g) (ha : 0 ≤ a) (hb : b ≤ 0) : peak g a b = 0 := by sorry
theorem gap_zero (hg : 0 < g) (ha : 0 ≤ a) (h : a = 0 ∨ b ≤ 0) : gap g a b = 0 := by sorry
theorem peak_scaled (hg : 0 < g) (a : ℝ) (hb : 0 < b) : peak g a b = b * B g (a/b) := by sorry
theorem peak_scaled_neg (hg : 0 < g) (a : ℝ) (hb : 0 < b) : peak g (-a) (-b) = b * A g (a/b) := by sorry
theorem gap_scaled (hg : 0 < g) (a : ℝ) (hb : 0 < b) : gap g a b = b * min (A g (a/b)) (B g (a/b)) := by sorry
theorem gap_optimal (hg : 0 < g) (ha : 0 ≤ a) (hcap : b ≤ 1 / (g+1 : ℝ)) : gap g a b ≤ K g ∧ (gap g a b = K g ↔ a = tStar g / (g+1 : ℝ) ∧ b = 1 / (g+1 : ℝ)) := by sorry
theorem peak_escape {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (hg : 0 < g) (ha : Tendsto a l atTop) (hb : ∀ᶠ i in l, b i ≤ 1) : Tendsto (fun i => peak g (a i) (b i)) l (𝓝 0) := by sorry
theorem gap_escape {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (hg : 0 < g) (ha : Tendsto a l atTop) (hb : ∀ᶠ i in l, b i ≤ 1) : Tendsto (fun i => gap g (a i) (b i)) l (𝓝 0) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {ι : Type*} {l : Filter ι} {a b t : ι → ℝ}
theorem ratio_limit (hg : 0 < g) (ht : ∀ᶠ i in l, 0 ≤ t i) (h : Tendsto (fun i => min (A g (t i)) (B g (t i))) l (𝓝 (A g (tStar g)))) : Tendsto t l (𝓝 (tStar g)) := by sorry
theorem gap_near (hg : 0 < g) (ha : ∀ᶠ i in l, 0 ≤ a i) (hb : ∀ᶠ i in l, b i ≤ 1 / (g+1 : ℝ)) (h : Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g))) : Tendsto a l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto b l (𝓝 (1 / (g+1 : ℝ))) := by sorry
theorem gap_target (hg : 0 < g) (ha : Tendsto a l (𝓝 (tStar g / (g+1 : ℝ)))) (hb : Tendsto b l (𝓝 (1 / (g+1 : ℝ)))) : Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g)) := by sorry
theorem gap_tendsto_iff (hg : 0 < g) (ha : ∀ᶠ i in l, 0 ≤ a i) (hb : ∀ᶠ i in l, b i ≤ 1 / (g+1 : ℝ)) : Tendsto (fun i => gap g (a i) (b i)) l (𝓝 (K g)) ↔ Tendsto a l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto b l (𝓝 (1 / (g+1 : ℝ))) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
variable {g : ℕ} {x y t z : ℝ}
def slope (g : ℕ) (t z : ℝ) : ℝ := g / z + 1 / (z-t) - 2*z
theorem w_deriv (hg : 0 < g) (hz : 0 < z) : HasDerivAt (w g) (w g z * (g / z - 2*z)) z := by sorry
theorem left_deriv (hg : 0 < g) (hz : z ∈ Ioo 0 t) : HasDerivAt (fun x => w g x * (t-x)) (w g z * (t-z) * slope g t z) z := by sorry
theorem right_deriv (hg : 0 < g) (ht : 0 ≤ t) (hz : t < z) : HasDerivAt (fun x => w g x * (x-t)) (w g z * (z-t) * slope g t z) z := by sorry
theorem left_stationary (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z) (e : w g z * (t-z) = A g t) : z ∈ Ioo 0 t ∧ slope g t z = 0 := by sorry
theorem right_stationary (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z) (e : w g z * (z-t) = B g t) : t < z ∧ slope g t z = 0 := by sorry
theorem slope_lt (g : ℕ) (hx : 0 < x) (hxy : x < y) (h : y < t ∨ t < x) : slope g t y < slope g t x := by sorry
theorem slope_left (g : ℕ) (t : ℝ) : StrictAntiOn (slope g t) (Ioo 0 t) := by sorry
theorem slope_right (g : ℕ) (ht : 0 ≤ t) : StrictAntiOn (slope g t) (Ioi t) := by sorry
theorem unique_left_root (hg : 0 < g) (ht : 0 < t) : ∃! z, z ∈ Ioo 0 t ∧ slope g t z = 0 := by sorry
theorem unique_right_root (hg : 0 < g) (ht : 0 ≤ t) : ∃! z, t < z ∧ slope g t z = 0 := by sorry
theorem left_optimum_iff (hg : 0 < g) (ht : 0 < t) (hz : 0 ≤ z) : w g z * (t-z) = A g t ↔ z ∈ Ioo 0 t ∧ slope g t z = 0 := by sorry
theorem right_optimum_iff (hg : 0 < g) (ht : 0 ≤ t) (hz : 0 ≤ z) : w g z * (z-t) = B g t ↔ t < z ∧ slope g t z = 0 := by sorry
theorem root_signs {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f s) (hz : z ∈ s) (hr : f z = 0) (hx : x ∈ s) : (0 < f x ↔ x < z) ∧ (f x < 0 ↔ z < x) := by sorry
theorem bisection (hg : 0 < g) (ht : 0 ≤ t) : (A g t < B g t ↔ t < tStar g) ∧ (B g t < A g t ↔ tStar g < t) := by sorry
end Coupon.Impact.Balance
namespace Coupon.Impact.Balance
open Real Set Filter
open scoped Topology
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
theorem sample_nonneg (s : Sample g a b δ P Q Z V) : 0 ≤ min P Q := by sorry
theorem clipped (s : Sample g a b δ P Q Z V) (ht : 0 ≤ t) (hta : t ≤ a) (d : D) : V d ≤ profile g t b (Z d) + (t+1)*δ := by sorry
theorem sample_approx (s : Sample g a b δ P Q Z V) (d : D) :
    |V d - profile g a b (Z d)| ≤ (a+1)*δ := by sorry
theorem peak_mono (hg : 0 < g) (a : ℝ) {B : ℝ} (h : b ≤ B) : peak g a b ≤ peak g a B := by sorry
theorem clipped_peak (hg : 0 < g) (s : Sample g a b δ P Q Z V) (ht : 0 ≤ t) (hta : t ≤ a) : P ≤ peak g t 1 + (t+1)*δ := by sorry
theorem sample_gap_le (hg : 0 < g) (s : Sample g a b δ P Q Z V) : min P Q ≤ gap g a b + (a+1)*δ := by sorry
theorem cutoff (hg : 0 < g) : ∃ t, 0 < t ∧ peak g t 1 < K g := by sorry
theorem sample_upper (hg : 0 < g) (s : Sample g a b δ P Q Z V) (ht : 0 ≤ t) (hcut : peak g t 1 ≤ K g) : min P Q ≤ K g + (t+1)*δ := by sorry
theorem sample_fixed (s : Sample g a b δ P Q Z V) (x y : ℝ) (d : D) :
    |V d - profile g x y (Z d)| ≤
      (a+1)*δ + (|b-y| * W (g+1) + |a-x| * W g) := by sorry
variable {ι : Type*} {l : Filter ι} {z v : ι → D → ℝ} {p m e x y : ι → ℝ}
theorem discrete_peak_limit (hg : 0 < g) (a b : ℝ) (he : Tendsto e l (𝓝 0)) (hZ : ∀ᶠ i in l, ∀ d, 0 ≤ z i d) (happrox : ∀ᶠ i in l, ∀ d, |v i d - profile g a b (z i d)| ≤ e i) (hP : ∀ᶠ i in l, IsGreatest (range (v i)) (p i)) (h0 : ∀ᶠ i in l, 0 ≤ p i) (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) : Tendsto p l (𝓝 (peak g a b)) := by sorry
theorem sample_finite (hg : 0 < g) (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i)) (he : Tendsto e l (𝓝 0)) (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) : Tendsto p l (𝓝 (peak g a b)) ∧ Tendsto m l (𝓝 (peak g (-a) (-b))) := by sorry
theorem sample_escape (hg : 0 < g) (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i)) (he : Tendsto e l (𝓝 0)) (hx : Tendsto x l atTop) : Tendsto p l (𝓝 0) ∧ Tendsto (fun i => min (p i) (m i)) l (𝓝 0) := by sorry
theorem sample_near (hg : 0 < g) (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i)) (he : Tendsto e l (𝓝 0)) (hr : Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g))) : Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by sorry
theorem sample_tendsto_iff (hg : 0 < g) (s : ∀ᶠ i in l, Sample g (x i) (y i) (e i) (p i) (m i) (z i) (v i)) (he : Tendsto e l (𝓝 0)) (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) : Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g)) ↔ Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by sorry
theorem choose_error {n : ι → ℕ} (hn : Tendsto n l atTop) {F : ι → ℝ → Prop} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, F i ε) : ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, F i (e i) := by sorry
theorem sample_iff_of_uniform (hg : 0 < g) {n : ι → ℕ} (hn : Tendsto n l atTop) (s : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, Sample g (x i) (y i) δ (p i) (m i) (z i) (v i)) (hd : ∀ r : ℝ, 0 < r → ∃ d : ι → D, Tendsto (fun i => z i (d i)) l (𝓝 r)) : Tendsto (fun i => min (p i) (m i)) l (𝓝 (K g)) ↔ Tendsto x l (𝓝 (tStar g / (g+1 : ℝ))) ∧ Tendsto y l (𝓝 (1 / (g+1 : ℝ))) := by sorry
end Coupon.Impact.Balance
open Filter Set Topology
namespace Coupon.MaxProfile
noncomputable def q (j : ℕ) (x : ℝ) : ℝ := x ^ ((j : ℝ) / 2) * Real.exp (-x)
noncomputable def s (r : ℕ) : ℝ := (r : ℝ) + 2
noncomputable def u (r : ℕ) : ℝ := (3 * s r + Real.sqrt (s r * (s r + 16))) / 4
noncomputable def profile (r : ℕ) (x : ℝ) : ℝ := q r x * (x / s r - 1)
noncomputable def L (r : ℕ) : ℝ := profile r (u r)
variable {j r : ℕ} {x : ℝ}
theorem q_nonneg (j : ℕ) (hx : 0 ≤ x) : 0 ≤ q j x := by sorry
theorem q_pos (j : ℕ) (hx : 0 < x) : 0 < q j x := by sorry
theorem q_zero (hj : 0 < j) : q j 0 = 0 := by sorry
theorem q_add_two (j : ℕ) (hx : 0 ≤ x) : q (j + 2) x = q j x * x := by sorry
theorem continuous_q (j : ℕ) : Continuous (q j) := by sorry
theorem q_tendsto_zero (hj : 0 < j) : Tendsto (q j) (𝓝 0) (𝓝 0) := by sorry
theorem q_tendsto_atTop (j : ℕ) : Tendsto (q j) atTop (𝓝 0) := by sorry
theorem hasDerivAt_q (j : ℕ) (hx : 0 < x) : HasDerivAt (q j) (q j x / x * ((j : ℝ) / 2 - x)) x := by sorry
theorem q_strictMonoOn (j : ℕ) : StrictMonoOn (q j) (Icc 0 ((j : ℝ) / 2)) := by sorry
theorem q_strictAntiOn (j : ℕ) : StrictAntiOn (q j) (Ici ((j : ℝ) / 2)) := by sorry
theorem q_lt_max (j : ℕ) (hx : 0 ≤ x) (hne : x ≠ (j : ℝ) / 2) : q j x < q j ((j : ℝ) / 2) := by sorry
theorem q_max (j : ℕ) (hx : 0 ≤ x) : q j x ≤ q j ((j : ℝ) / 2) := by sorry
theorem q_eq_max_iff (j : ℕ) (hx : 0 ≤ x) : q j x = q j ((j : ℝ) / 2) ↔ x = (j : ℝ) / 2 := by sorry
theorem s_pos (r : ℕ) : 0 < s r := by sorry
theorem s_lt_u (r : ℕ) : s r < u r := by sorry
theorem u_pos (r : ℕ) : 0 < u r := by sorry
theorem u_root (r : ℕ) : 2 * u r ^ 2 - 3 * s r * u r + (r : ℝ) * s r = 0 := by sorry
theorem u_upper (hr : 0 < r) : 2 * u r < 3 * s r := by sorry
theorem L_pos (r : ℕ) : 0 < L r := by sorry
theorem continuous_profile (r : ℕ) : Continuous (profile r) := by sorry
theorem profile_tendsto_zero (hr : 0 < r) : Tendsto (profile r) (𝓝 0) (𝓝 0) := by sorry
theorem profile_eq (r : ℕ) (hx : 0 ≤ x) : profile r x = q (r + 2) x / s r - q r x := by sorry
theorem profile_tendsto_atTop (r : ℕ) : Tendsto (profile r) atTop (𝓝 0) := by sorry
theorem hasDerivAt_profile (r : ℕ) (hx : 0 < x) : HasDerivAt (profile r) (q r x / (2 * x * s r) * ((u r - x) * (2 * x + 2 * u r - 3 * s r))) x := by sorry
theorem profile_strictMonoOn (r : ℕ) : StrictMonoOn (profile r) (Icc (s r) (u r)) := by sorry
theorem profile_strictAntiOn (r : ℕ) : StrictAntiOn (profile r) (Ici (u r)) := by sorry
theorem profile_nonpos (r : ℕ) (hx : 0 ≤ x) (h : x ≤ s r) : profile r x ≤ 0 := by sorry
theorem profile_lt_max (r : ℕ) (hx : 0 ≤ x) (hne : x ≠ u r) : profile r x < L r := by sorry
theorem profile_max (r : ℕ) (hx : 0 ≤ x) : profile r x ≤ L r := by sorry
theorem profile_eq_max_iff (r : ℕ) (hx : 0 ≤ x) : profile r x = L r ↔ x = u r := by sorry
theorem opposite_larger (hr : 0 < r) : L r < q r ((r : ℝ) / 2) * (1 - (r : ℝ) / (2 * s r)) := by sorry
theorem tie_negative (hr : 0 < r) : q (2 * r) (u r) * (2 * u r / s r - 3) < 0 := by sorry
theorem tie_difference (r : ℕ) : 2 * (q (r + (r + 2)) (u r) / s r - q (2 * r) (u r)) - q (2 * r) (u r) = q (2 * r) (u r) * (2 * u r / s r - 3) := by sorry
variable {α : Type*} {l : Filter α} {v t : α → ℝ}
theorem tendsto_u (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (h : Tendsto (fun i => profile r (v i)) l (𝓝 (L r))) : Tendsto v l (𝓝 (u r)) := by sorry
theorem envelope_le (r : ℕ) (hx : 0 ≤ x) {a : ℝ} (ha : a ≤ 1 / s r) : a * q (r + 2) x - q r x ≤ profile r x := by sorry
theorem envelope_tendsto_iff (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (ht : ∀ᶠ i in l, t i ≤ 1 / s r) : Tendsto (fun i => t i * q (r + 2) (v i) - q r (v i)) l (𝓝 (L r)) ↔ Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) := by sorry
theorem envelope_localizes (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {p e : α → ℝ} (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - q r (v i) + e i) : Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) := by sorry
theorem exclude_extra (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {p e : α → ℝ} (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - q r (v i) + e i) : ∀ᶠ i in l, t i * q (r + 2) (v i) - 2 * q r (v i) + e i < p i := by sorry
theorem count_localization (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {a : α → ℕ} (ha : ∀ᶠ i in l, 1 ≤ a i) {p e : α → ℝ} (hp : Tendsto p l (𝓝 (L r))) (he : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, p i ≤ t i * q (r + 2) (v i) - (a i : ℝ) * q r (v i) + e i) : Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) ∧ ∀ᶠ i in l, a i = 1 := by sorry
theorem count_tendsto_iff (r : ℕ) (hv : ∀ᶠ i in l, 0 ≤ v i) (ht : ∀ᶠ i in l, t i ≤ 1 / s r) {a : α → ℕ} (ha : ∀ᶠ i in l, 1 ≤ a i) {p : α → ℝ} (he : Tendsto (fun i => p i - (t i * q (r + 2) (v i) - (a i : ℝ) * q r (v i))) l (𝓝 0)) : Tendsto p l (𝓝 (L r)) ↔ Tendsto v l (𝓝 (u r)) ∧ Tendsto t l (𝓝 (1 / s r)) ∧ ∀ᶠ i in l, a i = 1 := by sorry
end Coupon.MaxProfile
