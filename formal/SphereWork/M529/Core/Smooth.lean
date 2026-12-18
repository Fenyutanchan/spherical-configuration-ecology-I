import SphereWork.M529.Core.Slice
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# M529：球面点映射的二阶光滑性

`point x v = cos ‖v‖ • x + (sin ‖v‖ / ‖v‖) • v` 在 `v = 0` 附近二阶连续可微。
把 `cos √u` 与 `sin √u / √u` 写成收敛半径至少为一的幂级数 `cosR, sincR`，
则 `point x v = cosR (‖v‖²) • x + sincR (‖v‖²) • v`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- `cos √u` 的系数。 -/
def cosC (k : ℕ) : ℝ := (-1) ^ k / ((2 * k).factorial : ℝ)
/-- `sin √u / √u` 的系数。 -/
def sincC (k : ℕ) : ℝ := (-1) ^ k / ((2 * k + 1).factorial : ℝ)

def cosR : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) cosC
def sincR : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) sincC

theorem coef_bound {m : ℕ} (k : ℕ) : |(-1 : ℝ) ^ k / (m.factorial : ℝ)| ≤ 1 := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  have : (1 : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_le_one (by linarith)]
  exact this

theorem radius_one (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  have h := (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound 1 (r := 1) (fun k => by
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
      Real.norm_eq_abs]
    exact hc k)
  simpa using h

theorem analyticAt_series (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) {u : ℝ} (hu : |u| < 1) :
    AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) u := by
  have hr := radius_one c hc
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by norm_num) hr
  have hb := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall hpos
  apply hb.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hr
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_lt_one.mpr hu

theorem cosR_sq (ρ : ℝ) : cosR (ρ ^ 2) = Real.cos ρ := by
  unfold cosR
  rw [FormalMultilinearSeries.ofScalars_sum_eq, ← (Real.hasSum_cos ρ).tsum_eq]
  congr 1
  funext k
  simp only [cosC, smul_eq_mul]
  rw [← pow_mul]
  ring

theorem sincR_sq {ρ : ℝ} (hρ : ρ ≠ 0) : sincR (ρ ^ 2) = Real.sin ρ / ρ := by
  unfold sincR
  rw [FormalMultilinearSeries.ofScalars_sum_eq, ← ((Real.hasSum_sin ρ).div_const ρ).tsum_eq]
  congr 1
  funext k
  simp only [sincC, smul_eq_mul]
  have e : ρ ^ (2 * k + 1) = (ρ ^ 2) ^ k * ρ := by rw [← pow_mul, pow_succ]
  rw [e]
  field_simp

theorem cosR_zero : cosR 0 = 1 := by
  have h := cosR_sq 0
  rwa [zero_pow two_ne_zero, Real.cos_zero] at h

/-- 球面点映射的幂级数形式。 -/
theorem point_series (x v : E) : point x v = cosR (‖v‖ ^ 2) • x + sincR (‖v‖ ^ 2) • v := by
  by_cases hv : v = 0
  · subst hv
    simp [point_zero, cosR_zero]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [point, cosR_sq, sincR_sq hn]

theorem cosR_contDiffAt {u : ℝ} (hu : |u| < 1) : ContDiffAt ℝ 2 cosR u :=
  (analyticAt_series cosC (fun k => coef_bound k) hu).contDiffAt

theorem sincR_contDiffAt {u : ℝ} (hu : |u| < 1) : ContDiffAt ℝ 2 sincR u :=
  (analyticAt_series sincC (fun k => coef_bound k) hu).contDiffAt

/-- `‖v‖ < 1` 处球面点映射二阶连续可微。 -/
theorem point_contDiffAt (x : E) {v : E} (hv : ‖v‖ < 1) : ContDiffAt ℝ 2 (point x) v := by
  have hfun : point x = fun w => cosR (‖w‖ ^ 2) • x + sincR (‖w‖ ^ 2) • w :=
    funext (point_series x)
  rw [hfun]
  have hn : |‖v‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg v]
  have h1 : ContDiffAt ℝ 2 (fun w : E => ‖w‖ ^ 2) v := (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun w : E => cosR (‖w‖ ^ 2)) v :=
    ContDiffAt.comp (g := cosR) (f := fun w : E => ‖w‖ ^ 2) v (cosR_contDiffAt hn) h1
  have hs : ContDiffAt ℝ 2 (fun w : E => sincR (‖w‖ ^ 2)) v :=
    ContDiffAt.comp (g := sincR) (f := fun w : E => ‖w‖ ^ 2) v (sincR_contDiffAt hn) h1
  exact (hc.smul contDiffAt_const).add (hs.smul contDiffAt_id)

variable {n d : ℕ}

/-- 截面坐标图。 -/
def chartMap (X : Points n) (L : Vec d →ₗ[ℝ] Points n) (x : Vec d) : Points n :=
  onSlice X (L x)

theorem chartMap_apply (X : Points n) (L : Vec d →ₗ[ℝ] Points n) (x : Vec d) (i : Fin n) :
    chartMap X L x i = point (X i) (L x i) := onSlice_eq _ _ _

theorem chartMap_zero (X : Points n) (L : Vec d →ₗ[ℝ] Points n) : chartMap X L 0 = X := by
  funext i
  rw [chartMap_apply, map_zero, Pi.zero_apply, point_zero]

/-- 坐标图在各点切向量长度小于一处二阶连续可微。 -/
theorem chartMap_contDiffAt (X : Points n) (L : Vec d →ₗ[ℝ] Points n) {x : Vec d}
    (hx : ∀ i, ‖L x i‖ < 1) : ContDiffAt ℝ 2 (chartMap X L) x := by
  have hfun : chartMap X L = fun y i => point (X i) (L y i) := by
    funext y i; exact chartMap_apply X L y i
  rw [hfun]
  refine contDiffAt_pi.mpr fun i => ?_
  let Li : Vec d →L[ℝ] E := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hL : ContDiffAt ℝ 2 (fun y : Vec d => L y i) x := Li.contDiff.contDiffAt
  exact ContDiffAt.comp (g := point (X i)) (f := fun y : Vec d => L y i) x
    (point_contDiffAt (X i) (hx i)) hL

/-- 坐标图上的点都是单位向量。 -/
theorem chartMap_norm {X : Points n} {L : Vec d →ₗ[ℝ] Points n} (hX : UnitPoints X)
    (hn : ∀ z, normalSlice X (L z)) (x : Vec d) (i : Fin n) : ‖chartMap X L x i‖ = 1 := by
  rw [chartMap_apply]
  exact point_norm (hX i) ((hn x).1 i)

/-- 坐标图在原点的导数为 `L`。 -/
theorem chartMap_hasFDerivAt {X : Points n} (hX : UnitPoints X) (L : Vec d →ₗ[ℝ] Points n) :
    HasFDerivAt (chartMap X L) L.toContinuousLinearMap 0 := by
  have hfun : chartMap X L = fun y i => point (X i) (L y i) := by
    funext y i; exact chartMap_apply X L y i
  rw [hfun]
  refine hasFDerivAt_pi'.mpr fun i => ?_
  let Li : Vec d →L[ℝ] E := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hp : HasFDerivAt (point (X i)) (ContinuousLinearMap.id ℝ E) (Li 0) := by
    rw [map_zero]
    exact (point_deriv (X i) (hX i)).hasFDerivAt
  have h := hp.comp (0 : Vec d) Li.hasFDerivAt
  rw [ContinuousLinearMap.id_comp] at h
  exact h

end Sphere.Work.M529
