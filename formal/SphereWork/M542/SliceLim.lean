import SphereWork.M542.Kernel2

/-!
# M542：近端乘子的大小

数值界下两条近端边微分的对角项不超过 `1`，非对角项不超过 `0.12`，行列式不小于 `0.02`，
故克拉默法则给出的两个乘子都不超过能量两个偏导数绝对值之和的 `50` 倍。
截面能量在编码点的一阶导数沿 `u, v, ψ` 方向为零，且一阶导数连续。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section bounds
variable {a b h e c s : ℝ}

theorem frac_le {x y c : ℝ} (hx : x ^ 2 < 1 / 3) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) : x ^ 2 * R y * c / R x ≤ 0.42 := by
  have rx := R_sq (show x ^ 2 ≤ 1 by linarith)
  have px := R_pos (show x ^ 2 < 1 by linarith)
  have hRx : 0.8 < R x := by nlinarith
  have hRy : R y ≤ 1 := R_le_one y
  have hRy0 : 0 ≤ R y := R_nonneg y
  rw [div_le_iff₀ px]
  have : x ^ 2 * R y * c ≤ 1 / 3 := by
    have h1 : R y * c ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x]
  nlinarith

theorem d23_x_le (hG : Good a b h e c s) : d23 h e c s (1 / 2) (1 / 2) 0 ≤ 1 := by
  have f1 := frac_le (y := e) hG.uh hG.pc.le hG.c_le
  have f2 := frac_le (y := h) hG.ue hG.pc.le hG.c_le
  have hhe : h * e ≤ 1 / 3 := by nlinarith [hG.uh, hG.ue, sq_nonneg (h - e)]
  unfold d23
  nlinarith

theorem d12_y_le (hG : Good a b h e c s) : d12 b h c s (1 / 2) (-(1 / 2)) 0 ≤ 1 := by
  have f1 := frac_le (y := b) hG.uh hG.ps.le hG.s_le
  have f2 := frac_le (y := h) hG.ub hG.ps.le hG.s_le
  have hhb : h * b ≤ 1 / 3 := by nlinarith [hG.uh, hG.ub, sq_nonneg (h - b)]
  unfold d12
  nlinarith

end bounds

section mu
variable {Fx Fy G1x G1y G2x G2y : ℝ}

theorem mu_small (h1x : 0 < G1x) (h1x' : G1x ≤ 1) (h2y : 0 < G2y) (h2y' : G2y ≤ 1)
    (h1y : |G1y| ≤ 0.12) (h2x : |G2x| ≤ 0.12) (hd : 0.02 ≤ G1x * G2y - G2x * G1y) :
    |mu1 Fx Fy G1x G1y G2x G2y| ≤ 50 * (|Fx| + |Fy|) ∧
      |mu2 Fx Fy G1x G1y G2x G2y| ≤ 50 * (|Fx| + |Fy|) := by
  have hdp : 0 < G1x * G2y - G2x * G1y := by linarith
  unfold mu1 mu2
  rw [abs_div, abs_div, abs_of_pos hdp]
  constructor
  · rw [div_le_iff₀ hdp]
    have : |-Fx * G2y + Fy * G2x| ≤ |Fx| + |Fy| := by
      calc |-Fx * G2y + Fy * G2x| ≤ |-Fx * G2y| + |Fy * G2x| := abs_add_le _ _
        _ = |Fx| * G2y + |Fy| * |G2x| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos h2y]
        _ ≤ |Fx| * 1 + |Fy| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left h2y' (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        _ = |Fx| + |Fy| := by ring
    nlinarith [abs_nonneg Fx, abs_nonneg Fy]
  · rw [div_le_iff₀ hdp]
    have : |-Fy * G1x + Fx * G1y| ≤ |Fx| + |Fy| := by
      calc |-Fy * G1x + Fx * G1y| ≤ |-Fy * G1x| + |Fx * G1y| := abs_add_le _ _
        _ = |Fy| * G1x + |Fx| * |G1y| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos h1x]
        _ ≤ |Fy| * 1 + |Fx| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left h1x' (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        _ = |Fx| + |Fy| := by ring
    nlinarith [abs_nonneg Fx, abs_nonneg Fy]

end mu

/-- 数值界下两条近端边的行列式不小于 `0.02`。 -/
theorem det_ge {a b h e c s : ℝ} (hG : Good a b h e c s) :
    0.02 ≤ d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 -
      d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0 := by
  have g1 := d23_x_ge hG
  have g2 := d12_y_ge hG
  have he := prod_gt hG.ph hG.pe hG.lh hG.le
  have hb := prod_gt hG.ph hG.pb hG.lh hG.lb
  have s1 := d23_y_small hG
  have s2 := d12_x_small hG
  have hab : |d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0| ≤ 0.12 * 0.12 := by
    rw [abs_mul]; exact mul_le_mul s2 s1 (abs_nonneg _) (by norm_num)
  have hprod : 0.19 * 0.19 ≤ d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have := le_abs_self (d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0)
  nlinarith

/-! ## 截面能量的一阶导数 -/

section D1
variable {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hF : ContDiffOn ℝ 2 (F f) (Metric.ball base ε))
include hε hF

theorem fderiv_contAt (d : P4) : ContinuousAt (fun p => fderiv ℝ (F f) p d) base := by
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (F f)) base :=
    (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hb)).fderiv_right (by norm_num)
  exact h1.continuousAt.clm_apply continuousAt_const

theorem fderiv_base_zero (d : P4) (hd : d.1 = 0) : fderiv ℝ (F f) base d = 0 := by
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have hdiff : DifferentiableAt ℝ (F f) (codeQ, 0, 0, 0) :=
    (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hb)).differentiableAt (by norm_num)
  exact DF_slice_zero hdiff d hd

end D1

end Sphere.Work.M542
