import SphereWork.M542.Line

/-!
# M542：曲线能量关于 `v` 为偶函数

`v ↦ -v` 交换 `b = √M·eᵛ` 与 `e = √M·e⁻ᵛ`，故 `curveD`、`curveU` 不变。两条近端边的
二次式给出 `zz(M, v)² + zz(M, -v)² = 1`，两者非负，于是
`arccos zz(M, -v) = π/2 - arccos zz(M, v)`，即 `curvePsi M (-v) = -curvePsi M v`。
再由反射对称 `shape_refl`，曲线能量 `E(M, v) = F f (cpt M v)` 关于 `v` 为偶函数，
从而它沿 `v` 的一、三阶偏导数在 `v = 0` 处为零。在编码点附近 `E` 四阶连续可微。
本文件复制自本人已合并的 `SphereWork/M541/C/Even.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 曲线参数的对称 -/

theorem cb_neg (M v : ℝ) : cb M (-v) = ce M v := rfl

theorem ce_neg (M v : ℝ) : ce M (-v) = cb M v := by simp only [cb, ce, neg_neg]

theorem ck_neg (M v : ℝ) : ck M (-v) = ck M v := by
  unfold ck; rw [cb_neg, ce_neg]; ring

theorem cr_neg (M v : ℝ) : cr M (-v) = cr M v := by
  unfold cr; rw [ck_neg, cb_neg, ce_neg]; ring

theorem cd_neg (M v : ℝ) : cd M (-v) = cd M v := by
  unfold cd; rw [cr_neg, ck_neg]

theorem curveU_neg (M v : ℝ) : curveU M (-v) = curveU M v := by
  rw [curveU_eq, curveU_eq, cd_neg]

theorem zz_neg (M v : ℝ) :
    zz M (-v) = (M + cd M v * cb M v) / (R (cd M v) * R (cb M v)) := by
  rw [zz, cd_neg, ce_neg]

theorem curvePsi_zz (M v : ℝ) : curvePsi M v = Real.arccos (zz M v) - Real.pi / 4 := rfl

/-- 两条近端边的二次式。 -/
theorem zz_sq_add {M v : ℝ} (hM : 0 < M) (hr : 0 ≤ cr M v) (h1 : cd M v ^ 2 < 1)
    (h2 : ce M v ^ 2 < 1) (h3 : cb M v ^ 2 < 1) : zz M v ^ 2 + zz M (-v) ^ 2 = 1 := by
  rw [zz_neg, zz]
  have hbe : cb M v * ce M v = M := cb_ce hM.le v
  have hk : ck M v * (1 + M) = M * (cb M v + ce M v) := by
    have : (1 + M) ≠ 0 := by positivity
    rw [ck]; field_simp
  have hq := cd_quad hr
  have rh2 := R_sq h1.le
  have re2 := R_sq h2.le
  have rb2 := R_sq h3.le
  generalize cd M v = h at hq h1 rh2 ⊢
  generalize cb M v = b at hbe hk hq h3 rb2 ⊢
  generalize ce M v = e at hbe hk hq h2 re2 ⊢
  generalize ck M v = k at hk hq
  have hid : (M + h * e) ^ 2 * (1 - b ^ 2) + (M + h * b) ^ 2 * (1 - e ^ 2) =
      (1 - h ^ 2) * (1 - b ^ 2) * (1 - e ^ 2) := by
    linear_combination (1 - M ^ 2) * hq +
      (-(h ^ 2 + 1) * (b * e + M) - 2 * M * b * h - 2 * M * e * h) * hbe +
      (-2 * h * (1 - M)) * hk
  rw [div_pow, div_pow, mul_pow, mul_pow, rh2, re2, rb2]
  have i1 : 0 < 1 - h ^ 2 := by linarith
  have i2 : 0 < 1 - e ^ 2 := by linarith
  have i3 : 0 < 1 - b ^ 2 := by linarith
  field_simp
  linear_combination hid

theorem ce_nonneg (M v : ℝ) : 0 ≤ ce M v := by unfold ce; positivity

theorem cb_nonneg (M v : ℝ) : 0 ≤ cb M v := by unfold cb; positivity

/-- 扭角关于 `v` 为奇函数。 -/
theorem curvePsi_neg {M v : ℝ} (hM : 0 < M) (hr : 0 ≤ cr M v) (hd : 0 ≤ cd M v)
    (h1 : cd M v ^ 2 < 1) (h2 : ce M v ^ 2 < 1) (h3 : cb M v ^ 2 < 1) :
    curvePsi M (-v) = -curvePsi M v := by
  have hs := zz_sq_add hM hr h1 h2 h3
  have hz0 : 0 ≤ zz M v := by
    unfold zz
    exact div_nonneg (add_nonneg hM.le (mul_nonneg hd (ce_nonneg M v)))
      (mul_nonneg (R_nonneg _) (R_nonneg _))
  have hw0 : 0 ≤ zz M (-v) := by
    rw [zz_neg]
    exact div_nonneg (add_nonneg hM.le (mul_nonneg hd (cb_nonneg M v)))
      (mul_nonneg (R_nonneg _) (R_nonneg _))
  have key : Real.arccos (zz M (-v)) = Real.arcsin (zz M v) := by
    rw [Real.arccos_eq_arcsin hw0]
    congr 1
    rw [show 1 - zz M (-v) ^ 2 = zz M v ^ 2 by linarith, Real.sqrt_sq hz0]
  rw [curvePsi_zz, curvePsi_zz, key, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-! ## 曲线能量 -/

/-- 曲线能量作为 `(M, v)` 的函数。 -/
def EE (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F f (cpt p.1 p.2)

theorem EE_eq (f : ℝ → ℝ) (M v : ℝ) : EE f (M, v) = curveEnergy f M v := rfl

/-- 曲线能量关于 `v` 为偶函数。 -/
theorem EE_even (f : ℝ → ℝ) {M v : ℝ} (h1 : CDom (M, v)) (h2 : CDom (M, -v)) :
    EE f (M, -v) = EE f (M, v) := by
  obtain ⟨hM, hr, hd, hd1, he1, -, -⟩ := h1
  have hb1 : cb M v ^ 2 < 1 := by
    have h := h2.2.2.2.2.1
    simp only at h
    rwa [ce_neg] at h
  have hψ := curvePsi_neg hM hr.le hd.le hd1 he1 hb1
  rw [EE_eq, EE_eq]
  unfold curveEnergy
  apply energy_shape
  unfold alongCurve
  rw [curveU_neg, hψ]
  exact shape_refl M (curveU M v) v (curvePsi M v)

/-- 编码点附近的小球：曲线参数光滑且 `Good`。 -/
theorem curve_ball : ∃ r > 0, ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (cdom_near.and curve_good)
  exact ⟨r, hr, fun p hp => h hp⟩

theorem dist_neg (M v : ℝ) :
    dist ((M, -v) : ℝ × ℝ) (codeQ, 0) = dist ((M, v) : ℝ × ℝ) (codeQ, 0) := by
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_neg]

theorem softExp_smooth4 (s : ℝ) : ∀ t < 1, ContDiffAt ℝ 4 (softExp s) t := by
  intro t _
  unfold softExp
  fun_prop

section ball
variable {r : ℝ}
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))

include hball in
/-- 曲线能量在小球上四阶连续可微。 -/
theorem EE_smooth {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 4 f t) :
    Smooth4 (EE f) (Metric.ball (codeQ, 0) r) := by
  refine ⟨Metric.isOpen_ball, fun p hp => ?_⟩
  obtain ⟨hD, hG⟩ := hball p hp
  have h1 := ContDiffAt.comp (g := Fc f) (f := fun q : ℝ × ℝ => cpt q.1 q.2) p
    (cd_Fc hf hG) (cd_cpt hD)
  have h2 : EE f =ᶠ[𝓝 p] (Fc f ∘ fun q : ℝ × ℝ => cpt q.1 q.2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hball q hq).2
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

include hball in
/-- 一、三阶偏导数在 `v = 0` 处为零。 -/
theorem EE_odd {f : ℝ → ℝ} (S : Smooth4 (EE f) (Metric.ball (codeQ, 0) r)) {M : ℝ}
    (hM : ((M, 0) : ℝ × ℝ) ∈ Metric.ball (codeQ, 0) r) :
    vdn 1 (EE f) (M, 0) = 0 ∧ vdn 3 (EE f) (M, 0) = 0 := by
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), EE f (M, -v) = EE f (M, v) := by
    have hU : IsOpen (Metric.ball ((codeQ, 0) : ℝ × ℝ) r) := Metric.isOpen_ball
    filter_upwards [(slice_open hU M).mem_nhds (show (0 : ℝ) ∈
      {v : ℝ | ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r} from hM)] with v hv
    have hv' : ((M, -v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r := by
      rw [Metric.mem_ball, dist_neg]; exact hv
    exact EE_even f (hball _ hv).1 (hball _ hv').1
  exact ⟨S.odd_zero hM hev (by norm_num) ⟨0, rfl⟩, S.odd_zero hM hev (by norm_num) ⟨1, rfl⟩⟩

end ball

/-- 编码点处的偏导数即曲线系数的阶乘倍。 -/
theorem EE_base {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (S : Smooth4 (EE f) (Metric.ball (codeQ, 0) r))
    {k : ℕ} (hk : k ≤ 4) : vdn k (EE f) (codeQ, 0) = iteratedDeriv k (curveEnergy f codeQ) 0 :=
  (S.iter k hk 0 (Metric.mem_ball_self hr)).symm

end Sphere.Work.M542
