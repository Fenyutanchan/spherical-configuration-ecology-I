import SphereWork.M542.Signs2

/-!
# M542：沿约束曲线的导数

曲线参数 `curveU, curvePsi` 关于 `v` 的偏导数 `U₁, Ψ₁` 在编码点附近连续，
在 `(q, 0)` 处分别为 `0` 与 `ψ₁ = √2·q(1 + q)/(1 - q)²`。在编码点附近的小球中，
曲线上两条近端边恒取 `M`，于是曲线速度上这两条边的边微分为零；
曲线速度上的一阶变分等于曲线能量的导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 两个曲线参数作为 `(M, v)` 的函数。 -/
def cU (p : ℝ × ℝ) : ℝ := curveU p.1 p.2
def cΨ (p : ℝ × ℝ) : ℝ := curvePsi p.1 p.2

theorem vd_hasDerivAt' {G : ℝ × ℝ → ℝ} {M t : ℝ} (hd : DifferentiableAt ℝ G (M, t)) :
    HasDerivAt (fun v => G (M, v)) (vd G (M, t)) t :=
  hd.hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt M t)

theorem vd_contAt {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : ContDiffAt ℝ 2 G p) :
    ContinuousAt (vd G) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) p := hG.fderiv_right (by norm_num)
  exact (h1.continuousAt.clm_apply continuousAt_const)

theorem cU_cd {p : ℝ × ℝ} (hD : CDom p) : ContDiffAt ℝ 4 cU p :=
  cd_curveU hD.1 hD.2.1 hD.2.2.1

theorem cΨ_cd {p : ℝ × ℝ} (hD : CDom p) : ContDiffAt ℝ 4 cΨ p := cd_curvePsi hD

theorem cU_hasDerivAt {M v : ℝ} (hD : CDom (M, v)) :
    HasDerivAt (fun v => curveU M v) (vd cU (M, v)) v :=
  vd_hasDerivAt' (G := cU) ((cU_cd hD).differentiableAt (by norm_num))

theorem cΨ_hasDerivAt {M v : ℝ} (hD : CDom (M, v)) :
    HasDerivAt (fun v => curvePsi M v) (vd cΨ (M, v)) v :=
  vd_hasDerivAt' (G := cΨ) ((cΨ_cd hD).differentiableAt (by norm_num))

theorem cdom_q0 : CDom (codeQ, 0) := cdom_near.self_of_nhds

theorem cU_vd_q0 : vd cU (codeQ, 0) = 0 := by
  have h1 := cU_hasDerivAt cdom_q0
  have h2 := hasDerivAt_cu (M := codeQ) (v := 0) q_pos cdom_q0.2.1.ne' cdom_q0.2.2.1.ne'
  rw [du_zero] at h2
  exact h1.unique h2

theorem cΨ_vd_q0 : vd cΨ (codeQ, 0) = Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2 :=
  (cΨ_hasDerivAt cdom_q0).unique hasDerivAt_psi_q

theorem psi1_pos : 0 < Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2 := by
  have := q_bounds
  apply div_pos _ (by nlinarith)
  have := q_pos
  positivity

theorem cU_vd_contAt : ContinuousAt (vd cU) (codeQ, 0) :=
  vd_contAt ((cU_cd cdom_q0).of_le (by norm_num))
theorem cΨ_vd_contAt : ContinuousAt (vd cΨ) (codeQ, 0) :=
  vd_contAt ((cΨ_cd cdom_q0).of_le (by norm_num))

/-! ## 曲线上的近端边 -/

section ball
variable {r : ℝ}
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
include hball

/-- 小球中曲线上两条近端边取 `M`。 -/
theorem curve_ip {M v : ℝ} (hp : ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) :
    ⟪alongCurve M v 1, alongCurve M v 2⟫ = M ∧ ⟪alongCurve M v 2, alongCurve M v 3⟫ = M := by
  obtain ⟨hD, hG⟩ := hball _ hp
  obtain ⟨c1, c2⟩ := curve_contacts hG hD.1 hD.2.1 hD.2.2.1
  rw [along_eq, hG.ip, hG.ip]
  exact ⟨c2, c1⟩

/-- 曲线速度。 -/
theorem curve_vel {M v0 : ℝ} (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) :
    HasDerivAt (fun v => alongCurve M v)
      (vel (cpt M v0) (0, vd cU (M, v0), 1, vd cΨ (M, v0))) v0 := by
  obtain ⟨hD, hG⟩ := hball _ hp
  exact curve_hasDerivAt (cU_hasDerivAt hD) (cΨ_hasDerivAt hD) hG

/-- 曲线速度上两条近端边的边微分为零。 -/
theorem curve_edge0 {M v0 : ℝ} (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) :
    edgeD (alongCurve M v0) (vel (cpt M v0) (0, vd cU (M, v0), 1, vd cΨ (M, v0))) 1 2 = 0 ∧
      edgeD (alongCurve M v0) (vel (cpt M v0) (0, vd cU (M, v0), 1, vd cΨ (M, v0))) 2 3 = 0 := by
  have hV := curve_vel hball hp
  have hev : ∀ᶠ v in 𝓝 v0, ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r := by
    have hc : Continuous (fun v : ℝ => ((M, v) : ℝ × ℝ)) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp)
  have e12 : HasDerivAt (fun v => ⟪alongCurve M v 1, alongCurve M v 2⟫) 0 v0 :=
    (hasDerivAt_const v0 M).congr_of_eventuallyEq
      (hev.mono fun v hv => (curve_ip hball hv).1)
  have e23 : HasDerivAt (fun v => ⟪alongCurve M v 2, alongCurve M v 3⟫) 0 v0 :=
    (hasDerivAt_const v0 M).congr_of_eventuallyEq
      (hev.mono fun v hv => (curve_ip hball hv).2)
  exact ⟨(hasDerivAt_ip hV 1 2).unique e12, (hasDerivAt_ip hV 2 3).unique e23⟩

/-- 曲线速度上的一阶变分是曲线能量的导数。 -/
theorem curve_first {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) {M v0 : ℝ}
    (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) :
    HasDerivAt (curveEnergy f M)
      (firstVar f (alongCurve M v0) (vel (cpt M v0) (0, vd cU (M, v0), 1, vd cΨ (M, v0)))) v0 :=
  hasDerivAt_energy hf (curve_vel hball hp)

end ball

end Sphere.Work.M542
