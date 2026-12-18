import SphereWork.M542.CaseTwo

/-!
# M542：曲线速度上的二次型

在驻点处，若乘子矩阵的近端乘子只放在 `(1,2), (2,3)` 两对边上，则沿约束曲线的加权能量
与曲线能量只差常数，故曲线速度上的二次型等于曲线能量的二阶导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section qv
variable {f f1 f2 : ℝ → ℝ} {M v0 r A0 A1 B0 B1 m12 m23 : ℝ}
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
  (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r)
include hball hp

theorem curve_contDiffAt : ContDiffAt ℝ 2 (fun v => alongCurve M v) v0 := by
  obtain ⟨hD, hG⟩ := hball _ hp
  have hs : ContDiffAt ℝ 2 (fun v : ℝ => ((M, v) : ℝ × ℝ)) v0 := by fun_prop
  have hu : ContDiffAt ℝ 2 (fun v => curveU M v) v0 :=
    ((cU_cd hD).of_le (by norm_num)).comp v0 hs
  have hψ : ContDiffAt ℝ 2 (fun v => curvePsi M v) v0 :=
    ((cΨ_cd hD).of_le (by norm_num)).comp v0 hs
  exact inHalf_contDiffAt hu contDiffAt_id hψ hG

omit hball in
theorem curve_near :
    ∀ᶠ v in 𝓝 v0, ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r := by
  have hc : Continuous (fun v : ℝ => ((M, v) : ℝ × ℝ)) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp)

theorem curve_unit : ∀ᶠ v in 𝓝 v0, ∀ i, ‖alongCurve M v i‖ = 1 := by
  filter_upwards [curve_near hp] with v hv
  obtain ⟨-, hG⟩ := hball _ hv
  intro i
  rw [along_eq]
  exact hG.norm i

/-- 沿曲线加权能量与曲线能量只差常数。 -/
theorem curve_lam (hM : 0 ≤ M) : ∀ᶠ v in 𝓝 v0,
    lam (wmat A0 A1 B0 B1 m12 m23 0) f (alongCurve M v) =
      curveEnergy f M v + 2 * M * (A0 + A1 + B0 + B1 + m12 + m23) := by
  filter_upwards [curve_near hp] with v hv
  obtain ⟨-, hG⟩ := hball _ hv
  obtain ⟨c12, c23⟩ := curve_ip hball hv
  have hpr := inHalf_pairs (p := cpt M v) hG hM
  simp only [cpt] at hpr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hpr
  have hal : alongCurve M v = inHalf M (curveU M v) v (curvePsi M v) := rfl
  rw [lam_wmat, hal]
  rw [hal] at c12 c23
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, c12, c23]
  unfold curveEnergy
  rw [← hal]
  ring

/-- 曲线速度上的二次型等于曲线能量的二阶导数。 -/
theorem qform_curve (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hM : 0 ≤ M)
    (hpar : ∀ i, force (alongCurve M v0) (cc f (alongCurve M v0)
      (wmat A0 A1 B0 B1 m12 m23 0)) i = ⟪force (alongCurve M v0) (cc f (alongCurve M v0)
        (wmat A0 A1 B0 B1 m12 m23 0)) i, alongCurve M v0 i⟫ • alongCurve M v0 i) :
    qform f (alongCurve M v0) (wmat A0 A1 B0 B1 m12 m23 0)
      (vel (cpt M v0) (0, vd cU (M, v0), 1, vd cΨ (M, v0))) =
      iteratedDeriv 2 (curveEnergy f M) v0 := by
  have h := qform_along hf hf1 (wmat_symm A0 A1 B0 B1 m12 m23 0) (curve_contDiffAt hball hp)
    (curve_unit hball hp) hpar (curve_lam (f := f) (A0 := A0) (A1 := A1) (B0 := B0) (B1 := B1)
      (m12 := m12) (m23 := m23) hball hp hM)
  rw [h, (curve_vel hball hp).deriv]

end qv

end Sphere.Work.M542
