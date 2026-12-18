import SphereWork.M542.Contacts
import SphereWork.M542.D2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# M542：曲线参数的光滑性与扭角斜率

在编码点附近 `(M, v) ↦ (M, curveU M v, v, curvePsi M v)` 四阶连续可微；
`curveU` 关于 `v` 在零处导数为零。在 `M = q` 处 `cos θ = 2q/(1 - q) = √2/2`，
求导得 `curvePsi` 的斜率 `ψ₁ = √2·q(1 + q)/(1 - q)²`，从而 `ψ₁² = 2q²K²/(1 - q)²`。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821），光滑阶由二提高到四。
本文件复制自本人已合并的 `SphereWork/M541/C/CurveDer.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 光滑性 -/

/-- 曲线参数光滑的条件。 -/
def CDom (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < cr p.1 p.2 ∧ 0 < cd p.1 p.2 ∧ cd p.1 p.2 ^ 2 < 1 ∧ ce p.1 p.2 ^ 2 < 1 ∧
    -1 < zz p.1 p.2 ∧ zz p.1 p.2 < 1

section smooth
variable {p : ℝ × ℝ}

theorem cd_cb (hp : 0 < p.1) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => cb q.1 q.2) p :=
  (contDiffAt_fst.sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p contDiffAt_snd)

theorem cd_ce (hp : 0 < p.1) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => ce q.1 q.2) p :=
  (contDiffAt_fst.sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p contDiffAt_snd.neg)

theorem cd_ck (hp : 0 < p.1) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => ck q.1 q.2) p :=
  (contDiffAt_fst.mul ((cd_cb hp).add (cd_ce hp))).div (contDiffAt_const.add contDiffAt_fst)
    (by linarith)

theorem cd_cr (hp : 0 < p.1) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => cr q.1 q.2) p :=
  ((((cd_ck hp).pow 2).add contDiffAt_const).sub ((cd_cb hp).pow 2)).sub ((cd_ce hp).pow 2)

theorem cd_cd (hp : 0 < p.1) (hr : 0 < cr p.1 p.2) :
    ContDiffAt ℝ 4 (fun q : ℝ × ℝ => cd q.1 q.2) p :=
  ((cd_cr hp).sqrt hr.ne').sub (cd_ck hp)

theorem cd_curveU (hp : 0 < p.1) (hr : 0 < cr p.1 p.2) (hd : 0 < cd p.1 p.2) :
    ContDiffAt ℝ 4 (fun q : ℝ × ℝ => curveU q.1 q.2) p := by
  simp only [curveU_eq]
  exact ((contDiffAt_fst.sqrt hp.ne').div (cd_cd hp hr) hd.ne').log
    (div_pos (Real.sqrt_pos.mpr hp) hd).ne'

theorem cd_Rof {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 4 g p) (h1 : g p ^ 2 < 1) :
    ContDiffAt ℝ 4 (fun q => R (g q)) p := by
  unfold R
  exact (contDiffAt_const.sub (hg.pow 2)).sqrt (by linarith)

theorem cd_zz (hD : CDom p) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => zz q.1 q.2) p := by
  obtain ⟨hp, hr, hd, hd1, he1, -, -⟩ := hD
  unfold zz
  exact (contDiffAt_fst.add ((cd_cd hp hr).mul (cd_ce hp))).div
    ((cd_Rof (cd_cd hp hr) hd1).mul (cd_Rof (cd_ce hp) he1))
    (mul_pos (R_pos hd1) (R_pos he1)).ne'

theorem cd_curvePsi (hD : CDom p) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => curvePsi q.1 q.2) p := by
  have h := cd_zz hD
  obtain ⟨-, -, -, -, -, h1, h2⟩ := hD
  simp only [curvePsi_eq, cpsi]
  exact ((Real.contDiffAt_arccos h1.ne' h2.ne).comp p h).sub contDiffAt_const

theorem cd_cpt (hD : CDom p) : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => cpt q.1 q.2) p := by
  have hu := cd_curveU hD.1 hD.2.1 hD.2.2.1
  have hψ := cd_curvePsi hD
  unfold cpt
  exact contDiffAt_fst.prodMk (hu.prodMk (contDiffAt_snd.prodMk hψ))

end smooth

/-! ## 编码点附近 -/

theorem zz_q0 : zz codeQ 0 = Real.sqrt 2 / 2 := by
  rw [zz, cd_q0, ce_zero]
  have hR : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by rw [← sq, Rq_sq]
  have h1 : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := by rw [← sq, sq_sqrt_q]
  rw [hR, h1, div_eq_iff (by linarith [q_bounds.2])]
  linear_combination (-1 : ℝ) * q_half

theorem contAt_zz : ContinuousAt (fun p : ℝ × ℝ => zz p.1 p.2) (codeQ, 0) := by
  have hR : R (cd codeQ 0) * R (ce codeQ 0) ≠ 0 := by
    rw [cd_q0, ce_zero, ← sq, Rq_sq]; linarith [q_bounds.2]
  exact (continuous_fst.continuousAt.add (contAt_cd.mul cont_ce.continuousAt)).div
    ((cont_R.continuousAt.comp contAt_cd).mul (cont_R.continuousAt.comp cont_ce.continuousAt)) hR

theorem cdom_near : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), CDom p := by
  have hq := q_bounds
  have hr := sqrt_q_bounds
  have hs2 := sqrt2_bounds
  have e1 := curve_dom
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), cd p.1 p.2 ^ 2 < 1 :=
    (contAt_cd.pow 2).eventually_lt continuousAt_const
      (by show cd codeQ 0 ^ 2 < 1; rw [cd_q0, sq_sqrt_q]; linarith)
  have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), ce p.1 p.2 ^ 2 < 1 :=
    (cont_ce.continuousAt.pow 2).eventually_lt continuousAt_const
      (by show ce codeQ 0 ^ 2 < 1; rw [ce_zero, sq_sqrt_q]; linarith)
  have e4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), -1 < zz p.1 p.2 :=
    continuousAt_const.eventually_lt contAt_zz
      (by show (-1 : ℝ) < zz codeQ 0; rw [zz_q0]; linarith)
  have e5 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), zz p.1 p.2 < 1 :=
    contAt_zz.eventually_lt continuousAt_const
      (by show zz codeQ 0 < 1; rw [zz_q0]; linarith)
  filter_upwards [e1, e2, e3, e4, e5] with p a1 a2 a3 a4 a5
  exact ⟨a1.1, a1.2.1, a1.2.2, a2, a3, a4, a5⟩

/-! ## 沿 `v` 的导数 -/

theorem curve_hasDerivAt_v {M : ℝ} (hD : CDom (M, 0)) :
    HasDerivAt (fun v => cpt M v)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ), deriv (fun v => curvePsi M v) 0) 0 := by
  have hψ : DifferentiableAt ℝ (fun v => curvePsi M v) 0 := by
    have h := (cd_curvePsi hD).differentiableAt (by norm_num)
    have hl : DifferentiableAt ℝ (fun v : ℝ => ((M, v) : ℝ × ℝ)) 0 := by fun_prop
    exact h.comp (0 : ℝ) hl
  have hu := hasDerivAt_cu hD.1 hD.2.1.ne' hD.2.2.1.ne'
  rw [du_zero] at hu
  exact (hasDerivAt_const (0 : ℝ) M).prodMk (hu.prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk
    hψ.hasDerivAt))

end Sphere.Work.M542
