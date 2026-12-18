import SphereWork.M542.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# M542：曲线函数的显式形式、基点值与 `v` 导数

`curveD M v = √(k² + 1 - b² - e²) - k`，其中 `b = √M eᵛ, e = √M e⁻ᵛ`，
`k = M(b + e)/(1 + M)`。在编码点 `(M, v) = (q, 0)` 处 `d = √q`，故 `curveU q 0 = 0`。
`curveU` 对 `v` 的导数 `du` 在 `v = 0` 处为零，并关于 `(M, v)` 连续。
本文件复制自本人在 PR #820（M538）中的同名文件。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Curve.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 编码常数 -/

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt2_bounds : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem q_pos : 0 < codeQ := by unfold codeQ; positivity

theorem q_mul : codeQ * (1 + 2 * Real.sqrt 2) = 1 := by
  unfold codeQ
  have : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  field_simp

theorem q_poly : 7 * codeQ ^ 2 + 2 * codeQ - 1 = 0 := by
  have h := q_mul
  have hs := sqrt2_sq
  have hq : codeQ * (2 * Real.sqrt 2) = 1 - codeQ := by linarith
  have h2 : codeQ ^ 2 * 8 = (1 - codeQ) ^ 2 := by
    have : (codeQ * (2 * Real.sqrt 2)) ^ 2 = (1 - codeQ) ^ 2 := by rw [hq]
    nlinarith [this]
  nlinarith [h2]

theorem q_bounds : 0.2612 < codeQ ∧ codeQ < 0.26121 := by
  have h := q_mul
  have hs := sqrt2_bounds
  have hq := q_pos
  constructor <;> nlinarith

/-- `√q` 的记号。 -/
theorem sq_sqrt_q : Real.sqrt codeQ ^ 2 = codeQ := Real.sq_sqrt q_pos.le

theorem sqrt_q_pos : 0 < Real.sqrt codeQ := Real.sqrt_pos.mpr q_pos

theorem sqrt_q_bounds : 0.511 < Real.sqrt codeQ ∧ Real.sqrt codeQ < 0.5111 := by
  have h := sq_sqrt_q
  have hq := q_bounds
  have hp := sqrt_q_pos
  constructor <;> nlinarith

/-! ## 曲线函数 -/

def cb (M v : ℝ) : ℝ := Real.sqrt M * Real.exp v
def ce (M v : ℝ) : ℝ := Real.sqrt M * Real.exp (-v)
def ck (M v : ℝ) : ℝ := M * (cb M v + ce M v) / (1 + M)
def cr (M v : ℝ) : ℝ := ck M v ^ 2 + 1 - cb M v ^ 2 - ce M v ^ 2
def cd (M v : ℝ) : ℝ := Real.sqrt (cr M v) - ck M v

theorem curveD_eq (M v : ℝ) : curveD M v = cd M v := rfl

theorem curveU_eq (M v : ℝ) : curveU M v = Real.log (Real.sqrt M / cd M v) := rfl

/-- 曲线扭角的显式形式。 -/
def cpsi (M v : ℝ) : ℝ :=
  Real.arccos ((M + cd M v * ce M v) / (R (cd M v) * R (ce M v))) - Real.pi / 4

theorem curvePsi_eq (M v : ℝ) : curvePsi M v = cpsi M v := rfl

theorem cb_zero (M : ℝ) : cb M 0 = Real.sqrt M := by simp [cb]
theorem ce_zero (M : ℝ) : ce M 0 = Real.sqrt M := by simp [ce]

theorem cb_ce {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : cb M v * ce M v = M := by
  unfold cb ce
  calc Real.sqrt M * Real.exp v * (Real.sqrt M * Real.exp (-v))
      = Real.sqrt M ^ 2 * (Real.exp v * Real.exp (-v)) := by ring
    _ = M := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt hM]

/-! ## 基点值 -/

theorem ck_q0 : ck codeQ 0 = 2 * codeQ * Real.sqrt codeQ / (1 + codeQ) := by
  rw [ck, cb_zero, ce_zero]; ring

theorem cr_q0 : cr codeQ 0 = (ck codeQ 0 + Real.sqrt codeQ) ^ 2 := by
  have h1 : 0 < 1 + codeQ := by linarith [q_pos]
  have hs := sq_sqrt_q
  have hp := q_poly
  have hk : ck codeQ 0 * (1 + codeQ) = 2 * codeQ * Real.sqrt codeQ := by
    rw [ck_q0]; field_simp
  have h0 : (1 - 3 * Real.sqrt codeQ ^ 2 - 2 * ck codeQ 0 * Real.sqrt codeQ) * (1 + codeQ) = 0 := by
    linear_combination (-2 * Real.sqrt codeQ) * hk + (-1 : ℝ) * hp + (-(3 + 7 * codeQ)) * hs
  have h2 : 1 - 3 * Real.sqrt codeQ ^ 2 - 2 * ck codeQ 0 * Real.sqrt codeQ = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · linarith
  rw [cr, cb_zero, ce_zero]
  linear_combination h2

theorem ck_q0_pos : 0 < ck codeQ 0 := by
  rw [ck_q0]; have := q_pos; have := sqrt_q_pos; positivity

theorem sqrt_cr_q0 : Real.sqrt (cr codeQ 0) = ck codeQ 0 + Real.sqrt codeQ := by
  rw [cr_q0, Real.sqrt_sq (by linarith [ck_q0_pos, sqrt_q_pos])]

theorem cr_q0_pos : 0 < cr codeQ 0 := by
  rw [cr_q0]; have := ck_q0_pos; have := sqrt_q_pos; positivity

theorem cd_q0 : cd codeQ 0 = Real.sqrt codeQ := by
  rw [cd, sqrt_cr_q0]; ring

theorem curveU_q0 : curveU codeQ 0 = 0 := by
  rw [curveU_eq, cd_q0, div_self sqrt_q_pos.ne', Real.log_one]

/-! ## 对 `v` 的导数 -/

def dck (M v : ℝ) : ℝ := M * (cb M v - ce M v) / (1 + M)
def dcr (M v : ℝ) : ℝ := 2 * ck M v * dck M v - 2 * cb M v ^ 2 + 2 * ce M v ^ 2
def dcd (M v : ℝ) : ℝ := dcr M v / (2 * Real.sqrt (cr M v)) - dck M v
def du (M v : ℝ) : ℝ := -(dcd M v / cd M v)

theorem hasDerivAt_cb (M v : ℝ) : HasDerivAt (fun v => cb M v) (cb M v) v := by
  unfold cb
  simpa using (Real.hasDerivAt_exp v).const_mul (Real.sqrt M)

theorem hasDerivAt_ce (M v : ℝ) : HasDerivAt (fun v => ce M v) (-ce M v) v := by
  unfold ce
  have h := ((hasDerivAt_neg v).exp).const_mul (Real.sqrt M)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_ck (M v : ℝ) : HasDerivAt (fun v => ck M v) (dck M v) v := by
  unfold ck dck
  have h := (((hasDerivAt_cb M v).add (hasDerivAt_ce M v)).const_mul M).div_const (1 + M)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_cr (M v : ℝ) : HasDerivAt (fun v => cr M v) (dcr M v) v := by
  unfold cr dcr
  have h := ((((hasDerivAt_ck M v).pow 2).add_const 1).sub ((hasDerivAt_cb M v).pow 2)).sub
    ((hasDerivAt_ce M v).pow 2)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

theorem hasDerivAt_cd {M v : ℝ} (hr : cr M v ≠ 0) :
    HasDerivAt (fun v => cd M v) (dcd M v) v := by
  unfold cd dcd
  exact ((hasDerivAt_cr M v).sqrt hr).sub (hasDerivAt_ck M v)

theorem hasDerivAt_cu {M v : ℝ} (hM : 0 < M) (hr : cr M v ≠ 0) (hd : cd M v ≠ 0) :
    HasDerivAt (fun v => curveU M v) (du M v) v := by
  have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have h1 := (hasDerivAt_const v (Real.sqrt M)).div (hasDerivAt_cd hr) hd
  have h2 := h1.log (div_ne_zero hs hd)
  simp only [curveU_eq]
  refine h2.congr_deriv ?_
  simp only [Pi.div_apply]
  unfold du
  field_simp
  ring

theorem du_zero (M : ℝ) : du M 0 = 0 := by
  have h1 : dck M 0 = 0 := by rw [dck, cb_zero, ce_zero]; ring
  have h2 : dcr M 0 = 0 := by rw [dcr, h1, cb_zero, ce_zero]; ring
  rw [du, dcd, h1, h2]; simp

/-! ## 连续性 -/

theorem cont_cb : Continuous (fun p : ℝ × ℝ => cb p.1 p.2) := by
  unfold cb; fun_prop

theorem cont_ce : Continuous (fun p : ℝ × ℝ => ce p.1 p.2) := by
  unfold ce; fun_prop

theorem contAt_ck : ContinuousAt (fun p : ℝ × ℝ => ck p.1 p.2) (codeQ, 0) := by
  unfold ck
  have h0 : (1 + codeQ) ≠ 0 := by linarith [q_pos]
  exact (continuous_fst.mul (cont_cb.add cont_ce)).continuousAt.div
    (continuous_const.add continuous_fst).continuousAt h0

theorem contAt_cr : ContinuousAt (fun p : ℝ × ℝ => cr p.1 p.2) (codeQ, 0) := by
  unfold cr
  exact (((contAt_ck.pow 2).add continuousAt_const).sub (cont_cb.continuousAt.pow 2)).sub
    (cont_ce.continuousAt.pow 2)

theorem contAt_cd : ContinuousAt (fun p : ℝ × ℝ => cd p.1 p.2) (codeQ, 0) := by
  unfold cd
  exact (Real.continuous_sqrt.continuousAt.comp contAt_cr).sub contAt_ck

theorem contAt_du : ContinuousAt (fun p : ℝ × ℝ => du p.1 p.2) (codeQ, 0) := by
  have h0 : (1 + codeQ) ≠ 0 := by linarith [q_pos]
  have hdck : ContinuousAt (fun p : ℝ × ℝ => dck p.1 p.2) (codeQ, 0) := by
    unfold dck
    exact (continuous_fst.mul (cont_cb.sub cont_ce)).continuousAt.div
      (continuous_const.add continuous_fst).continuousAt h0
  have hdcr : ContinuousAt (fun p : ℝ × ℝ => dcr p.1 p.2) (codeQ, 0) := by
    unfold dcr
    exact (((continuousAt_const.mul contAt_ck).mul hdck).sub
      (continuousAt_const.mul (cont_cb.continuousAt.pow 2))).add
      (continuousAt_const.mul (cont_ce.continuousAt.pow 2))
  have hsq : (2 * Real.sqrt (cr codeQ 0)) ≠ 0 := by
    rw [sqrt_cr_q0]; have := ck_q0_pos; have := sqrt_q_pos; positivity
  have hdcd : ContinuousAt (fun p : ℝ × ℝ => dcd p.1 p.2) (codeQ, 0) := by
    unfold dcd
    exact (hdcr.div (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp contAt_cr)) hsq).sub hdck
  have hcd : cd codeQ 0 ≠ 0 := by rw [cd_q0]; exact sqrt_q_pos.ne'
  unfold du
  exact (hdcd.div contAt_cd hcd).neg

/-- 编码点附近的方框：各量有定义且 `|du| < ε`。 -/
theorem du_box {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ M v, |M - codeQ| < η → |v| < η →
    0 < M ∧ 0 < cr M v ∧ 0 < cd M v ∧ |du M v| < ε := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by simpa using q_pos)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), 0 < cr p.1 p.2 :=
    continuousAt_const.eventually_lt contAt_cr cr_q0_pos
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), 0 < cd p.1 p.2 :=
    continuousAt_const.eventually_lt contAt_cd (by rw [cd_q0]; exact sqrt_q_pos)
  have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), |du p.1 p.2| < ε := by
    have := contAt_du.abs
    exact this.eventually_lt continuousAt_const (by simp [du_zero, hε])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨η, hη, fun M v hM hv => ?_⟩
  have hd : dist (M, v) (codeQ, 0) < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hM hv
  exact hball hd

end Sphere.Work.M542
