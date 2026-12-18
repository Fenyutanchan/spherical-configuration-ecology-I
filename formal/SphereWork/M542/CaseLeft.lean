import SphereWork.M542.CurveTwo

/-!
# M542：曲线左端点（`T₁ < s < T₂`）

单指数势写作 `pot s 1 0`。左端点 `v = 0` 处：高度二次系数 `qα(s)/2 < 0`（M536）；
`curveU M 0 > 0`，两条非活跃近端边由单调性严格小于 `M`；曲线能量为偶函数，故 `v = 0` 处驻定；
二阶导数在 `(q, 0)` 处为 `2·curveCoef 2 s = q²K²σ(s) > 0`（M539、M536），由连续性在附近保持。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem pot_zero (s : ℝ) : pot s 1 0 = softExp s := by funext t; simp [pot]

theorem pot_smooth (s1 s2 w : ℝ) : ∀ t < 1, ContDiffAt ℝ 4 (pot s1 s2 w) t := by
  intro t _
  unfold pot softExp
  fun_prop

theorem heightCoef_eq (s : ℝ) : heightCoef (softExp s) codeQ = codeQ * eightAlpha s / 2 := by
  unfold eightAlpha; have := q_pos; field_simp

theorem alpha_D2 {s ε : ℝ} (hε : 0 < ε) (hF : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base ε)) :
    fderiv ℝ (fderiv ℝ (F (softExp s))) base wx wx = codeQ * eightAlpha s / 2 ∧
      fderiv ℝ (fderiv ℝ (F (softExp s))) base wy wy = codeQ * eightAlpha s / 2 := by
  obtain ⟨h1, h2⟩ := base_D2 Metric.isOpen_ball hF (Metric.mem_ball_self hε)
  rw [heightCoef_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- 曲线能量在 `v = 0` 处的一、二阶导数。 -/
theorem left_curve {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 4 f t)
    (hpos : 0 < iteratedDeriv 2 (curveEnergy f codeQ) 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), deriv (curveEnergy f (codeQ + δ)) 0 = 0 ∧
      0 < iteratedDeriv 2 (curveEnergy f (codeQ + δ)) 0 := by
  obtain ⟨r, hr, hball⟩ := curve_ball
  have S := EE_smooth hball hf
  have hc : ContinuousAt (vdn 2 (EE f)) (codeQ, 0) :=
    (S.c2.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  have hv : vdn 2 (EE f) (codeQ, 0) = iteratedDeriv 2 (curveEnergy f codeQ) 0 :=
    EE_base hr S (by norm_num)
  have hpair := pair_tendsto (g := fun _ => (0 : ℝ)) tendsto_const_nhds
  have t2 := hc.tendsto.comp hpair
  rw [hv] at t2
  filter_upwards [hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    t2.eventually (lt_mem_nhds hpos)] with δ hb h2
  have e1 := S.iter (M := codeQ + δ) 1 (by norm_num) 0 hb
  have e2 := S.iter (M := codeQ + δ) 2 (by norm_num) 0 hb
  have hfun : (fun v => EE f (codeQ + δ, v)) = curveEnergy f (codeQ + δ) := funext fun v => rfl
  rw [hfun, iteratedDeriv_one] at e1
  rw [hfun] at e2
  refine ⟨?_, ?_⟩
  · rw [e1]; exact (EE_odd hball S hb).1
  · rw [e2]; exact h2

/-- 左端点的数值事实。 -/
theorem left_facts : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < curveU (codeQ + δ) 0 ∧
    Qp (hA (cpt (codeQ + δ) 0)) (hB (cpt (codeQ + δ) 0)) (hC (cpt (codeQ + δ) 0)) < codeQ + δ ∧
    Qp (hA (cpt (codeQ + δ) 0)) (hE (cpt (codeQ + δ) 0)) (hS (cpt (codeQ + δ) 0)) < codeQ + δ := by
  have hg : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  filter_upwards [curve_point_facts hg, self_mem_nhdsWithin] with δ hpt hδ
  obtain ⟨hG, hM0, hr, hd⟩ := hpt
  have hδ0 : 0 < δ := hδ
  set M := codeQ + δ
  have hqM : codeQ < M := by simp only [M]; linarith
  set p := cpt M 0
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hr hd
  have hBE' : hB p = hE p := by simp only [p]; rw [hB_cpt, hE_cpt, cb_zero, ce_zero]
  have hHlt : hH p < Real.sqrt M := by rw [hH_cpt hM0 hd]; exact cd_lt_sqrt hqM
  have hsM := Real.mul_self_sqrt hM0.le
  have hah : hA p * hH p = M := hAH p hM0.le
  have hHA : hH p < hA p := by
    have hpH := hG.ph
    have hpA := hG.pa
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [Real.sqrt_nonneg M]
  have hA1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hu : 0 < curveU M 0 := by
    rw [curveU_eq]
    apply Real.log_pos
    rw [lt_div_iff₀ hd, one_mul]
    exact cd_lt_sqrt hqM
  refine ⟨hu, ?_, ?_⟩
  · have := Qp_lt hG.ph hHA hA1 hG.pb hG.pc.le
    rw [hBE'] at this ⊢
    linarith [c1]
  · have := Qp_lt hG.ph hHA hA1 hG.pe hG.ps.le
    rw [← hBE'] at this ⊢
    linarith [c2]

/-- 左端点（`T₁ < s < T₂`）在小放宽量时有正接触。 -/
theorem left_contact (hM535 : M535) (hM536 : M536) (hM539 : M539) {s : ℝ} (hs : 0 < s)
    (h1 : eightT1 < s) (h2 : s < eightT2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), positiveContact (alongCurve (codeQ + δ) 0) (codeQ + δ) (softExp s) := by
  obtain ⟨ε, hε, -, hF⟩ := F_ball (softExp_smooth4 s)
  obtain ⟨ax, ay⟩ := alpha_D2 hε (hF.of_le (by norm_num))
  have hα : eightAlpha s < 0 := ((hM536.2.2.2.2.2.2 s hs).2.2.1).mpr h2
  have hσ : 0 < eightSigma s := by
    rcases lt_trichotomy (eightSigma s) 0 with h | h | h
    · exact absurd (((hM536.2.2.2.2.2.2 s hs).1).mp h) (not_lt.mpr h1.le)
    · exact absurd (((hM536.2.2.2.2.2.2 s hs).2.1).mp h) h1.ne'
    · exact h
  have hpos : 0 < iteratedDeriv 2 (curveEnergy (pot s 1 0) codeQ) 0 := by
    rw [pot_zero]
    have hc := hM539.1 s hs
    unfold curveCoef at hc
    have hK : 0 < eightK := by unfold eightK; positivity
    have : iteratedDeriv 2 (curveEnergy (softExp s) codeQ) 0 =
        2 * (codeQ ^ 2 * eightK ^ 2 / 2 * eightSigma s) := by
      rw [← hc]; norm_num [Nat.factorial]; ring
    rw [this]
    have := q_pos
    positivity
  have hq := q_pos
  have hx : fderiv ℝ (fderiv ℝ (F (softExp s))) base wx wx +
      0 * fderiv ℝ (fderiv ℝ (F (softExp 1))) base wx wx < 0 := by
    rw [ax, zero_mul, add_zero]; nlinarith
  have hy : fderiv ℝ (fderiv ℝ (F (softExp s))) base wy wy +
      0 * fderiv ℝ (fderiv ℝ (F (softExp 1))) base wy wy < 0 := by
    rw [ay, zero_mul, add_zero]; nlinarith
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ (fun _ : ℝ => (0 : ℝ)) δ ∧ 0 ≤ (fun _ : ℝ => (0 : ℝ)) δ ∧
      (fun _ : ℝ => (0 : ℝ)) δ < curveU (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ) ∧
      Qp (hA (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ)))
        (hB (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ)))
        (hC (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ))) < codeQ + δ ∧
      Qp (hA (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ)))
        (hE (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ)))
        (hS (cpt (codeQ + δ) ((fun _ : ℝ => (0 : ℝ)) δ))) < codeQ + δ ∧
      deriv (curveEnergy (pot s 1 ((fun _ : ℝ => (0 : ℝ)) δ)) (codeQ + δ))
        ((fun _ : ℝ => (0 : ℝ)) δ) = 0 ∧
      0 < iteratedDeriv 2 (curveEnergy (pot s 1 ((fun _ : ℝ => (0 : ℝ)) δ)) (codeQ + δ))
        ((fun _ : ℝ => (0 : ℝ)) δ) := by
    filter_upwards [left_facts, left_curve (pot_smooth s 1 0) hpos] with δ hl hc
    exact ⟨le_rfl, le_rfl, hl.1, hl.2.1, hl.2.2, hc.1, hc.2⟩
  have h := curve_two hM535 hs one_pos le_rfl tendsto_const_nhds tendsto_const_nhds hx hy hev
  filter_upwards [h] with δ hδ
  rwa [pot_zero] at hδ

end Sphere.Work.M542
