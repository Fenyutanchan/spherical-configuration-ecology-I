import SphereWork.M542.CaseLeft

/-!
# M542：混合势的曲线中点

混合势 `mixSoft w = pot (1/10) 20 w`，权 `w = mixW M → mixW₀ > 0`（M540、M541）。中点 `v = V/2`：
高度二次系数 `q(α(1/10) + mixW₀ α(20))/2 < 0`（M540）；`curveU M (V/2) > V/2`，两条非活跃近端边严格小于
`M`（取自本人已合并的 M544）；`mixW` 的定义使曲线能量在中点驻定；二阶导数为正（M541）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 中点的数值事实。 -/
theorem mid_facts (hM538 : M538) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    curveV (codeQ + δ) / 2 < curveU (codeQ + δ) (curveV (codeQ + δ) / 2) ∧
    Qp (hA (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
      (hB (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
      (hC (cpt (codeQ + δ) (curveV (codeQ + δ) / 2))) < codeQ + δ ∧
    Qp (hA (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
      (hE (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
      (hS (cpt (codeQ + δ) (curveV (codeQ + δ) / 2))) < codeQ + δ := by
  have hg : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (curveV_zero hM538).div_const 2
    simpa using this
  have hdom := curve_uniform hM538 (P := fun M v => 0 < M ∧ 0 < cr M v ∧ 0 < cd M v) curve_dom
  filter_upwards [curve_point_facts hg, M_lt_one, hM538.2.1, hdom, self_mem_nhdsWithin] with
    δ hpt hM1 h538 hdomδ hδ
  have hδ0 : 0 < δ := hδ
  obtain ⟨hG, hM0, hr, hd⟩ := hpt
  set M := codeQ + δ with hMdef
  have hqM : codeQ < M := by rw [hMdef]; linarith
  obtain ⟨hV0, -, -⟩ := h538
  set V := curveV M with hVdef
  have huv := u_gt_v hqM hV0 hVdef (fun v h0 h1 => (hdomδ v h0 h1).2.2)
  set p := cpt M (V / 2) with hp
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hr hd
  set A := Real.exp (curveU M (V / 2)) with hAdef
  set B := Real.exp (V / 2) with hBdef
  have hB1 : 1 < B := by rw [hBdef]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have hBA : B < A := Real.exp_lt_exp.mpr huv
  have hsM := Real.sqrt_pos.mpr hM0
  have ha : hA p = Real.sqrt M * A := rfl
  have hb : hB p = Real.sqrt M * B := rfl
  have he : hE p = Real.sqrt M / B := by
    simp only [hE, hp, cpt, Real.exp_neg, div_eq_mul_inv, hBdef]
  have hh : hH p = Real.sqrt M / A := by
    simp only [hH, hp, cpt, Real.exp_neg, div_eq_mul_inv, hAdef]
  have hHA : hH p < hA p := by
    rw [hh, ha, div_lt_iff₀ (by linarith)]
    have h1 : 1 < A * A := by nlinarith
    calc Real.sqrt M = Real.sqrt M * 1 := (mul_one _).symm
      _ < Real.sqrt M * (A * A) := mul_lt_mul_of_pos_left h1 hsM
      _ = Real.sqrt M * A * A := by ring
  have hEB : hE p < hB p := by
    rw [he, hb, div_lt_iff₀ (by linarith)]
    have h1 : 1 < B * B := by nlinarith
    calc Real.sqrt M = Real.sqrt M * 1 := (mul_one _).symm
      _ < Real.sqrt M * (B * B) := mul_lt_mul_of_pos_left h1 hsM
      _ = Real.sqrt M * B * B := by ring
  have hA1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hB1' : hB p ^ 2 < 1 := by linarith [hG.ub]
  refine ⟨huv, ?_, ?_⟩
  · have e1 := Qp_lt hG.ph hHA hA1 hG.pb hG.pc.le
    have e2 := Qp_lt hG.pe hEB hB1' hG.ph hG.pc.le
    rw [Qp_symm (hB p), Qp_symm (hE p)] at e2
    linarith [c1]
  · have hsq := Real.sq_sqrt hM0.le
    have hA2 : M * A ^ 2 < 1 := by
      have := hG.ua; rw [ha, mul_pow, hsq] at this; linarith
    have hB2 : M * B ^ 2 < 1 := by
      have := hG.ub; rw [hb, mul_pow, hsq] at this; linarith
    have e := Qp_cross hM0 (by linarith) hB1.le hBA hG.ps hA2 hB2
    rw [← ha, ← he, ← hh, ← hb] at e
    linarith [c2]

/-- `mixW` 使混合势的曲线能量在中点驻定。 -/
theorem mixW_stat {r M : ℝ}
    (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
      Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
        (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
    (hb : ((M, curveV M / 2) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) (hw : 0 < mixW M) :
    deriv (curveEnergy (pot (1 / 10) 20 (mixW M)) M) (curveV M / 2) = 0 := by
  have d1 := curve_first (M := M) (v0 := curveV M / 2) hball
    (fun t => (hasDerivAt_softExp (s := 1 / 10) (by norm_num) t)) hb
  have d2 := curve_first (M := M) (v0 := curveV M / 2) hball
    (fun t => (hasDerivAt_softExp (s := 20) (by norm_num) t)) hb
  have hsum : curveEnergy (pot (1 / 10) 20 (mixW M)) M =
      fun t => curveEnergy (softExp (1 / 10)) M t + mixW M * curveEnergy (softExp 20) M t := by
    funext t; unfold curveEnergy; exact energy_pot _ _
  have hdef : mixW M = -(deriv (curveEnergy (softExp (1 / 10)) M) (curveV M / 2)) /
      deriv (curveEnergy (softExp 20) M) (curveV M / 2) := rfl
  have hd2 : deriv (curveEnergy (softExp 20) M) (curveV M / 2) ≠ 0 := by
    intro h0; rw [hdef, h0, div_zero] at hw; exact lt_irrefl _ hw
  have hD : HasDerivAt (fun t => curveEnergy (softExp (1 / 10)) M t +
      mixW M * curveEnergy (softExp 20) M t)
      (deriv (curveEnergy (softExp (1 / 10)) M) (curveV M / 2) +
        mixW M * deriv (curveEnergy (softExp 20) M) (curveV M / 2)) (curveV M / 2) := by
    rw [d1.deriv, d2.deriv]; exact d1.add (d2.const_mul (mixW M))
  rw [hsum, hD.deriv, hdef]
  field_simp
  ring

/-- 中点处混合势的曲线能量驻定。 -/
theorem mid_deriv (hM538 : M538) (hM541 : M541) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    deriv (curveEnergy (pot (1 / 10) 20 (mixW (codeQ + δ))) (codeQ + δ))
      (curveV (codeQ + δ) / 2) = 0 := by
  obtain ⟨r, hr, hball⟩ := curve_ball
  have hg : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (curveV_zero hM538).div_const 2
    simpa using this
  filter_upwards [(pair_tendsto hg).eventually (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr)), hM541.2] with δ hb h541
  exact mixW_stat hball hb h541.1

/-- 混合势的中点在小放宽量时有正接触。 -/
theorem mid_contact (hM535 : M535) (hM538 : M538) (hM540 : M540) (hM541 : M541) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), positiveContact (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2))
      (codeQ + δ) (mixSoft (mixW (codeQ + δ))) := by
  obtain ⟨ε1, hε1, -, hF1⟩ := F_ball (softExp_smooth4 (1 / 10))
  obtain ⟨ε2, hε2, -, hF2⟩ := F_ball (softExp_smooth4 20)
  obtain ⟨ax1, ay1⟩ := alpha_D2 hε1 (hF1.of_le (by norm_num))
  obtain ⟨ax2, ay2⟩ := alpha_D2 hε2 (hF2.of_le (by norm_num))
  have hw0 : 0 < mixW0 := hM540.2.2.2.2.2.2.2.2.2.2.1
  have hα : eightAlpha (1 / 10) + mixW0 * eightAlpha 20 < -0.14286 :=
    hM540.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := q_pos
  have hx : fderiv ℝ (fderiv ℝ (F (softExp (1 / 10)))) base wx wx +
      mixW0 * fderiv ℝ (fderiv ℝ (F (softExp 20))) base wx wx < 0 := by
    rw [ax1, ax2]; nlinarith
  have hy : fderiv ℝ (fderiv ℝ (F (softExp (1 / 10)))) base wy wy +
      mixW0 * fderiv ℝ (fderiv ℝ (F (softExp 20))) base wy wy < 0 := by
    rw [ay1, ay2]; nlinarith
  have hg : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (curveV_zero hM538).div_const 2
    simpa using this
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ mixW (codeQ + δ) ∧ 0 ≤ curveV (codeQ + δ) / 2 ∧
      curveV (codeQ + δ) / 2 < curveU (codeQ + δ) (curveV (codeQ + δ) / 2) ∧
      Qp (hA (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
        (hB (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
        (hC (cpt (codeQ + δ) (curveV (codeQ + δ) / 2))) < codeQ + δ ∧
      Qp (hA (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
        (hE (cpt (codeQ + δ) (curveV (codeQ + δ) / 2)))
        (hS (cpt (codeQ + δ) (curveV (codeQ + δ) / 2))) < codeQ + δ ∧
      deriv (curveEnergy (pot (1 / 10) 20 (mixW (codeQ + δ))) (codeQ + δ))
        (curveV (codeQ + δ) / 2) = 0 ∧
      0 < iteratedDeriv 2 (curveEnergy (pot (1 / 10) 20 (mixW (codeQ + δ))) (codeQ + δ))
        (curveV (codeQ + δ) / 2) := by
    filter_upwards [mid_facts hM538, mid_deriv hM538 hM541, hM541.2, hM538.2.1]
      with δ hf hd h541 h538
    exact ⟨h541.1.le, by linarith [h538.1], hf.1, hf.2.1, hf.2.2, hd, h541.2.1⟩
  have h := curve_two hM535 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 20)
    hw0.le hM541.1 hg hx hy hev
  filter_upwards [h] with δ hδ
  exact hδ

end Sphere.Work.M542
