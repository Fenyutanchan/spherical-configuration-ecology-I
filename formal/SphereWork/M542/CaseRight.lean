import SphereWork.M542.RightLim

/-!
# M542：曲线右端点（`0 < s < T₁`）

右端点 `v = V` 处 `u = v`，三条近端边 `(1,2), (2,3), (3,4)` 都取 `M`。曲线能量的二阶系数
`q²K²σ(s)/2 < 0`（M539、M536），故 `V > 0` 处曲线能量的导数为负；边 `(3,4)` 沿曲线的微分趋于正数，
于是第三个乘子 `-E'/G₃'` 为正且趋于零；边 `(2,3)` 的乘子由 `x` 方向的驻点式给出，也为正且趋于零。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 右端点的不活跃边：`(0,1)` 严格小于 `M`。 -/
theorem right_Qp {M V : ℝ} (hG : Good (hA (cpt M V)) (hB (cpt M V)) (hH (cpt M V))
      (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)))
    (hM : 0 < M) (hUV : curveU M V = V) (hV : 0 < V)
    (c1 : Qp (hH (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) = M) :
    Qp (hA (cpt M V)) (hB (cpt M V)) (hC (cpt M V)) < M := by
  set p := cpt M V
  have hAB : hA p = hB p := by simp only [p, hA, hB, cpt]; rw [hUV]
  have hHE : hH p = hE p := by simp only [p, hH, hE, cpt]; rw [hUV]
  have hsM := Real.sqrt_pos.mpr hM
  have hHA : hH p < hA p := by
    simp only [p, hH, hA, cpt]; rw [hUV]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hsM
  have hA1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have e1 := Qp_lt hG.ph hHA hA1 hG.pb hG.pc.le
  have e2 := Qp_lt hG.ph hHA hA1 hG.ph hG.pc.le
  rw [← hAB, Qp_symm (hH p)] at e1
  rw [← hHE] at c1
  rw [← hAB]
  linarith

/-- 右端点（`0 < s < T₁`）在小放宽量时有正接触。 -/
theorem right_contact (hM535 : M535) (hM536 : M536) (hM538 : M538) (hM539 : M539) {s : ℝ}
    (hs : 0 < s) (h1 : s < eightT1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), positiveContact (alongCurve (codeQ + δ) (curveV (codeQ + δ)))
      (codeQ + δ) (softExp s) := by
  have hT : eightT1 < eightT2 := by linarith [hM536.1, hM536.2.1, hM536.2.2.1]
  -- 光滑性与符号
  obtain ⟨ε1, hε1, -, hF1⟩ := F_ball (softExp_smooth4 s)
  obtain ⟨ε2, hε2, -, hF2⟩ := F_ball (softExp_smooth4 1)
  have hε : 0 < min ε1 ε2 := lt_min hε1 hε2
  have hF1' : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base (min ε1 ε2)) :=
    (hF1.of_le (by norm_num)).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hF2' : ContDiffOn ℝ 2 (F (softExp 1)) (Metric.ball base (min ε1 ε2)) :=
    (hF2.of_le (by norm_num)).mono (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨ax, -⟩ := alpha_D2 hε hF1'
  have hα : eightAlpha s < 0 := ((hM536.2.2.2.2.2.2 s hs).2.2.1).mpr (by linarith)
  have hq := q_pos
  have hx : fderiv ℝ (fderiv ℝ (F (softExp s))) base wx wx +
      0 * fderiv ℝ (fderiv ℝ (F (softExp 1))) base wx wx < 0 := by
    rw [ax, zero_mul, add_zero]; nlinarith
  obtain ⟨ρx, hρx, hFxn⟩ := Fx_neg2 hε hF1' hF2' (F_negswap _) (F_negswap _) hx
  obtain ⟨ρO, η, hρO, hη, hodd⟩ := odd_pos hM535 hs one_pos
  obtain ⟨r, hr, hball⟩ := curve_ball
  have hcb : ∀ M v, ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r → CDom (M, v) ∧
      Good (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v)) (hC (cpt M v))
        (hS (cpt M v)) := fun M v h => hball (M, v) h
  -- 曲线能量的导数
  have hσ : eightSigma s < 0 := ((hM536.2.2.2.2.2.2 s hs).1).mpr h1
  have hneg : iteratedDeriv 2 (curveEnergy (pot s 1 0) codeQ) 0 < 0 := by
    rw [pot_zero]
    have hc := hM539.1 s hs
    unfold curveCoef at hc
    have : iteratedDeriv 2 (curveEnergy (softExp s) codeQ) 0 =
        2 * (codeQ ^ 2 * eightK ^ 2 / 2 * eightSigma s) := by
      rw [← hc]; norm_num [Nat.factorial]; ring
    rw [this]
    have hK : 0 < eightK := by unfold eightK; positivity
    have : 0 < codeQ ^ 2 * eightK ^ 2 / 2 := by positivity
    nlinarith
  obtain ⟨ρE, hρE, hdEn⟩ := dE_neg (pot_smooth s 1 0) hneg
  -- 极限
  have hg := curveV_zero hM538
  have hpair := pair_tendsto hg
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (curveV (codeQ + δ))) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp hpair
  have hZ := curve_tendsto hg
  have hΨ := cΨ_vd_contAt.tendsto.comp hpair
  rw [cΨ_vd_q0] at hΨ
  have hFx := Fd_tendsto (w := fun _ => (0 : ℝ)) (s1 := s) (s2 := 1) hε hF1' hF2'
    tendsto_const_nhds hg (d := wx) rfl
  have hdE := dE_tendsto (pot_smooth s 1 0) hg
  have hG3 := dG3_tendsto hg
  have hmC : Tendsto (fun δ => muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    have := ((hdE.neg).div hG3 dG3_lim_pos.ne').div_const 2
    simpa [muC, dG3] using this
  have hG_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (cpt (codeQ + δ) (curveV (codeQ + δ))))
      (hB (cpt (codeQ + δ) (curveV (codeQ + δ)))) (hH (cpt (codeQ + δ) (curveV (codeQ + δ))))
      (hE (cpt (codeQ + δ) (curveV (codeQ + δ)))) (hC (cpt (codeQ + δ) (curveV (codeQ + δ))))
      (hS (cpt (codeQ + δ) (curveV (codeQ + δ)))) := by
    filter_upwards [hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))]
      with δ hδ
    exact (hcb _ _ hδ).2
  have hmD : Tendsto (fun δ => muD s 1 0 (codeQ + δ) (curveV (codeQ + δ)) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    have hsum : Tendsto (fun δ => 10 * (|Fd s 1 0 (cpt (codeQ + δ) (curveV (codeQ + δ))) wx| +
        |muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)) / 2|)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (hFx.abs.add hmC.abs).const_mul 10
      simpa using this
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hG_ev] with δ hGδ
    set p := cpt (codeQ + δ) (curveV (codeQ + δ))
    have g1 := d23_x_ge hGδ
    have he := prod_gt hGδ.ph hGδ.pe hGδ.lh hGδ.le
    have g2 := d12_x_small hGδ
    have hpos : 0 < d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (1 / 2) 0 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_two]
    unfold muD
    rw [abs_div, abs_neg, abs_of_pos hpos]
    have hnum : |Fd s 1 0 p wx + 2 * muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)) *
        d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0| ≤
        |Fd s 1 0 p wx| + 2 * |muC s 1 0 (codeQ + δ) (curveV (codeQ + δ))| * 0.12 := by
      calc _ ≤ |Fd s 1 0 p wx| + |2 * muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)) *
            d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_two]
          have := abs_nonneg (muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)))
          nlinarith
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hpos]
    have hm := abs_nonneg (muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)))
    have hf := abs_nonneg (Fd s 1 0 p wx)
    rw [abs_div, abs_two]
    nlinarith
  have hWA := wA_ev hM535 hs one_pos le_rfl (tendsto_const_nhds (x := (0 : ℝ))) hZ hmC hη
  have hWB := wB_ev hM535 hs one_pos le_rfl (tendsto_const_nhds (x := (0 : ℝ))) hZ hmC hη
  have hρ : 0 < min ρx (min ε1 ε2) := lt_min hρx hε
  filter_upwards [hM538.2.1,
    hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    hpair.eventually (Metric.ball_mem_nhds _ hρE),
    hp.eventually (Metric.ball_mem_nhds base hρ), hZ.eventually (Metric.ball_mem_nhds optEight hρO),
    hΨ.eventually (lt_mem_nhds psi1_pos), hG3.eventually (lt_mem_nhds dG3_lim_pos),
    hmC.eventually (Metric.ball_mem_nhds (0 : ℝ) hη),
    hmD.eventually (Metric.ball_mem_nhds (0 : ℝ) hη), hWA, hWB] with δ h538 hb hbE hpd hzd hψd
    hG3d hmCd hmDd hwa hwb
  obtain ⟨hV0, hUV, -⟩ := h538
  have hb' : ((codeQ + δ, curveV (codeQ + δ)) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r := hb
  obtain ⟨hD, hG⟩ := hcb _ _ hb'
  have hM : 0 < codeQ + δ := hD.1
  obtain ⟨c1, -⟩ := curve_contacts hG hM hD.2.1 hD.2.2.1
  have hpd' : dist (cpt (codeQ + δ) (curveV (codeQ + δ))) base < min ρx (min ε1 ε2) := hpd
  have hin : cpt (codeQ + δ) (curveV (codeQ + δ)) ∈ Metric.ball base (min ε1 ε2) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hpd' (min_le_right _ _))
  have hd1 : DifferentiableAt ℝ (F (softExp s)) (cpt (codeQ + δ) (curveV (codeQ + δ))) :=
    (hF1'.contDiffAt (Metric.isOpen_ball.mem_nhds hin)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (F (softExp 1)) (cpt (codeQ + δ) (curveV (codeQ + δ))) :=
    (hF2'.contDiffAt (Metric.isOpen_ball.mem_nhds hin)).differentiableAt (by norm_num)
  have hFxδ : Fd s 1 0 (cpt (codeQ + δ) (curveV (codeQ + δ))) wx < 0 :=
    hFxn _ (lt_of_lt_of_le hpd' (min_le_left _ _)) 0 (by simpa using hρx)
      (by simp only [cpt]; rw [hUV]; linarith)
  have hdEδ : deriv (curveEnergy (pot s 1 0) (codeQ + δ)) (curveV (codeQ + δ)) < 0 :=
    hdEn _ _ hbE hV0
  have hhb : hH (cpt (codeQ + δ) (curveV (codeQ + δ))) ≤
      hB (cpt (codeQ + δ) (curveV (codeQ + δ))) := by
    simp only [hH, hB, cpt]; rw [hUV]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
  have h0 := right_Qp hG hM hUV hV0 c1
  have hmCd' : |muC s 1 0 (codeQ + δ) (curveV (codeQ + δ)) / 2| < η := by
    have := hmCd; rw [Real.dist_eq, sub_zero] at this; exact this
  have hmDd' : |muD s 1 0 (codeQ + δ) (curveV (codeQ + δ)) / 2| < η := by
    have := hmDd; rw [Real.dist_eq, sub_zero] at this; exact this
  have h := three_at hs one_pos le_rfl hball hb' hodd hd1 hd2 hUV hFxδ hψd.ne' hdEδ hG3d h0 hhb
    hzd ⟨hwa.1.1, hwa.2.1, hwb.1.1, hwb.2.1⟩ ⟨hmCd', hmDd'⟩
    ⟨hwa.1.2, hwa.2.2, hwb.1.2, hwb.2.2⟩
  rwa [pot_zero] at h

end Sphere.Work.M542
