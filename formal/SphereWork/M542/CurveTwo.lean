import SphereWork.M542.WEv

/-!
# M542：两条近端约束活跃的曲线点（小放宽量）

对趋于零的曲线参数 `g δ`，在两条近端边活跃、`u > v ≥ 0`、两条非活跃近端边严格小于 `M`、
曲线能量在该点驻定且二阶导数为正、高度二次系数为负的条件下，曲线点在小放宽量时有正接触。
所需的小量（能量偏导、近端乘子、步距二乘子与 `β` 之差、点组与编码点的距离）都由连续性得到。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section lim
variable {s1 s2 ε : ℝ} {w : ℝ → ℝ} {w0 : ℝ} {g : ℝ → ℝ}

theorem Fd_tendsto (hε : 0 < ε) (hF1 : ContDiffOn ℝ 2 (F (softExp s1)) (Metric.ball base ε))
    (hF2 : ContDiffOn ℝ 2 (F (softExp s2)) (Metric.ball base ε))
    (hwlim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w0)) (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0))
    {d : P4} (hd : d.1 = 0) :
    Tendsto (fun δ => Fd s1 s2 (w δ) (cpt (codeQ + δ) (g δ)) d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp (pair_tendsto hg)
  have t1 := (fderiv_contAt hε hF1 d).tendsto.comp hp
  have t2 := (fderiv_contAt hε hF2 d).tendsto.comp hp
  rw [fderiv_base_zero hε hF1 d hd] at t1
  rw [fderiv_base_zero hε hF2 d hd] at t2
  have := t1.add (hwlim.mul t2)
  simp only [mul_zero, add_zero] at this
  exact this

/-- 数值界下两个近端乘子不超过能量偏导之和的 `50` 倍。 -/
theorem mu_bound {s1 s2 w : ℝ} {p : P4} (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) :
    |muA s1 s2 w p| ≤ 50 * (|Fd s1 s2 w p wx| + |Fd s1 s2 w p wy|) ∧
      |muB s1 s2 w p| ≤ 50 * (|Fd s1 s2 w p wx| + |Fd s1 s2 w p wy|) :=
  mu_small (lt_of_lt_of_le (mul_pos hG.ph hG.pe) (d23_x_ge hG)) (d23_x_le hG)
    (lt_of_lt_of_le (mul_pos hG.ph hG.pb) (d12_y_ge hG)) (d12_y_le hG) (d23_y_small hG)
    (d12_x_small hG) (det_ge hG)

end lim

/-- 两条近端约束活跃的曲线点在小放宽量时有正接触。 -/
theorem curve_two (hM535 : M535) {s1 s2 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    {w : ℝ → ℝ} {w0 : ℝ} (hw0 : 0 ≤ w0) (hwlim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w0))
    {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hαx : fderiv ℝ (fderiv ℝ (F (softExp s1))) base wx wx +
      w0 * fderiv ℝ (fderiv ℝ (F (softExp s2))) base wx wx < 0)
    (hαy : fderiv ℝ (fderiv ℝ (F (softExp s1))) base wy wy +
      w0 * fderiv ℝ (fderiv ℝ (F (softExp s2))) base wy wy < 0)
    (hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ w δ ∧ 0 ≤ g δ ∧ g δ < curveU (codeQ + δ) (g δ) ∧
      Qp (hA (cpt (codeQ + δ) (g δ))) (hB (cpt (codeQ + δ) (g δ)))
        (hC (cpt (codeQ + δ) (g δ))) < codeQ + δ ∧
      Qp (hA (cpt (codeQ + δ) (g δ))) (hE (cpt (codeQ + δ) (g δ)))
        (hS (cpt (codeQ + δ) (g δ))) < codeQ + δ ∧
      deriv (curveEnergy (pot s1 s2 (w δ)) (codeQ + δ)) (g δ) = 0 ∧
      0 < iteratedDeriv 2 (curveEnergy (pot s1 s2 (w δ)) (codeQ + δ)) (g δ)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      positiveContact (alongCurve (codeQ + δ) (g δ)) (codeQ + δ) (pot s1 s2 (w δ)) := by
  obtain ⟨ε1, hε1, -, hF1⟩ := F_ball (softExp_smooth4 s1)
  obtain ⟨ε2, hε2, -, hF2⟩ := F_ball (softExp_smooth4 s2)
  have hε : 0 < min ε1 ε2 := lt_min hε1 hε2
  have hF1' : ContDiffOn ℝ 2 (F (softExp s1)) (Metric.ball base (min ε1 ε2)) :=
    (hF1.of_le (by norm_num)).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hF2' : ContDiffOn ℝ 2 (F (softExp s2)) (Metric.ball base (min ε1 ε2)) :=
    (hF2.of_le (by norm_num)).mono (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨ρx, hρx, hFxn⟩ := Fx_neg2 hε hF1' hF2' (F_negswap _) (F_negswap _) hαx
  obtain ⟨ρy, hρy, hFyn⟩ := Fy_neg2 hε hF1' hF2' (F_swap _) (F_swap _) hαy
  obtain ⟨ρO, η, hρO, hη, hodd⟩ := odd_pos hM535 hs1 hs2
  obtain ⟨r, hr, hball⟩ := curve_ball
  have hcb : ∀ M v, ((M, v) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r → CDom (M, v) ∧
      Good (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v)) (hC (cpt M v))
        (hS (cpt M v)) := fun M v h => hball (M, v) h
  have hpair := pair_tendsto hg
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp hpair
  have hZ := curve_tendsto hg
  have hΨ := cΨ_vd_contAt.tendsto.comp hpair
  rw [cΨ_vd_q0] at hΨ
  have hFx := Fd_tendsto (w := w) (s1 := s1) (s2 := s2) hε hF1' hF2' hwlim hg (d := wx) rfl
  have hFy := Fd_tendsto (w := w) (s1 := s1) (s2 := s2) hε hF1' hF2' hwlim hg (d := wy) rfl
  have hsum : Tendsto (fun δ => 25 * (|Fd s1 s2 (w δ) (cpt (codeQ + δ) (g δ)) wx| +
      |Fd s1 s2 (w δ) (cpt (codeQ + δ) (g δ)) wy|)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (hFx.abs.add hFy.abs).const_mul 25
    simpa using this
  have hG_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (cpt (codeQ + δ) (g δ)))
      (hB (cpt (codeQ + δ) (g δ))) (hH (cpt (codeQ + δ) (g δ))) (hE (cpt (codeQ + δ) (g δ)))
      (hC (cpt (codeQ + δ) (g δ))) (hS (cpt (codeQ + δ) (g δ))) := by
    filter_upwards [hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))]
      with δ hδ
    exact (hcb (codeQ + δ) (g δ) hδ).2
  have hmB : Tendsto (fun δ => muB s1 s2 (w δ) (cpt (codeQ + δ) (g δ)) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hG_ev] with δ hGδ
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have := (mu_bound (s1 := s1) (s2 := s2) (w := w δ) hGδ).2
    linarith
  have hmA : Tendsto (fun δ => muA s1 s2 (w δ) (cpt (codeQ + δ) (g δ)) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hG_ev] with δ hGδ
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have := (mu_bound (s1 := s1) (s2 := s2) (w := w δ) hGδ).1
    linarith
  have hWA := wA_ev hM535 hs1 hs2 hw0 hwlim hZ (m := fun _ => 0) tendsto_const_nhds hη
  have hWB := wB_ev hM535 hs1 hs2 hw0 hwlim hZ hmB hη
  have hρ : 0 < min (min ρx ρy) (min ε1 ε2) := lt_min (lt_min hρx hρy) hε
  filter_upwards [hev, hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    hp.eventually (Metric.ball_mem_nhds base hρ),
    hwlim.eventually (Metric.ball_mem_nhds w0 (lt_min hρx hρy)),
    hZ.eventually (Metric.ball_mem_nhds optEight hρO), hΨ.eventually (lt_mem_nhds psi1_pos),
    hmB.eventually (Metric.ball_mem_nhds (0 : ℝ) hη),
    hmA.eventually (Metric.ball_mem_nhds (0 : ℝ) hη), hWA, hWB] with δ hv hb hpd hwd hzd hψd
    hmBd hmAd hwa hwb
  obtain ⟨hw, hg0, hgu, h0, h3, hdE, hE2⟩ := hv
  set M := codeQ + δ
  set v0 := g δ
  set p := cpt M v0 with hpdef
  have hpd' : dist p base < min (min ρx ρy) (min ε1 ε2) := hpd
  have hwd' : |w δ - w0| < min ρx ρy := by rw [← Real.dist_eq]; exact hwd
  have hpu : p.2.1 = curveU M v0 := rfl
  have hpv : p.2.2.1 = v0 := rfl
  have hin : p ∈ Metric.ball base (min ε1 ε2) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hpd' (min_le_right _ _))
  have hd1 : DifferentiableAt ℝ (F (softExp s1)) p :=
    (hF1'.contDiffAt (Metric.isOpen_ball.mem_nhds hin)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (F (softExp s2)) p :=
    (hF2'.contDiffAt (Metric.isOpen_ball.mem_nhds hin)).differentiableAt (by norm_num)
  have hFxδ : Fd s1 s2 (w δ) p wx < 0 :=
    hFxn p (lt_of_lt_of_le hpd' ((min_le_left _ _).trans (min_le_left _ _))) (w δ)
      (lt_of_lt_of_le hwd' (min_le_left _ _)) (by rw [hpu, hpv]; linarith)
  have hFyδ : Fd s1 s2 (w δ) p wy < 0 :=
    hFyn p (lt_of_lt_of_le hpd' ((min_le_left _ _).trans (min_le_right _ _))) (w δ)
      (lt_of_lt_of_le hwd' (min_le_right _ _)) (by rw [hpu, hpv]; linarith)
  have hsM := Real.sqrt_nonneg M
  have hhe : hH p ≤ hE p := by
    simp only [hH, hE, hpdef, cpt]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hsM
  have hhb : hH p ≤ hB p := by
    simp only [hH, hB, hpdef, cpt]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hsM
  have hmBd' : |muB s1 s2 (w δ) p / 2| < η := by
    have := hmBd; rw [Real.dist_eq, sub_zero] at this; exact this
  have hmAd' : |muA s1 s2 (w δ) p / 2| < η := by
    have := hmAd; rw [Real.dist_eq, sub_zero] at this; exact this
  exact two_at hs1 hs2 hw hball hb hodd hd1 hd2 hFxδ hFyδ hψd.ne' hdE hE2 h0 h3 hhe hhb hzd
    ⟨hwa.1.1, hwa.2.1, hwb.1.1, hwb.2.1⟩ ⟨hmBd', hmAd'⟩ ⟨hwa.1.2, hwa.2.2, hwb.1.2, hwb.2.2⟩

end Sphere.Work.M542
