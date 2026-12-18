import SphereWork.M542.WLim

/-!
# M542：基点的连续性、近端边比较与曲线中点

`inHalf` 关于参数连续，在编码参数处等于 `optEight`；曲线点在小放宽量时满足数值界并趋于编码点。
跨环正号项对第一个高度严格递减；曲线左端下层高度小于 `√M`；曲线中点处 `curveU M v > v`。
本文件取自本人已合并的 `SphereWork/M543/Bases.lean`、`Facts.lean`、`Anti.lean`（PR #831）
与 `SphereWork/M544/Mid.lean`（PR #832）中的相应引理。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem xyz_eq_sum (x y z : ℝ) :
    xyz x y z = x • xyz 1 0 0 + y • xyz 0 1 0 + z • xyz 0 0 1 := by
  apply PiLp.ext; intro k
  fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]

theorem continuous_xyz {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun p => xyz (f p) (g p) (h p)) := by
  have e : (fun p => xyz (f p) (g p) (h p)) =
      fun p => f p • xyz 1 0 0 + g p • xyz 0 1 0 + h p • xyz 0 0 1 :=
    funext fun p => xyz_eq_sum _ _ _
  rw [e]
  fun_prop

theorem ring8_continuous :
    Continuous (fun p : P4 => ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) := by
  have c1 := cont_hA; have c2 := cont_hB; have c3 := cont_hH; have c4 := cont_hE
  have c5 := cont_hC; have c6 := cont_hS
  have r1 : Continuous fun p => R (hA p) := cont_R.comp cont_hA
  have r2 : Continuous fun p => R (hB p) := cont_R.comp cont_hB
  have r3 : Continuous fun p => R (hH p) := cont_R.comp cont_hH
  have r4 : Continuous fun p => R (hE p) := cont_R.comp cont_hE
  have k0 : Continuous fun _ : P4 => (0 : ℝ) := continuous_const
  refine continuous_pi fun i => ?_
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuous_xyz r1 k0 c1
  · exact continuous_xyz (r2.mul c5) (r2.mul c6) c2.neg
  · exact continuous_xyz k0 r3 c3
  · exact continuous_xyz (r4.mul c6).neg (r4.mul c5) c4.neg
  · exact continuous_xyz r1.neg k0 c1
  · exact continuous_xyz (r2.mul c5).neg (r2.mul c6).neg c2.neg
  · exact continuous_xyz k0 r3.neg c3
  · exact continuous_xyz (r4.mul c6) (r4.mul c5).neg c4.neg

theorem inHalf_continuous :
    Continuous (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : (fun p : P4 => inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p => ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := funext inHalf_hgt
  rw [h]
  exact ring8_continuous

theorem inHalf_base : inHalf codeQ 0 0 0 = optEight := by
  funext j
  fin_cases j <;> simp [inHalf, optEight] <;> congr 1 <;> ring

theorem R_lt_R {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ^ 2 < 1) : R y < R x := by
  unfold R
  apply Real.sqrt_lt_sqrt (by nlinarith)
  nlinarith

/-- 跨环正号项对第一个高度严格递减。 -/
theorem Qp_lt {x y j c : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ^ 2 < 1) (hj : 0 < j)
    (hc : 0 ≤ c) : Qp y j c < Qp x j c := by
  unfold Qp
  have h1 := R_lt_R hx.le hxy hy
  have h2 : 0 ≤ R j := R_nonneg j
  have h3 : R y * R j * c ≤ R x * R j * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le h2) hc
  nlinarith

/-- 左端曲线点下层高度小于 `√M`。 -/
theorem cd_lt_sqrt {M : ℝ} (hM : codeQ < M) : cd M 0 < Real.sqrt M := by
  have hq := q_pos
  have hM0 : 0 < M := lt_trans hq hM
  have hsM := Real.sq_sqrt hM0.le
  have hs0 := Real.sqrt_pos.mpr hM0
  have hb : cb M 0 = Real.sqrt M := cb_zero M
  have he : ce M 0 = Real.sqrt M := ce_zero M
  have hk : ck M 0 = 2 * M * Real.sqrt M / (1 + M) := by
    rw [ck, hb, he]; ring
  have hkpos : 0 < ck M 0 := by rw [hk]; positivity
  unfold cd
  rw [sub_lt_iff_lt_add, add_comm]
  apply Real.sqrt_lt' (by positivity) |>.mpr
  rw [cr, hb, he, hk]
  have hpoly : 0 < 7 * M ^ 2 + 2 * M - 1 := by nlinarith [q_poly]
  rw [show (2 * M * Real.sqrt M / (1 + M) + Real.sqrt M) ^ 2 =
    (2 * M * Real.sqrt M / (1 + M)) ^ 2 + 4 * M ^ 2 / (1 + M) + M by
      field_simp
      ring_nf
      rw [show Real.sqrt M ^ 2 = M from hsM]
      ring]
  have hden : 0 < 1 + M := by linarith
  rw [hsM]
  have : 1 - 3 * M < 4 * M ^ 2 / (1 + M) := by
    rw [lt_div_iff₀ hden]; nlinarith
  linarith

theorem inHalf_tendsto {p : ℝ → P4} (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 base)) :
    Tendsto (fun δ => inHalf (p δ).1 (p δ).2.1 (p δ).2.2.1 (p δ).2.2.2) (𝓝[>] (0 : ℝ))
      (𝓝 optEight) := by
  have h := (inHalf_continuous.tendsto base).comp hp
  simp only [base] at h
  rw [inHalf_base] at h
  exact h

theorem M_lt_one : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeQ + δ < 1 := by
  have hq := q_bounds
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 - codeQ := eventually_lt_nhds (by linarith)
  filter_upwards [nhdsWithin_le_nhds h] with δ hδ
  linarith

/-- 反棱柱的跨环近端边严格小于 `M`。 -/
theorem anti_Qp_lt {M : ℝ} (hM : codeQ < M) (hM1 : M < 1) :
    Qp (Real.sqrt M) (Real.sqrt M) (Real.sqrt 2 / 2) < M := by
  have hq := q_pos
  have hM0 : 0 < M := lt_trans hq hM
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hRR : R (Real.sqrt M) * R (Real.sqrt M) = 1 - M := by
    rw [← sq, R_sq (by rw [Real.sq_sqrt hM0.le]; linarith), Real.sq_sqrt hM0.le]
  unfold Qp
  rw [hRR, ← sq, Real.sq_sqrt hM0.le]
  have h := q_half
  nlinarith

theorem curveV_zero (hM538 : M538) :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hM538.1.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem pair_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => ((codeQ + δ, g δ) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (codeQ, 0)) := by
  have h1 : Tendsto (fun δ : ℝ => codeQ + δ) (𝓝[>] (0 : ℝ)) (𝓝 codeQ) := by
    have hc : Continuous (fun δ : ℝ => codeQ + δ) := continuous_const.add continuous_id
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact h1.prodMk_nhds hg

/-- 小放宽量时曲线点满足数值界，`M`、`cr`、`cd` 都为正。 -/
theorem curve_point_facts {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (cpt (codeQ + δ) (g δ))) (hB (cpt (codeQ + δ) (g δ)))
      (hH (cpt (codeQ + δ) (g δ))) (hE (cpt (codeQ + δ) (g δ))) (hC (cpt (codeQ + δ) (g δ)))
      (hS (cpt (codeQ + δ) (g δ))) ∧ 0 < codeQ + δ ∧ 0 < cr (codeQ + δ) (g δ) ∧
      0 < cd (codeQ + δ) (g δ) := by
  have ht := pair_tendsto hg
  filter_upwards [ht.eventually curve_good, ht.eventually curve_dom] with δ h1 h2
  exact ⟨h1, h2⟩

theorem curve_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => alongCurve (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 optEight) := by
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp (pair_tendsto hg)
  have h2 := inHalf_tendsto hp
  exact h2

theorem inHalf_zero (M : ℝ) : inHalf M 0 0 0 = ring8 (Real.sqrt M) (Real.sqrt M) (Real.sqrt M)
    (Real.sqrt M) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  rw [inHalf_ring8]
  simp

/-- 编码点附近成立的性质沿整段曲线成立。 -/
theorem curve_uniform (hM538 : M538) {P : ℝ → ℝ → Prop}
    (hP : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), P p.1 p.2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v, 0 ≤ v → v ≤ curveV (codeQ + δ) → P (codeQ + δ) v := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), curveV (codeQ + δ) < ε :=
    (curveV_zero hM538).eventually (eventually_lt_nhds hε)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε := nhdsWithin_le_nhds (eventually_lt_nhds hε)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with δ hV hδ hδ0
  intro v hv0 hvV
  have hδ0' : 0 < δ := hδ0
  have hd : dist (codeQ + δ, v) (codeQ, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero,
      abs_of_pos hδ0', abs_of_nonneg hv0]
    exact max_lt hδ (lt_of_le_of_lt hvV hV)
  exact hball hd

theorem cd_continuous (M : ℝ) : Continuous (fun v => cd M v) := by
  unfold cd cr ck cb ce
  fun_prop

/-- 曲线中点处 `curveU M v > v`。 -/
theorem u_gt_v {M V : ℝ} (hqM : codeQ < M) (hV0 : 0 < V)
    (hV : V = curveV M) (hcd : ∀ v, 0 ≤ v → v ≤ V → 0 < cd M v) :
    V / 2 < curveU M (V / 2) := by
  have hM0 : 0 < M := lt_trans q_pos hqM
  have hsM := Real.sqrt_pos.mpr hM0
  set g : ℝ → ℝ := fun v => curveU M v - v with hg
  have hg0 : 0 < g 0 := by
    simp only [hg, sub_zero, curveU_eq]
    apply Real.log_pos
    rw [lt_div_iff₀ (hcd 0 le_rfl hV0.le), one_mul]
    exact cd_lt_sqrt hqM
  have hcont : ContinuousOn g (Set.Icc 0 (V / 2)) := by
    have h1 : ContinuousOn (fun v => Real.sqrt M / cd M v) (Set.Icc 0 (V / 2)) :=
      continuousOn_const.div (cd_continuous M).continuousOn
        (fun v hv => (hcd v hv.1 (by linarith [hv.2])).ne')
    have h2 : ContinuousOn (fun v => Real.log (Real.sqrt M / cd M v)) (Set.Icc 0 (V / 2)) :=
      h1.log (fun v hv => (div_pos hsM (hcd v hv.1 (by linarith [hv.2]))).ne')
    simp only [hg, curveU_eq]
    exact h2.sub continuousOn_id
  by_contra hcon
  rw [not_lt] at hcon
  have hle : g (V / 2) ≤ 0 := by simp only [hg]; linarith
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ V / 2) hcont
    ⟨hle, hg0.le⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact absurd hgv hg0.ne'
  have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hmem : v ∈ {w : ℝ | 0 < w ∧ curveU M w = w} := by
    refine ⟨hvpos, ?_⟩
    simp only [hg] at hgv
    linarith
  have hinf : curveV M ≤ v := csInf_le ⟨0, fun w hw => hw.1.le⟩ hmem
  linarith [hv.2]

/-- 跨环正号项的交叉比较。 -/
theorem Qp_cross {M A B s : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hB : 1 ≤ B) (hAB : B < A)
    (hs : 0 < s) (hA2 : M * A ^ 2 < 1) (hB2 : M * B ^ 2 < 1) :
    Qp (Real.sqrt M * A) (Real.sqrt M / B) s < Qp (Real.sqrt M / A) (Real.sqrt M * B) s := by
  have hA : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hsM := Real.sq_sqrt hM0.le
  have hsMp := Real.sqrt_pos.mpr hM0
  have hR1 : R (Real.sqrt M * A) * R (Real.sqrt M / B) =
      Real.sqrt ((1 - M * A ^ 2) * (1 - M / B ^ 2)) := by
    rw [R_mul_R (by rw [mul_pow, hsM]; linarith)]
    congr 1
    rw [mul_pow, div_pow, hsM]
  have hR2 : R (Real.sqrt M / A) * R (Real.sqrt M * B) =
      Real.sqrt ((1 - M / A ^ 2) * (1 - M * B ^ 2)) := by
    rw [R_mul_R (by rw [div_pow, hsM, div_le_one (by positivity)]; nlinarith)]
    congr 1
    rw [mul_pow, div_pow, hsM]
  have hA1 : 1 < A := lt_of_le_of_lt hB hAB
  have hB2' : M / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hkey : (1 - M * A ^ 2) * (1 - M / B ^ 2) < (1 - M / A ^ 2) * (1 - M * B ^ 2) := by
    have he : (1 - M / A ^ 2) * (1 - M * B ^ 2) - (1 - M * A ^ 2) * (1 - M / B ^ 2) =
        M * (A ^ 2 - B ^ 2) * (A ^ 2 * B ^ 2 + 1 - M * (A ^ 2 + B ^ 2)) / (A ^ 2 * B ^ 2) := by
      field_simp
      ring
    have hpos : 0 < M * (A ^ 2 - B ^ 2) * (A ^ 2 * B ^ 2 + 1 - M * (A ^ 2 + B ^ 2)) /
        (A ^ 2 * B ^ 2) := by
      apply div_pos _ (by positivity)
      apply mul_pos (mul_pos hM0 (by nlinarith))
      nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hA1.le (n := 2)))
        (sub_nonneg.mpr (one_le_pow₀ hB (n := 2)))]
    linarith
  have hsq : Real.sqrt ((1 - M * A ^ 2) * (1 - M / B ^ 2)) <
      Real.sqrt ((1 - M / A ^ 2) * (1 - M * B ^ 2)) :=
    Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) hkey
  unfold Qp
  rw [hR1, hR2]
  have hprod : Real.sqrt M * A * (Real.sqrt M / B) = M * (A / B) := by
    field_simp; rw [hsM]
  have hprod2 : Real.sqrt M / A * (Real.sqrt M * B) = M * (B / A) := by
    field_simp; rw [hsM]
  rw [hprod, hprod2]
  have hBA : B / A < A / B := by
    rw [div_lt_div_iff₀ hA hB0]; nlinarith
  nlinarith [mul_lt_mul_of_pos_left hBA hM0]

theorem Qp_symm (i j c : ℝ) : Qp i j c = Qp j i c := by unfold Qp; ring

end Sphere.Work.M542
