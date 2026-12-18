import SphereWork.M529.Core.Global
import SphereWork.M529.Core.Nondeg
import SphereWork.M529.Core.Sym

/-!
# M529：一般的有限罚项延拓

设 `Z` 是约束极小者，约束极小者在全等意义下唯一，`Z` 带正接触乘子，
活跃边微分满行秩或满列秩，且 `Z` 具有给定几何类型。则对所有足够大的罚项指数 `H`，
带罚项势的能量有唯一的全局最低全等类，它非退化且与 `Z` 同类型。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-! ## 带罚项势的导数 -/

theorem capped_deriv {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) {M c H : ℝ}
    (hH : H ≠ 0) (t : ℝ) :
    HasDerivAt (cappedPot f M c H) (f1 t + c * Real.exp (H * (t - M))) t := by
  have h := (((hasDerivAt_id t).sub_const M).const_mul H).exp.const_mul (c / H)
  refine (hf t).add (h.congr_deriv ?_)
  simp only [id]
  field_simp

theorem capped_deriv2 {f1 f2 : ℝ → ℝ} (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) {M c H : ℝ} (t : ℝ) :
    HasDerivAt (fun t => f1 t + c * Real.exp (H * (t - M)))
      (f2 t + c * H * Real.exp (H * (t - M))) t := by
  have h := (((hasDerivAt_id t).sub_const M).const_mul H).exp.const_mul c
  refine (hf1 t).add (h.congr_deriv ?_)
  simp only [id]
  ring

theorem capped_contDiff {f : ℝ → ℝ} (hfc : ContDiff ℝ 2 f) (M c H : ℝ) :
    ContDiff ℝ 2 (cappedPot f M c H) := by
  unfold cappedPot
  exact hfc.add (contDiff_const.mul ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp))

/-! ## 能量的不变性 -/

theorem EH_shape {f : ℝ → ℝ} {M c H : ℝ} {X Y : Points 7} (h : shape X = shape Y) :
    EH f M c H X = EH f M c H Y :=
  energy_eq_of_shape_eq _ (fun x y => by unfold dot; rw [real_inner_comm])
    (fun Q x y => by unfold dot; rw [Q.inner_map_map]) h

theorem isLocalMin_of_ball {F : Vec 11 → ℝ} {r : ℝ} {x : Vec 11} (hx : ‖x‖ < r)
    (hmin : minimizesBall F r x) : IsLocalMin F x := by
  have hball : Metric.ball x (r - ‖x‖) ∈ 𝓝 x := Metric.ball_mem_nhds x (by linarith)
  filter_upwards [hball] with z hz
  apply hmin.2
  rw [Metric.mem_ball, dist_eq_norm] at hz
  calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ r := by linarith

theorem hessAt_add_const {G : Vec 11 → ℝ} (K : ℝ) (x w : Vec 11) :
    hessAt (fun y => G y + K) x w = hessAt G x w := by
  unfold hessAt
  have : fderiv ℝ (fun y => G y + K) = fderiv ℝ G := funext fun y => fderiv_add_const K
  rw [this]

theorem config_of_shape {X Y : Points 7} (hY : Configuration Y) (h : shape X = shape Y) :
    Configuration X := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  refine ⟨fun i j hij => σ.injective (hY.1 (Q.injective ?_)), fun i => ?_⟩
  · rw [← hQ, ← hQ]; exact hij
  · rw [hQ, Q.norm_map]; exact hY.2 _

/-! ## 固定罚项指数 -/

section step
variable {f : ℝ → ℝ} {M c H : ℝ} {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7}

/-- 截面坐标中的罚项函数。 -/
abbrev Fpen (f : ℝ → ℝ) (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M c H : ℝ) :
    Vec 11 → ℝ :=
  highPenalty (fun x => Energy (dot f) (chartMap Z L x)) (aOf (chartMap Z L) M) c H

theorem Fpen_eq (x : Vec 11) :
    Fpen f Z L M c H x = EH f M c H (chartMap Z L x) + c / H * offK H :=
  highPenalty_eq (chartMap Z L) f M c H x

/-- 全局最低全等类唯一，且对应球内唯一最低点。 -/
theorem unique_step (hfcont : Continuous f) (hZc : Configuration Z)
    (hn : ∀ z, normalSlice Z (L z)) {r rs : ℝ} (hrs : rs ≤ r) {x0 : Vec 11}
    (huniq0 : ∀ z, minimizesBall (Fpen f Z L M c H) r z → z = x0)
    (hfree : ∀ Y ∈ KP, EH f M c H Y ≤ EH f M c H Z → Function.Injective Y)
    (hloc : ∀ Y, Minimum (dot (cappedPot f M c H)) Y →
      ∃ z : Vec 11, ‖z‖ < rs ∧ shape (chartMap Z L z) = shape Y) :
    ‖x0‖ < rs ∧ UniqueMin (cappedPot f M c H) (chartMap Z L x0) := by
  obtain ⟨⟨Y0, hY0⟩, hK⟩ := min_of_free hfcont hZc hfree
  have key : ∀ Y, Minimum (dot (cappedPot f M c H)) Y →
      ‖x0‖ < rs ∧ shape (chartMap Z L x0) = shape Y := by
    intro Y hY
    obtain ⟨z, hz, hsh⟩ := hloc Y hY
    have hball : minimizesBall (Fpen f Z L M c H) r z := by
      refine ⟨by linarith, fun z' _ => ?_⟩
      rw [Fpen_eq, Fpen_eq, EH_shape hsh]
      have := (hK Y hY).2 (chartMap Z L z') (fun i => chartMap_norm hZc.2 hn z' i)
      linarith
    have hzx := huniq0 z hball
    subst hzx
    exact ⟨hz, hsh⟩
  obtain ⟨hx0, hsh0⟩ := key Y0 hY0
  have hXc : Configuration (chartMap Z L x0) := config_of_shape hY0.1 hsh0
  refine ⟨hx0, ⟨hXc, fun Y' hY' => ?_⟩, fun Y hY => (key Y hY).2.symm⟩
  have h := hY0.2 Y' hY'
  have he : EH f M c H (chartMap Z L x0) = EH f M c H Y0 := EH_shape hsh0
  simp only [EH] at he
  rw [he]
  exact h

/-- 球内最低点处坐标海森矩阵正定推出非退化。 -/
theorem nondeg_step {f1 f2 : ℝ → ℝ} (hfc : ContDiff ℝ 2 f) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) (hH : H ≠ 0) (hZ : UnitPoints Z)
    (hn : ∀ z, normalSlice Z (L z)) {r : ℝ} {x0 : Vec 11} (hx0r : ‖x0‖ < r)
    (hsmall : ∀ i, ‖L x0 i‖ < 1)
    (htr : ∀ v, Tangent (chartMap Z L x0) v →
      ∃ w : Vec 11, ∃ ω : E, v = fderiv ℝ (chartMap Z L) x0 w + rot (chartMap Z L x0) ω)
    (hmin0 : minimizesBall (Fpen f Z L M c H) r x0)
    (hhess0 : ∀ v, v ≠ 0 → 0 < hessAt (Fpen f Z L M c H) x0 v) :
    Nondegenerate (cappedPot f M c H) (chartMap Z L x0) := by
  have hFfun : Fpen f Z L M c H = fun x => EH f M c H (chartMap Z L x) + c / H * offK H :=
    funext fun x => Fpen_eq x
  have hmin : IsLocalMin (fun x => Energy (dot (cappedPot f M c H)) (chartMap Z L x)) x0 := by
    have h := isLocalMin_of_ball hx0r hmin0
    rw [hFfun] at h
    filter_upwards [h] with z hz
    have hz' : EH f M c H (chartMap Z L x0) + c / H * offK H ≤
        EH f M c H (chartMap Z L z) + c / H * offK H := hz
    simp only [EH] at hz'
    linarith
  refine nondeg_gen (φ := chartMap Z L) (fun x i => chartMap_norm hZ hn x i)
    (capped_contDiff hfc M c H) (capped_deriv hf hH) (capped_deriv2 hf1)
    (chartMap_contDiffAt Z L hsmall) htr hmin (fun w hw => ?_)
  have h := hhess0 w hw
  rw [hFfun, hessAt_add_const] at h
  exact h

end step

/-! ## 主结论 -/

/-- 一般的有限罚项延拓。 -/
theorem finite_penalty (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512)
    {f f1 f2 : ℝ → ℝ} (hfc : ContDiff ℝ 2 f) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {M c : ℝ} (hM : M < 1) (hc : 0 < c)
    {Z : Points 7} (hZ : capMin f M Z) (hfull : FullRank Z)
    (huniq : ∀ X : Points 7, Configuration X → capMin f M X → shape X = shape Z)
    (hpc : positiveContact7 Z M f) (hrank : RowFull Z M ∨ ColFull Z M)
    {G : Set (E → E)} {Ls : List ℕ} (htype : HasType Z G Ls) :
    ∀ᶠ H in atTop, ∃ X : Points 7, regularMin (cappedPot f M c H) X ∧ HasType X G Ls := by
  have hZc := hZ.1
  have hfcont : Continuous f := hfc.continuous
  obtain ⟨L, hinj, hrange⟩ := shape_coordinates hZc hfull
  have hn : ∀ z, normalSlice Z (L z) := normal_of_range hrange
  obtain ⟨y, h1, h2⟩ := contact_penalty hM509 hc hZc hfull hinj hrange hpc hrank
  have hpen := penaltyOK_of hfc hf hf1 hc hZ.2.1 h1 h2
  obtain ⟨r, hr, hev⟩ := hM512 11 49 _ _ c y hpen
  obtain ⟨rT, hrT, htr⟩ := transversal hZc hfull hinj hrange
  obtain ⟨r501, δ501, hr501, -, h501, -⟩ := hM501 7 Z G Ls hZc hfull htype
  obtain ⟨K, hKpos, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  set nL := ‖L.toContinuousLinearMap‖ with hnL
  set C : ℝ := (K : ℝ) with hCdef
  have hCnn : 0 ≤ C := K.2
  have hnLnn : 0 ≤ nL := norm_nonneg _
  have hC : ∀ x, ‖x‖ ≤ C * ‖L x‖ := fun x => hK.le_mul_norm (map_zero L) x
  have hLb : ∀ x, ‖L x‖ ≤ nL * ‖x‖ := fun x => L.toContinuousLinearMap.le_opNorm x
  set rs := min (min rT r) (min (1 / (nL + 1)) (min (r / (C * nL + 1)) (r501 / (nL + 1))))
    with hrsdef
  have hrs : 0 < rs := by
    refine lt_min (lt_min hrT hr) (lt_min (by positivity) (lt_min (by positivity) ?_))
    positivity
  obtain ⟨δc, hδc, hchart⟩ := local_chart hZc hfull hinj hn hrs
  filter_upwards [hev, localize hM507 hfcont hc hM hZ huniq hδc,
    collision_free hfcont hc hM hZ.2.1, eventually_gt_atTop 0] with H hH hloc hfree hHpos
  obtain ⟨x0, hx0r, hmin0, huniq0, hhess0⟩ := hH
  have hloc' : ∀ Y, Minimum (dot (cappedPot f M c H)) Y →
      ∃ z : Vec 11, ‖z‖ < rs ∧ shape (chartMap Z L z) = shape Y := by
    intro Y hY
    obtain ⟨W, hWs, hWc, hWd⟩ := hloc Y hY
    obtain ⟨R, z, hz, hWz⟩ := hchart W hWc hWd
    refine ⟨z, hz, ?_⟩
    rw [← hWs]
    refine (shape_eq_iff _ _).mpr ⟨R.symm, Equiv.refl _, fun i => ?_⟩
    rw [Equiv.refl_apply, hWz i, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hrsr : rs ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨hx0, huniqmin⟩ := unique_step hfcont hZc hn hrsr huniq0 hfree hloc'
  -- 各项小量
  have hx0T : ‖x0‖ < rT := lt_of_lt_of_le hx0 ((min_le_left _ _).trans (min_le_left _ _))
  have hx01 : ‖x0‖ < 1 / (nL + 1) :=
    lt_of_lt_of_le hx0 ((min_le_right _ _).trans (min_le_left _ _))
  have hx0C : ‖x0‖ < r / (C * nL + 1) :=
    lt_of_lt_of_le hx0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hx05 : ‖x0‖ < r501 / (nL + 1) :=
    lt_of_lt_of_le hx0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : ∀ i, ‖L x0 i‖ < 1 := by
    intro i
    have h := hLb x0
    have hb : nL * ‖x0‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hx01
      nlinarith [norm_nonneg x0]
    exact lt_of_le_of_lt ((norm_le_pi_norm (L x0) i).trans h) hb
  -- 非退化
  have hnd := nondeg_step hfc hf hf1 hHpos.ne' hZc.2 hn hx0r hsmall (htr x0 hx0T).2 hmin0
    hhess0
  -- 类型
  have hCx0 : C * ‖L x0‖ ≤ r := by
    have h := hLb x0
    rw [lt_div_iff₀ (by positivity)] at hx0C
    have : C * ‖L x0‖ ≤ C * nL * ‖x0‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hCnn
    nlinarith [norm_nonneg x0, mul_nonneg hCnn hnLnn]
  have hfix := fixed_of_unique hrange (F := Fpen f Z L M c H)
    (fun x x' hs => by rw [Fpen_eq, Fpen_eq, EH_shape hs]) hC hCx0 hmin0 huniq0
  have hLx0 : ‖L x0‖ < r501 := by
    have h := hLb x0
    rw [lt_div_iff₀ (by positivity)] at hx05
    nlinarith [norm_nonneg x0]
  exact ⟨chartMap Z L x0, ⟨huniqmin, hnd⟩, (h501 (L x0) hfix hLx0).2⟩

end Sphere.Work.M529
