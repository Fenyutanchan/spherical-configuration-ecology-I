import SphereWork.M529.Core.Deriv

/-!
# M529：坐标图与旋转的横截性

截面坐标图在原点的导数为 `L`，其像（法截面）与旋转速度空间直和为切空间。
导数连续，旋转速度对构型连续，故在原点附近的坐标点处，坐标图的导数像与该点的
旋转速度仍张成整个切空间。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

theorem ip3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

/-- 叉积的范数界。 -/
theorem spin_norm_le (w x : E) : ‖spin w x‖ ≤ ‖w‖ * ‖x‖ := by
  have key : ⟪spin w x, spin w x⟫ ≤ ⟪w, w⟫ * ⟪x, x⟫ := by
    simp only [ip3]
    change (w 1 * x 2 - w 2 * x 1) * (w 1 * x 2 - w 2 * x 1) +
      (w 2 * x 0 - w 0 * x 2) * (w 2 * x 0 - w 0 * x 2) +
      (w 0 * x 1 - w 1 * x 0) * (w 0 * x 1 - w 1 * x 0) ≤ _
    nlinarith [sq_nonneg (w 0 * x 0 + w 1 * x 1 + w 2 * x 2)]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow] at key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

theorem rot_sub_norm (X Y : Points 7) (w : E) : ‖rot X w - rot Y w‖ ≤ ‖w‖ * ‖X - Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖spin w (X i) - spin w (Y i)‖ ≤ _
  rw [← map_sub]
  exact (spin_norm_le w _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X - Y) i) (norm_nonneg w))

/-- 截面坐标图沿直线的导数。 -/
theorem chart_line {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {x w : Vec 11}
    (hd : DifferentiableAt ℝ (chartMap Z L) (x + s • w)) :
    HasDerivAt (fun t : ℝ => chartMap Z L (x + t • w)) (fderiv ℝ (chartMap Z L) (x + s • w) w)
      s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  exact hd.hasFDerivAt.comp_hasDerivAt s hl

/-- 坐标图的导数是切向量。 -/
theorem chart_deriv_tangent {Z : Points 7} (hZ : UnitPoints Z) {L : Vec 11 →ₗ[ℝ] Points 7}
    (hn : ∀ z, normalSlice Z (L z)) {x : Vec 11} (hd : DifferentiableAt ℝ (chartMap Z L) x)
    (w : Vec 11) : Tangent (chartMap Z L x) (fderiv ℝ (chartMap Z L) x w) := by
  intro i
  have hd' : DifferentiableAt ℝ (chartMap Z L) (x + (0 : ℝ) • w) := by
    rwa [zero_smul, add_zero]
  have hc := hasDerivAt_point (chart_line hd') i
  have h1 := hc.inner ℝ hc
  have hconst : (fun t : ℝ => ⟪chartMap Z L (x + t • w) i, chartMap Z L (x + t • w) i⟫) =
      fun _ => 1 := by
    funext t
    rw [real_inner_self_eq_norm_sq, chartMap_norm hZ hn, one_pow]
  rw [hconst] at h1
  have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [zero_smul, add_zero] at h0
  have hc2 : ⟪chartMap Z L x i, fderiv ℝ (chartMap Z L) x w i⟫ =
      ⟪fderiv ℝ (chartMap Z L) x w i, chartMap Z L x i⟫ := real_inner_comm _ _
  show ⟪chartMap Z L x i, fderiv ℝ (chartMap Z L) x w i⟫ = 0
  linarith

/-- 原点附近的横截性。 -/
theorem transversal {Z : Points 7} (hZ : Configuration Z) (hfull : FullRank Z)
    {L : Vec 11 →ₗ[ℝ] Points 7} (hinj : Function.Injective L)
    (hrange : Set.range L = {v | normalSlice Z v}) :
    ∃ rT > 0, ∀ x : Vec 11, ‖x‖ < rT →
      DifferentiableAt ℝ (chartMap Z L) x ∧
      ∀ v, Tangent (chartMap Z L x) v →
        ∃ w : Vec 11, ∃ ω : E, v = fderiv ℝ (chartMap Z L) x w + rot (chartMap Z L x) ω := by
  have hn (z : Vec 11) : normalSlice Z (L z) := by
    have h : L z ∈ Set.range L := ⟨z, rfl⟩
    rw [hrange] at h
    exact h
  set φ := chartMap Z L with hφ
  let T0 : Vec 11 × E →ₗ[ℝ] Points 7 :=
    L.comp (LinearMap.fst ℝ _ _) + (rot Z).comp (LinearMap.snd ℝ _ _)
  have hT0 : LinearMap.ker T0 = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz' : L z.1 + rot Z z.2 = 0 := hz
    have hrot : Rotational Z (L z.1) := by
      have : L z.1 = rot Z (-z.2) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hz'
      rw [this]
      exact rot_mem.mp ⟨-z.2, rfl⟩
    have h1 : L z.1 = 0 := normal_rot_zero (hn z.1) hrot
    have h2 : z.1 = 0 := hinj (by rw [h1, map_zero])
    have h3 : rot Z z.2 = 0 := by rw [h1, zero_add] at hz'; exact hz'
    have h4 : z.2 = 0 := rot_inj hfull (by rw [h3, map_zero])
    exact Prod.ext h2 h4
  obtain ⟨K, hKpos, hK⟩ := T0.exists_antilipschitzWith hT0
  have hlow (z : Vec 11 × E) : ‖z‖ ≤ K * ‖T0 z‖ := hK.le_mul_norm (map_zero T0) z
  have hKr : (0 : ℝ) < K := hKpos
  have hC : ContDiffAt ℝ 2 φ 0 := chartMap_contDiffAt Z L (fun i => by simp)
  have hDcont : ContinuousAt (fderiv ℝ φ) 0 :=
    (hC.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hD0 : fderiv ℝ φ 0 = L.toContinuousLinearMap := (chartMap_hasFDerivAt hZ.2 L).fderiv
  have hφ0 : φ 0 = Z := chartMap_zero Z L
  have hη : (0 : ℝ) < 1 / (4 * K) := by positivity
  obtain ⟨r1, hr1, h1⟩ := Metric.continuousAt_iff.mp hDcont (1 / (4 * K)) hη
  obtain ⟨r2, hr2, h2⟩ := Metric.continuousAt_iff.mp hC.continuousAt (1 / (4 * K)) hη
  set nL := ‖L.toContinuousLinearMap‖ with hnL
  have hr3 : 0 < 1 / (nL + 1) := by positivity
  refine ⟨min (min r1 r2) (1 / (nL + 1)), lt_min (lt_min hr1 hr2) hr3, fun x hx => ?_⟩
  have hx1 : ‖x‖ < r1 := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ < r2 := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ < 1 / (nL + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  -- 可微
  have hsmall : ∀ i, ‖L x i‖ < 1 := by
    intro i
    have h := L.toContinuousLinearMap.le_opNorm x
    have hLx : ‖L x i‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) i
    have : nL * ‖x‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hx3
      nlinarith [norm_nonneg x, norm_nonneg L.toContinuousLinearMap]
    change ‖L x i‖ < 1
    calc ‖L x i‖ ≤ ‖L x‖ := hLx
      _ = ‖L.toContinuousLinearMap x‖ := rfl
      _ ≤ nL * ‖x‖ := h
      _ < 1 := this
  have hdiff : DifferentiableAt ℝ φ x :=
    (chartMap_contDiffAt Z L hsmall).differentiableAt (by norm_num)
  refine ⟨hdiff, fun v hv => ?_⟩
  -- 线性映射 `T x`
  let Tx : Vec 11 × E →ₗ[ℝ] Points 7 :=
    (fderiv ℝ φ x).toLinearMap.comp (LinearMap.fst ℝ _ _) + (rot (φ x)).comp (LinearMap.snd ℝ _ _)
  have hdist1 : ‖fderiv ℝ φ x - L.toContinuousLinearMap‖ < 1 / (4 * K) := by
    have := h1 (x := x) (by rwa [dist_zero_right])
    rwa [dist_eq_norm, hD0] at this
  have hdist2 : ‖φ x - Z‖ < 1 / (4 * K) := by
    have := h2 (x := x) (by rwa [dist_zero_right])
    rwa [dist_eq_norm, hφ0] at this
  have hTinj : Function.Injective Tx := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hdiff' : T0 z = T0 z - Tx z := by rw [hz, sub_zero]
    have hbound : ‖T0 z - Tx z‖ ≤ ‖z‖ / (2 * K) := by
      have he : T0 z - Tx z = (L.toContinuousLinearMap - fderiv ℝ φ x) z.1 +
          (rot Z z.2 - rot (φ x) z.2) := by
        simp only [T0, Tx, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, sub_apply, ContinuousLinearMap.coe_coe,
          LinearMap.coe_toContinuousLinearMap']
        abel
      rw [he]
      have e1 : ‖(L.toContinuousLinearMap - fderiv ℝ φ x) z.1‖ ≤ 1 / (4 * K) * ‖z‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul hdist1.le (norm_fst_le z) (norm_nonneg _) hη.le
      have e2 : ‖rot Z z.2 - rot (φ x) z.2‖ ≤ ‖z‖ * (1 / (4 * K)) := by
        refine (rot_sub_norm Z (φ x) z.2).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul (norm_snd_le z) hdist2.le (norm_nonneg _) (norm_nonneg _)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ 1 / (4 * K) * ‖z‖ + ‖z‖ * (1 / (4 * K)) := add_le_add e1 e2
        _ = ‖z‖ / (2 * K) := by field_simp; ring
    have hz0 : ‖z‖ ≤ ‖z‖ / 2 := by
      have := hlow z
      rw [hdiff'] at this
      calc ‖z‖ ≤ K * ‖T0 z - Tx z‖ := this
        _ ≤ K * (‖z‖ / (2 * K)) := mul_le_mul_of_nonneg_left hbound hKr.le
        _ = ‖z‖ / 2 := by field_simp
    have : ‖z‖ = 0 := by linarith [norm_nonneg z]
    exact norm_eq_zero.mp this
  -- 像落在切空间中，维数相同
  have hunit : UnitPoints (φ x) := fun i => chartMap_norm hZ.2 hn x i
  have hle : LinearMap.range Tx ≤ LinearMap.ker (radial (φ x)) := by
    rintro _ ⟨z, rfl⟩
    apply (radial_ker _ _).mpr
    intro i
    change ⟪φ x i, fderiv ℝ φ x z.1 i + spin z.2 (φ x i)⟫ = 0
    rw [inner_add_right, chart_deriv_tangent hZ.2 hn hdiff z.1 i, zero_add]
    exact tangent_rot (φ x) z.2 i
  have hdim : Module.finrank ℝ (LinearMap.range Tx) =
      Module.finrank ℝ (LinearMap.ker (radial (φ x))) := by
    rw [LinearMap.finrank_range_of_inj hTinj, tangent_dim hunit]
    simp [Module.finrank_prod]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
  have hvm : v ∈ LinearMap.range Tx := by rw [heq]; exact (radial_ker _ _).mpr hv
  obtain ⟨z, hz⟩ := hvm
  exact ⟨z.1, z.2, hz.symm⟩

end Sphere.Work.M529
