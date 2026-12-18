import SphereWork.M529.Geo.ScaledLinear

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter Set
open scoped Topology

noncomputable section

def facetThird (p : Facet) : ℝ := movingLowerGap codeM 0 (facetLift p)

lemma facetThird_model_neg :
    ∃ η : ℝ, 0 < η ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Facet, ‖δ⁻¹ • p-mirrorUnit‖ < η → facetThird p < 0 := by
  have h0 : HasFDerivAt (movingLowerGap codeM 0) (edgeLinear codeM 0) (facetLift 0) := by
    rw [map_zero]
    exact lowerGap_deriv codeM_pos codeM_quarter 0
  let A := (edgeLinear codeM 0).comp facetLift
  have hf : HasFDerivAt facetThird A 0 := h0.comp (0 : Facet) facetLift.hasFDerivAt
  have hzero : facetThird 0 = 0 := by simp only [facetThird,map_zero,lowerGap_zero]
  have hc : 0 < lowerD codeM*sevenL := mul_pos (lowerD_pos codeM_pos codeM_quarter) sevenL_pos
  obtain ⟨r,η,hr,hη,hbound⟩ := uniform_scaled_linear hf hzero mirrorUnit hc
  have hA : A mirrorUnit = -3*(lowerD codeM*sevenL) := by
    change edgeLinear codeM 0 (facetLift (1,(sevenL,sevenL))) = _
    rw [facetLift_apply,edgeLinear_plane 0 _ (facetPoint_sum sevenL sevenL),← sevenL_identity]
    change lowerD codeM*(-sevenL-sevenL)-(lowerD codeM*sevenL)*1 = _
    ring
  refine ⟨η,hη,?_⟩
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  filter_upwards [ht,self_mem_nhdsWithin] with δ hδr hδ
  intro p hp
  have hδp : 0 < δ := hδ
  have h := hbound δ hδp hδr p hp
  rw [hA] at h
  have hu := (abs_le.mp h).2
  have hpositive := mul_pos hc hδp
  nlinarith only [hu,hpositive]

def inverseLinear : Facet →L[ℝ] Facet := fderiv ℝ slackInverse 0

lemma inverseLinear_apply (p : Facet) :
    inverseLinear p =
      (p.1,(sevenL*p.1-p.2.1/lowerD codeM,sevenL*p.1-p.2.2/lowerD codeM)) := by
  rw [inverseLinear,slack_inverse_strict.hasFDerivAt.fderiv]
  exact slack_inverse_deriv_apply p

lemma inverse_two_point {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y z : Facet, ‖y‖ < r → ‖z‖ < r →
      ‖slackInverse z-slackInverse y-inverseLinear (z-y)‖ ≤ ε*‖z-y‖ := by
  have h : HasStrictFDerivAt slackInverse inverseLinear 0 := by
    rw [inverseLinear,slack_inverse_strict.hasFDerivAt.fderiv]
    exact slack_inverse_strict
  have hs := (hasStrictFDerivAt_iff_isLittleO.mp h).bound hε
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hs
  refine ⟨r,hr,fun y z hy hz => ?_⟩
  have hb : (z,y) ∈ Metric.ball ((0 : Facet),(0 : Facet)) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(z,y)-(0 : Facet×Facet)‖ < r
    rw [sub_zero,Prod.norm_def]
    exact max_lt hz hy
  exact hball (z,y) hb

lemma one_pulse_fderiv_bound {a δ u x y gx gy : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hu : 0 < u)
    (hx : u/2 ≤ x) (hy : |y| ≤ u/16)
    (hgx : gx ≤ -(a/2)*δ) (hgy : |gy| ≤ (3*a/2)*δ) :
    x*gx+y*gy ≤ -(a*δ)*u/8 := by
  have hx0 : 0 ≤ x := by linarith only [hu,hx]
  have hA0 : 0 ≤ a*δ := (mul_pos ha hδ).le
  have hNeg := mul_le_mul_of_nonneg_left hgx hx0
  have hLow := mul_le_mul_of_nonneg_right hx (show 0 ≤ (a/2)*δ by positivity)
  have hAbs : |y*gy| ≤ (u/16)*((3*a/2)*δ) := by
    rw [abs_mul]
    exact mul_le_mul hy hgy (abs_nonneg _) (by positivity)
  have hOther := (le_abs_self (y*gy)).trans hAbs
  have hpos := mul_nonneg hA0 hu.le
  nlinarith only [hNeg,hLow,hOther,hpos]

def pulseDirection (left : Bool) : Facet := if left then dirX else dirY

def idealPulse (left : Bool) (u : ℝ) : Facet :=
  if left then (0,(u,0)) else (0,(0,u))

lemma pulse_direction_norm (left : Bool) : ‖pulseDirection left‖ = 1 := by
  cases left <;> simp [pulseDirection,dirX,dirY,Prod.norm_def,Real.norm_eq_abs]

lemma ideal_pulse_norm (left : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ‖idealPulse left u‖ = u := by
  cases left <;> simp [idealPulse,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hu,hu]

lemma inverse_pulse_value (left : Bool) (t : ℝ) :
    inverseLinear ((-t) • pulseDirection left) = idealPulse left (t/lowerD codeM) := by
  cases left <;>
    simp [inverseLinear_apply,pulseDirection,idealPulse,dirX,dirY,Prod.smul_mk,smul_eq_mul, neg_div]

lemma inverse_pulse_bound {r : ℝ}
    (hball : ∀ y z : Facet, ‖y‖ < r → ‖z‖ < r →
      ‖slackInverse z-slackInverse y-inverseLinear (z-y)‖ ≤
        (1/(16*lowerD codeM))*‖z-y‖)
    (left : Bool) (y : Facet) {t : ℝ} (ht : 0 < t)
    (hy : ‖y‖ < r) (hy' : ‖y+(-t) • pulseDirection left‖ < r) :
    ‖slackInverse (y+(-t) • pulseDirection left)-slackInverse y-
      idealPulse left (t/lowerD codeM)‖ ≤ (t/lowerD codeM)/16 := by
  let q := y+(-t) • pulseDirection left
  have h := hball y q hy hy'
  have he : q-y = (-t) • pulseDirection left := by dsimp only [q]; abel
  rw [he,inverse_pulse_value,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht,
    pulse_direction_norm,mul_one] at h
  convert h using 1
  have hD := (lowerD_pos codeM_pos codeM_quarter).ne'
  field_simp [hD] <;> ring

lemma pulse_norm_of_approx {left : Bool} {u : ℝ} {w : Facet}
    (hu : 0 < u) (he : ‖w-idealPulse left u‖ ≤ u/16) : ‖w‖ ≤ 2*u := by
  have h := norm_add_le (w-idealPulse left u) (idealPulse left u)
  rw [sub_add_cancel,ideal_pulse_norm left hu.le] at h
  linarith only [h,he,hu]

private lemma abs_facet_1 (p : Facet) : |p.2.1| ≤ ‖p‖ := by
  rw [← Real.norm_eq_abs,Prod.norm_def,Prod.norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

private lemma abs_facet_2 (p : Facet) : |p.2.2| ≤ ‖p‖ := by
  rw [← Real.norm_eq_abs,Prod.norm_def,Prod.norm_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma pulse_energy_fderiv {s a δ u : ℝ} {p w : Facet}
    (ha : 0 < a) (hδ : 0 < δ) (hu : 0 < u)
    (hXl : -(3*a/2)*δ ≤ gapDX s p) (hXu : gapDX s p ≤ -(a/2)*δ)
    (hYl : -(3*a/2)*δ ≤ gapDY s p) (hYu : gapDY s p ≤ -(a/2)*δ)
    (hfirst : w.1 = 0) {left : Bool} (he : ‖w-idealPulse left u‖ ≤ u/16) :
    fderiv ℝ (facetEnergy s) p w ≤ -(a*δ)*u/8 := by
  have haδ := mul_pos ha hδ
  have hx : |gapDX s p| ≤ (3*a/2)*δ :=
    abs_le.mpr ⟨by linarith only [hXl],by nlinarith only [hXu,haδ]⟩
  have hy : |gapDY s p| ≤ (3*a/2)*δ :=
    abs_le.mpr ⟨by linarith only [hYl],by nlinarith only [hYu,haδ]⟩
  have hw : w = w.2.1 • dirX + w.2.2 • dirY := by
    apply Prod.ext
    · simpa [dirX,dirY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using hfirst
    · apply Prod.ext <;> simp [dirX,dirY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  have hscale : fderiv ℝ (facetEnergy s) p w = w.2.1*gapDX s p+w.2.2*gapDY s p := by
    conv_lhs => rw [hw]
    simp only [map_add,map_smul,smul_eq_mul,gapDX,gapDY]
  rw [hscale]
  cases left
  · have h1 := (abs_facet_1 (w-idealPulse false u)).trans he
    have h2 := (abs_facet_2 (w-idealPulse false u)).trans he
    change |w.2.1-0| ≤ u/16 at h1
    change |w.2.2-u| ≤ u/16 at h2
    rw [sub_zero] at h1
    have hMain : u/2 ≤ w.2.2 := by linarith only [(abs_le.mp h2).1,hu]
    rw [add_comm]
    exact one_pulse_fderiv_bound ha hδ hu hMain h1 hYu hx
  · have h1 := (abs_facet_1 (w-idealPulse true u)).trans he
    have h2 := (abs_facet_2 (w-idealPulse true u)).trans he
    change |w.2.1-u| ≤ u/16 at h1
    change |w.2.2-0| ≤ u/16 at h2
    rw [sub_zero] at h2
    have hMain : u/2 ≤ w.2.1 := by linarith only [(abs_le.mp h1).1,hu]
    exact one_pulse_fderiv_bound ha hδ hu hMain h2 hXu hy

/-- Lower either positive slack while holding the other slack and the cap
    parameter fixed. The actual inverse is only required to satisfy its
    two-point first-order estimate; no assertion of a globally smooth inverse
    is used. -/
lemma exists_decreasing_pulse {s δ a η r : ℝ} {p : Facet}
    (hδ : 0 < δ) (ha : 0 < a) (hp : p.1 = δ)
    (hnear : ‖δ⁻¹ • p-mirrorUnit‖ < η)
    (hDiff : DifferentiableAt ℝ (facetEnergy s) p)
    (hXl : -(3*a/2)*δ ≤ gapDX s p) (hXu : gapDX s p ≤ -(a/2)*δ)
    (hYl : -(3*a/2)*δ ≤ gapDY s p) (hYu : gapDY s p ≤ -(a/2)*δ)
    (hY : ‖slackMap p‖ < r) (hleft : slackInverse (slackMap p) = p)
    (hright : ∀ y : Facet, ‖y‖ < r → slackMap (slackInverse y) = y)
    (hInv : ∀ y z : Facet, ‖y‖ < r → ‖z‖ < r →
      ‖slackInverse z-slackInverse y-inverseLinear (z-y)‖ ≤
        (1/(16*lowerD codeM))*‖z-y‖)
    (left : Bool) (hpos : 0 < if left then (slackMap p).2.1 else (slackMap p).2.2)
    (hslack : 0 ≤ (slackMap p).2.1 ∧ 0 ≤ (slackMap p).2.2) :
    ∃ p' : Facet, p'.1 = δ ∧ ‖δ⁻¹ • p'-mirrorUnit‖ < η ∧
      0 ≤ (slackMap p').2.1 ∧ 0 ≤ (slackMap p').2.2 ∧ facetEnergy s p' < facetEnergy s p := by
  let y := slackMap p
  let v := if left then y.2.1 else y.2.2
  let D := lowerD codeM
  let K := 2/D
  have hD : 0 < D := lowerD_pos codeM_pos codeM_quarter
  have hK : 0 < K := div_pos (by norm_num) hD
  have hK' : 0 < K+1 := by linarith only [hK]
  have hv : 0 < v := hpos
  have hY' : 0 < r-‖y‖ := sub_pos.mpr hY
  let μ := η-‖δ⁻¹ • p-mirrorUnit‖
  have hμ : 0 < μ := sub_pos.mpr hnear
  let e := a*δ/64
  have he : 0 < e := div_pos (mul_pos ha hδ) (by norm_num)
  obtain ⟨rE,hrE,hE⟩ := Metric.eventually_nhds_iff_ball.mp (hDiff.hasFDerivAt.isLittleO.bound he)
  let b := min v (min (r-‖y‖) (min (rE/(K+1)) (δ*μ/(K+1))))
  have hb : 0 < b := lt_min hv (lt_min hY' (lt_min (div_pos hrE hK') (div_pos (mul_pos hδ hμ) hK')))
  let t := b/2
  have ht : 0 < t := half_pos hb
  have htb : t < b := half_lt_self hb
  have htv : t < v := htb.trans_le (min_le_left _ _)
  have htY : t < r-‖y‖ := htb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htE : t < rE/(K+1) := htb.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htμ : t < δ*μ/(K+1) := htb.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let y' := y+(-t) • pulseDirection left
  have hy' : ‖y'‖ < r := by
    have h := norm_add_le y ((-t) • pulseDirection left)
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht,pulse_direction_norm,mul_one] at h
    exact h.trans_lt (by linarith only [htY])
  let p' := slackInverse y'
  have hright' : slackMap p' = y' := hright y' hy'
  let w := p'-p
  let u := t/D
  have hu : 0 < u := div_pos ht hD
  have hfirst : p'.1 = δ := by
    have h : y'.1 = y.1 := by
      cases left <;> simp [y',pulseDirection,dirX,dirY,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]
    exact (congrArg Prod.fst hright').trans (h.trans hp)
  have hw : w.1 = 0 := by
    change p'.1-p.1 = 0
    rw [hfirst,hp,sub_self]
  have happrox := inverse_pulse_bound hInv left y ht hY hy'
  have hleft' : slackInverse y = p := hleft
  rw [hleft'] at happrox
  have happrox' : ‖w-idealPulse left u‖ ≤ u/16 := happrox
  have hW : ‖w‖ ≤ 2*u := pulse_norm_of_approx hu happrox'
  have hWK : ‖w‖ ≤ K*t := by
    have hmul : 2*u = K*t := by dsimp only [u,K]; ring
    rwa [hmul] at hW
  have hWenergy : ‖w‖ < rE := by
    have h := (lt_div_iff₀ hK').mp htE
    exact hWK.trans_lt (by linarith only [h,ht])
  have hWscale : ‖w‖ < δ*μ := by
    have h := (lt_div_iff₀ hK').mp htμ
    exact hWK.trans_lt (by linarith only [h,ht])
  have hnew : ‖δ⁻¹ • p'-mirrorUnit‖ < η := by
    have hEq : δ⁻¹ • p'-mirrorUnit = (δ⁻¹ • p-mirrorUnit)+δ⁻¹ • w := by
      dsimp only [w]
      rw [smul_sub]
      abel
    rw [hEq]
    apply (norm_add_le _ _).trans_lt
    have hscale : ‖δ⁻¹ • w‖ < μ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
      calc
        _ < δ⁻¹*(δ*μ) := mul_lt_mul_of_pos_left hWscale (inv_pos.mpr hδ)
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
    dsimp only [μ] at hscale
    linarith only [hscale]
  have hsl : 0 ≤ (slackMap p').2.1 ∧ 0 ≤ (slackMap p').2.2 := by
    rw [hright']
    cases left
    · have h : t < y.2.2 := htv
      simpa [y',pulseDirection,dirX,dirY,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,sub_eq_add_neg]
        using And.intro hslack.1 (sub_nonneg.mpr h.le)
    · have h : t < y.2.1 := htv
      simpa [y',pulseDirection,dirX,dirY,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,sub_eq_add_neg]
        using And.intro (sub_nonneg.mpr h.le) hslack.2
  have hP : p' ∈ Metric.ball p rE := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hWenergy
  have herr := hE p' hP
  change ‖facetEnergy s p'-facetEnergy s p-fderiv ℝ (facetEnergy s) p w‖ ≤ e*‖w‖ at herr
  rw [Real.norm_eq_abs] at herr
  have hterm := (abs_le.mp herr).2.trans (mul_le_mul_of_nonneg_left hW he.le)
  have hd := pulse_energy_fderiv ha hδ hu hXl hXu hYl hYu hw happrox'
  have hneg : a*δ*u > 0 := mul_pos (mul_pos ha hδ) hu
  refine ⟨p',hfirst,hnew,hsl.1,hsl.2,?_⟩
  dsimp only [e] at hterm
  nlinarith only [hterm,hd,hneg]

end

end Sphere.Proofs.M529Work.Geo
