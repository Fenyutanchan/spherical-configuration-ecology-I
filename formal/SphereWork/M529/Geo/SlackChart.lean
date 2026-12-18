import SphereWork.M529.Geo.LowerSlopes
import SphereWork.M529.Geo.AnalyticEnergy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology

noncomputable section

abbrev Facet := ℝ × (ℝ × ℝ)

def facetPoint (x y : ℝ) : Vec 3 := ![-x-y,x,y]

lemma facetPoint_sum (x y : ℝ) : (∑ i, facetPoint x y i) = 0 := by
  simp [facetPoint,Fin.sum_univ_three] <;> ring

lemma facetPoint_of_sum (z : Vec 3) (hz : (∑ i, z i) = 0) :
    facetPoint (z 1) (z 2) = z := by
  rw [Fin.sum_univ_three] at hz
  funext i
  fin_cases i
  · change -z 1-z 2 = z 0
    linarith only [hz]
  · rfl
  · rfl

private def c0 : Facet →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
private def cr : Facet →L[ℝ] (ℝ×ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)
private def c1 : Facet →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp cr
private def c2 : Facet →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp cr

def facetLift : Facet →L[ℝ] GapParam :=
  c0.prod (ContinuousLinearMap.pi ![-c1-c2,c1,c2])

lemma facetLift_apply (p : Facet) : facetLift p = (p.1,facetPoint p.2.1 p.2.2) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

def slackMap (p : Facet) : Facet :=
  (p.1,(-movingLowerGap codeM 1 (facetLift p),-movingLowerGap codeM 2 (facetLift p)))

lemma slackMap_zero : slackMap 0 = 0 := by
  simp [slackMap,lowerGap_zero]

private def slackRow (i : Fin 3) : Facet →L[ℝ] ℝ :=
  -(edgeLinear codeM i).comp facetLift

private def slackLinear : Facet →L[ℝ] Facet := c0.prod ((slackRow 1).prod (slackRow 2))

private lemma slackLinear_apply (p : Facet) :
    slackLinear p =
      (p.1,(lowerD codeM*(sevenL*p.1-p.2.1),lowerD codeM*(sevenL*p.1-p.2.2))) := by
  have hx := edgeLinear_plane (m := codeM) (δ := p.1) 1 (facetPoint p.2.1 p.2.2)
    (facetPoint_sum p.2.1 p.2.2)
  have hy := edgeLinear_plane (m := codeM) (δ := p.1) 2 (facetPoint p.2.1 p.2.2)
    (facetPoint_sum p.2.1 p.2.2)
  rw [← sevenL_identity] at hx hy
  change (p.1,(-edgeLinear codeM 1 (facetLift p),-edgeLinear codeM 2 (facetLift p))) = _
  rw [facetLift_apply,hx,hy]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp [facetPoint] <;> ring

private def axisInverse : Facet →L[ℝ] Facet :=
  c0.prod ((sevenL • c0 - (lowerD codeM)⁻¹ • c1).prod
    (sevenL • c0 - (lowerD codeM)⁻¹ • c2))

private lemma axisInverse_apply (p : Facet) :
    axisInverse p =
      (p.1,(sevenL*p.1-p.2.1/lowerD codeM,sevenL*p.1-p.2.2/lowerD codeM)) := by
  simp [axisInverse,c0,c1,c2,cr,smul_eq_mul,div_eq_mul_inv,mul_comm]

private def slackEquiv : Facet ≃L[ℝ] Facet where
  toLinearEquiv :=
    { toFun := slackLinear
      invFun := axisInverse
      left_inv := by
        intro p
        change axisInverse (slackLinear p) = p
        rw [axisInverse_apply,slackLinear_apply]
        have hD := (lowerD_pos codeM_pos codeM_quarter).ne'
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> dsimp <;> field_simp [hD] <;> ring
      right_inv := by
        intro p
        change slackLinear (axisInverse p) = p
        rw [slackLinear_apply,axisInverse_apply]
        have hD := (lowerD_pos codeM_pos codeM_quarter).ne'
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> dsimp <;> field_simp [hD] <;> ring
      map_add' := map_add slackLinear
      map_smul' := map_smul slackLinear }
  continuous_toFun := slackLinear.continuous
  continuous_invFun := axisInverse.continuous

def liftBase (p : Facet) : GapParam := (codeM,0)+facetLift p

lemma liftBase_apply (p : Facet) : liftBase p = (codeM+p.1,(facetLift p).2) := by
  simp [liftBase,facetLift_apply]

private lemma slack_analytic (i : Fin 3) :
    AnalyticAt ℝ (fun p : Facet => -movingLowerGap codeM i (facetLift p)) 0 := by
  have hbase : AnalyticAt ℝ liftBase 0 :=
    analyticAt_const.add (facetLift.analyticAt 0)
  have hbase0 : liftBase 0 = (codeM,(0 : Vec 3)) := by simp [liftBase]
  have h : AnalyticAt ℝ ((fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase) 0 :=
    (lowerChord_analytic_at_center i).comp_of_eq hbase hbase0
  have hv : (fun p : Facet => lowerChord (codeM+p.1) (facetLift p).2 i) =
      (fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase := by
    funext p
    rw [Function.comp_apply,liftBase_apply]
  have hM : AnalyticAt ℝ (fun p : Facet => codeM+p.1) 0 :=
    analyticAt_const.add (c0.analyticAt 0)
  rw [← hv] at h
  exact (h.sub hM).neg

private lemma row_strict (i : Fin 3) :
    HasStrictFDerivAt (fun p : Facet => -movingLowerGap codeM i (facetLift p)) (slackRow i) 0 := by
  have hG : HasFDerivAt (movingLowerGap codeM i) (edgeLinear codeM i) (facetLift 0) := by
    rw [map_zero]
    exact lowerGap_deriv codeM_pos codeM_quarter i
  have h : HasFDerivAt (fun p : Facet => -movingLowerGap codeM i (facetLift p)) (slackRow i) 0 :=
    (hG.comp (0 : Facet) (facetLift.hasFDerivAt)).neg
  rw [← h.fderiv]
  exact (slack_analytic i).hasStrictFDerivAt

private lemma slack_strict : HasStrictFDerivAt slackMap (slackEquiv : Facet →L[ℝ] Facet) 0 :=
  (c0.hasStrictFDerivAt).prodMk ((row_strict 1).prodMk (row_strict 2))

def slackInverse : Facet → Facet :=
  slack_strict.localInverse slackMap slackEquiv 0

lemma slackInverse_zero : slackInverse 0 = 0 := by
  simpa only [slackInverse,slackMap_zero] using slack_strict.localInverse_apply_image

lemma slack_inverse_left : ∀ᶠ p : Facet in 𝓝 0, slackInverse (slackMap p) = p :=
  slack_strict.eventually_left_inverse

lemma slack_inverse_right : ∀ᶠ p : Facet in 𝓝 0, slackMap (slackInverse p) = p := by
  simpa only [slackInverse,slackMap_zero] using slack_strict.eventually_right_inverse

lemma slack_inverse_strict :
    HasStrictFDerivAt slackInverse (slackEquiv.symm : Facet →L[ℝ] Facet) 0 := by
  simpa only [slackInverse,slackMap_zero] using slack_strict.to_localInverse

lemma slack_inverse_deriv_apply (p : Facet) :
    (slackEquiv.symm : Facet →L[ℝ] Facet) p =
      (p.1,(sevenL*p.1-p.2.1/lowerD codeM,sevenL*p.1-p.2.2/lowerD codeM)) :=
  axisInverse_apply p

private def axisRay : ℝ →L[ℝ] Facet := ContinuousLinearMap.inl ℝ ℝ (ℝ×ℝ)

def rootParam (δ : ℝ) : Facet := slackInverse (axisRay δ)

def vertexWidth (δ : ℝ) : ℝ := (rootParam δ).2.1

lemma rootParam_zero : rootParam 0 = 0 := by
  simp only [rootParam,map_zero,slackInverse_zero]

lemma rootParam_deriv : HasDerivAt rootParam (1,(sevenL,sevenL)) 0 := by
  have hf : HasFDerivAt slackInverse (slackEquiv.symm : Facet →L[ℝ] Facet) (axisRay 0) := by
    rw [map_zero]
    exact slack_inverse_strict.hasFDerivAt
  have h := (hf.comp 0 (axisRay.hasFDerivAt)).hasDerivAt
  change HasDerivAt rootParam ((slackEquiv.symm : Facet →L[ℝ] Facet) (axisRay 1)) 0 at h
  rw [slack_inverse_deriv_apply] at h
  simpa [axisRay] using h

lemma rootParam_lim : Tendsto rootParam (𝓝 0) (𝓝 0) := by
  simpa only [rootParam_zero] using rootParam_deriv.continuousAt.tendsto

lemma rootParam_right : ∀ᶠ δ in 𝓝 (0 : ℝ), slackMap (rootParam δ) = axisRay δ := by
  have h : Tendsto axisRay (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto axisRay (𝓝 0) (𝓝 (axisRay 0)) := axisRay.continuous.continuousAt.tendsto
    rwa [map_zero] at h0
  exact h.eventually slack_inverse_right

lemma vertexWidth_deriv : HasDerivAt vertexWidth sevenL 0 := by
  have h := c1.hasFDerivAt.comp_hasDerivAt 0 rootParam_deriv
  change HasDerivAt (fun t : ℝ => (rootParam t).2.1) sevenL 0
  exact h

lemma vertexWidth_lim :
    Tendsto (fun δ : ℝ => vertexWidth δ/δ) (𝓝[>] 0) (𝓝 sevenL) := by
  have hw : vertexWidth 0 = 0 := by simp only [vertexWidth,rootParam_zero,Prod.fst_zero,Prod.snd_zero]
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp vertexWidth_deriv
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  simpa only [hw,zero_add,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using hs.mono_left hm

lemma vertexWidth_positive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < vertexWidth δ := by
  have he := vertexWidth_lim.eventually_const_lt sevenL_pos
  filter_upwards [he,self_mem_nhdsWithin] with δ h hδ
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < δ from hδ)).mp h

def reflectFacet : Facet →L[ℝ] Facet := c0.prod (c2.prod c1)

private lemma lowerChord_reflect_one (m x y : ℝ) :
    lowerChord m (facetPoint y x) 1 = lowerChord m (facetPoint x y) 2 := by
  have h0 : facetPoint y x 0 = facetPoint x y 0 := by
    change -y-x = -x-y
    ring
  have hD0 : ringDepth m (facetPoint y x) 0 = ringDepth m (facetPoint x y) 0 := by
    simp only [ringDepth,gapAngle,h0]
  have hR0 : ringRadius m (facetPoint y x) 0 = ringRadius m (facetPoint x y) 0 := by
    simp only [ringRadius,hD0]
  have hD2 : ringDepth m (facetPoint y x) 2 = ringDepth m (facetPoint x y) 1 := rfl
  have hR2 : ringRadius m (facetPoint y x) 2 = ringRadius m (facetPoint x y) 1 := rfl
  have hA1 : gapAngle (facetPoint y x) 1 = gapAngle (facetPoint x y) 2 := rfl
  change ringDepth m (facetPoint y x) 2 * ringDepth m (facetPoint y x) 0 -
      ringRadius m (facetPoint y x) 2 * ringRadius m (facetPoint y x) 0 *
        Real.cos (gapAngle (facetPoint y x) 1/2) =
    ringDepth m (facetPoint x y) 0 * ringDepth m (facetPoint x y) 1 -
      ringRadius m (facetPoint x y) 0 * ringRadius m (facetPoint x y) 1 *
        Real.cos (gapAngle (facetPoint x y) 2/2)
  rw [hD0,hR0,hD2,hR2,hA1]
  ring

private lemma slack_reflect (p : Facet) :
    slackMap (reflectFacet p) = reflectFacet (slackMap p) := by
  have hf : reflectFacet p = (p.1,(p.2.2,p.2.1)) := rfl
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change -movingLowerGap codeM 1 (facetLift (reflectFacet p)) =
        -movingLowerGap codeM 2 (facetLift p)
      rw [facetLift_apply,facetLift_apply,hf]
      unfold movingLowerGap
      rw [lowerChord_reflect_one]
    · change -movingLowerGap codeM 2 (facetLift (reflectFacet p)) =
        -movingLowerGap codeM 1 (facetLift p)
      rw [facetLift_apply,facetLift_apply,hf]
      unfold movingLowerGap
      rw [← lowerChord_reflect_one]

lemma rootParam_symmetric :
    ∀ᶠ δ in 𝓝 (0 : ℝ), rootParam δ = (δ,(vertexWidth δ,vertexWidth δ)) := by
  have hflip : Tendsto (fun δ => reflectFacet (rootParam δ)) (𝓝 0) (𝓝 0) := by
    have hf : Tendsto reflectFacet (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto reflectFacet (𝓝 0) (𝓝 (reflectFacet 0)) := reflectFacet.continuous.continuousAt.tendsto
      rwa [map_zero] at h0
    exact hf.comp rootParam_lim
  filter_upwards [rootParam_right,
    rootParam_lim.eventually slack_inverse_left, hflip.eventually slack_inverse_left] with δ hr hl hk
  have he : slackMap (reflectFacet (rootParam δ)) = slackMap (rootParam δ) := by
    rw [slack_reflect,hr]
    rfl
  have hEq : reflectFacet (rootParam δ) = rootParam δ := by
    calc
      reflectFacet (rootParam δ) = slackInverse (slackMap (reflectFacet (rootParam δ))) := hk.symm
      _ = slackInverse (slackMap (rootParam δ)) := congrArg slackInverse he
      _ = rootParam δ := hl
  have h1 : (rootParam δ).1 = δ := congrArg Prod.fst hr
  have h2 : (rootParam δ).2.2 = (rootParam δ).2.1 := congrArg (fun p : Facet => p.2.1) hEq
  exact Prod.ext h1 (Prod.ext rfl h2)

lemma vertex_exact_contacts :
    ∀ᶠ δ in 𝓝 (0 : ℝ),
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 1 = codeM+δ ∧
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 2 = codeM+δ := by
  filter_upwards [rootParam_right,rootParam_symmetric] with δ hr hs
  rw [hs] at hr
  have ha : -movingLowerGap codeM 1 (facetLift (δ,(vertexWidth δ,vertexWidth δ))) = 0 :=
    congrArg (fun p : Facet => p.2.1) hr
  have hb : -movingLowerGap codeM 2 (facetLift (δ,(vertexWidth δ,vertexWidth δ))) = 0 :=
    congrArg (fun p : Facet => p.2.2) hr
  rw [facetLift_apply,movingLowerGap] at ha hb
  dsimp only at ha hb
  constructor <;> linarith only [ha,hb]

private def thirdGap (δ : ℝ) : ℝ := movingLowerGap codeM 0 (facetLift (rootParam δ))

private lemma thirdGap_deriv : HasDerivAt thirdGap (-3*lowerD codeM*sevenL) 0 := by
  have hG : HasFDerivAt (movingLowerGap codeM 0) (edgeLinear codeM 0) (facetLift (rootParam 0)) := by
    rw [rootParam_zero,map_zero]
    exact lowerGap_deriv codeM_pos codeM_quarter 0
  have h := hG.comp_hasDerivAt 0 (facetLift.hasFDerivAt.comp_hasDerivAt 0 rootParam_deriv)
  change HasDerivAt thirdGap (edgeLinear codeM 0 (facetLift (1,(sevenL,sevenL)))) 0 at h
  have hg : edgeLinear codeM 0 (facetLift (1,(sevenL,sevenL))) = -3*lowerD codeM*sevenL := by
    rw [facetLift_apply,edgeLinear_plane 0 _ (facetPoint_sum sevenL sevenL),← sevenL_identity]
    change lowerD codeM*(-sevenL-sevenL)-(lowerD codeM*sevenL)*1 = _
    ring
  rwa [hg] at h

lemma vertex_third_strict :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 0 < codeM+δ := by
  have hz : thirdGap 0 = 0 := by simp only [thirdGap,rootParam_zero,map_zero,lowerGap_zero]
  have hf := hasDerivAt_iff_tendsto_slope_zero.mp thirdGap_deriv
  have hs : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  have ht : Tendsto (fun δ => thirdGap δ/δ) (𝓝[>] 0) (𝓝 (-3*lowerD codeM*sevenL)) := by
    simpa only [hz,zero_add,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using hf.mono_left hs
  have hn : -3*lowerD codeM*sevenL < 0 := by
    have hd := lowerD_pos codeM_pos codeM_quarter
    have hL := sevenL_pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hd) hL
  have he := ht.eventually_lt tendsto_const_nhds hn
  filter_upwards [he, (rootParam_symmetric.filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with δ h hsym hδ
  have hthird : thirdGap δ < 0 := by
    simpa only [zero_mul] using (div_lt_iff₀ (show 0 < δ from hδ)).mp h
  rw [thirdGap,hsym,facetLift_apply,movingLowerGap] at hthird
  linarith only [hthird]

lemma vertex_nearby :
    Tendsto (fun δ => (codeM+δ,facetPoint (vertexWidth δ) (vertexWidth δ))) (𝓝 0) (𝓝 (codeM,0)) := by
  have ha : ContinuousAt liftBase (0 : Facet) :=
    (continuous_const.add facetLift.continuous).continuousAt
  have hbase0 : liftBase 0 = (codeM,(0 : Vec 3)) := by simp [liftBase]
  have ht : Tendsto (fun δ => liftBase (rootParam δ)) (𝓝 0) (𝓝 (codeM,(0 : Vec 3))) := by
    rw [← hbase0]
    exact ha.tendsto.comp rootParam_lim
  apply ht.congr'
  filter_upwards [rootParam_symmetric] with δ hδ
  rw [hδ,liftBase_apply,facetLift_apply]

lemma slackMap_continuousAt_zero : ContinuousAt slackMap 0 := slack_strict.continuousAt

end

end Sphere.Proofs.M529Work.Geo
