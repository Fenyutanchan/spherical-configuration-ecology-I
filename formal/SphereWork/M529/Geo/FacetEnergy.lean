import SphereWork.M529.Geo.SlackChart
import SphereWork.M529.Geo.PlaneJets

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology

noncomputable section

def facetEnergy (s : ℝ) (p : Facet) : ℝ := reducedEnergy s (liftBase p)

def dirX : Facet := (0,(1,0))
def dirY : Facet := (0,(0,1))

def gapDX (s : ℝ) (p : Facet) : ℝ := fderiv ℝ (facetEnergy s) p dirX
def gapDY (s : ℝ) (p : Facet) : ℝ := fderiv ℝ (facetEnergy s) p dirY

private lemma facetPoint_zero : facetPoint 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [facetPoint]

private lemma liftBase_analytic (p : Facet) : AnalyticAt ℝ liftBase p :=
  analyticAt_const.add (facetLift.analyticAt p)

lemma facetEnergy_analytic_center (s δ : ℝ) (hm : 0 < codeM+δ) (hq : codeM+δ < 1/4) :
    AnalyticAt ℝ (facetEnergy s) (δ,(0,0)) := by
  have he : liftBase (δ,(0,0)) = (codeM+δ,(0 : Vec 3)) := by
    rw [liftBase_apply,facetLift_apply]
    dsimp only
    rw [facetPoint_zero]
  exact (reducedEnergy_analytic s (codeM+δ) hm hq).comp_of_eq (liftBase_analytic _) he

lemma facetEnergy_analytic_zero (s : ℝ) : AnalyticAt ℝ (facetEnergy s) 0 := by
  have h := facetEnergy_analytic_center s 0 (by simpa only [add_zero] using codeM_pos)
    (by simpa only [add_zero] using codeM_quarter)
  exact h

lemma partialX_analytic_zero (s : ℝ) : AnalyticAt ℝ (gapDX s) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ dirX).analyticAt _).comp (facetEnergy_analytic_zero s).fderiv

lemma partialY_analytic_zero (s : ℝ) : AnalyticAt ℝ (gapDY s) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ dirY).analyticAt _).comp (facetEnergy_analytic_zero s).fderiv

lemma facetEnergy_reflect (s : ℝ) (p : Facet) :
    facetEnergy s (reflectFacet p) = facetEnergy s p := by
  have h : reflectFacet p = (p.1,(p.2.2,p.2.1)) := rfl
  rw [h]
  simp only [facetEnergy,liftBase_apply,facetLift_apply]
  change gapEnergySym (softExp s) (codeM+p.1) (-p.2.2-p.2.1) p.2.2 p.2.1 =
    gapEnergySym (softExp s) (codeM+p.1) (-p.2.1-p.2.2) p.2.1 p.2.2
  rw [show -p.2.2-p.2.1 = -p.2.1-p.2.2 by ring,gapEnergySym_swap12]

private def facetRay (v : Facet) : ℝ →L[ℝ] Facet :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

private lemma facetRay_apply (v : Facet) (t : ℝ) : facetRay v t = t • v := rfl

lemma facet_affine_line_deriv {f : Facet → ℝ} {p : Facet}
    (hp : DifferentiableAt ℝ f p) (v : Facet) :
    HasDerivAt (fun t : ℝ => f (p+t • v)) (fderiv ℝ f p v) 0 := by
  have hR : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have h : HasFDerivAt (facetRay v) (facetRay v) (0 : ℝ) := (facetRay v).hasFDerivAt
    have hE : (facetRay v : ℝ → Facet) = (fun t : ℝ => t • v) := funext (facetRay_apply v)
    have h1 : facetRay v 1 = v := by rw [facetRay_apply,one_smul]
    have h' := h.hasDerivAt
    rw [h1,hE] at h'
    exact h'
  have hline : HasDerivAt (fun t : ℝ => p+t • v) v 0 := hR.const_add p
  have hf : HasFDerivAt f (fderiv ℝ f p) (p+(0 : ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hp.hasFDerivAt
  exact hf.comp_hasDerivAt 0 hline

private lemma center_direction_zero {s δ x y : ℝ} (hm : 0 < codeM+δ) (hq : codeM+δ < 1/4) :
    fderiv ℝ (facetEnergy s) (δ,(0,0)) (0,(x,y)) = 0 := by
  have hD := facet_affine_line_deriv (facetEnergy_analytic_center s δ hm hq).differentiableAt
    ((0,(x,y)) : Facet)
  have he : (fun t : ℝ => facetEnergy s ((δ,(0,0))+t•(0,(x,y)))) =
      planeLine s (codeM+δ) (-x-y) x := by
    funext t
    rw [facetEnergy,liftBase_apply,facetLift_apply,planeLine]
    apply congrArg (reducedEnergy s)
    apply Prod.ext
    · simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
    · funext i
      fin_cases i <;> simp [facetPoint,planePoint,Pi.smul_apply,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> ring
  have h1 : deriv (planeLine s (codeM+δ) (-x-y) x) 0 = 0 := by
    simpa only [planeCoef,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using
      (planeCoef_one s hm hq (-x-y) x)
  have hd := hD.deriv
  rw [he,h1] at hd
  exact hd.symm

lemma gapDX_center (s δ : ℝ) (hm : 0 < codeM+δ) (hq : codeM+δ < 1/4) :
    gapDX s (δ,(0,0)) = 0 :=
  center_direction_zero (x := 1) (y := 0) hm hq

lemma gapDY_center (s δ : ℝ) (hm : 0 < codeM+δ) (hq : codeM+δ < 1/4) :
    gapDY s (δ,(0,0)) = 0 :=
  center_direction_zero (x := 0) (y := 1) hm hq

private def mirrorRay : ℝ →L[ℝ] Facet := facetRay (dirX+dirY)

private lemma mirrorRay_apply (t : ℝ) : mirrorRay t = (0,(t,t)) := by
  rw [mirrorRay,facetRay_apply]
  simp [dirX,dirY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]

private lemma mirror_partial_equals (s t : ℝ) (hp : DifferentiableAt ℝ (facetEnergy s) (mirrorRay t)) :
    gapDX s (mirrorRay t) = gapDY s (mirrorRay t) := by
  have hX := (facet_affine_line_deriv hp dirX).deriv
  have hY := (facet_affine_line_deriv hp dirY).deriv
  have hpoint (u : ℝ) : reflectFacet (mirrorRay t+u•dirX) = mirrorRay t+u•dirY := by
    have hm : reflectFacet (mirrorRay t) = mirrorRay t := by
      rw [mirrorRay_apply]; rfl
    have hd : reflectFacet dirX = dirY := rfl
    rw [map_add,map_smul,hm,hd]
  have he : (fun u : ℝ => facetEnergy s (mirrorRay t+u•dirX)) =
      fun u => facetEnergy s (mirrorRay t+u•dirY) := by
    funext u
    exact (facetEnergy_reflect s _).symm.trans (congrArg (facetEnergy s) (hpoint u))
  rw [he] at hX
  exact hX.symm.trans hY

private def mirrorEnergy (s : ℝ) (t : ℝ) : ℝ := facetEnergy s (mirrorRay t)

private lemma mirrorEnergy_second (s : ℝ) :
    iteratedDeriv 2 (mirrorEnergy s) 0 = 2*sevenCoef 2 s codeM := by
  have h : mirrorEnergy s = planeLine s codeM (-2) 1 := by
    funext t
    rw [mirrorEnergy,mirrorRay_apply,facetEnergy,liftBase_apply,facetLift_apply,planeLine]
    apply congrArg (reducedEnergy s)
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;> simp [facetPoint,planePoint,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [h]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hs := planeCoef_two s codeM_pos codeM_quarter (-2) 1
  simp only [planeCoef,hfac] at hs
  have hnum : ((-2 : ℝ)^2+1^2+(-(-2)-1)^2) = 6 := by norm_num
  rw [hnum] at hs
  linarith only [hs]

private lemma mirrorEnergy_deriv_eq (s : ℝ) :
    deriv (mirrorEnergy s) =ᶠ[𝓝 0] fun t => 2*gapDX s (mirrorRay t) := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ (facetEnergy s) (mirrorRay t) := by
    have ht : Tendsto mirrorRay (𝓝 (0 : ℝ)) (𝓝 (0 : Facet)) := by
      have h0 : Tendsto mirrorRay (𝓝 (0 : ℝ)) (𝓝 (mirrorRay 0)) :=
        mirrorRay.continuous.continuousAt.tendsto
      rwa [map_zero] at h0
    exact ht.eventually (facetEnergy_analytic_zero s).eventually_analyticAt
  filter_upwards [hnear] with t ht
  have hr : HasDerivAt mirrorRay (dirX+dirY) t := by
    have h : HasFDerivAt mirrorRay mirrorRay t := mirrorRay.hasFDerivAt
    simpa only [mirrorRay,facetRay_apply,one_smul] using h.hasDerivAt
  have hd := (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hr).deriv
  have hdx := mirror_partial_equals s t ht.differentiableAt
  change deriv ((facetEnergy s) ∘ (mirrorRay : ℝ → Facet)) t = _
  rw [hd,map_add]
  change gapDX s (mirrorRay t)+gapDY s (mirrorRay t) = 2*gapDX s (mirrorRay t)
  rw [← hdx]
  ring

private lemma along_mirror_near (s : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ (facetEnergy s) (mirrorRay t) := by
  have ht : Tendsto mirrorRay (𝓝 (0 : ℝ)) (𝓝 (0 : Facet)) := by
    have h0 : Tendsto mirrorRay (𝓝 (0 : ℝ)) (𝓝 (mirrorRay 0)) :=
      mirrorRay.continuous.continuousAt.tendsto
    rwa [map_zero] at h0
  exact ht.eventually (facetEnergy_analytic_zero s).eventually_analyticAt

private lemma ray_deriv_at_zero (g : Facet → ℝ) (hg : DifferentiableAt ℝ g 0) (v : Facet) :
    HasDerivAt (fun t => g (facetRay v t)) (fderiv ℝ g 0 v) 0 := by
  have hr : HasFDerivAt (facetRay v) (facetRay v) (0 : ℝ) := (facetRay v).hasFDerivAt
  have hu : HasDerivAt (facetRay v) v 0 := by
    simpa only [facetRay_apply,one_smul] using hr.hasDerivAt
  have hd : HasFDerivAt g (fderiv ℝ g 0) (facetRay v 0) := by
    rw [map_zero]
    exact hg.hasFDerivAt
  exact hd.comp_hasDerivAt 0 hu

private lemma mirrorDX_rate (s : ℝ) :
    fderiv ℝ (gapDX s) 0 (dirX+dirY) = sevenCoef 2 s codeM := by
  have hm : HasDerivAt (fun t => gapDX s (mirrorRay t))
      (fderiv ℝ (gapDX s) 0 (dirX+dirY)) 0 :=
    ray_deriv_at_zero _ (partialX_analytic_zero s).differentiableAt _
  have he : HasDerivAt (deriv (mirrorEnergy s))
      (2*fderiv ℝ (gapDX s) 0 (dirX+dirY)) 0 :=
    (hm.const_mul 2).congr_of_eventuallyEq (mirrorEnergy_deriv_eq s)
  have hs := mirrorEnergy_second s
  change iteratedDeriv (1+1) (mirrorEnergy s) 0 = _ at hs
  rw [iteratedDeriv_succ,iteratedDeriv_one] at hs
  linarith only [he.deriv,hs]

private lemma mirrorDY_rate (s : ℝ) :
    fderiv ℝ (gapDY s) 0 (dirX+dirY) = sevenCoef 2 s codeM := by
  have hx : HasDerivAt (fun t => gapDX s (mirrorRay t))
      (fderiv ℝ (gapDX s) 0 (dirX+dirY)) 0 :=
    ray_deriv_at_zero _ (partialX_analytic_zero s).differentiableAt _
  have hy : HasDerivAt (fun t => gapDY s (mirrorRay t))
      (fderiv ℝ (gapDY s) 0 (dirX+dirY)) 0 :=
    ray_deriv_at_zero _ (partialY_analytic_zero s).differentiableAt _
  have he : (fun t => gapDY s (mirrorRay t)) =ᶠ[𝓝 0] fun t => gapDX s (mirrorRay t) := by
    filter_upwards [along_mirror_near s] with t ht
    exact (mirror_partial_equals s t ht.differentiableAt).symm
  exact hy.deriv.symm.trans ((hx.congr_of_eventuallyEq he).deriv.trans (mirrorDX_rate s))

private def centerDirection : Facet := (1,(0,0))

private lemma direction_axis_apply (t : ℝ) :
    facetRay centerDirection t = (t,(0,0)) := by
  rw [facetRay_apply]
  simp [centerDirection,Prod.smul_mk,smul_eq_mul]

private lemma axis_partial_rate_zero {g : Facet → ℝ} (hg : DifferentiableAt ℝ g 0)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), g (t,(0,0)) = 0) :
    fderiv ℝ g 0 centerDirection = 0 := by
  have hd := ray_deriv_at_zero g hg centerDirection
  have he : (fun _t : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => g (facetRay centerDirection t) := by
    filter_upwards [hz] with t ht
    rw [direction_axis_apply,ht]
  have hh := (hd.congr_of_eventuallyEq he).deriv
  simpa only [deriv_const] using hh.symm

private lemma axis_pos_near :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < codeM+t ∧ codeM+t < 1/4 := by
  have h : Tendsto (fun t : ℝ => codeM+t) (𝓝 0) (𝓝 codeM) := by
    have hc : Continuous (fun t : ℝ => codeM+t) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  exact (tendsto_const_nhds.eventually_lt h codeM_pos).and
    (h.eventually_lt tendsto_const_nhds codeM_quarter)

def mirrorUnit : Facet := (1,(sevenL,sevenL))

lemma partial_mirror_rates (s : ℝ) :
    fderiv ℝ (gapDX s) 0 mirrorUnit = sevenL*sevenCoef 2 s codeM ∧
    fderiv ℝ (gapDY s) 0 mirrorUnit = sevenL*sevenCoef 2 s codeM := by
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), gapDX s (t,(0,0)) = 0 := by
    filter_upwards [axis_pos_near] with t ht
    exact gapDX_center s t ht.1 ht.2
  have hy : ∀ᶠ t in 𝓝 (0 : ℝ), gapDY s (t,(0,0)) = 0 := by
    filter_upwards [axis_pos_near] with t ht
    exact gapDY_center s t ht.1 ht.2
  have hX := axis_partial_rate_zero (partialX_analytic_zero s).differentiableAt hx
  have hY := axis_partial_rate_zero (partialY_analytic_zero s).differentiableAt hy
  have h : mirrorUnit = centerDirection+sevenL • (dirX+dirY) := by
    simp [mirrorUnit,centerDirection,dirX,dirY,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]
  constructor
  · rw [h,map_add,map_smul,hX,mirrorDX_rate,zero_add,smul_eq_mul]
  · rw [h,map_add,map_smul,hY,mirrorDY_rate,zero_add,smul_eq_mul]

end

end Sphere.Proofs.M529Work.Geo
