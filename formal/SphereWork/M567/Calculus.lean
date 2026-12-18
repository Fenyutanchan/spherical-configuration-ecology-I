/- 本文件改编自已合并的 `SphereWork/M564/Calculus.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），删去了只属于八点的两条引理，改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Local second-derivative chain rule adapted from SphereWork/M582/Calculus.lean
   by @inertia42 (PR #848), 54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M567.Coordinates

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma line_d (x v : U) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

lemma mul_d (v : U) (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
  simpa using (hasDerivAt_id' t).smul_const v

lemma chain_dd {F : U → ℝ} {c : ℝ → U} {Y v : U}
    (hF : ContDiffAt ℝ 2 F Y) (hc : ContDiffAt ℝ 2 c 0) (e : c 0 = Y) (d : HasDerivAt c v 0) :
    HasDerivAt (deriv (fun t => F (c t)))
      (hessAt F Y v + fderiv ℝ F Y (deriv (deriv c) 0)) 0 := by
  have eq : deriv (fun t => F (c t)) =ᶠ[𝓝 (0:ℝ)] fun t => fderiv ℝ F (c t) (deriv c t) := by
    have tc : Tendsto c (𝓝 0) (𝓝 Y) := e ▸ hc.continuousAt.tendsto
    filter_upwards [hc.eventually (by decide),tc.eventually (hF.eventually (by decide))] with t ht hf
    exact ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by decide)).hasDerivAt).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ eq
  have a : ContDiffAt ℝ 1 (fderiv ℝ F) Y := hF.fderiv_right (by decide)
  have b : ContDiffAt ℝ 1 (deriv c) 0 := hc.derivWithin (by decide)
  have t := ((a.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).clm_apply
    (b.differentiableAt (by decide)).hasDerivAt
  simpa only [Function.comp_apply,e,d.deriv,hessAt] using t

lemma dd_zero {F : U → ℝ} (hF : ContDiffAt ℝ 2 F 0) (v : U) :
    HasDerivAt (deriv (fun t : ℝ => F (t • v))) (hessAt F 0 v) 0 := by
  have c : ContDiffAt ℝ 2 (fun t : ℝ => t • v) 0 := by fun_prop
  have h : deriv (fun t : ℝ => t • v) = fun _ => v := funext fun s => (mul_d v s).deriv
  have d := chain_dd hF c (zero_smul ℝ v) (mul_d v 0)
  rw [h,deriv_const,map_zero,add_zero] at d
  exact d

lemma line_dd {F : U → ℝ} {x : U} (hF : ContDiffAt ℝ 2 F x) (v : U) :
    HasDerivAt (deriv (fun t : ℝ => F (x+t • v))) (hessAt F x v) 0 := by
  have c : ContDiffAt ℝ 2 (fun t : ℝ => x+t • v) 0 := by fun_prop
  have h : deriv (fun t : ℝ => x+t • v) = fun _ => v := funext fun s => (line_d x v s).deriv
  have d := chain_dd hF c (by simp) (line_d x v 0)
  rw [h,deriv_const,map_zero,add_zero] at d
  exact d

end Sphere.Work.M567
