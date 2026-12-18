/- 本文件改编自已合并的 `SphereWork/M564/Slice.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Slice.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Slice.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Slice.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- Normal slice regularity and the metric projection, from SliceExp.lean.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M567.Linear
import SphereWork.M567.Exponential

noncomputable section
open Filter Metric NormedSpace
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Work.M567
open Sphere.Tasks

def sliceMap {n : ℕ} (X : Points n) (v : sectionSpace X) : Points n :=
  onSlice X v.val

private def coordGen {n : ℕ} (X : Points n) (i : Fin n) :
    sectionSpace X →L[ℝ] (E →L[ℝ] E) :=
  (gen (X i)).comp
    ((ContinuousLinearMap.proj i).comp (sectionSpace X).subtypeL)

private lemma slice_exp {n : ℕ} {X : Points n} (hX : Configuration X)
    (v : sectionSpace X) (i : Fin n) :
    sliceMap X v i = exp (coordGen X i v) (X i) := by
  have ht : normalSlice X v.val := v.property
  symm
  simpa only [sliceMap,onSlice,sphericalPath,one_mul,coordGen,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,Submodule.subtypeL_apply] using
    (orbit_eq (hX.2 i) (ht.1 i))

theorem slice_smooth {n : ℕ} {X : Points n} (hX : Configuration X) :
    ContDiff ℝ 3 (sliceMap X) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  apply contDiffAt_pi.mpr
  intro i
  simp_rw [slice_exp hX]
  exact (((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp v
    (coordGen X i).contDiff.contDiffAt).clm_apply contDiffAt_const)

theorem slice_zero {n : ℕ} (X : Points n) : sliceMap X 0 = X := by
  funext i
  simp [sliceMap,onSlice,sphericalPath]

theorem slice_strict {n : ℕ} {X : Points n} (hX : Configuration X) :
    HasStrictFDerivAt (sliceMap X) (sectionSpace X).subtypeL 0 := by
  have reg := (slice_smooth hX).contDiffAt (x:= (0 : sectionSpace X))
  have dif := reg.differentiableAt (by decide)
  have derivative : fderiv ℝ (sliceMap X) 0 = (sectionSpace X).subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have d := hasDerivAt_pi.mp
      (dif.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)) i
    have hcoord : coordGen X i v (X i) = v.val i := by
      have ht : normalSlice X v.val := v.property
      change gen (X i) (v.val i) (X i) = _
      rw [gen_apply,real_inner_self_eq_norm_sq,hX.2,real_inner_comm,ht.1,
        one_pow,one_smul,zero_smul,sub_zero]
    have d' := (hasDerivAt_exp_smul_const (coordGen X i v) (0:ℝ)).clm_apply
      (hasDerivAt_const (0:ℝ) (X i))
    rw [zero_smul ℝ (coordGen X i v),exp_zero,one_mul,hcoord,map_zero,add_zero] at d'
    apply d.unique
    have hEq (t : ℝ) : sliceMap X (t • v) i = exp (t • coordGen X i v) (X i) := by
      rw [slice_exp hX,map_smul]
    change HasDerivAt (fun t : ℝ => sliceMap X (t • v) i) (v.val i) 0
    simp_rw [hEq]
    exact d'
  exact reg.hasStrictFDerivAt (derivative ▸ dif.hasFDerivAt) (by decide)

theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape : Points n → ShapeSpace n) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  apply (shape_dist_le_iff X Y dist_nonneg).mpr
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, ?_⟩
  intro i
  have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist X Y)).mp (le_refl _) i
  change ‖X i - Y i‖ ≤ dist X Y
  simpa only [dist_eq_norm] using h

end Sphere.Work.M567
