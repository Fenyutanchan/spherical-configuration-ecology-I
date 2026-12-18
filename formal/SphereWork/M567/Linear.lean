/- 本文件改编自已合并的 `SphereWork/M564/Linear.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Linear.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Linear.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Linear.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- The linear slice and edge map from SliceLinear.lean, on all normal velocities.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereTasks.Part5
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Work.M567
open Sphere.Tasks

def sectionSpace {n : ℕ} (X : Points n) : Submodule ℝ (Points n) where
  carrier := {v | normalSlice X v}
  zero_mem' := by
    refine ⟨fun i => by simp, fun w _ => by simp⟩
  add_mem' := by
    intro v w hv hw
    change normalSlice X v at hv
    change normalSlice X w at hw
    refine ⟨?_, ?_⟩
    · intro i
      simp [Pi.add_apply,inner_add_right,hv.1 i,hw.1 i]
    · intro t hr
      simp [Pi.add_apply,inner_add_left,Finset.sum_add_distrib,hv.2 t hr,hw.2 t hr]
  smul_mem' := by
    intro a v hv
    change normalSlice X v at hv
    refine ⟨?_, ?_⟩
    · intro i
      simp [Pi.smul_apply,real_inner_smul_right,hv.1 i]
    · intro w hw
      simp [Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum,hv.2 w hw]

lemma eq_zero_of_normal_rotational {n : ℕ} {X v : Points n}
    (h : normalSlice X v) (hr : Rotational X v) : v = 0 := by
  have hs : ∑ j : Fin n, ‖v j‖^2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using h.2 v hr
  funext i
  have h0 : ‖v i‖^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hs i (Finset.mem_univ i)
  exact norm_eq_zero.mp (by nlinarith)

end Sphere.Work.M567
