/- 本文件改编自已合并的 `SphereWork/M564/Action.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Action.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Action.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Capture.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- Action of a stabilizer pair on the full normal space.
   Adapted from SphereProofs/M501.lean by @ChouYuanjue (PR #726),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M567.Move

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n m : ℕ} {X : Points n} {f : ℝ → ℝ}

lemma act {v : Points n} (nv : normalSlice X v)
    {Q : O} {σ : Equiv.Perm (Fin n)} (m : ∀ i, X (σ i) = Q (X i)) :
    let w := fun i => Q.symm (v (σ i))
    normalSlice X w ∧ ‖w‖ = ‖v‖ ∧
    ∀ i, onSlice X w i = Q.symm (onSlice X v (σ i)) := by
  let w := fun i => Q.symm (v (σ i))
  have qw (i) : Q (w i) = v (σ i) := Q.apply_symm_apply _
  have nw (i) : ‖w i‖ = ‖v (σ i)‖ := Q.symm.norm_map _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    change ⟪X i,w i⟫ = 0
    rw [← Q.inner_map_map,qw,← m,nv.1]
  · rintro z ⟨A,hA,eA⟩
    let B : E →ₗ[ℝ] E :=
      Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
    have b (x) : B x = Q (A (Q.symm x)) := rfl
    have skewB (x y) : ⟪B x,y⟫ + ⟪x,B y⟫ = 0 := by
      rw [← Q.symm.inner_map_map (B x), ← Q.symm.inner_map_map x,b,b,
        Q.symm_apply_apply,Q.symm_apply_apply,hA]
    have zero := nv.2 (fun i => B (X i)) ⟨B,skewB,fun i => rfl⟩
    rw [← zero,← Equiv.sum_comp σ (fun i => ⟪v i,B (X i)⟫)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ⟪w i,z i⟫ = ⟪v (σ i),B (X (σ i))⟫
    rw [← Q.inner_map_map (w i),qw,eA,b,m,Q.symm_apply_apply]
  · change ‖w‖ = _
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (nw i).trans_le (norm_le_pi_norm v _)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← nw]
      exact norm_le_pi_norm _ _
  · intro i
    change onSlice X w i = _
    simp only [onSlice,sphericalPath,nw,m i,map_add,map_smul,Q.symm_apply_apply]
    rfl

end Sphere.Work.M567
