import SphereWork.M567.Lift

/-!
# M567：截面小球内的局部结论

对充分大的 `M`，截面小球内的最低构型非退化，且在该小球内唯一。
改编自已合并的 `SphereWork/M564/Local.lean`（@inertia42，PR #853，CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

def localConclusion (s H M : ℝ) :=
  ∀ v : V, ‖v‖ < s → Minimum (dot (designMix H M)) (sliceMap B v) →
    Nondegenerate (designMix H M) (sliceMap B v) ∧
    ∀ w : V, ‖w‖ < s → Minimum (dot (designMix H M)) (sliceMap B w) → w = v

theorem local_minima (C : Coords) (h320 : M320) {H c : ℝ} (hc : 0 < c)
    (grow : ∀ X : Points 7, design7 X → kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X)
    (h122 : M122) (h124 : M124) (h514 : M514) :
    ∃ r s : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < s ∧ ∀ M : ℝ, 1 / r ≤ M → localConclusion s H M := by
  obtain ⟨r,hr,hr1,unif⟩ := C.uniform h320 hc grow h124 h514
  have t : Tendsto (param C.L) (𝓝 0) (𝓝 0) := by
    simpa only [C.origin] using C.param_reg'.continuous.tendsto 0
  have small : ∀ᶠ x in 𝓝 (0:Z), ‖x‖ < r :=
    (continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using hr))
  have near := C.left.and (t.eventually (small.and ((C.at_min h122).and
    (C.lift_hessian h122))))
  obtain ⟨s,hs,good⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨r,s,hr,hr1,hs,fun M hM => ?_⟩
  have M0 : M ≠ 0 := by
    have : 0 < 1 / r := by positivity
    exact (lt_of_lt_of_le this hM).ne'
  have pull (v : V) (sv : ‖v‖ < s) (m : Minimum (dot (designMix H M)) (sliceMap B v)) :
      C.J (param C.L v) = v ∧ ‖param C.L v‖ < r ∧
      fderiv ℝ (C.F H M) (param C.L v) = 0 ∧
      ((∀ u, u ≠ 0 → 0 < hessAt (C.F H M) (param C.L v) u) →
        Nondegenerate (designMix H M) (sliceMap B v)) := by
    obtain ⟨e,p,d,l⟩ := good (y := v) (by rwa [dist_zero_right])
    have eq : C.pts (param C.L v) = sliceMap B v := by rw [Coords.pts,e]
    have m' : Minimum (dot (designMix H M)) (C.pts (param C.L v)) := eq ▸ m
    refine ⟨e,p,d H M M0 m',?_⟩
    rw [← eq]
    exact l H M M0 m'
  intro v sv mv
  obtain ⟨ev,pv,dv,l⟩ := pull v sv mv
  refine ⟨l (unif M hM _ _ pv pv dv dv).2,fun w sw mw => ?_⟩
  obtain ⟨ew,pw,dw,_⟩ := pull w sw mw
  exact ew.symm.trans ((congrArg C.J (unif M hM _ _ pw pv dw dv).1).trans ev)

end Sphere.Work.M567
