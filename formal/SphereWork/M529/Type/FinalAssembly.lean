import SphereWork.M529.Branch.Assembly
import SphereWork.M529.Type.Center
import SphereWork.M529.Type.VertexGroup

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Work.M529

/-- Assembly from the two positive-contact facts, with the HasType facts supplied by
the `Type/Center.lean` and `Type/VertexGroup.lean` files. -/
theorem m529_of_positiveContact
    (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM521 : M521) (hM523 : M523) (hM524 : M524) (hM526 : M526) (hM527 : M527)
    (hpcCenter : ∀ s : ℝ, sevenThreshold ≤ s →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        positiveContact7 (centerZ δ) (codeM + δ) (softExp s))
    (hpcVertex : ∀ s : ℝ, 0 < s → s < sevenThreshold →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        positiveContact7 (vertexZ δ) (codeM + δ) (softExp s)) :
    M529 := by
  exact Sphere.Work.M529.m529_of_branch_data hM501 hM507 hM509 hM512 hM521 hM526 hM527
    hpcCenter centerZ_hasType hpcVertex vertexZ_hasType

end Sphere.Work.M529
