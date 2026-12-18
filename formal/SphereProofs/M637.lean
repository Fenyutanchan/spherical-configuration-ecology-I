import SphereWork.M637.Bridge
import ThomsonN7.Solution

namespace Sphere.Proofs
open Sphere.Tasks

/-- The sole upstream interface is `Sphere.Work.M637.SevenInput`; its three
components are definitionally the following declarations from Tran, commit
`25f2fa53119273458cfbb3c4230904bffdd61e53`. -/
theorem verifiedM637 : M637 :=
  Sphere.Work.M637.m637_of_sevenInput
    ⟨ThomsonN7.pentBipyramid_mem,
      ThomsonN7.thomson_seven,
      ThomsonN7.thomson_seven_unique⟩

end Sphere.Proofs
