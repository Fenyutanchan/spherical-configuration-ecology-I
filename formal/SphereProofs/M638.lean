import SphereWork.M638.Cap
import ThomsonN7.Solution

namespace Sphere.Proofs
open Sphere.Tasks

/-!
The task-card signature is unchanged.  Dot supplies the actual source module
at commit `25f2fa53119273458cfbb3c4230904bffdd61e53`.
The local, independently compiled proof is `m638_of_capInput`: it takes the
full cap conclusion, selects the least edge and re-gauges its permutation.
-/
theorem verifiedM638 : M638 :=
  Sphere.Work.M638.m638_of_capInput
    (ThomsonN7.Glue.capSpec_sound ThomsonN7.Final.hcap)

end Sphere.Proofs
