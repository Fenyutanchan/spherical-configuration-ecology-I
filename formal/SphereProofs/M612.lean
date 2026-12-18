import SphereTasks.Part1B
import SphereTasks.Part6
import SphereWork.M612.M4DescentProof
import SphereWork.M612.M4FinalBridge

open Sphere.Tasks

namespace Sphere.Proofs

/-- M612: elimination of stable variables and analytic descent to the two dihedral invariants.
The proof establishes the generic analytic descent `GenericDescentInterface` for every analytic
germ invariant under the two generators `turnP2 (π/5)` and `mirrorP2`, and then feeds it to the
already-compiled reduction `m612_of_generic_descent`. -/
theorem verifiedM612 (hM610 : M610) (hM611 : M611) (hM130 : M130) : M612 :=
  Sphere.Work.M612.M4.m612_of_generic_descent
    Sphere.Work.M612.M4.generic_descent_proof

end Sphere.Proofs
