import SphereTasks.Part5
import SphereWork.M529.Type.FinalAssembly
import SphereWork.M529.Contact.CenterProof
import SphereWork.M529.Contact.VertexFinal

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM529 (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM521 : M521) (hM523 : M523) (hM524 : M524) (hM526 : M526) (hM527 : M527) : M529 :=
  Sphere.Work.M529.m529_of_positiveContact hM501 hM507 hM509 hM512 hM521 hM523 hM524 hM526 hM527
    (Sphere.Work.M529.positiveContact7_center_eventually hM521)
    (Sphere.Work.M529.positiveContact7_vertex_eventually hM521 hM523 hM527)

end Sphere.Proofs
