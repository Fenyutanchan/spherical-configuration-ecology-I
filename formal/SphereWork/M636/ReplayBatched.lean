import SphereWork.M636.ReplayMaterialize

namespace Sphere.Work.M636

private theorem replayBoxLink (b c : QBox)
    (x : b.x = c.x) (y : b.y = c.y) (z : b.z = c.z) : b = c :=
  qBox_extensional b c x y z

namespace Batched
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
m636_materialize ""
end Batched

theorem verified_fast_batched : checkFast 48 0 initialBox initialA initialD = true := by
  have hB : Batched.br = initialBox := by apply replayBoxLink <;> decide +kernel
  have hA : Batched.ar = initialA := by decide +kernel
  have hD : Batched.dr = initialD := by decide +kernel
  simpa only [hB,hA,hD] using Batched.pr

theorem verified_distinct_batched : checkDistinctCert 48 0 initialBox initialA initialD = true :=
  checkFast_sound _ _ _ _ _ verified_fast_batched

end Sphere.Work.M636
