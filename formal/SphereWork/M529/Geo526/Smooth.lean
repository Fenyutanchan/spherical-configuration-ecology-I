import SphereWork.M529.Geo526.Sector
import SphereWork.M529.Geo526.Center

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks
open scoped Topology

noncomputable section

def reducedEnergy (s : ℝ) (p : ℝ × Vec 3) : ℝ :=
  gapEnergySym (softExp s) p.1 (p.2 0) (p.2 1) (p.2 2)

lemma sectorDepth_zero (m : ℝ) : sectorDepth m 0 = depth m := by
  simp [sectorDepth, sectorAngle, depth]

end

end Sphere.Proofs.M529Work.Geo526
