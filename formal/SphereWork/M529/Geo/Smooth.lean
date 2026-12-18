import SphereWork.M529.Geo.Sector
import SphereWork.M529.Geo.Center

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped Topology

noncomputable section

def reducedEnergy (s : ℝ) (p : ℝ × Vec 3) : ℝ :=
  gapEnergySym (softExp s) p.1 (p.2 0) (p.2 1) (p.2 2)

lemma sectorDepth_zero (m : ℝ) : sectorDepth m 0 = depth m := by
  simp [sectorDepth, sectorAngle, depth]

end

end Sphere.Proofs.M529Work.Geo
