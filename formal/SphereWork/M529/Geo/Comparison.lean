import SphereTasks.Part5
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

def gapSquare (z : Vec 3) : ℝ := ∑ i, z i ^ 2
def gapProduct (z : Vec 3) : ℝ := ∏ i, z i


end

end Sphere.Proofs.M529Work.Geo
