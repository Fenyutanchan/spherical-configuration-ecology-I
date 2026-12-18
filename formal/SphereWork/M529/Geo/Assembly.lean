import SphereWork.M529.Geo.Cap
import SphereWork.M529.Geo.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

lemma center_eq_gap_zero (m : ℝ) : center m = gapPoints m 0 := by
  unfold center gapLine
  have hz : (![2*(0 : ℝ), -(0 : ℝ), -(0 : ℝ)] : Vec 3) = 0 := by
    funext i
    fin_cases i <;> norm_num
  rw [hz]

lemma continuous_softExp (s : ℝ) : Continuous (softExp s) := by
  unfold softExp
  exact (((continuous_const.mul continuous_id).rexp).sub continuous_const).div_const s


end

end Sphere.Proofs.M529Work.Geo
