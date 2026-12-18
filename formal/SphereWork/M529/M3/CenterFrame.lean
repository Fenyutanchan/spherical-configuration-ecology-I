import SphereWork.M529.Branch.Basic
import SphereWork.M529.Branch.Rigidity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity

def centerB (M : ℝ) : ℝ := gapDepth M (2 * Real.pi / 3)

lemma centerZ_coords_all (δ : ℝ) :
    centerZ δ 0 = xyz 0 0 1 ∧
    centerZ δ 1 = polar (codeM + δ) 0 ∧
    centerZ δ 3 = polar (codeM + δ) (2 * Real.pi / 3) ∧
    centerZ δ 5 = polar (codeM + δ) (4 * Real.pi / 3) ∧
    centerZ δ 2 = polar (-(centerB (codeM + δ))) (Real.pi / 3) ∧
    centerZ δ 4 = polar (-(centerB (codeM + δ))) Real.pi ∧
    centerZ δ 6 = polar (-(centerB (codeM + δ))) (5 * Real.pi / 3) := by
  have hz : centerZ δ = gapPoints (codeM + δ) 0 := centerZ_eq_gapPoints δ
  rw [hz]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gapPoints, gapAngle, ringDepth, centerB] <;> congr 1 <;> ring

lemma center_frame {δ : ℝ} (hM0 : 0 < codeM + δ) (hM1 : codeM + δ < 1 / 4) :
    Frame (centerZ δ) (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - (codeM + δ) ^ 2)) (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
  let M := codeM + δ
  let b := centerB M
  have hb0 : 0 < b := by
    have h := Geo526.depth_pos (m := M) hM0 hM1
    simpa [b, centerB, Geo526.depth] using h
  have hb1 : b < 1 := by
    have h := Geo526.depth_lt_one (m := M) hM0
    simpa [b, centerB, Geo526.depth] using h
  have hcs : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsn : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcs4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.cos_two_pi_sub, hcs]
  have hsn4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.sin_two_pi_sub, hsn]
  have hcs1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsn1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  obtain ⟨h0, h1, h3, h5, h2, h4, h6⟩ := centerZ_coords_all δ
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    simp [polar, xyz]
  · rw [h3]
    simp only [polar, xyz, hcs, hsn]
    congr 1 <;> ring
  · rw [h5]
    simp only [polar, xyz, hcs4, hsn4]
    congr 1 <;> ring
  · rw [h4]
    simp [polar, xyz]
  · have c5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, hcs1]
    have s5 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
        Real.sin_two_pi_sub, hsn1]
    rw [h6]
    simp only [polar, xyz, c5, s5]
    congr 1 <;> ring
  · rw [h2]
    simp only [polar, xyz, hcs1, hsn1]
    congr 1 <;> ring

end Sphere.Proofs.M529Work.M3
