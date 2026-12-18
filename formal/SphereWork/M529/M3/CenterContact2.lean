import SphereWork.M529.M3.CenterContact

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity
open Sphere.Proofs.M529Work.Numeric

/-- First-order contact identity with the explicit weights on the center branch. -/
lemma center_first_order {δ : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4)
    {s : ℝ} (hs : 0 < s) {v : Points 7} (hv : Tangent (centerZ δ) v) :
    firstVar (softExp s) (centerZ δ) v +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        wCenter s (codeM + δ) (centerB (codeM + δ))
          (Real.sqrt (1 - centerB (codeM + δ) ^ 2) / Real.sqrt (1 - (codeM + δ) ^ 2))
          (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
          (Real.sqrt (1 - (codeM + δ) ^ 2)) (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) i j *
          edgeD (centerZ δ) v i j = 0 := by
  let M := codeM + δ
  let b := centerB M
  let r := Real.sqrt (1 - M ^ 2)
  let R := Real.sqrt (1 - b ^ 2)
  have hM0 : 0 < M := add_pos codeM_pos hδ
  have hb0 : 0 < b := centerB_pos hM0 hM1
  have hb1 : b < 1 := centerB_lt_one hM0
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hF := center_frame (δ := δ) hM0 hM1
  have hring : Rings (centerZ δ) M b (R / r) (r / R) := hF.rings hr0 hR0
  have hT := center_table_centerZ (δ := δ) hM0 hM1
  rw [sum_wCenter]
  rw [firstVar_center_ring hT hring hs hv]
  have hcross := hring.crossD hv
  rw [hcross]
  have hden : 2 * M + b * (r / R) ≠ 0 := by
    have : 0 < 2 * M + b * (r / R) := by positivity
    exact ne_of_gt this
  have hcmul : cC s (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2)) (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) *
      (2 * (codeM + δ) + centerB (codeM + δ) *
        (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))) =
      -downC s (codeM + δ) (centerB (codeM + δ))
        (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
        (Real.sqrt (1 - (codeM + δ) ^ 2)) (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
    have hden' : 2 * (codeM + δ) + centerB (codeM + δ) *
        (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2)) ≠ 0 := by
      simpa [M, b, r, R] using hden
    unfold cC
    exact div_mul_cancel₀ _ hden'
  unfold aC
  linear_combination hcmul * poleRow (centerZ δ) v

end Sphere.Proofs.M529Work.M3
