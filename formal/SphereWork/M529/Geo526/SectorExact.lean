import SphereWork.M529.Geo526.Sector
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

/- The finite expansion over the 21 edges adapts the expansion in
   SphereWork/M524/Geometry.lean at 800d6ec, CC BY-NC 4.0. -/
private lemma sum_pairs_seven (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
    F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 1 2 + F 1 3 + F 1 4 + F 1 5 +
    F 1 6 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 3 4 + F 3 5 + F 3 6 + F 4 5 + F 4 6 + F 5 6 := by
  simp only [Fin.sum_univ_seven, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]
  norm_num; ring

private lemma polar_north (a θ : ℝ) : ⟪xyz 0 0 1, polar a θ⟫ = a := by
  have h : polar 1 0 = xyz 0 0 1 := by simp [polar, xyz]
  rw [← h, gapPolarDot]
  norm_num

private lemma up_dot (m x a b : ℝ) (h : Real.cos (a-b) = Real.cos (sectorAngle x)) :
    ⟪polar m a, polar m b⟫ = sectorUp m x := by
  rw [gapPolarDot,h]
  rfl

private lemma near_dot (m x a b : ℝ) (h : Real.cos (a-b) = Real.cos (sectorAngle x/2)) :
    ⟪polar m a, polar (-sectorDepth m x) b⟫ = sectorNear m x := by
  rw [gapPolarDot, h, neg_sq]
  unfold sectorNear upperRadius sectorRadius
  ring

private lemma near_dot_rev (m x a b : ℝ) (h : Real.cos (b-a) = Real.cos (sectorAngle x/2)) :
    ⟪polar (-sectorDepth m x) a, polar m b⟫ = sectorNear m x := by
  rw [real_inner_comm]
  exact near_dot m x b a h

private lemma far_dot (m x y z a b : ℝ)
    (h : Real.cos (a-b) = -Real.cos ((sectorAngle y-sectorAngle z)/2)) :
    ⟪polar m a, polar (-sectorDepth m x) b⟫ = sectorFar m x y z := by
  rw [gapPolarDot, h, neg_sq]
  unfold sectorFar upperRadius sectorRadius
  ring

private lemma far_dot_rev (m x y z a b : ℝ)
    (h : Real.cos (b-a) = -Real.cos ((sectorAngle y-sectorAngle z)/2)) :
    ⟪polar (-sectorDepth m x) a, polar m b⟫ = sectorFar m x y z := by
  rw [real_inner_comm]
  exact far_dot m x y z b a h

lemma gapEnergy_reduced (f : ℝ → ℝ) (m : ℝ) (z : Vec 3) (hs : (∑ i, z i) = 0) :
    Energy (dot f) (gapPoints m z) = gapEnergySym f m (z 0) (z 1) (z 2) := by
  let w (i : Fin 3) := gapAngle z i
  let F (i j : Fin 7) := ⟪gapPoints m z i, gapPoints m z j⟫
  have ws : w 0 + w 1 + w 2 = 2*Real.pi := gapAngle_sum z hs
  have E01 : F 0 1 = m := by exact polar_north _ _
  have E02 : F 0 2 = -sectorDepth m (z 0) := by exact polar_north _ _
  have E03 : F 0 3 = m := by exact polar_north _ _
  have E04 : F 0 4 = -sectorDepth m (z 1) := by exact polar_north _ _
  have E05 : F 0 5 = m := by exact polar_north _ _
  have E06 : F 0 6 = -sectorDepth m (z 2) := by exact polar_north _ _
  have E12 : F 1 2 = sectorNear m (z 0) := by
    apply near_dot
    change Real.cos (0-w 0/2) = Real.cos (w 0/2)
    rw [zero_sub,Real.cos_neg]
  have E13 : F 1 3 = sectorUp m (z 0) := by
    apply up_dot
    change Real.cos (0-w 0) = Real.cos (w 0)
    rw [zero_sub,Real.cos_neg]
  have E14 : F 1 4 = sectorFar m (z 1) (z 2) (z 0) := by
    apply far_dot
    change Real.cos (0-(w 0+w 1/2)) = -Real.cos ((w 2-w 0)/2)
    rw [show 0-(w 0+w 1/2) = -(Real.pi-(w 2-w 0)/2) by linarith only [ws],
      Real.cos_neg, Real.cos_pi_sub]
  have E15 : F 1 5 = sectorUp m (z 2) := by
    apply up_dot
    change Real.cos (0-(w 0+w 1)) = Real.cos (w 2)
    rw [show 0-(w 0+w 1) = -(2*Real.pi-w 2) by linarith only [ws],
      Real.cos_neg, Real.cos_two_pi_sub]
  have E16 : F 1 6 = sectorNear m (z 2) := by
    apply near_dot
    change Real.cos (0-(w 0+w 1+w 2/2)) = Real.cos (w 2/2)
    rw [show 0-(w 0+w 1+w 2/2) = -(2*Real.pi-w 2/2) by linarith only [ws],
      Real.cos_neg, Real.cos_two_pi_sub]
  have E23 : F 2 3 = sectorNear m (z 0) := by
    apply near_dot_rev
    change Real.cos (w 0-w 0/2) = Real.cos (w 0/2)
    congr 1
    ring
  have E24 : F 2 4 = sectorLower m (z 2) (z 0) (z 1) := (lowerChord_two m z hs).symm
  have E25 : F 2 5 = sectorFar m (z 0) (z 1) (z 2) := by
    apply far_dot_rev
    change Real.cos ((w 0+w 1)-w 0/2) = -Real.cos ((w 1-w 2)/2)
    rw [show (w 0+w 1)-w 0/2 = Real.pi+(w 1-w 2)/2 by linarith only [ws],
      Real.cos_add, Real.cos_pi, Real.sin_pi]
    ring
  have E26 : F 2 6 = sectorLower m (z 1) (z 2) (z 0) := (lowerChord_one m z hs).symm
  have E34 : F 3 4 = sectorNear m (z 1) := by
    apply near_dot
    change Real.cos (w 0-(w 0+w 1/2)) = Real.cos (w 1/2)
    rw [show w 0-(w 0+w 1/2) = -(w 1/2) by ring, Real.cos_neg]
  have E35 : F 3 5 = sectorUp m (z 1) := by
    apply up_dot
    change Real.cos (w 0-(w 0+w 1)) = Real.cos (w 1)
    rw [show w 0-(w 0+w 1) = -w 1 by ring, Real.cos_neg]
  have E36 : F 3 6 = sectorFar m (z 2) (z 0) (z 1) := by
    apply far_dot
    change Real.cos (w 0-(w 0+w 1+w 2/2)) = -Real.cos ((w 0-w 1)/2)
    rw [show w 0-(w 0+w 1+w 2/2) = -(Real.pi-(w 0-w 1)/2) by linarith only [ws],
      Real.cos_neg, Real.cos_pi_sub]
  have E45 : F 4 5 = sectorNear m (z 1) := by
    apply near_dot_rev
    change Real.cos ((w 0+w 1)-(w 0+w 1/2)) = Real.cos (w 1/2)
    congr 1
    ring
  have E46 : F 4 6 = sectorLower m (z 0) (z 1) (z 2) := (lowerChord_zero m z hs).symm
  have E56 : F 5 6 = sectorNear m (z 2) := by
    apply near_dot
    change Real.cos ((w 0+w 1)-(w 0+w 1+w 2/2)) = Real.cos (w 2/2)
    rw [show (w 0+w 1)-(w 0+w 1+w 2/2) = -(w 2/2) by ring, Real.cos_neg]
  change (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (F i j)) = _
  rw [sum_pairs_seven (fun i j => f (F i j)), E01,E02,E03,E04,E05,E06,E12,E13,E14,E15,E16,
    E23,E24,E25,E26,E34,E35,E36,E45,E46,E56]
  unfold gapEnergySym sector
  ring

end

end Sphere.Proofs.M529Work.Geo526
