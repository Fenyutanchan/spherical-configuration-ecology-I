import SphereTasks.Part5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def gapAngle (z : Vec 3) (i : Fin 3) : ℝ := 2*Real.pi/3 + z i
def ringDepth (m : ℝ) (z : Vec 3) (i : Fin 3) : ℝ := gapDepth m (gapAngle z i)
def ringRadius (m : ℝ) (z : Vec 3) (i : Fin 3) : ℝ := Real.sqrt (1 - ringDepth m z i ^ 2)

def lowerChord (m : ℝ) (z : Vec 3) (i : Fin 3) : ℝ :=
  ringDepth m z (i+1) * ringDepth m z (i+2) -
    ringRadius m z (i+1) * ringRadius m z (i+2) * Real.cos (gapAngle z i/2)

lemma gapAngle_sum (z : Vec 3) (hz : (∑ i, z i) = 0) :
    gapAngle z 0 + gapAngle z 1 + gapAngle z 2 = 2*Real.pi := by
  rw [Fin.sum_univ_three] at hz
  unfold gapAngle
  linarith only [hz]

private lemma xyz_dot (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x*u + y*v + z*w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u*x + v*y + w*z = _
  ring

lemma gapPolarDot (a b θ φ : ℝ) : ⟪polar a θ, polar b φ⟫ =
    Real.sqrt (1-a^2) * Real.sqrt (1-b^2) * Real.cos (θ-φ) + a*b := by
  unfold polar
  rw [xyz_dot, Real.cos_sub]
  ring

lemma gapP0 (m : ℝ) (z : Vec 3) : gapPoints m z 0 = xyz 0 0 1 := rfl
lemma gapU0 (m : ℝ) (z : Vec 3) : gapPoints m z 1 = polar m 0 := rfl
lemma gapL0 (m : ℝ) (z : Vec 3) :
    gapPoints m z 2 = polar (-ringDepth m z 0) (gapAngle z 0/2) := rfl
lemma gapU1 (m : ℝ) (z : Vec 3) : gapPoints m z 3 = polar m (gapAngle z 0) := rfl
lemma gapL1 (m : ℝ) (z : Vec 3) :
    gapPoints m z 4 = polar (-ringDepth m z 1) (gapAngle z 0+gapAngle z 1/2) := rfl
lemma gapU2 (m : ℝ) (z : Vec 3) :
    gapPoints m z 5 = polar m (gapAngle z 0+gapAngle z 1) := rfl
lemma gapL2 (m : ℝ) (z : Vec 3) :
    gapPoints m z 6 = polar (-ringDepth m z 2)
      (gapAngle z 0+gapAngle z 1+gapAngle z 2/2) := rfl

lemma lowerChord_zero (m : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    lowerChord m z 0 = ⟪gapPoints m z 4, gapPoints m z 6⟫ := by
  have hs := gapAngle_sum z hz
  have he : (gapAngle z 0 + gapAngle z 1/2) -
      (gapAngle z 0 + gapAngle z 1 + gapAngle z 2/2) = -(Real.pi - gapAngle z 0/2) := by
    linarith only [hs]
  rw [gapL1, gapL2, gapPolarDot, neg_sq, neg_sq, he, Real.cos_neg, Real.cos_pi_sub]
  change ringDepth m z 1 * ringDepth m z 2 -
    ringRadius m z 1 * ringRadius m z 2 * Real.cos (gapAngle z 0/2) = _
  unfold ringRadius
  ring

lemma lowerChord_one (m : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    lowerChord m z 1 = ⟪gapPoints m z 2, gapPoints m z 6⟫ := by
  have hs := gapAngle_sum z hz
  have he : gapAngle z 0/2 -
      (gapAngle z 0 + gapAngle z 1 + gapAngle z 2/2) = -(Real.pi + gapAngle z 1/2) := by
    linarith only [hs]
  rw [gapL0, gapL2, gapPolarDot, neg_sq, neg_sq, he, Real.cos_neg, Real.cos_add, Real.cos_pi, Real.sin_pi]
  change ringDepth m z 2 * ringDepth m z 0 -
    ringRadius m z 2 * ringRadius m z 0 * Real.cos (gapAngle z 1/2) = _
  unfold ringRadius
  ring

lemma lowerChord_two (m : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    lowerChord m z 2 = ⟪gapPoints m z 2, gapPoints m z 4⟫ := by
  have hs := gapAngle_sum z hz
  have he : gapAngle z 0/2 - (gapAngle z 0 + gapAngle z 1/2) =
      -(Real.pi - gapAngle z 2/2) := by
    linarith only [hs]
  rw [gapL0, gapL1, gapPolarDot, neg_sq, neg_sq, he, Real.cos_neg, Real.cos_pi_sub]
  change ringDepth m z 0 * ringDepth m z 1 -
    ringRadius m z 0 * ringRadius m z 1 * Real.cos (gapAngle z 2/2) = _
  unfold ringRadius
  ring

lemma lowerChord_le_of_cap {m : ℝ} {z : Vec 3} (hz : (∑ i, z i) = 0)
    (hcap : MaxLe (gapPoints m z) m) (i : Fin 3) : lowerChord m z i ≤ m := by
  fin_cases i
  · exact (lowerChord_zero m z hz).le.trans (hcap 4 6 (by decide))
  · exact (lowerChord_one m z hz).le.trans (hcap 2 6 (by decide))
  · exact (lowerChord_two m z hz).le.trans (hcap 2 4 (by decide))

end

end Sphere.Proofs.M529Work.Geo
