import SphereWork.M529.Geo.Triangle
import SphereWork.M529.Geo.GapEdges
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

/- General axial rotation construction adapted from SphereProofs/M517.lean,
   upstream 492736033d4b7b66463a9b2956902e02038f170f, CC BY-NC 4.0. -/
private lemma rotate_inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x*u+y*v+z*w := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  change u*x+v*y+w*z = _
  ring

private def rotateLinear (a : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a 1 1
  map_add' p q := by
    ext k
    fin_cases k <;> simp [turn,xyz] <;> ring
  map_smul' r p := by
    ext k
    fin_cases k <;> simp [turn,xyz] <;> ring

private lemma rotate_norm (a : ℝ) (p : E) : ‖turn a 1 1 p‖ = ‖p‖ := by
  have hsq : ‖turn a 1 1 p‖^2 = ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [rotate_inner_xyz,rotate_inner_xyz]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      _ = (Real.cos a ^ 2+Real.sin a ^ 2)*p 0^2+
          (Real.cos a ^ 2+Real.sin a ^ 2)*p 1^2+p 2^2 := by ring
      _ = _ := by rw [hcs]; ring
  nlinarith [norm_nonneg (turn a 1 1 p),norm_nonneg p]

private def rotateO (a : ℝ) : O :=
  (LinearIsometry.mk (rotateLinear a) (rotate_norm a)).toLinearIsometryEquiv rfl

private lemma rotate_north (a : ℝ) : turn a 1 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k
  fin_cases k <;> simp [turn,xyz]

private lemma rotate_polar (a z θ : ℝ) : turn a 1 1 (polar z θ) = polar z (θ+a) := by
  ext k
  fin_cases k <;> simp [turn,polar,xyz,Real.cos_add,Real.sin_add] <;> ring

private lemma polar_period (z θ : ℝ) : polar z (θ+2*Real.pi) = polar z θ := by
  simp [polar,Real.cos_add_two_pi,Real.sin_add_two_pi]

def cycleGap (z : Vec 3) : Vec 3 := fun i => z (i+1)

lemma cycleGap_sum (z : Vec 3) (hz : (∑ i, z i) = 0) :
    (∑ i, cycleGap z i) = 0 := by
  rw [Fin.sum_univ_three] at hz ⊢
  change z 1+z 2+z 0 = 0
  linarith only [hz]

lemma cycleGap_dist_le (z w : Vec 3) : ‖cycleGap z-cycleGap w‖ ≤ ‖z-w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact norm_le_pi_norm (z-w) (i+1)

lemma cycleGap_scale (a : ℝ) (z : Vec 3) : cycleGap (a•z) = a•cycleGap z := rfl

lemma cycleGap_ideal_one (L : ℝ) : cycleGap (idealVertex L 1) = idealVertex L 0 := by
  funext i
  fin_cases i <;> rfl

lemma cycleGap_ideal_two (L : ℝ) :
    cycleGap (cycleGap (idealVertex L 2)) = idealVertex L 0 := by
  funext i
  fin_cases i <;> rfl

private def cycleLabels : Equiv.Perm (Fin 7) where
  toFun := (![(0 : Fin 7),3,4,5,6,1,2] : Fin 7 → Fin 7)
  invFun := (![(0 : Fin 7),5,6,1,2,3,4] : Fin 7 → Fin 7)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma shape_gap_cycle (m : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    shape (gapPoints m (cycleGap z)) = shape (gapPoints m z) := by
  let a := gapAngle z 0
  let b := gapAngle z 1
  let c := gapAngle z 2
  have hs : a+b+c = 2*Real.pi := gapAngle_sum z hz
  have hangle (i : Fin 3) : gapAngle (cycleGap z) i = gapAngle z (i+1) := rfl
  have hdepth (i : Fin 3) : ringDepth m (cycleGap z) i = ringDepth m z (i+1) := rfl
  refine (shape_eq_iff _ _).mpr ⟨rotateO (-a),cycleLabels,?_⟩
  intro i
  fin_cases i
  · change gapPoints m (cycleGap z) 0 = turn (-a) 1 1 (gapPoints m z 0)
    rw [gapP0,gapP0,rotate_north]
  · change gapPoints m (cycleGap z) 1 = turn (-a) 1 1 (gapPoints m z 3)
    rw [gapU0,gapU1,rotate_polar]
    change polar m 0 = polar m (a+(-a))
    rw [add_neg_cancel]
  · change gapPoints m (cycleGap z) 2 = turn (-a) 1 1 (gapPoints m z 4)
    rw [gapL0,gapL1,rotate_polar,hangle,hdepth]
    change polar (-ringDepth m z 1) (b/2) = polar (-ringDepth m z 1) (a+b/2+(-a))
    congr 1
    ring
  · change gapPoints m (cycleGap z) 3 = turn (-a) 1 1 (gapPoints m z 5)
    rw [gapU1,gapU2,rotate_polar,hangle]
    change polar m b = polar m (a+b+(-a))
    congr 1
    ring
  · change gapPoints m (cycleGap z) 4 = turn (-a) 1 1 (gapPoints m z 6)
    rw [gapL1,gapL2,rotate_polar,hangle,hangle,hdepth]
    change polar (-ringDepth m z 2) (b+c/2) = polar (-ringDepth m z 2) (a+b+c/2+(-a))
    congr 1
    ring
  · change gapPoints m (cycleGap z) 5 = turn (-a) 1 1 (gapPoints m z 1)
    rw [gapU2,gapU0,rotate_polar,hangle,hangle]
    change polar m (b+c) = polar m (0+(-a))
    rw [show b+c = (0+(-a))+2*Real.pi by linarith only [hs],polar_period]
  · change gapPoints m (cycleGap z) 6 = turn (-a) 1 1 (gapPoints m z 2)
    rw [gapL2,gapL0,rotate_polar,hangle,hangle,hangle,hdepth]
    change polar (-ringDepth m z 0) (b+c+a/2) = polar (-ringDepth m z 0) (a/2+(-a))
    rw [show b+c+a/2 = (a/2+(-a))+2*Real.pi by linarith only [hs],polar_period]

end

end Sphere.Proofs.M529Work.Geo
