import SphereWork.M529.M3.CenterFirst
import SphereWork.M529.Chart.Local
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity

lemma xyz_norm_sq (x y z : ℝ) : ⟪xyz x y z, xyz x y z⟫ = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [inner_xyz_c]; ring

/-- `northRow` and `poleRow` are linearly independent functionals on the tangent space
of a framed configuration. -/
lemma northRow_poleRow_indep {X : Points 7} {M b r R : ℝ}
    (H : Frame X M b r R) (T : CenterTable X M b r R)
    (hr2 : r ^ 2 = 1 - M ^ 2) (hR2 : R ^ 2 = 1 - b ^ 2)
    (hr : 0 < r) (hR : 0 < R) {α β : ℝ}
    (h : ∀ v : Points 7, Tangent X v → α * northRow X v + β * poleRow X v = 0) :
    α = 0 ∧ β = 0 := by
  have h1 := H.u; have h0 := H.north; have h2 := H.e
  have h3 : Real.sqrt 3 ^ 2 = 3 := by norm_num [Real.sq_sqrt]
  have hx11 : ⟪X 1, X 1⟫ = 1 := by
    rw [h1, xyz_norm_sq]; nlinarith [hr2]
  have hx22 : ⟪X 2, X 2⟫ = 1 := by
    rw [h2, xyz_norm_sq]; nlinarith [hR2, h3]
  have hx10 : ⟪X 1, xyz 0 0 1⟫ = M := by rw [h1, inner_xyz_c]; ring
  have hx20 : ⟪X 2, xyz 0 0 1⟫ = -b := by rw [h2, inner_xyz_c]; ring
  have hxz1 : ⟪xyz 0 0 1, X 1⟫ = M := by rw [h1, inner_xyz_c]; ring
  have hxz2 : ⟪xyz 0 0 1, X 2⟫ = -b := by rw [h2, inner_xyz_c]; ring
  let vU : Points 7 := fun i => if i = 1 then xyz 0 0 1 - M • X 1 else 0
  have hvU : Tangent X vU := by
    intro i
    by_cases hi : i = 1
    · subst hi
      change ⟪X 1, xyz 0 0 1 - M • X 1⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, hx11, hx10]
      ring
    · have hv : vU i = 0 := by simp [vU, hi]
      rw [hv]; exact inner_zero_right _
  have hpoleU : poleRow X vU = 0 := by
    unfold poleRow
    simp [edgeD, vU, show (2 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 1 by decide,
      show (6 : Fin 7) ≠ 1 by decide]
  have hnorthU : northRow X vU = r ^ 2 := by
    unfold northRow
    have e01 : edgeD X vU 0 1 = r ^ 2 := by
      have hv0 : vU (0 : Fin 7) = 0 := by simp [vU, show (0 : Fin 7) ≠ 1 by decide]
      have hv1 : vU (1 : Fin 7) = xyz 0 0 1 - M • X 1 := by simp [vU]
      unfold edgeD
      rw [hv0, hv1, inner_zero_left, zero_add, h0, inner_sub_right, real_inner_smul_right,
        xyz_norm_sq, hxz1]
      norm_num
      nlinarith [hr2]
    have e03 : edgeD X vU 0 3 = 0 := by
      simp [edgeD, vU, show (3 : Fin 7) ≠ 1 by decide]
    have e05 : edgeD X vU 0 5 = 0 := by
      simp [edgeD, vU, show (5 : Fin 7) ≠ 1 by decide]
    rw [e01, e03, e05]; ring
  have hU := h vU hvU
  rw [hnorthU, hpoleU] at hU
  have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hα : α = 0 := by nlinarith [hU, hr2pos]
  refine ⟨hα, ?_⟩
  have h' : ∀ v : Points 7, Tangent X v → β * poleRow X v = 0 := by
    intro v hv
    have := h v hv
    rw [hα, zero_mul, zero_add] at this
    exact this
  let vL : Points 7 := fun i => if i = 2 then xyz 0 0 1 + b • X 2 else 0
  have hvL : Tangent X vL := by
    intro i
    by_cases hi : i = 2
    · subst hi
      change ⟪X 2, xyz 0 0 1 + b • X 2⟫ = 0
      rw [inner_add_right, real_inner_smul_right, hx22, hx20]
      ring
    · have hv : vL i = 0 := by simp [vL, hi]
      rw [hv]; exact inner_zero_right _
  have hnorthL : northRow X vL = 0 := by
    unfold northRow
    simp [edgeD, vL, show (1 : Fin 7) ≠ 2 by decide, show (3 : Fin 7) ≠ 2 by decide,
      show (5 : Fin 7) ≠ 2 by decide]
  have hpoleL : poleRow X vL = R ^ 2 := by
    unfold poleRow
    have e02 : edgeD X vL 0 2 = R ^ 2 := by
      have hv0 : vL (0 : Fin 7) = 0 := by simp [vL, show (0 : Fin 7) ≠ 2 by decide]
      have hv2 : vL (2 : Fin 7) = xyz 0 0 1 + b • X 2 := by simp [vL]
      unfold edgeD
      rw [hv0, hv2, inner_zero_left, zero_add, h0, inner_add_right, real_inner_smul_right,
        xyz_norm_sq, hxz2]
      norm_num
      nlinarith [hR2]
    have e04 : edgeD X vL 0 4 = 0 := by
      simp [edgeD, vL, show (4 : Fin 7) ≠ 2 by decide]
    have e06 : edgeD X vL 0 6 = 0 := by
      simp [edgeD, vL, show (6 : Fin 7) ≠ 2 by decide]
    rw [e02, e04, e06]; ring
  have hL := h' vL hvL
  rw [hpoleL] at hL
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hR
  exact (by nlinarith [hL, hR2pos] : β = 0)

end Sphere.Proofs.M529Work.M3
