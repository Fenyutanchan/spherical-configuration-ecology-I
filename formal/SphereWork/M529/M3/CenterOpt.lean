import SphereWork.M529.M3.CenterSigns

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

lemma edgeD_symm (X v : Points 7) (i j : Fin 7) : edgeD X v j i = edgeD X v i j := by
  unfold edgeD
  rw [real_inner_comm (v j) (X i), real_inner_comm (X j) (v i)]
  ring

lemma sevenForce_eq_rows (X : Points 7) (v : Points 7) (a b : ℝ) :
    a * (edgeD X v 0 1 + edgeD X v 0 3 + edgeD X v 0 5) +
      b * (edgeD X v 1 2 + edgeD X v 3 2 + edgeD X v 3 4 +
        edgeD X v 5 4 + edgeD X v 5 6 + edgeD X v 1 6) =
    a * northRow X v + b * crossRow X v := by
  unfold northRow crossRow
  rw [edgeD_symm X v 2 3, edgeD_symm X v 4 5]
  ring

/-- The optimized seven-point configuration carries the frame, rings and table data
with positive `r` and `R`. -/
lemma optSeven_data :
    ∃ b x y r R, 0 < b ∧ b < 1 ∧ 0 < r ∧ 0 < R ∧ r ^ 2 = 1 - codeM ^ 2 ∧ R ^ 2 = 1 - b ^ 2 ∧
      r * R = 2 * codeM * (1 + b) ∧ Frame optSeven codeM b r R ∧
      Rings optSeven codeM b x y ∧ CenterTable optSeven codeM b r R ∧
      x = R / r ∧ y = r / R := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  have hcfg := M517_proved.2.2.1
  have h3 : Real.sqrt 3 ^ 2 = 3 := by norm_num [Real.sq_sqrt]
  have hx01 : ⟪optSeven 0, optSeven 1⟫ = codeM := T.h01
  have hx12 : ⟪optSeven 1, optSeven 2⟫ = codeM := T.h12
  have hx24 : ⟪optSeven 2, optSeven 4⟫ = codeM := T.h24
  have hF0 := F.north; have hF1 := F.u; have hF2 := F.e; have hF4 := F.a
  have hr2 : r ^ 2 = 1 - codeM ^ 2 := by
    have h := hcfg.2 1
    rw [hF1] at h
    have h2 : ‖xyz r 0 codeM‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← real_inner_self_eq_norm_sq, xyz_norm_sq] at h2
    linarith
  have hR2 : R ^ 2 = 1 - b ^ 2 := by
    have h := hcfg.2 2
    rw [hF2] at h
    have h2 : ‖xyz (R / 2) (R * Real.sqrt 3 / 2) (-b)‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← real_inner_self_eq_norm_sq, xyz_norm_sq] at h2
    nlinarith [h2, h3]
  have hcros : r * R = 2 * codeM * (1 + b) := by
    rw [hF1, hF2] at hx12
    rw [inner_xyz_c] at hx12
    nlinarith [hx12]
  have hRpos : 0 < R := by
    have hc0 : 0 < codeM := by linarith [W.ml]
    have hb0 : 0 < b := by linarith [W.bl]
    have : 0 < r * R := by rw [hcros]; nlinarith
    nlinarith [hr]
  have hx_eq : x = R / r := by
    have h := congrArg (fun z : E => z 0) H.opp1
    rw [hF4, hF1, hF0] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xyz, PiLp.add_apply,
      PiLp.smul_apply] at h
    -- use inner product with xyz 1 0 0 instead to read x-coordinate
    have h2 := congrArg (fun z : E => ⟪z, xyz 1 0 0⟫) H.opp1
    simp only [inner_add_left, real_inner_smul_left, inner_xyz_c] at h2
    rw [hF4, hF1, hF0] at h2
    simp only [inner_xyz_c] at h2
    field_simp [hr.ne']
    linarith
  have hy_eq : y = r / R := by
    have h := congrArg (fun z : E => ⟪z, xyz 1 0 0⟫) H.rev1
    simp only [inner_add_left, real_inner_smul_left, inner_xyz_c] at h
    rw [hF1, hF4, hF0] at h
    simp only [inner_xyz_c] at h
    field_simp [hRpos.ne']
    linarith
  have hb_pos : 0 < b := by linarith [W.bl]
  have hb_lt : b < 1 := by linarith [W.bu]
  exact ⟨b, x, y, r, R, hb_pos, hb_lt, hr, hRpos, hr2, hR2, hcros, F, H,
    center_table F hr2 hR2 hcros, hx_eq, hy_eq⟩

end Sphere.Proofs.M529Work.M3
