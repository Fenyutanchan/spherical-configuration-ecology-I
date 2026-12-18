import SphereWork.M529.M3.CenterFrame

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity

/-- The 21 inner products of the center configuration in the `Frame` coordinates. -/
structure CenterTable (X : Points 7) (M b r R : ℝ) : Prop where
  h01 : ⟪X 0, X 1⟫ = M
  h02 : ⟪X 0, X 2⟫ = -b
  h03 : ⟪X 0, X 3⟫ = M
  h04 : ⟪X 0, X 4⟫ = -b
  h05 : ⟪X 0, X 5⟫ = M
  h06 : ⟪X 0, X 6⟫ = -b
  h12 : ⟪X 1, X 2⟫ = M
  h13 : ⟪X 1, X 3⟫ = (3 * M ^ 2 - 1) / 2
  h14 : ⟪X 1, X 4⟫ = -M * b - r * R
  h15 : ⟪X 1, X 5⟫ = (3 * M ^ 2 - 1) / 2
  h16 : ⟪X 1, X 6⟫ = M
  h23 : ⟪X 2, X 3⟫ = M
  h24 : ⟪X 2, X 4⟫ = (3 * b ^ 2 - 1) / 2
  h25 : ⟪X 2, X 5⟫ = -M * b - r * R
  h26 : ⟪X 2, X 6⟫ = (3 * b ^ 2 - 1) / 2
  h34 : ⟪X 3, X 4⟫ = M
  h35 : ⟪X 3, X 5⟫ = (3 * M ^ 2 - 1) / 2
  h36 : ⟪X 3, X 6⟫ = -M * b - r * R
  h45 : ⟪X 4, X 5⟫ = M
  h46 : ⟪X 4, X 6⟫ = (3 * b ^ 2 - 1) / 2
  h56 : ⟪X 5, X 6⟫ = M

lemma inner_xyz_c (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

set_option maxHeartbeats 1600000 in
lemma center_table {X : Points 7} {M b r R : ℝ} (H : Frame X M b r R)
    (hr2 : r ^ 2 = 1 - M ^ 2) (hR2 : R ^ 2 = 1 - b ^ 2)
    (hcros : r * R = 2 * M * (1 + b)) : CenterTable X M b r R := by
  have h0 := H.north; have h1 := H.u; have h3 := H.v; have h5 := H.w
  have h4 := H.a; have h6 := H.c; have h2 := H.e
  have sq3 : Real.sqrt 3 ^ 2 = 3 := by norm_num [Real.sq_sqrt]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq, sq3]
  constructor
  · rw [h0, h1, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h0, h2, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h0, h3, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h0, h4, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h0, h5, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h0, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h1, h2, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h1, h3, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h1, h4, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h1, h5, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h1, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h2, h3, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h2, h4, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h2, h5, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h2, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h3, h4, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h3, h5, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h3, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h4, h5, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h4, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]
  · rw [h5, h6, inner_xyz_c]; ring_nf <;> (try simp only [sq3]) <;> nlinarith [hr2, hR2, hcros]

lemma center_table_centerZ {δ : ℝ} (hM0 : 0 < codeM + δ) (hM1 : codeM + δ < 1 / 4) :
    CenterTable (centerZ δ) (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - (codeM + δ) ^ 2)) (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
  have hF := center_frame hM0 hM1
  have hr2 : Real.sqrt (1 - (codeM + δ) ^ 2) ^ 2 = 1 - (codeM + δ) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hb0 := Geo526.depth_pos (m := codeM + δ) hM0 hM1
  have hb1 := Geo526.depth_lt_one (m := codeM + δ) hM0
  have hB0 : 0 < centerB (codeM + δ) := by simpa [centerB, Geo526.depth] using hb0
  have hB1 : centerB (codeM + δ) < 1 := by simpa [centerB, Geo526.depth] using hb1
  have hR2 : Real.sqrt (1 - centerB (codeM + δ) ^ 2) ^ 2 = 1 - centerB (codeM + δ) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hcros : Real.sqrt (1 - (codeM + δ) ^ 2) * Real.sqrt (1 - centerB (codeM + δ) ^ 2) =
      2 * (codeM + δ) * (1 + centerB (codeM + δ)) := by
    have h := Geo526.cross_center_identity (m := codeM + δ) hM0 hM1
    simp only [centerB, Geo526.depth] at h ⊢
    linarith
  exact center_table hF hr2 hR2 hcros

end Sphere.Proofs.M529Work.M3
