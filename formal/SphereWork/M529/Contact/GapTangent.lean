import SphereWork.M529.Contact.CenterPositive
import SphereWork.M529.Branch.RowFull

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo

/-- Derivative at zero of the gap parametrization, as a linear map in the gap vector. -/
def gapDeriv (M : ℝ) : Vec 3 →ₗ[ℝ] Points 7 :=
  (fderiv ℝ (fun z : Vec 3 => gapPoints M z) 0).toLinearMap

lemma cvel_gapCurve_eq (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3) :
    cvel (gapCurve M z) = gapDeriv M z := by
  have hf : DifferentiableAt ℝ (fun w : Vec 3 => gapPoints M w) 0 :=
    (contDiffAt_gapPoints M hM0 hM1).differentiableAt (by norm_num)
  have hlin : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have hf0 : HasFDerivAt (fun w : Vec 3 => gapPoints M w)
      (fderiv ℝ (fun w : Vec 3 => gapPoints M w) 0) ((0 : ℝ) • z) := by
    simpa using hf.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hlin
  have hcomp_deriv : deriv (fun x : ℝ => gapPoints M (x • z)) 0 =
      fderiv ℝ (fun w : Vec 3 => gapPoints M w) 0 z := by
    simpa [Function.comp_def] using hcomp.deriv
  funext i
  have hcomp_pi : deriv (fun x : ℝ => gapPoints M (x • z)) 0 =
      fun j => deriv (fun t : ℝ => gapPoints M (t • z) j) 0 :=
    deriv_pi (𝕜 := ℝ) (x := (0 : ℝ))
      (φ := fun x : ℝ => gapPoints M (x • z))
      (fun j => (differentiableAt_pi.mp hcomp.differentiableAt) j)
  have hleft : deriv (fun t : ℝ => gapPoints M (t • z) i) 0 =
      (fderiv ℝ (fun w : Vec 3 => gapPoints M w) 0 z) i := by
    rw [← congrFun hcomp_pi i, hcomp_deriv]
  change deriv (fun t : ℝ => gapPoints M (t • z) i) 0 = gapDeriv M z i
  simpa [gapDeriv] using hleft

lemma hasDerivAt_sectorUp_linear (M a : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    HasDerivAt (fun t : ℝ => sectorUp M (t * a))
      (-(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * a) 0 := by
  have hsq : Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - M ^ 2) = 1 - M ^ 2 := by
    rw [← sq, Real.sq_sqrt (by nlinarith)]
  have hfun : (fun t : ℝ => sectorUp M (t * a)) =
      fun t : ℝ => (1 - M ^ 2) * Real.cos (2 * Real.pi / 3 + t * a) + M ^ 2 := by
    funext t
    unfold sectorUp sectorAngle upperRadius
    rw [hsq]
    ring
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ => 2 * Real.pi / 3 + t * a) a 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
    simpa using h1.const_add (2 * Real.pi / 3)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi / 3 + t * a))
      (-Real.sin (2 * Real.pi / 3) * a) 0 := by
    have h := (Real.hasDerivAt_cos (2 * Real.pi / 3 + (0 : ℝ) * a)).comp (0 : ℝ) harg
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h
  have hmul := (hcos.const_mul (1 - M ^ 2)).add_const (M ^ 2)
  convert hmul using 1
  ring

lemma edgeD_gapDeriv_13 (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) :
    edgeD (gapPoints M 0) (gapDeriv M z) 1 3 =
      -(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 0 := by
  let γ := gapCurve M z
  have hγ := gapCurve_contDiffAt M hM0 hM1 z
  have hsum_t : ∀ t : ℝ, (∑ i, (t • z) i) = 0 := by
    intro t; simp [Pi.smul_apply, ← Finset.mul_sum, hz]
  have hinner : (fun t : ℝ => ⟪γ t 1, γ t 3⟫) =
      fun t : ℝ => sectorUp M (t * z 0) := by
    funext t
    change gapPair M (t • z) 1 3 = _
    rw [(gapPair_data M (t • z) (hsum_t t)).e13]
    simp [Pi.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun t : ℝ => ⟪γ t 1, γ t 3⟫)
      (edgeD (gapPoints M 0) (cvel γ) 1 3) 0 := by
    simpa [γ, gapCurve_zero] using inner_first_curve hγ 1 3
  have h2 : HasDerivAt (fun t : ℝ => ⟪γ t 1, γ t 3⟫)
      (-(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 0) 0 := by
    rw [hinner]; exact hasDerivAt_sectorUp_linear M (z 0) hM0 hM1
  simpa [γ, cvel_gapCurve_eq M hM0 hM1 z] using h1.unique h2

lemma edgeD_gapDeriv_35 (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) :
    edgeD (gapPoints M 0) (gapDeriv M z) 3 5 =
      -(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 1 := by
  let γ := gapCurve M z
  have hγ := gapCurve_contDiffAt M hM0 hM1 z
  have hsum_t : ∀ t : ℝ, (∑ i, (t • z) i) = 0 := by
    intro t; simp [Pi.smul_apply, ← Finset.mul_sum, hz]
  have hinner : (fun t : ℝ => ⟪γ t 3, γ t 5⟫) =
      fun t : ℝ => sectorUp M (t * z 1) := by
    funext t
    change gapPair M (t • z) 3 5 = _
    rw [(gapPair_data M (t • z) (hsum_t t)).e35]
    simp [Pi.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun t : ℝ => ⟪γ t 3, γ t 5⟫)
      (edgeD (gapPoints M 0) (cvel γ) 3 5) 0 := by
    simpa [γ, gapCurve_zero] using inner_first_curve hγ 3 5
  have h2 : HasDerivAt (fun t : ℝ => ⟪γ t 3, γ t 5⟫)
      (-(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 1) 0 := by
    rw [hinner]; exact hasDerivAt_sectorUp_linear M (z 1) hM0 hM1
  simpa [γ, cvel_gapCurve_eq M hM0 hM1 z] using h1.unique h2

lemma edgeD_gapDeriv_15 (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) :
    edgeD (gapPoints M 0) (gapDeriv M z) 1 5 =
      -(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 2 := by
  let γ := gapCurve M z
  have hγ := gapCurve_contDiffAt M hM0 hM1 z
  have hsum_t : ∀ t : ℝ, (∑ i, (t • z) i) = 0 := by
    intro t; simp [Pi.smul_apply, ← Finset.mul_sum, hz]
  have hinner : (fun t : ℝ => ⟪γ t 1, γ t 5⟫) =
      fun t : ℝ => sectorUp M (t * z 2) := by
    funext t
    change gapPair M (t • z) 1 5 = _
    rw [(gapPair_data M (t • z) (hsum_t t)).e15]
    simp [Pi.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun t : ℝ => ⟪γ t 1, γ t 5⟫)
      (edgeD (gapPoints M 0) (cvel γ) 1 5) 0 := by
    simpa [γ, gapCurve_zero] using inner_first_curve hγ 1 5
  have h2 : HasDerivAt (fun t : ℝ => ⟪γ t 1, γ t 5⟫)
      (-(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) * z 2) 0 := by
    rw [hinner]; exact hasDerivAt_sectorUp_linear M (z 2) hM0 hM1
  simpa [γ, cvel_gapCurve_eq M hM0 hM1 z] using h1.unique h2


lemma gapCurve_hunit (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, ‖gapCurve M z t i‖ = 1 :=
  Filter.Eventually.of_forall (gapCurve_unit M hM0 hM1 z)

lemma gapDeriv_tangent (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3) :
    Tangent (gapPoints M 0) (gapDeriv M z) := by
  have hγ := gapCurve_contDiffAt M hM0 hM1 z
  have ht := cvel_tangent hγ (gapCurve_hunit M hM0 hM1 z)
  rw [cvel_gapCurve_eq M hM0 hM1 z] at ht
  simpa [gapCurve_zero] using ht

lemma gapCoeff_ne_zero (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    -(1 - M ^ 2) * Real.sin (2 * Real.pi / 3) ≠ 0 := by
  have h1 : 0 < 1 - M ^ 2 := by nlinarith
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hs]
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma edgeD_gapDeriv_eq_zero_of_mem_S9f (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) {p : Fin 7 × Fin 7} (hp : p ∈ S9f) :
    edgeD (gapPoints M 0) (gapDeriv M z) p.1 p.2 = 0 := by
  let γ := gapCurve M z
  have hγ := gapCurve_contDiffAt M hM0 hM1 z
  have hev := gapCurve_active_eventually M hM0 hM1 hz
  have hconst : (fun t : ℝ => ⟪γ t p.1, γ t p.2⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => M := by
    filter_upwards [hev] with t ht
    exact ht ⟨p, hp⟩
  have hzero : deriv (fun t : ℝ => ⟪γ t p.1, γ t p.2⟫) 0 = 0 := by
    simpa using hconst.deriv_eq
  have hfirst := inner_first_curve hγ p.1 p.2
  have hv : edgeD (gapPoints M 0) (cvel γ) p.1 p.2 = 0 := by
    have h' := hfirst.deriv.symm.trans hzero
    simpa [γ, gapCurve_zero] using h'
  simpa [γ, cvel_gapCurve_eq M hM0 hM1 z] using hv

lemma gapDeriv_injective_on_sumzero (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) (hzero : gapDeriv M z = 0) : z = 0 := by
  have hcoeff := gapCoeff_ne_zero M hM0 hM1
  have h13 := edgeD_gapDeriv_13 M hM0 hM1 hz
  have h35 := edgeD_gapDeriv_35 M hM0 hM1 hz
  have h15 := edgeD_gapDeriv_15 M hM0 hM1 hz
  rw [hzero] at h13 h35 h15
  simp only [edgeD, Pi.zero_apply, inner_zero_left, inner_zero_right, add_zero] at h13 h35 h15
  have h0 : z 0 = 0 := (mul_eq_zero.mp h13.symm).resolve_left hcoeff
  have h1 : z 1 = 0 := (mul_eq_zero.mp h35.symm).resolve_left hcoeff
  have h2 : z 2 = 0 := (mul_eq_zero.mp h15.symm).resolve_left hcoeff
  funext i
  fin_cases i <;> simp [h0, h1, h2]

end Sphere.Work.M529
