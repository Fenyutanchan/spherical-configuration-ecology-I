import SphereWork.M529.Geo.Center
import SphereWork.M529.Geo.GapEdges
import SphereWork.M529.Geo.DepthSlopes
import SphereWork.M529.Geo.GapLinearBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology

noncomputable section

def radius0 (m : ℝ) : ℝ := Real.sqrt (1-depth m^2)

def lowerD (m : ℝ) : ℝ := Real.sqrt 3*radius0 m^2/4-3*depth m*depthA m/2

def edgeLinear (m : ℝ) (i : Fin 3) : GapCLM :=
    (3*depth m*depthM m-1) • dM +
    (3*depth m*depthA m/2) • (dZ (i+1)+dZ (i+2)) +
    (Real.sqrt 3*radius0 m^2/4) • dZ i

def movingLowerGap (m : ℝ) (i : Fin 3) (p : GapParam) : ℝ :=
  lowerChord (m+p.1) p.2 i-(m+p.1)

lemma radius0_pos {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) : 0 < radius0 m := by
  have hb := pow_lt_pow_left₀ (depth_lt_one hm) (depth_pos hm hm').le
    (show (2 : ℕ) ≠ 0 by decide)
  exact Real.sqrt_pos.mpr (by simpa using sub_pos.mpr hb)

lemma lowerD_pos {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) : 0 < lowerD m := by
  have hb := depth_pos hm hm'
  have hR := radius0_pos hm hm'
  have hms : 0 < 1-m^2 := by nlinarith [hm,hm']
  have ha : depthA m < 0 := by
    unfold depthA
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hh := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ)<8)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ)<3))) (sq_pos_of_pos hm)) hms
    nlinarith only [hh]
  unfold lowerD
  have hs : 0 < Real.sqrt 3 * radius0 m^2 / 4 := by positivity
  have hh := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ)<3) hb) ha
  linarith only [hs,hh]

private lemma gapAngle_cos_deriv (i : Fin 3) :
    HasFDerivAt (fun p : GapParam => Real.cos (gapAngle p.2 i/2))
      ((-Real.sqrt 3/4) • dZ i) 0 := by
  have hA : HasFDerivAt (incrA i) (dZ i) 0 := by
    simpa only [incrA, zero_add] using
      (hasFDerivAt_const (2*Real.pi/3) (0 : GapParam)).add (dZ i).hasFDerivAt
  have hh : HasFDerivAt (fun p => incrA i p/2) ((1/2 : ℝ) • dZ i) 0 := by
    convert hA.mul_const (1/2 : ℝ) using 1
    funext p
    ring
  have hh0 : incrA i 0 / 2 = Real.pi/3 := by simp; ring
  have h := hh.cos
  rw [hh0, Real.sin_pi_div_three, smul_smul] at h
  have hcoeff : -(Real.sqrt 3/2)*(1/2) = -Real.sqrt 3/4 := by ring
  simpa only [incrA_apply, gapAngle, hcoeff] using h

private lemma cos_gap_zero (i : Fin 3) : Real.cos (gapAngle 0 i/2) = 1/2 := by
  rw [show gapAngle 0 i/2 = Real.pi/3 by simp [gapAngle]; ring, Real.cos_pi_div_three]

lemma lowerGap_deriv {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    HasFDerivAt (movingLowerGap m i) (edgeLinear m i) 0 := by
  have hM : HasFDerivAt (incrM m) dM 0 := by
    simpa only [incrM, zero_add] using
      (hasFDerivAt_const m (0 : GapParam)).add dM.hasFDerivAt
  have h := (((depth_deriv m (i+1)).mul (depth_deriv m (i+2))).sub
    (((radius_deriv hm hm' (i+1)).mul (radius_deriv hm hm' (i+2))).mul
      (gapAngle_cos_deriv i))).sub hM
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro p
    simp [edgeLinear, depthLinear, ringDepth_at_zero, ringRadius_at_zero, cos_gap_zero, radius0,
      Pi.mul_apply, Pi.sub_apply]
    have hn : Real.sqrt (1-depth m^2) ≠ 0 := (radius0_pos hm hm').ne'
    field_simp [hn]
    <;> ring

lemma lowerGap_zero (i : Fin 3) : movingLowerGap codeM i 0 = 0 := by
  have hp := depth_pos codeM_pos codeM_quarter
  have hq := pow_le_pow_left₀ hp.le (depth_lt_one codeM_pos).le 2
  have hq' : 0 ≤ 1-depth codeM^2 := by simpa using sub_nonneg.mpr hq
  simp only [movingLowerGap, lowerChord, Prod.fst_zero, Prod.snd_zero, add_zero,
    ringDepth_at_zero, ringRadius_at_zero, cos_gap_zero]
  rw [Real.mul_self_sqrt hq']
  linarith only [centerLower_code]

private lemma sum_complement (i : Fin 3) (z : Vec 3) (hz : (∑ j, z j) = 0) :
    z (i+1) + z (i+2) = -z i := by
  rw [Fin.sum_univ_three] at hz
  fin_cases i
  · change z 1 + z 2 = -z 0
    linarith only [hz]
  · change z 2 + z 0 = -z 1
    linarith only [hz]
  · change z 0 + z 1 = -z 2
    linarith only [hz]

lemma edgeLinear_plane {m δ : ℝ} (i : Fin 3) (z : Vec 3) (hz : (∑ j, z j) = 0) :
    edgeLinear m i (δ,z) = lowerD m*z i - (1-3*depth m*depthM m)*δ := by
  calc
    _ = (3*depth m*depthM m-1)*δ +
        (3*depth m*depthA m/2)*(z (i+1)+z (i+2)) +
        (Real.sqrt 3*radius0 m^2/4)*z i := by
      simp [edgeLinear]
      ring
    _ = _ := by rw [sum_complement i z hz]; unfold lowerD; ring

lemma sevenL_identity : lowerD codeM * sevenL = 1-3*depth codeM*depthM codeM := by
  let m := codeM
  let r := Real.sqrt (1-m^2)
  let R := radius0 m
  let b := depth m
  let d := 1+3*m^2
  have hm : 0 < m := codeM_pos
  have hms : 0 < 1-m^2 := by nlinarith [codeM_quarter, codeM_pos]
  have hr : 0 < r := Real.sqrt_pos.mpr hms
  have hR : 0 < R := radius0_pos codeM_pos codeM_quarter
  have hd : 0 < d := by dsimp [d]; positivity
  have hRform : R = 4*m*r/d := depthRadius codeM_pos codeM_quarter
  have hden : m+b*r/(2*R) = d/(8*m) := by
    rw [hRform]
    dsimp only [b,d]
    rw [depth_formula]
    field_simp [hm.ne', hr.ne', hd.ne']
    <;> ring
  have hterm :
      3*b*(Real.sqrt 3*r*R/2)/(4*(m+b*r/(2*R))) = -(3*b*depthA m/2) := by
    rw [hden,hRform]
    calc
      _ = 12*b*Real.sqrt 3*m^2*(r*r)/d^2 := by
        field_simp [hm.ne', hd.ne']
        <;> ring
      _ = _ := by
        have hr2 : r*r = 1-m^2 := Real.mul_self_sqrt hms.le
        rw [hr2]
        unfold depthA d
        ring
  have hL : sevenL = (1-3*b*depthM m)/lowerD m := by
    simp only [sevenL, ← depth_formula]
    change (1+48*b*m/(1+3*m^2)^2) /
      (3*b*(Real.sqrt 3*r*R/2)/(4*(m+b*r/(2*R)))+Real.sqrt 3*R^2/4) = _
    rw [hterm]
    unfold depthM lowerD
    change (1+48*b*m/(1+3*m^2)^2) /
      (-(3*b*depthA m/2)+Real.sqrt 3*R^2/4) =
      (1-3*b*(-16*m/(1+3*m^2)^2))/(Real.sqrt 3*R^2/4-3*b*depthA m/2)
    congr 1 <;> ring
  rw [hL]
  change lowerD m*((1-3*b*depthM m)/lowerD m) = _
  have hD : lowerD m ≠ 0 := (lowerD_pos codeM_pos codeM_quarter).ne'
  field_simp [hD]
  <;> rfl

lemma sevenL_pos : 0 < sevenL := by
  have hb := depth_pos codeM_pos codeM_quarter
  have hm : depthM codeM < 0 := by
    unfold depthM
    exact div_neg_of_neg_of_pos (by linarith [codeM_pos]) (by positivity)
  have h := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ)<3) hb) hm
  have h' : 0 < lowerD codeM*sevenL := by
    rw [sevenL_identity]
    linarith only [h]
  exact pos_of_mul_pos_right h' (lowerD_pos codeM_pos codeM_quarter).le

lemma eventual_triangle {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ j, z j) = 0 → ‖z‖ ≤ C*δ →
      MaxLe (gapPoints (codeM+δ) z) (codeM+δ) → ∀ i, z i ≤ (sevenL+η)*δ := by
  have hh := eventual_all_gap_coordinates (movingLowerGap codeM) (edgeLinear codeM)
    (lowerGap_deriv codeM_pos codeM_quarter) lowerGap_zero
    (lowerD_pos codeM_pos codeM_quarter) hC hη (L := sevenL) (by
      intro i δ z hz
      rw [edgeLinear_plane i z hz, ← sevenL_identity]
      ring)
  filter_upwards [hh] with δ h
  intro z hz hzn hcap
  apply h z hz hzn
  intro i
  exact sub_nonpos.mpr (lowerChord_le_of_cap hz hcap i)

end

end Sphere.Proofs.M529Work.Geo
