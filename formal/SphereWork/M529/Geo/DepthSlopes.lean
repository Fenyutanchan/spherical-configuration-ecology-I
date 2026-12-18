import SphereWork.M529.Geo.Center
import SphereWork.M529.Geo.GapEdges
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

abbrev GapParam := ℝ × Vec 3
abbrev GapCLM := GapParam →L[ℝ] ℝ

def dM : GapCLM := ContinuousLinearMap.fst ℝ ℝ (Vec 3)
def dZ (i : Fin 3) : GapCLM := (ContinuousLinearMap.proj i).comp
  (ContinuousLinearMap.snd ℝ ℝ (Vec 3))

def depthM (m : ℝ) : ℝ := -16*m/(1+3*m^2)^2
def depthA (m : ℝ) : ℝ := -8*Real.sqrt 3*m^2*(1-m^2)/(1+3*m^2)^2
def depthLinear (m : ℝ) (i : Fin 3) : GapCLM := depthM m • dM + depthA m • dZ i

def incrM (m : ℝ) : GapParam → ℝ := (fun _ => m) + ⇑dM
def incrA (i : Fin 3) : GapParam → ℝ := (fun _ => 2*Real.pi/3) + ⇑(dZ i)

@[simp] lemma incrM_apply (m : ℝ) (p : GapParam) : incrM m p = m+p.1 := rfl
@[simp] lemma incrA_apply (i : Fin 3) (p : GapParam) : incrA i p = 2*Real.pi/3+p.2 i := rfl

@[simp] lemma dM_apply (p : GapParam) : dM p = p.1 := rfl
@[simp] lemma dZ_apply (i : Fin 3) (p : GapParam) : dZ i p = p.2 i := rfl

private lemma incrM_deriv (m : ℝ) : HasFDerivAt (incrM m) dM 0 := by
  simpa only [incrM, zero_add] using
    (hasFDerivAt_const m (0 : GapParam)).add dM.hasFDerivAt

private lemma incrA_deriv (i : Fin 3) : HasFDerivAt (incrA i) (dZ i) 0 := by
  simpa only [incrA, zero_add] using
    (hasFDerivAt_const (2*Real.pi/3) (0 : GapParam)).add (dZ i).hasFDerivAt

private lemma sq_deriv {f : GapParam → ℝ} {f' : GapCLM}
    (h : HasFDerivAt f f' 0) : HasFDerivAt (fun p => (f p)^2) ((2*f 0) • f') 0 := by
  have he : (fun p => (f p)^2) = f*f := by
    funext p
    simp only [Pi.mul_apply, pow_two]
  rw [he, two_mul, add_smul]
  exact h.mul h

@[simp] private lemma incrM_zero (m : ℝ) : incrM m 0 = m := by simp
@[simp] private lemma incrA_half_zero (i : Fin 3) : incrA i 0 / 2 = Real.pi/3 := by
  simp only [incrA_apply, Prod.snd_zero, Pi.zero_apply, add_zero]
  ring

lemma depth_deriv (m : ℝ) (i : Fin 3) :
    HasFDerivAt (fun p : GapParam => ringDepth (m+p.1) p.2 i) (depthLinear m i) 0 := by
  let U : GapParam → ℝ := fun p => (incrM m p)^2
  let T : GapParam → ℝ := fun p => (1-U p)*Real.cos (incrA i p/2)^2
  let dU : GapCLM := (2*m) • dM
  let dT : GapCLM := (-m/2) • dM + (-(1-m^2)*Real.sqrt 3/4) • dZ i
  have hu : HasFDerivAt U dU 0 := by
    simpa only [U, dU, incrM_zero] using sq_deriv (incrM_deriv m)
  have hhalf : HasFDerivAt (fun p => incrA i p/2) ((1/2 : ℝ) • dZ i) 0 := by
    convert (incrA_deriv i).mul_const (1/2 : ℝ) using 1
    funext p
    ring
  have hcos : HasFDerivAt (fun p => Real.cos (incrA i p/2)) ((-Real.sqrt 3/4) • dZ i) 0 := by
    have hh := hhalf.cos
    rw [incrA_half_zero, Real.sin_pi_div_three, smul_smul] at hh
    convert hh using 1
    ring
  have hcos2 : HasFDerivAt (fun p => Real.cos (incrA i p/2)^2)
      ((-Real.sqrt 3/4) • dZ i) 0 := by
    have hratio : (2 : ℝ)*(1/2) = 1 := by norm_num
    simpa only [incrA_half_zero, Real.cos_pi_div_three, hratio, one_smul] using sq_deriv hcos
  have hT : HasFDerivAt T dT 0 := by
    have he : dT = (((fun _ : GapParam => (1 : ℝ)) - U) 0) •
          ((-Real.sqrt 3/4) • dZ i) +
        Real.cos (incrA i 0 / 2)^2 • (0-dU) := by
      rw [incrA_half_zero, Real.cos_pi_div_three]
      apply ContinuousLinearMap.ext
      intro p
      simp [dT, dU, U, Pi.sub_apply]
      ring
    rw [he]
    exact ((hasFDerivAt_const (1 : ℝ) (0 : GapParam)).sub hu).mul hcos2
  have hT0 : T 0 = (1-m^2)/4 := by
    change (1-(incrM m 0)^2)*Real.cos (incrA i 0/2)^2 = _
    rw [incrM_zero, incrA_half_zero, Real.cos_pi_div_three]
    ring
  have hU0 : U 0 = m^2 := by simp [U]
  have hd0 : (T+U) 0 = (1+3*m^2)/4 := by
    rw [Pi.add_apply,hT0,hU0]
    ring
  have hp : 0 < 1+3*m^2 := by positivity
  have hd : (T+U) 0 ≠ 0 := by rw [hd0]; positivity
  have hi : HasFDerivAt (fun p => ((T+U) p)⁻¹)
      ((-(((T+U) 0)^2)⁻¹) • (dT+dU)) 0 :=
    (hasDerivAt_inv hd).comp_hasFDerivAt (0 : GapParam) (hT.add hu)
  have he : (fun p : GapParam => ringDepth (m+p.1) p.2 i) =
      (T-U)*(fun p => ((T+U) p)⁻¹) := by
    funext p
    simp [ringDepth, gapDepth, T, U, gapAngle, div_eq_mul_inv]
  have hmap : depthLinear m i =
      (T-U) 0 • ((-(((T+U) 0)^2)⁻¹) • (dT+dU)) + ((T+U) 0)⁻¹ • (dT-dU) := by
    rw [hd0, Pi.sub_apply,hT0,hU0]
    apply ContinuousLinearMap.ext
    intro p
    simp [depthLinear,depthM,depthA,dT,dU]
    field_simp [hp.ne']
    <;> ring
  rw [he,hmap]
  exact (hT.sub hu).mul hi

lemma ringDepth_at_zero (m : ℝ) (i : Fin 3) : ringDepth m 0 i = depth m := by
  simp [ringDepth, gapAngle, depth]

lemma ringRadius_at_zero (m : ℝ) (i : Fin 3) :
    ringRadius m 0 i = Real.sqrt (1-depth m^2) := by
  simp [ringRadius, ringDepth_at_zero]

lemma radius_deriv {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    HasFDerivAt (fun p : GapParam => ringRadius (m+p.1) p.2 i)
      ((-depth m / Real.sqrt (1-depth m^2)) • depthLinear m i) 0 := by
  have hb := depth_deriv m i
  have hbs := sq_deriv hb
  have hinside := (hasFDerivAt_const (1 : ℝ) (0 : GapParam)).sub hbs
  have hb2 := pow_lt_pow_left₀ (depth_lt_one hm) (depth_pos hm hm').le
    (show (2 : ℕ) ≠ 0 by decide)
  have hpos : 0 < 1-depth m^2 := by simpa using sub_pos.mpr hb2
  have hne : ((fun _ : GapParam => (1 : ℝ)) -
      (fun p : GapParam => ringDepth (m+p.1) p.2 i ^ 2)) 0 ≠ 0 := by
    simp [ringDepth_at_zero]
    exact hpos.ne'
  have hn := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt (0 : GapParam) hinside
  have he : (fun p : GapParam => ringRadius (m+p.1) p.2 i) =
      Real.sqrt ∘ ((fun _ : GapParam => (1 : ℝ)) -
        (fun p : GapParam => ringDepth (m+p.1) p.2 i ^ 2)) := rfl
  have hz : ((fun _ : GapParam => (1 : ℝ)) -
      (fun p : GapParam => ringDepth (m+p.1) p.2 i ^ 2)) 0 = 1-depth m^2 := by
    simp [ringDepth_at_zero,Pi.sub_apply]
  have hmap : (-depth m / Real.sqrt (1-depth m^2)) • depthLinear m i =
      (1/(2*Real.sqrt (((fun _ : GapParam => (1 : ℝ)) -
        (fun p : GapParam => ringDepth (m+p.1) p.2 i ^ 2)) 0))) •
        (0-(2*ringDepth (m+(0 : GapParam).1) (0 : GapParam).2 i) • depthLinear m i) := by
    rw [hz]
    apply ContinuousLinearMap.ext
    intro p
    simp [ringDepth_at_zero]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    <;> ring
  rw [he,hmap]
  exact hn

end

end Sphere.Proofs.M529Work.Geo
