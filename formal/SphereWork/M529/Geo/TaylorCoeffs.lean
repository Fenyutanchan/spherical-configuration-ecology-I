import SphereWork.M529.Geo.PlaneJets
import SphereWork.M529.Geo.Assembly
import SphereWork.M529.Geo.Comparison
import Mathlib.Tactic.FunProp

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter Set
open scoped BigOperators Topology

noncomputable section

private abbrev W := ℝ × Vec 3
private def modelDir : W := (0, planePoint 2 (-1))

def jointCoef (n : ℕ) (s m : ℝ) : ℝ :=
  iteratedFDeriv ℝ n (reducedEnergy s) (m,0) (fun _ => modelDir) / (n.factorial : ℝ)

lemma sevenCoef_joint (n : ℕ) (s : ℝ) {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    sevenCoef n s m = jointCoef n s m := by
  have h := analytic_line_deriv (g := reducedEnergy s) (a := ((m,0) : W)) (v := modelDir) (t := 0)
    (by simpa only [zero_smul,add_zero] using reducedEnergy_analytic s m hm hm') n
  simp only [zero_smul,add_zero] at h
  have he : (fun t : ℝ => reducedEnergy s ((m,0)+t • modelDir)) = planeLine s m 2 (-1) := by
    funext t
    simp [modelDir,planeLine, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [he] at h
  rw [← planeCoef_match]
  simp only [planeCoef,jointCoef,h]

private def cmmEval {n : ℕ} (v : Fin n → W) : (W [×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => F v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖) (fun F => by
      change ‖F v‖ ≤ (∏ i, ‖v i‖)*‖F‖
      rw [mul_comm]
      exact F.le_opNorm v)

lemma sevenCoef_differentiableAt (n : ℕ) (s : ℝ) :
    DifferentiableAt ℝ (sevenCoef n s) codeM := by
  have ha := reducedEnergy_analytic s codeM codeM_pos codeM_quarter
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (reducedEnergy s)) ((codeM,0) : W) :=
    (ha.contDiffAt (n := n+1)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have hin : DifferentiableAt ℝ (fun m : ℝ => ((m,0) : W)) codeM :=
    (ContinuousLinearMap.inl ℝ ℝ (Vec 3)).differentiableAt
  have hc : DifferentiableAt ℝ (jointCoef n s) codeM :=
    ((cmmEval (fun _ : Fin n => modelDir)).differentiableAt.comp codeM (hd.comp codeM hin)).div_const _
  have he : jointCoef n s =ᶠ[𝓝 codeM] sevenCoef n s := by
    filter_upwards [lt_mem_nhds codeM_pos, Iio_mem_nhds codeM_quarter] with m hm hm'
    exact (sevenCoef_joint n s hm hm').symm
  exact hc.congr_of_eventuallyEq he.symm

/-- The uniform remainder vanishes to fourth order in the gap vector, not merely
in the moving cap parameter. This retains a strict comparison all the way to z=0. -/
lemma trueEnergyTaylor (s : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ m z, |m-codeM| < r → ‖z‖ < r → 0 < m → m < 1/4 →
      (∑ i, z i) = 0 →
      |Energy (dot (softExp s)) (gapPoints m z) - Energy (dot (softExp s)) (center m) -
        sevenCoef 2 s m/6 * gapSquare z - sevenCoef 3 s m/2 * gapProduct z| ≤ C*‖z‖^4/24 := by
  obtain ⟨r,C,hr,hC,hT⟩ := localAnalyticTaylor4 (reducedEnergy_analytic s codeM codeM_pos codeM_quarter)
  refine ⟨r,C,hr,hC,?_⟩
  intro m z hmz hzr hm hm' hsum
  have hp : ‖((m,0) : W)-(codeM,0)‖ < r := by
    simpa [Prod.norm_def, Real.norm_eq_abs, abs_nonneg] using hmz
  have hv : ‖((0,z) : W)‖ < r := by
    simpa [Prod.norm_def, norm_nonneg] using hzr
  let x := z 0
  let y := z 1
  have hz : planePoint x y = z := planePoint_of_sum z hsum
  have hfun : (fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) = planeLine s m x y := by
    funext t
    simp [planeLine,hz,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  have htail := hT ((m,0) : W) ((0,z) : W) hp hv
  change |(fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) 1 -
    ((fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) 0 +
      iteratedDeriv 1 (fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) 0 +
      iteratedDeriv 2 (fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) 0/2 +
      iteratedDeriv 3 (fun t : ℝ => reducedEnergy s (((m,0) : W)+t • (0,z))) 0/6)| ≤
      C*‖((0,z) : W)‖^4/24 at htail
  rw [hfun] at htail
  have h0 : planeLine s m x y 0 = Energy (dot (softExp s)) (center m) := by
    rw [center_eq_gap_zero, planeLine, zero_smul]
    exact (gapEnergy_reduced (softExp s) m (0 : Vec 3) (by simp)).symm
  have h1 : planeLine s m x y 1 = Energy (dot (softExp s)) (gapPoints m z) := by
    rw [planeLine, one_smul, hz]
    exact (gapEnergy_reduced (softExp s) m z hsum).symm
  have hQ : gapSquare z = x^2+y^2+(-x-y)^2 := by
    rw [← hz, gapSquare, Fin.sum_univ_three]
    rfl
  have hP : gapProduct z = x*y*(-x-y) := by
    rw [← hz, gapProduct, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [planePoint]
    <;> ring
  have hc1 := planeCoef_one s hm hm' x y
  have hc2 := planeCoef_two s hm hm' x y
  have hc3 := planeCoef_three s hm hm' x y
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have d1 : iteratedDeriv 1 (planeLine s m x y) 0 = 0 := by
    simpa only [planeCoef,Nat.factorial_one,Nat.cast_one,div_one] using hc1
  have d2 : iteratedDeriv 2 (planeLine s m x y) 0/2 = sevenCoef 2 s m/6*gapSquare z := by
    simpa only [planeCoef,hfac2,← hQ] using hc2
  have d3 : iteratedDeriv 3 (planeLine s m x y) 0/6 = sevenCoef 3 s m/2*gapProduct z := by
    simpa only [planeCoef,hfac3,← hP] using hc3
  rw [h1, h0, d1, d2, d3, add_zero] at htail
  have he :
      Energy (dot (softExp s)) (gapPoints m z) -
          (Energy (dot (softExp s)) (center m) +
            sevenCoef 2 s m/6*gapSquare z+sevenCoef 3 s m/2*gapProduct z) =
      Energy (dot (softExp s)) (gapPoints m z) - Energy (dot (softExp s)) (center m) -
        sevenCoef 2 s m/6*gapSquare z - sevenCoef 3 s m/2*gapProduct z := by ring
  rw [he] at htail
  simpa [Prod.norm_def, norm_nonneg] using htail

end

end Sphere.Proofs.M529Work.Geo
