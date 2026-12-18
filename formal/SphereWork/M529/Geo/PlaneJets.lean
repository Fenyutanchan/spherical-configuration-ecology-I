import SphereWork.M529.Geo.AnalyticEnergy
import SphereWork.M529.Geo.DirectionalTaylor
import SphereWork.M529.Geo.JetPolynomial
import SphereWork.M529.Geo.SectorExact
import SphereWork.M529.Geo.SymmetricForms
import Mathlib.Tactic.FinCases

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

def planePoint (x y : ℝ) : Vec 3 := ![x,y,-x-y]

lemma planePoint_sum (x y : ℝ) : (∑ i, planePoint x y i) = 0 := by
  simp [planePoint, Fin.sum_univ_three]

lemma planePoint_of_sum (z : Vec 3) (hz : (∑ i, z i) = 0) :
    planePoint (z 0) (z 1) = z := by
  rw [Fin.sum_univ_three] at hz
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -z 0-z 1 = z 2
    linarith only [hz]

private def planeMap : (ℝ × ℝ) →L[ℝ] Vec 3 :=
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  ContinuousLinearMap.pi ![A,B,-A-B]

@[simp] private lemma planeMap_apply (u : ℝ × ℝ) :
    planeMap u = planePoint u.1 u.2 := by
  funext i
  fin_cases i <;> rfl

def planeLine (s m x y t : ℝ) : ℝ := reducedEnergy s (m,t • planePoint x y)
def planeCoef (n : ℕ) (s m x y : ℝ) : ℝ :=
  iteratedDeriv n (planeLine s m x y) 0 / (n.factorial : ℝ)

lemma planeLine_swap01 (s m x y : ℝ) : planeLine s m x y = planeLine s m y x := by
  funext t
  have he : t*(-y-x) = t*(-x-y) := by ring
  change gapEnergySym (softExp s) m (t*x) (t*y) (t*(-x-y)) =
    gapEnergySym (softExp s) m (t*y) (t*x) (t*(-y-x))
  rw [he, gapEnergySym_swap01]

lemma planeLine_swap12 (s m x y : ℝ) : planeLine s m x y = planeLine s m x (-x-y) := by
  funext t
  have he : t*(-x-(-x-y)) = t*y := by ring
  change gapEnergySym (softExp s) m (t*x) (t*y) (t*(-x-y)) =
    gapEnergySym (softExp s) m (t*x) (t*(-x-y)) (t*(-x-(-x-y)))
  rw [he, gapEnergySym_swap12]

lemma planeCoef_swap01 (n : ℕ) (s m x y : ℝ) : planeCoef n s m x y = planeCoef n s m y x := by
  unfold planeCoef
  rw [planeLine_swap01]

lemma planeCoef_swap12 (n : ℕ) (s m x y : ℝ) : planeCoef n s m x y = planeCoef n s m x (-x-y) := by
  unfold planeCoef
  rw [planeLine_swap12]

lemma planeCoef_cmm (n : ℕ) {m : ℝ} (s : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    ∃ B : (ℝ × ℝ) [×n]→L[ℝ] ℝ, ∀ x y, planeCoef n s m x y = B (fun _ => (x,y)) := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × Vec 3) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod planeMap
  let H := fun u : ℝ×ℝ => reducedEnergy s ((m,(0 : Vec 3)) + A u)
  have ha : AnalyticAt ℝ (fun u : ℝ×ℝ => (m,(0 : Vec 3)) + A u) 0 :=
    analyticAt_const.add (A.analyticAt 0)
  have hV : AnalyticAt ℝ H (0 : ℝ×ℝ) := by
    have h0 : (m,(0 : Vec 3)) + A 0 = (m,0) := by rw [map_zero,add_zero]
    have hp : AnalyticAt ℝ (reducedEnergy s) ((m,(0 : Vec 3)) + A 0) := by
      rw [h0]
      exact reducedEnergy_analytic s m hm hm'
    exact hp.comp_of_eq ha rfl
  refine ⟨((n.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ n H 0), fun x y => ?_⟩
  have hh := analytic_line_deriv (g := H) (a := (0 : ℝ×ℝ)) (v := (x,y)) (t := 0)
    (by simpa only [zero_smul, add_zero] using hV) n
  simp only [zero_smul, add_zero] at hh
  have hfun : (fun t : ℝ => H (0+t • (x,y))) = planeLine s m x y := by
    funext t
    change reducedEnergy s ((m,(0 : Vec 3)) + A (0+t • (x,y))) =
      reducedEnergy s (m,t • planePoint x y)
    have hA (u : ℝ × ℝ) : A u = ((0 : ℝ),planePoint u.1 u.2) := by
      simp [A,planeMap_apply]
    rw [zero_add, A.map_smul, hA]
    simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [hfun] at hh
  simp only [planeCoef, hh, ContinuousMultilinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

lemma planeCoef_match (n : ℕ) (s m : ℝ) : planeCoef n s m 2 (-1) = sevenCoef n s m := by
  have hh : planeLine s m 2 (-1) = fun t => Energy (dot (softExp s)) (gapLine m t) := by
    funext t
    let z := t • planePoint 2 (-1)
    have hsum : (∑ i, z i) = 0 := by
      simp only [z, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, planePoint_sum, mul_zero]
    have hz : z = ![2*t,-t,-t] := by
      funext i
      fin_cases i <;> simp [z, planePoint, Pi.smul_apply, smul_eq_mul] <;> ring
    have he := gapEnergy_reduced (softExp s) m z hsum
    calc
      reducedEnergy s (m,z) = Energy (dot (softExp s)) (gapPoints m z) := he.symm
      _ = Energy (dot (softExp s)) (gapLine m t) := by rw [gapLine, hz]
  simp only [planeCoef, sevenCoef, hh]

lemma planeCoef_one {m : ℝ} (s : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    ∀ x y, planeCoef 1 s m x y = 0 := by
  obtain ⟨B,hB⟩ := planeCoef_cmm 1 s hm hm'
  obtain ⟨a,b,h⟩ := diagonal_linear_form B
  exact symmetricLinear (fun x y => (hB x y).trans (h x y)) (planeCoef_swap01 1 s m)
    (planeCoef_swap12 1 s m)

lemma planeCoef_two {m : ℝ} (s : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    ∀ x y, planeCoef 2 s m x y = sevenCoef 2 s m/6*(x^2+y^2+(-x-y)^2) := by
  obtain ⟨B,hB⟩ := planeCoef_cmm 2 s hm hm'
  obtain ⟨a,b,c,h⟩ := diagonal_quadratic_form B
  have he := symmetricQuadratic (fun x y => (hB x y).trans (h x y)) (planeCoef_swap01 2 s m)
    (planeCoef_swap12 2 s m)
  simpa only [planeCoef_match] using he

lemma planeCoef_three {m : ℝ} (s : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    ∀ x y, planeCoef 3 s m x y = sevenCoef 3 s m/2*(x*y*(-x-y)) := by
  obtain ⟨B,hB⟩ := planeCoef_cmm 3 s hm hm'
  obtain ⟨a,b,c,d,h⟩ := diagonal_cubic_form B
  have he := symmetricCubic (fun x y => (hB x y).trans (h x y)) (planeCoef_swap01 3 s m)
    (planeCoef_swap12 3 s m)
  simpa only [planeCoef_match] using he

end

end Sphere.Proofs.M529Work.Geo
