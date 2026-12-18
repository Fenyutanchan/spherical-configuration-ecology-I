import SphereWork.M529.M3.Curves
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere.Tasks

/-- The second derivative along a line is the bilinear Hessian applied twice. -/
lemma hessAt_eq_iteratedDeriv_two_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} {x : V} (hg : ContDiffAt ℝ 2 g x) (v : V) :
    hessAt g x v = iteratedDeriv 2 (fun t : ℝ => g (x + t • v)) 0 := by
  let φ : ℝ → V := fun t => x + t • v
  let φ' : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hφ : ∀ t : ℝ, HasFDerivAt φ φ' t := by
    intro t
    have h1 : HasFDerivAt (fun s : ℝ => φ' s) φ' t := ContinuousLinearMap.hasFDerivAt φ'
    have h2 : (fun s : ℝ => φ' s) = (fun s : ℝ => s • v) := by
      funext s
      simp [φ']
    rw [h2] at h1
    have h := h1.const_add x
    simpa [φ] using h
  have hφ1 : (φ' : ℝ → V) 1 = v := by
    simp [φ']
  have hg_fderiv : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
    hg.fderiv_right (m := 1) (by norm_num)
  have hgfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    hg_fderiv.differentiableAt (by norm_num)
  -- differentiability of g near x, hence near 0 along φ
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := by
    have hcont : ContDiffAt ℝ 1 g x := hg.of_le (by norm_num)
    filter_upwards [hcont.eventually (by norm_num)] with y hy using hy.differentiableAt (by norm_num)
  have hg_ev' : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℝ g y := by
    simpa [φ] using hg_ev
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (φ t) :=
    (hφ 0).continuousAt.tendsto.eventually hg_ev'
  -- derivative of F t = fderiv g (φ t) v at 0
  have hgfd' : DifferentiableAt ℝ (fderiv ℝ g) (φ 0) := by
    simpa [φ] using hgfd
  have hcomp : HasFDerivAt (fun t : ℝ => fderiv ℝ g (φ t)) ((fderiv ℝ (fderiv ℝ g) x).comp φ') 0 := by
    have h := (hgfd'.hasFDerivAt).comp (0 : ℝ) (hφ 0)
    simpa [Function.comp_def, φ] using h
  let evv : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hF : HasDerivAt (fun t : ℝ => fderiv ℝ g (φ t) v)
      (fderiv ℝ (fderiv ℝ g) x v v) 0 := by
    have h := (evv.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp.hasDerivAt
    simpa [evv, φ', hφ1, Function.comp_def] using h
  -- derivative of g∘φ equals F near 0
  have hlin : ∀ t : ℝ, HasDerivAt φ v t := by
    intro t
    have h := (hφ t).hasDerivAt
    simpa [hφ1] using h
  have hD : deriv (fun t : ℝ => g (φ t)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => fderiv ℝ g (φ t) v := by
    filter_upwards [hφ_ev] with t ht
    have hgd : HasFDerivAt g (fderiv ℝ g (φ t)) (φ t) := ht.hasFDerivAt
    have h := hgd.comp_hasDerivAt t (hlin t)
    simpa [Function.comp_def] using h.deriv
  have htwo : iteratedDeriv 2 (fun t : ℝ => g (x + t • v)) =
      deriv (deriv (fun t : ℝ => g (φ t))) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htwo]
  rw [hD.deriv_eq]
  simpa [hessAt] using hF.deriv.symm

end Sphere.Proofs.M529Work.M3
