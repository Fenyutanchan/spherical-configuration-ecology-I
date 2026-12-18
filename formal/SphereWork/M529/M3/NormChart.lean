import SphereWork.M529.M3.Curves
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere.Tasks

/-- Normalized affine slice chart: project `X i + L y i` back to the unit sphere. -/
def normChart {n d : ℕ} (X : Points n) (L : Vec d →ₗ[ℝ] Points n) (y : Vec d) : Points n :=
  fun i => (‖X i + L y i‖)⁻¹ • (X i + L y i)

lemma normChart_zero {n d : ℕ} (X : Points n) (hX : ∀ i, ‖X i‖ = 1)
    (L : Vec d →ₗ[ℝ] Points n) : normChart X L 0 = X := by
  funext i
  simp [normChart, hX i]

lemma contDiffAt_normChart {n d : ℕ} (X : Points n) (hX : ∀ i, ‖X i‖ = 1)
    (L : Vec d →ₗ[ℝ] Points n) :
    ContDiffAt ℝ 2 (normChart X L) 0 := by
  rw [contDiffAt_pi]
  intro i
  let ℓ : Vec d →L[ℝ] E := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hℓ : ContDiff ℝ 2 (fun y : Vec d => X i + ℓ y) :=
    (contDiff_const (n := 2) (c := X i)).add ℓ.contDiff
  have hne : X i + ℓ 0 ≠ 0 := by
    simp only [map_zero, add_zero]
    exact norm_ne_zero_iff.mp (by rw [hX i]; norm_num)
  have hinv : ContDiffAt ℝ 2 (fun y : Vec d => (‖X i + ℓ y‖)⁻¹) 0 := by
    have hn : ContDiffAt ℝ 2 (fun y : Vec d => ‖X i + ℓ y‖) 0 :=
      ContDiffAt.norm ℝ (f := fun y : Vec d => X i + ℓ y) (x := 0) hℓ.contDiffAt hne
    refine ContDiffAt.inv (f := fun y : Vec d => ‖X i + ℓ y‖) (x := 0) hn ?_
    simp only [map_zero, add_zero]
    rw [hX i]
    norm_num
  have hsm : ContDiffAt ℝ 2 (fun y : Vec d => (‖X i + ℓ y‖)⁻¹ • (X i + ℓ y)) 0 :=
    ContDiffAt.smul (f := fun y : Vec d => (‖X i + ℓ y‖)⁻¹)
      (g := fun y : Vec d => X i + ℓ y) (x := 0) hinv hℓ.contDiffAt
  simpa [normChart, ℓ] using hsm

end Sphere.Proofs.M529Work.M3
