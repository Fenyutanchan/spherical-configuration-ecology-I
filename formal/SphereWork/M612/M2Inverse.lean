import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Analytic inverse function theorem

Mathlib provides the inverse function theorem for `ContDiffAt` functions and the fact that an
analytic open partial homeomorphism has an analytic inverse. Combining them gives analyticity of
the local inverse of an analytic map with invertible derivative.
-/

noncomputable section
open Filter Topology Set
open scoped Topology

namespace Sphere.Work.M612

/-- Local inverse of an analytic map at a point where the derivative is a continuous linear
equivalence is analytic, and is two-sided inverse on a neighborhood. -/
theorem analyticAt_localInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {a : E} {f' : E ≃L[ℝ] F}
    (hf : AnalyticAt ℝ f a) (hder : fderiv ℝ f a = (f' : E →L[ℝ] F)) :
    ∃ g : F → E,
      AnalyticAt ℝ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) := by
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f a := hf.contDiffAt
  have hfd : HasFDerivAt f (f' : E →L[ℝ] F) a := by
    simpa only [hder] using hf.differentiableAt.hasFDerivAt
  let R : OpenPartialHomeomorph E F :=
    hcd.toOpenPartialHomeomorph f hfd (by simp)
  have hcoe : (R : E → F) = f := hcd.toOpenPartialHomeomorph_coe hfd (by simp)
  have hmem : a ∈ R.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have htarget : f a ∈ R.target := hcd.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
  have hRana : AnalyticAt ℝ (R : E → F) a := by
    rw [hcoe]; exact hf
  have hRder : fderiv ℝ (R : E → F) a = (f' : E →L[ℝ] F) := by
    rw [hcoe]; exact hder
  have hsymm : AnalyticAt ℝ R.symm (f a) := R.analyticAt_symm' hmem hRana hRder
  refine ⟨R.symm, hsymm, ?_, ?_, ?_⟩
  · simpa [hcoe] using R.left_inv hmem
  · filter_upwards [R.open_source.mem_nhds hmem] with x hx
    simpa [hcoe] using R.left_inv hx
  · filter_upwards [R.open_target.mem_nhds htarget] with y hy
    simpa [hcoe] using R.right_inv hy

end Sphere.Work.M612
