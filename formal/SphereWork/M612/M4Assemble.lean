import SphereWork.M612.M2Assemble
import SphereWork.M612.M2W
import SphereWork.M612.M2Reduced

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M4
open Sphere Sphere.Tasks
open Sphere.Work.M612.M2

/-- Interface lemma: an analytic descent of `PsiRed` to the two dihedral invariants
yields the full task `M612` via the stable response `Wgen`. -/
theorem m612_of_descent
    (hdesc : ∀ (F : (ℝ × ℝ) → ℝ → ℝ)
      (hF : ∀ t ∈ InnerValues bipyramid,
        AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
      (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w),
      ∃ P : P2 → ℝ, AnalyticAt ℝ P 0 ∧
        ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          P (q, pentInvariant z) = PsiRed hF hpos (q, z)) :
    M612 := by
  intro F hF hpos
  obtain ⟨P, hPan, hPeq⟩ := hdesc F hF hpos
  refine ⟨fun q z => Wgen (F := F) hF hpos q z, fun q s => P (q, s), ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using Wgen_analytic (F := F) hF hpos
  · simpa [Function.comp_def] using hPan
  · have h := m612_reduced_and_radial (F := F) hF hpos hPan hPeq
    filter_upwards [h] with q hq
    simpa [Function.comp_def] using hq

/-- Componentwise form: existence of an analytic descent for the specific family `F`
already gives the conclusion shape of `M612` for that family. -/
theorem exists_WP_of_descent {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    {P : P2 → ℝ} (hPan : AnalyticAt ℝ P 0)
    (hPeq : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      P (q, pentInvariant z) = PsiRed hF hpos (q, z)) :
    ∃ (W : (ℝ × ℝ) → (ℝ × ℝ) → Points 7)
      (Q : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => W x.1 x.2) 0 ∧
      AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => Q x.1 x.2) 0 ∧
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        reducedPent (F q) (W q) (Q q) ∧
          radialDer (Q q) 1 = 10 * criticalD (F q) := by
  refine ⟨fun q z => Wgen (F := F) hF hpos q z, fun q s => P (q, s), ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using Wgen_analytic (F := F) hF hpos
  · simpa [Function.comp_def] using hPan
  · have h := m612_reduced_and_radial (F := F) hF hpos hPan hPeq
    filter_upwards [h] with q hq
    simpa [Function.comp_def] using hq

end Sphere.Work.M612.M4
