import SphereWork.M612.M4Assemble
import SphereWork.M612.M4CoordBridge

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M4
open Sphere Sphere.Tasks
open Sphere.Work.M612.M2
open Sphere.Work.M612.M1 (phaseMirror)

lemma eventually_slice_of_eventually_prod {P : (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    (h : ∀ᶠ p : P2 in 𝓝 0, P p.1 p.2) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0, P q z := by
  rw [show (0 : P2) = ((0 : ℝ × ℝ), (0 : ℝ × ℝ)) from rfl, nhds_prod_eq] at h
  rw [Filter.eventually_prod_iff] at h
  rcases h with ⟨pa, hpa, pb, hpb, hrect⟩
  filter_upwards [hpa] with q hq
  filter_upwards [hpb] with z hz
  exact hrect hq hz

/-- The generic analytic descent statement needed for `M612`: for every analytic germ
invariant under the two dihedral generators, there is an analytic function of `pentInvariant`. -/
def GenericDescentInterface : Prop :=
  ∀ f : P2 → ℝ, AnalyticAt ℝ f 0 →
    f ∘ turnP2 (Real.pi / 5) =ᶠ[𝓝 (0 : P2)] f →
    f ∘ mirrorP2 =ᶠ[𝓝 (0 : P2)] f →
    ∃ P : P2 → ℝ, AnalyticAt ℝ P 0 ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        P (q, pentInvariant z) = f (q, z)

/-- A generic descent theorem implies the descent property of `PsiRed` for every family `F`. -/
theorem descent_PsiRed_of_generic (hgen : GenericDescentInterface)
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∃ P : P2 → ℝ, AnalyticAt ℝ P 0 ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        P (q, pentInvariant z) = PsiRed hF hpos (q, z) :=
  hgen (PsiRed hF hpos) (PsiRed_analytic hF hpos)
    (PsiRed_turn_eventually hF hpos) (PsiRed_mirror_eventually hF hpos)

/-- Final integration interface: a generic analytic descent theorem yields `M612`. -/
theorem m612_of_generic_descent (hgen : GenericDescentInterface) : M612 :=
  m612_of_descent fun F hF hpos => descent_PsiRed_of_generic hgen hF hpos

/-- Same interface when the generic theorem is stated with slicewise (nested) invariance. -/
theorem m612_of_generic_descent_slice
    (hgen : ∀ f : P2 → ℝ, AnalyticAt ℝ f 0 →
      (∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        f (q, phaseTurn (Real.pi / 5) z) = f (q, z)) →
      (∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        f (q, phaseMirror z) = f (q, z)) →
      ∃ P : P2 → ℝ, AnalyticAt ℝ P 0 ∧
        ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          P (q, pentInvariant z) = f (q, z)) : M612 := by
  refine m612_of_descent fun F hF hpos => ?_
  have hrot : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      PsiRed hF hpos (q, phaseTurn (Real.pi / 5) z) = PsiRed hF hpos (q, z) := by
    apply eventually_slice_of_eventually_prod (P := fun q z =>
      PsiRed hF hpos (q, phaseTurn (Real.pi / 5) z) = PsiRed hF hpos (q, z))
    filter_upwards [PsiRed_turn_eventually hF hpos] with p hp
    simpa [Function.comp_def, turnP2_apply] using hp
  have hmir : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      PsiRed hF hpos (q, phaseMirror z) = PsiRed hF hpos (q, z) := by
    apply eventually_slice_of_eventually_prod (P := fun q z =>
      PsiRed hF hpos (q, phaseMirror z) = PsiRed hF hpos (q, z))
    filter_upwards [PsiRed_mirror_eventually hF hpos] with p hp
    simpa [Function.comp_def, mirrorP2_apply] using hp
  exact hgen (PsiRed hF hpos) (PsiRed_analytic hF hpos) hrot hmir

end Sphere.Work.M612.M4
