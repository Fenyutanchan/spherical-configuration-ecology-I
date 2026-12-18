import SphereWork.M612.M4MultiBridge
import SphereWork.M612.M4InvarianceBridge

noncomputable section
open scoped Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M4
open Sphere.Work.M612.M1

/-- Homogeneous components of a four-variable series with exponentially bounded coefficients
inherit eventual linear invariance. -/
theorem fourVarSeries_homog_invariant
    (c : (Fin 4 → ℕ) → ℝ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ α : Fin 4 → ℕ,
      |c α| ≤ C * R ^ (-(∑ i, α i : ℤ)))
    (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (hL0 : L 0 = 0)
    (hinv : fourVarSeries c ∘ L =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fourVarSeries c)
    (N : ℕ) (x : Fin 4 → ℝ) :
    (∑ α ∈ multiIndices 4 N, c α * ∏ i, (L x) i ^ α i) =
      ∑ α ∈ multiIndices 4 N, c α * ∏ i, x i ^ α i := by
  obtain ⟨r, hrpos, hball⟩ := fourVarSeries_hasFPowerSeriesOnBall c hC hR hbound
  have h := diag_comp_eq_of_eventuallyEq (f := fourVarSeries c) (p := series 4 c)
    (r := (r : ENNReal)) hball L hL0 hinv N x
  rw [series_apply_diag, series_apply_diag] at h
  exact h

end Sphere.Work.M612.M4
