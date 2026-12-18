import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open scoped Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M4

/-- If an analytic function on a real normed space has a power series `p` at `0` and is
eventually invariant under a continuous linear map `L` fixing `0`, then each diagonal
homogeneous polynomial `x ↦ p n (fun _ => x)` is invariant under `L`. -/
theorem diag_comp_eq_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p 0 r)
    (L : E →L[ℝ] E) (hL0 : L 0 = 0)
    (heq : f ∘ L =ᶠ[𝓝 (0 : E)] f) (n : ℕ) (x : E) :
    p n (fun _ : Fin n => L x) = p n (fun _ : Fin n => x) := by
  have hpL : HasFPowerSeriesOnBall f p (L 0) r := by simpa [hL0] using hp
  have hcomp : HasFPowerSeriesOnBall (f ∘ L) (p.compContinuousLinearMap L) 0 (r / ‖L‖ₑ) :=
    hpL.compContinuousLinearMap (u := L) (x := (0 : E))
  have hderiv : iteratedFDeriv ℝ n (f ∘ L) 0 = iteratedFDeriv ℝ n f 0 := by
    have h := (heq.iteratedFDeriv ℝ n).self_of_nhds
    exact h
  have hq := hcomp.factorial_smul x n
  have hp' := hp.factorial_smul (L x) n
  have hp'' := hp.factorial_smul x n
  have hq' : (p.compContinuousLinearMap L) n (fun _ : Fin n => x) =
      p n (fun _ : Fin n => L x) := rfl
  have hq0 : n.factorial • p n (fun _ : Fin n => L x) =
      iteratedFDeriv ℝ n (f ∘ L) 0 (fun _ : Fin n => x) := by
    simpa [hq'] using hq
  have hDfLx : iteratedFDeriv ℝ n f 0 (fun _ : Fin n => L x) =
      iteratedFDeriv ℝ n (f ∘ L) 0 (fun _ : Fin n => x) := hp'.symm.trans hq0
  have hDf : iteratedFDeriv ℝ n f 0 (fun _ : Fin n => L x) =
      iteratedFDeriv ℝ n f 0 (fun _ : Fin n => x) := by
    calc iteratedFDeriv ℝ n f 0 (fun _ : Fin n => L x)
        = iteratedFDeriv ℝ n (f ∘ L) 0 (fun _ : Fin n => x) := hDfLx
      _ = iteratedFDeriv ℝ n f 0 (fun _ : Fin n => x) := by rw [hderiv]
  have hmul : (n.factorial : ℝ) * p n (fun _ : Fin n => L x) =
      (n.factorial : ℝ) * p n (fun _ : Fin n => x) := by
    calc (n.factorial : ℝ) * p n (fun _ : Fin n => L x)
        = n.factorial • p n (fun _ : Fin n => L x) := by rw [nsmul_eq_mul]
      _ = iteratedFDeriv ℝ n f 0 (fun _ : Fin n => L x) := hp'
      _ = iteratedFDeriv ℝ n f 0 (fun _ : Fin n => x) := hDf
      _ = n.factorial • p n (fun _ : Fin n => x) := hp''.symm
      _ = (n.factorial : ℝ) * p n (fun _ : Fin n => x) := by rw [nsmul_eq_mul]
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) hmul

end Sphere.Work.M612.M4
