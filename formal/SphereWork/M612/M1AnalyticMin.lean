import SphereWork.M612.M1StrictMin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Metric

namespace Sphere.Work.M612.M1

section AnalyticStrictMin
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma iteratedFDeriv_two_diag_smul (Φ : X → ℝ) (q : X) (r : ℝ) (v : X) :
    iteratedFDeriv ℝ 2 Φ q (fun _ : Fin 2 => r • v) =
      r ^ 2 * iteratedFDeriv ℝ 2 Φ q (fun _ : Fin 2 => v) := by
  let F : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ := iteratedFDeriv ℝ 2 Φ q
  have h := F.map_smul_univ (fun _ : Fin 2 => r) (fun _ : Fin 2 => v)
  have hprod : (∏ _ : Fin 2, r) = r ^ 2 := by simp [Fin.prod_univ_two, sq]
  simpa [F, hprod, smul_eq_mul] using h

/-- Strict positivity of the Hessian at a point persists with half the constant
on a ball around that point. -/
lemma analytic_hessian_pos_ball {Φ : X → ℝ} {x0 : X} {c : ℝ} (hc : 0 < c)
    (hΦ : AnalyticAt ℝ Φ x0)
    (hhess : ∀ v : X, c * ‖v‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 Φ x0 (fun _ : Fin 2 => v)) :
    ∃ r > 0, ∀ y : X, dist y x0 < r → ∀ v : X,
      (c / 2) * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v) := by
  have hC2 : ContDiffAt ℝ 2 Φ x0 := hΦ.contDiffAt
  have hcont : ContinuousAt (fun y : X => iteratedFDeriv ℝ 2 Φ y) x0 :=
    hC2.continuousAt_iteratedFDeriv (by norm_num)
  obtain ⟨r2, hr2, hclose⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (by positivity)
  refine ⟨r2, hr2, ?_⟩
  intro y hy v
  have hnd := hclose hy
  have hnd' : ‖iteratedFDeriv ℝ 2 Φ y - iteratedFDeriv ℝ 2 Φ x0‖ < c / 2 := by
    simpa [dist_eq_norm] using hnd
  by_cases hv : v = 0
  · subst hv
    have hzero : iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => (0 : X)) = 0 := by
      have h := iteratedFDeriv_two_diag_smul Φ y (0 : ℝ) (0 : X)
      simpa using h
    simp [hzero]
  · let Ly : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ :=
      iteratedFDeriv ℝ 2 Φ y
    let L0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ :=
      iteratedFDeriv ℝ 2 Φ x0
    have hdecomp : Ly (fun _ : Fin 2 => v) =
        L0 (fun _ : Fin 2 => v) + (Ly - L0) (fun _ : Fin 2 => v) := by
      simp
    have hbound : ‖(Ly - L0) (fun _ : Fin 2 => v)‖ ≤
        ‖Ly - L0‖ * ‖v‖ ^ 2 := by
      have h := (Ly - L0).le_opNorm (fun _ : Fin 2 => v)
      have hprod : (∏ _ : Fin 2, ‖v‖) = ‖v‖ ^ 2 := by
        simp [Fin.prod_univ_two, pow_two]
      simpa [hprod] using h
    have hvpos : 0 < ‖v‖ ^ 2 := by
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
    have hstrict : ‖Ly - L0‖ * ‖v‖ ^ 2 < (c / 2) * ‖v‖ ^ 2 := by
      exact mul_lt_mul_of_pos_right hnd' hvpos
    have hlow0 : c * ‖v‖ ^ 2 ≤ L0 (fun _ : Fin 2 => v) := hhess v
    have hneg : -((c / 2) * ‖v‖ ^ 2) ≤ (Ly - L0) (fun _ : Fin 2 => v) := by
      have h1 : ‖(Ly - L0) (fun _ : Fin 2 => v)‖ < (c / 2) * ‖v‖ ^ 2 :=
        hbound.trans_lt hstrict
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using h1.le)).1
    rw [hdecomp]
    linarith

/-- In particular, a critical point with positive definite Hessian is the unique
critical point in some neighborhood. -/
theorem analytic_critical_unique {Φ : X → ℝ} {x0 : X} {c : ℝ} (hc : 0 < c)
    (hΦ : AnalyticAt ℝ Φ x0)
    (hcrit : fderiv ℝ Φ x0 = 0)
    (hhess : ∀ v : X, c * ‖v‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 Φ x0 (fun _ : Fin 2 => v)) :
    ∃ r > 0, ∀ x : X, dist x x0 < r → fderiv ℝ Φ x = 0 → x = x0 := by
  obtain ⟨r1, hr1, hAn⟩ := Metric.eventually_nhds_iff.mp hΦ.eventually_analyticAt
  obtain ⟨r2, hr2, hpos⟩ := analytic_hessian_pos_ball hc hΦ hhess
  let r : ℝ := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hC2 : ContDiffOn ℝ 2 Φ (Metric.ball x0 r) := by
    intro y hy
    have hy1 : dist y x0 < r1 :=
      (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    exact (hAn hy1).contDiffAt.contDiffWithinAt
  have hposball : ∀ y ∈ Metric.ball x0 r, ∀ v : X,
      (c / 2) * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v) := by
    intro y hy v
    exact hpos y ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _)) v
  have huniq := critical_unique_on_ball (Φ := Φ) (x0 := x0) (r := r) (c := c / 2)
    hr (by positivity) hC2 hposball hcrit
  refine ⟨r / 2, by positivity, ?_⟩
  intro x hx hfx
  exact huniq x (Metric.mem_ball.mpr (by
    have := Metric.mem_ball.mp hx
    linarith)) hfx

/-- A real-analytic function with vanishing gradient and strictly positive definite
Hessian at a point has a strict local minimum there. -/
theorem analytic_strict_min
    {Φ : X → ℝ} {x0 : X} {c : ℝ} (hc : 0 < c)
    (hΦ : AnalyticAt ℝ Φ x0)
    (hcrit : fderiv ℝ Φ x0 = 0)
    (hhess : ∀ v : X, c * ‖v‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 Φ x0 (fun _ : Fin 2 => v)) :
    ∃ r > 0, ∀ x : X, ‖x - x0‖ < r → x ≠ x0 → Φ x0 < Φ x := by
  have hC2 : ContDiffAt ℝ 2 Φ x0 := hΦ.contDiffAt
  have hcont : ContinuousAt (fun y : X => iteratedFDeriv ℝ 2 Φ y) x0 :=
    hC2.continuousAt_iteratedFDeriv (by norm_num)
  obtain ⟨r1, hr1, hAn⟩ := Metric.eventually_nhds_iff.mp hΦ.eventually_analyticAt
  obtain ⟨r2, hr2, hclose⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (by positivity)
  let r : ℝ := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hballC2 : ContDiffOn ℝ 2 Φ (Metric.ball x0 r) := by
    intro y hy
    have hy1 : dist y x0 < r1 := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    exact (hAn hy1).contDiffAt.contDiffWithinAt
  have hballpos : ∀ y ∈ Metric.ball x0 r, ∀ v : X,
      (c / 2) * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v) := by
    intro y hy v
    have hyr2 : dist y x0 < r2 :=
      (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    have hnd := hclose hyr2
    have hnd' : ‖iteratedFDeriv ℝ 2 Φ y - iteratedFDeriv ℝ 2 Φ x0‖ < c / 2 := by
      simpa [dist_eq_norm] using hnd
    by_cases hv : v = 0
    · subst hv
      have hzero : iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => (0 : X)) = 0 := by
        have h := iteratedFDeriv_two_diag_smul Φ y (0 : ℝ) (0 : X)
        simpa using h
      simp [hzero]
    · let Ly : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ :=
        iteratedFDeriv ℝ 2 Φ y
      let L0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ :=
        iteratedFDeriv ℝ 2 Φ x0
      have hdecomp : Ly (fun _ : Fin 2 => v) =
          L0 (fun _ : Fin 2 => v) + (Ly - L0) (fun _ : Fin 2 => v) := by
        simp
      have hbound : ‖(Ly - L0) (fun _ : Fin 2 => v)‖ ≤
          ‖Ly - L0‖ * ‖v‖ ^ 2 := by
        have h := (Ly - L0).le_opNorm (fun _ : Fin 2 => v)
        have hprod : (∏ _ : Fin 2, ‖v‖) = ‖v‖ ^ 2 := by
          simp [Fin.prod_univ_two, pow_two]
        simpa [hprod] using h
      have hvpos : 0 < ‖v‖ ^ 2 := by
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        positivity
      have hstrict : ‖Ly - L0‖ * ‖v‖ ^ 2 < (c / 2) * ‖v‖ ^ 2 := by
        exact mul_lt_mul_of_pos_right hnd' hvpos
      have hlow0 : c * ‖v‖ ^ 2 ≤ L0 (fun _ : Fin 2 => v) := hhess v
      have hneg : -((c / 2) * ‖v‖ ^ 2) ≤ (Ly - L0) (fun _ : Fin 2 => v) := by
        have h1 : ‖(Ly - L0) (fun _ : Fin 2 => v)‖ < (c / 2) * ‖v‖ ^ 2 :=
          hbound.trans_lt hstrict
        exact (abs_le.mp (by simpa [Real.norm_eq_abs] using h1.le)).1
      rw [hdecomp]
      linarith
  have hmin := strict_min_on_ball (Φ := Φ) (x0 := x0) (r := r) (c := c / 2)
    hr (by positivity) hballC2 hballpos hcrit
  refine ⟨r, hr, ?_⟩
  intro x hx hne
  apply hmin x
  · exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hx)
  · exact hne

end AnalyticStrictMin

end Sphere.Work.M612.M1
