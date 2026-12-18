import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M612.M1

section LineCalculus
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma hasDerivAt_line (x h : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • h) h t := by
  simpa using ((hasDerivAt_id t).smul_const h).const_add x

lemma deriv_line (Φ : X → ℝ) (x h : X) {t : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x + t • h)) :
    deriv (fun s : ℝ => Φ (x + s • h)) t = fderiv ℝ Φ (x + t • h) h := by
  have hline := hasDerivAt_line x h t
  have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt t hline
  simpa [Function.comp_def] using hcomp.deriv

/-- The second derivative of a function along an affine line. -/
lemma iteratedDeriv_two_line (Φ : X → ℝ) (x h : X) {t : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (x + t • h)) :
    iteratedDeriv 2 (fun s : ℝ => Φ (x + s • h)) t =
      iteratedFDeriv ℝ 2 Φ (x + t • h) (fun _ : Fin 2 => h) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv := hΦ.deriv_fderiv_add_smul (n := 1) (x := x) (y := h) (t := t)
  have heq : (deriv (fun s : ℝ => Φ (x + s • h))) =ᶠ[𝓝 t]
      (fun s : ℝ => iteratedFDeriv ℝ 1 Φ (x + s • h) (fun _ : Fin 1 => h)) := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • h) t := (hasDerivAt_line x h t).continuousAt
    filter_upwards [hcont.eventually (hΦ.eventually (by simp))] with s hs
    rw [deriv_line Φ x h (hs.differentiableAt (by norm_num))]
    simp [iteratedFDeriv_one_apply]
  rw [heq.deriv_eq]
  simpa using hderiv


/-- Order-one Taylor formula with integral remainder along an affine line. -/
lemma taylor_one_line (Φ : X → ℝ) (x h : X)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Φ (x + t • h)) :
    Φ (x + h) = Φ x + fderiv ℝ Φ x h +
      ∫ t in (0 : ℝ)..1, (1 - t) *
        iteratedFDeriv ℝ 2 Φ (x + t • h) (fun _ : Fin 2 => h) := by
  let g : ℝ → ℝ := fun t => Φ (x + t • h)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t := by
    intro t ht
    have hlin : ContDiffAt ℝ 2 (fun s : ℝ => x + s • h) t := by fun_prop
    exact (hΦ t ht).comp t hlin
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := (0 : ℝ))
    (y := (1 : ℝ)) (n := 1) (by
      intro t ht
      convert hg t ht using 2 <;> first | norm_num | simp)
  have hsum : (∑ k ∈ Finset.range (1 + 1), ((Nat.factorial k : ℝ)⁻¹) •
      (iteratedFDeriv ℝ k g 0) (fun _ : Fin k => (1 : ℝ))) =
      Φ x + fderiv ℝ Φ x h := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply]
    have h1 : iteratedFDeriv ℝ 1 g 0 (fun _ : Fin 1 => (1 : ℝ)) = fderiv ℝ Φ x h := by
      rw [iteratedFDeriv_one_apply]
      rw [fderiv_apply_one_eq_deriv]
      have hd := deriv_line Φ x h ((hΦ 0 (by simp)).differentiableAt (by norm_num))
      simpa [g] using hd
    rw [h1]
    simp [g]
  have hint : (∫ t in (0 : ℝ)..1, (1 - t) ^ (1 : ℕ) •
      iteratedFDeriv ℝ (1 + 1) g (0 + t • (1 : ℝ)) (fun _ : Fin (1 + 1) => (1 : ℝ))) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        iteratedFDeriv ℝ 2 Φ (x + t • h) (fun _ : Fin 2 => h) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have htI : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    have hline : ContDiffAt ℝ 2 Φ (x + t • h) := hΦ t htI
    have h2 : iteratedFDeriv ℝ 2 g t (fun _ : Fin 2 => (1 : ℝ)) =
        iteratedFDeriv ℝ 2 Φ (x + t • h) (fun _ : Fin 2 => h) := by
      rw [← iteratedDeriv_eq_iteratedFDeriv]
      simpa [g] using iteratedDeriv_two_line Φ x h hline
    have harg : (0 : ℝ) + t • (1 : ℝ) = t := by ring
    rw [harg, h2]
    simp [pow_one, smul_eq_mul]
  have htay' : Φ (x + h) =
      (∑ k ∈ Finset.range (1 + 1), ((Nat.factorial k : ℝ)⁻¹) •
        (iteratedFDeriv ℝ k g 0) (fun _ : Fin k => (1 : ℝ))) +
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (1 : ℕ) •
        iteratedFDeriv ℝ (1 + 1) g (0 + t • (1 : ℝ)) (fun _ : Fin (1 + 1) => (1 : ℝ)) := by
    simpa [g, Nat.factorial_one] using htay
  rw [htay', hsum, hint]


/-- Quantitative Taylor lower bound on a segment where the Hessian is positive. -/
lemma taylor_lower_bound {Φ : X → ℝ} {U : Set X} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 Φ U)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ y ∈ U, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v))
    {x h : X} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) :
    Φ x + fderiv ℝ Φ x h + c / 2 * ‖h‖ ^ 2 ≤ Φ (x + h) := by
  have hC2line : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Φ (x + t • h) := by
    intro t ht
    exact hC2.contDiffAt (hU.mem_nhds (hseg t ht))
  rw [taylor_one_line Φ x h hC2line]
  let Q : ℝ → ℝ := fun t =>
    iteratedFDeriv ℝ 2 Φ (x + t • h) (fun _ : Fin 2 => h)
  have hQcont : ContinuousOn Q (uIcc (0 : ℝ) 1) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    have hline : ContDiffAt ℝ 2 Φ (x + t • h) := hC2line t htI
    have h2cont : ContinuousAt (fun y : X => iteratedFDeriv ℝ 2 Φ y) (x + t • h) :=
      hline.continuousAt_iteratedFDeriv (by norm_num)
    have heval : ContinuousAt
        (fun y : X => iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => h)) (x + t • h) := by
      simpa [Function.comp_def] using
        ((continuous_eval_const (fun _ : Fin 2 => h)).continuousAt.comp h2cont)
    have hlin : ContinuousAt (fun s : ℝ => x + s • h) t := by fun_prop
    have hcomp : ContinuousAt (fun s : ℝ =>
        iteratedFDeriv ℝ 2 Φ (x + s • h) (fun _ : Fin 2 => h)) t :=
      heval.comp (f := fun s : ℝ => x + s • h)
        (g := fun y : X => iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => h)) hlin
    exact hcomp.continuousWithinAt
  have hQint : IntervalIntegrable Q volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable hQcont
  have hfint : IntervalIntegrable (fun t : ℝ => (1 - t) * (c * ‖h‖ ^ 2)) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable (by fun_prop)
  have hgcont : ContinuousOn (fun t : ℝ => (1 - t) * Q t) (uIcc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => (1 - t)) (uIcc (0 : ℝ) 1) := by fun_prop
    exact h1.mul hQcont
  have hgint : IntervalIntegrable (fun t : ℝ => (1 - t) * Q t) volume (0 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable hgcont
  have hmono : (∫ t in (0 : ℝ)..1, (1 - t) * (c * ‖h‖ ^ 2)) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * Q t := by
    apply intervalIntegral.integral_mono_on (by norm_num) hfint hgint
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ht
    have hnonneg : 0 ≤ 1 - t := by linarith [htI.2]
    have hbound := hpos (x + t • h) (hseg t htI) h
    exact mul_le_mul_of_nonneg_left hbound hnonneg
  have hval : (∫ t in (0 : ℝ)..1, (1 - t) * (c * ‖h‖ ^ 2)) = c / 2 * ‖h‖ ^ 2 := by
    have h1 : (∫ t in (0 : ℝ)..1, (1 - t) * (c * ‖h‖ ^ 2)) =
        (∫ t in (0 : ℝ)..1, (1 - t)) * (c * ‖h‖ ^ 2) := by
      rw [intervalIntegral.integral_mul_const]
    rw [h1]
    have h2 : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun t : ℝ => t) (1 : ℝ)
      -- ∫ t in 0..1, (1 - t) = ∫ t in 1-1 .. 1-0, t
      rw [this]
      have hsub : (1 : ℝ) - 1 = 0 ∧ (1 : ℝ) - 0 = 1 := by norm_num
      rw [hsub.1, hsub.2]
      rw [integral_id]
      norm_num
    rw [h2]
    ring
  rw [← hval]
  linarith [hmono]

/-- A critical point with strictly positive definite Hessian on a ball is a strict
local minimum on that ball. -/
theorem strict_min_on_ball {Φ : X → ℝ} {x0 : X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hC2 : ContDiffOn ℝ 2 Φ (Metric.ball x0 r))
    (hpos : ∀ y ∈ Metric.ball x0 r, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v))
    (hcrit : fderiv ℝ Φ x0 = 0) :
    ∀ x ∈ Metric.ball x0 r, x ≠ x0 → Φ x0 < Φ x := by
  intro x hx hne
  have hxdist : ‖x - x0‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x0 + t • (x - x0) ∈ Metric.ball x0 r := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖t • (x - x0)‖ = |t| * ‖x - x0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = t * ‖x - x0‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖x - x0‖ := by gcongr
      _ = ‖x - x0‖ := by ring
      _ < r := hxdist
  have hlow := taylor_lower_bound (Metric.isOpen_ball) hC2 hc hpos hseg
  have hxeq : x0 + (x - x0) = x := by abel
  rw [hxeq, hcrit] at hlow
  have hcpos : 0 < c / 2 * ‖x - x0‖ ^ 2 := by
    have hn : 0 < ‖x - x0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  simp only [zero_apply, zero_add] at hlow
  linarith


/-- Uniqueness of a critical point in a ball where the Hessian is positive definite. -/
theorem critical_unique_on_ball {Φ : X → ℝ} {x0 : X} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hC2 : ContDiffOn ℝ 2 Φ (Metric.ball x0 r))
    (hpos : ∀ y ∈ Metric.ball x0 r, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v))
    (hcrit0 : fderiv ℝ Φ x0 = 0) :
    ∀ x ∈ Metric.ball x0 (r / 2), fderiv ℝ Φ x = 0 → x = x0 := by
  intro x hx hcritx
  by_contra hne
  have hxdist : dist x x0 < r / 2 := Metric.mem_ball.mp hx
  have hsub : Metric.ball x (r / 2) ⊆ Metric.ball x0 r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x0 ≤ dist y x + dist x x0 := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hy hxdist
      _ = r := by ring
  have hC2' : ContDiffOn ℝ 2 Φ (Metric.ball x (r / 2)) := hC2.mono hsub
  have hpos' : ∀ y ∈ Metric.ball x (r / 2), ∀ v : X,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 Φ y (fun _ : Fin 2 => v) :=
    fun y hy v => hpos y (hsub hy) v
  have hminx := strict_min_on_ball (Φ := Φ) (x0 := x) (r := r / 2) (c := c)
    (by positivity) hc hC2' hpos' hcritx
  have hmin0 := strict_min_on_ball (Φ := Φ) (x0 := x0) (r := r) (c := c)
    hr hc hC2 hpos hcrit0
  have hx0in : x0 ∈ Metric.ball x (r / 2) := by
    rw [Metric.mem_ball]
    rw [dist_comm]
    exact hxdist
  have hx0ne : x0 ≠ x := Ne.symm hne
  have h1 := hminx x0 hx0in hx0ne
  have h2 := hmin0 x (by rw [Metric.mem_ball]; linarith) hne
  linarith

/-- A family of critical points whose Hessians are uniformly positive on a ball
consists of strict local minima. -/
theorem strict_min_family_on_ball
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ψ : P → X → ℝ} {x : P → X} {p0 : P} {c r : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hC2 : ∀ p, dist p p0 < r → ContDiffOn ℝ 2 (Ψ p) (Metric.ball (x p0) r))
    (hpos : ∀ p, dist p p0 < r → ∀ y ∈ Metric.ball (x p0) r, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (Ψ p) y (fun _ : Fin 2 => v))
    (hcrit : ∀ p, dist p p0 < r → fderiv ℝ (Ψ p) (x p) = 0)
    (hx : ∀ p, dist p p0 < r → dist (x p) (x p0) < r / 2) :
    ∀ p y, dist p p0 < r → dist y (x p) < r / 2 → y ≠ x p → Ψ p (x p) < Ψ p y := by
  intro p y hp hxy hne
  have hxball : x p ∈ Metric.ball (x p0) r := by
    rw [Metric.mem_ball]
    linarith [hx p hp]
  have hyball : y ∈ Metric.ball (x p0) r := by
    rw [Metric.mem_ball]
    calc dist y (x p0) ≤ dist y (x p) + dist (x p) (x p0) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hxy (hx p hp)
      _ = r := by ring
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, x p + t • (y - x p) ∈ Metric.ball (x p0) r := by
    intro t ht
    have hrepr : x p + t • (y - x p) = (1 - t) • x p + t • y := by
      module
    rw [hrepr]
    exact convex_ball (x p0) r hxball hyball
      (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  have hlow := taylor_lower_bound (Metric.isOpen_ball) (hC2 p hp) hc (hpos p hp) hconv
  have hcritp : fderiv ℝ (Ψ p) (x p) = 0 := hcrit p hp
  have hsum : x p + (y - x p) = y := by abel
  rw [hsum, hcritp] at hlow
  simp only [zero_apply] at hlow
  have hposdist : 0 < c / 2 * ‖y - x p‖ ^ 2 := by
    have hn : 0 < ‖y - x p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  linarith

end LineCalculus

end Sphere.Work.M612.M1
