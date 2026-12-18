import SphereWork.M612.M2Setup
import SphereWork.M612.M1StrictMin

set_option maxHeartbeats 400000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Metric

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks
open Sphere.Work.M612.M2

lemma U_coordEquiv (w : H) : U (coordEquiv w) = (w : Points 7) := by
  rw [U_apply_eq]
  simp [coordEquiv]

lemma norm_U_coordEquiv_le (w : H) :
    ‖coordEquiv w‖ ≤ ‖coordEquiv.toContinuousLinearMap‖ * ‖(w : Points 7)‖ := by
  have h := coordEquiv.toContinuousLinearMap.le_opNorm w
  simpa using h

/-- The strict-minimum half of `reducedPent`, reduced to the stable coordinates
and stated for a family of critical points. -/
theorem reducedPent_comparison
    {F : (ℝ × ℝ) → ℝ → ℝ}
    {x : P2 → (Fin d → ℝ)} {c r : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hx0 : x 0 = 0)
    (hC2 : ∀ p : P2, ‖p‖ < r → ContDiffOn ℝ 2
      (fun y : Fin d → ℝ => Phi F p.1 p.2 y) (Metric.ball (x 0) r))
    (hpos : ∀ p : P2, ‖p‖ < r → ∀ y ∈ Metric.ball (x 0) r, ∀ v : Fin d → ℝ,
      c * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun y : Fin d → ℝ => Phi F p.1 p.2 y) y
          (fun _ : Fin 2 => v))
    (hcrit : ∀ p : P2, ‖p‖ < r →
      fderiv ℝ (fun y : Fin d → ℝ => Phi F p.1 p.2 y) (x p) = 0)
    (hx : ∀ p : P2, ‖p‖ < r → dist (x p) (x 0) < r / 4) :
    ∃ δ > 0, ∀ p : P2, ∀ w : Points 7, ‖p‖ < δ → inStableBlock w → ‖w‖ < δ →
      w ≠ U (x p) →
        Phi F p.1 p.2 (x p) < Energy (dot (F p.1)) (pentChart p.2 w) := by
  let L : H →L[ℝ] (Fin d → ℝ) := coordEquiv.toContinuousLinearMap
  let C : ℝ := ‖L‖ + 1
  have hCpos : 0 < C := by positivity
  have hC1 : 1 ≤ C := by
    have hL : 0 ≤ ‖L‖ := norm_nonneg L
    dsimp [C]; linarith
  refine ⟨r / (4 * C), by positivity, ?_⟩
  intro p w hp hwstable hwnorm hne
  have hp_r : ‖p‖ < r := by
    have : r / (4 * C) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let wh : H := ⟨w, hwstable⟩
  let y : Fin d → ℝ := coordEquiv wh
  have hyU : U y = w := by
    simpa [y, wh] using U_coordEquiv wh
  have hy_norm : ‖y‖ < r / 4 := by
    have h1 : ‖y‖ ≤ ‖L‖ * ‖w‖ := by
      simpa [y, wh, L] using norm_U_coordEquiv_le wh
    have h2 : ‖L‖ * ‖w‖ ≤ ‖L‖ * (r / (4 * C)) := by
      exact mul_le_mul_of_nonneg_left hwnorm.le (norm_nonneg L)
    have h3 : ‖L‖ * (r / (4 * C)) < r / 4 := by
      have hn : ‖L‖ < C := by dsimp [C]; linarith
      have hposr : 0 < r / (4 * C) := by positivity
      calc ‖L‖ * (r / (4 * C))
          < C * (r / (4 * C)) := by gcongr
        _ = r / 4 := by field_simp [hCpos]
    linarith
  have hxdist : dist (x p) (x 0) < r / 4 := hx p hp_r
  have hx_norm : ‖x p‖ < r / 4 := by
    have hx0' : x 0 = 0 := hx0
    simpa [dist_zero_right, hx0'] using hxdist
  have hydist : dist y (x p) < r / 2 := by
    rw [dist_eq_norm]
    have htri : ‖y - x p‖ ≤ ‖y‖ + ‖x p‖ := by
      calc ‖y - x p‖ = ‖y + (-x p)‖ := by rw [sub_eq_add_neg]
        _ ≤ ‖y‖ + ‖-x p‖ := norm_add_le _ _
        _ = ‖y‖ + ‖x p‖ := by rw [norm_neg]
    linarith
  have hne_y : y ≠ x p := by
    intro hy
    apply hne
    rw [← hyU, hy]
  have hxball : x p ∈ Metric.ball (x 0) r := by
    rw [Metric.mem_ball]
    linarith
  have hyball : y ∈ Metric.ball (x 0) r := by
    rw [Metric.mem_ball]
    have hx0' : x 0 = 0 := hx0
    rw [hx0', dist_zero_right]
    linarith
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1,
      x p + t • (y - x p) ∈ Metric.ball (x 0) r := by
    intro t ht
    have hrepr : x p + t • (y - x p) = (1 - t) • x p + t • y := by
      module
    rw [hrepr]
    exact convex_ball (x 0) r hxball hyball
      (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  have hlow := taylor_lower_bound
    (Φ := fun y : Fin d → ℝ => Phi F p.1 p.2 y)
    (U := Metric.ball (x 0) r) (Metric.isOpen_ball)
    (hC2 p hp_r) hc (hpos p hp_r) hconv
  have hsum : x p + (y - x p) = y := by abel
  rw [hsum, hcrit p hp_r] at hlow
  simp only [zero_apply] at hlow
  have hposdist : 0 < c / 2 * ‖y - x p‖ ^ 2 := by
    have hn : 0 < ‖y - x p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_y)
    positivity
  have hlt : Phi F p.1 p.2 (x p) < Phi F p.1 p.2 y := by linarith
  have hPhi : Phi F p.1 p.2 y = Energy (dot (F p.1)) (pentChart p.2 w) := by
    simp [Phi, chart, hyU]
  rw [hPhi] at hlt
  exact hlt

end Sphere.Work.M612.M1
