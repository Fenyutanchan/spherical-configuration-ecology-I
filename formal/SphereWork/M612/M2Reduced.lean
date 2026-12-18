import SphereWork.M612.M2Radial
import Mathlib.Analysis.Asymptotics.Basic

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

lemma xSol_slice_critical {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ p : P2 in 𝓝 0,
      fderiv ℝ (fun y : V => Phi F p.1 p.2 y) (xSol hF hpos p) = 0 := by
  have hcrit := xSol_critical hF hpos
  have hcontφ : ContinuousAt (fun p : P2 => (p, xSol hF hpos p)) 0 := by
    exact continuousAt_id.prodMk (xSol_analytic hF hpos).continuousAt
  have hφ0 : (fun p : P2 => (p, xSol hF hpos p)) 0 = 0 := by
    simp [xSol_zero]
  have hEvAn : ∀ᶠ p : P2 in 𝓝 0,
      AnalyticAt ℝ (Φc F) (p, xSol hF hpos p) := by
    have h := (Φc_analytic hF).eventually_analyticAt
    have := hcontφ.eventually (by simpa [hφ0] using h)
    exact this
  filter_upwards [hcrit, hEvAn] with p hp hAnp
  have hdiff : DifferentiableAt ℝ (Φc F) (p, xSol hF hpos p) := hAnp.differentiableAt
  have hfun : (fun y : V => Phi F p.1 p.2 y) = (fun y : V => Φc F (p, y)) := rfl
  rw [hfun]
  ext v
  have hslice := Sphere.Work.M612.M1.fderiv_slice_gen (F := ℝ) (Ψ := Φc F)
    (r := (p, xSol hF hpos p)) hdiff v
  rw [hslice]
  have hgrad := congrArg (fun L : Dual => L v) hp
  simpa [grad_apply] using hgrad

lemma Wgen_analytic_z_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (fun z : ℝ × ℝ => Wgen (F := F) hF hpos q z) 0 := by
  have hW := Wgen_analytic (F := F) hF hpos
  have hEv : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 0,
      AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => Wgen (F := F) hF hpos x.1 x.2) p :=
    hW.eventually_analyticAt
  have hc : ContinuousAt (fun q : ℝ × ℝ => (q, (0 : ℝ × ℝ))) 0 :=
    ContinuousAt.prodMk continuousAt_id continuousAt_const
  filter_upwards [hc.eventually hEv] with q hq
  have hlin : AnalyticAt ℝ (fun z : ℝ × ℝ => (q, z)) 0 := by
    have hq0 : AnalyticAt ℝ (fun _ : ℝ × ℝ => q) 0 := analyticAt_const
    simpa using hq0.prod (analyticAt_id (𝕜 := ℝ) (E := ℝ × ℝ))
  have hcomp := AnalyticAt.comp
    (g := fun x : (ℝ × ℝ) × (ℝ × ℝ) => Wgen (F := F) hF hpos x.1 x.2)
    (f := fun z : ℝ × ℝ => (q, z)) hq hlin
  simpa [Function.comp_def] using hcomp

/-- For parameters `q` near `0`, the stable response is `o(‖z‖)` as `z → 0`. -/
lemma Wgen_norm_little_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖Wgen (F := F) hF hpos q z‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
  have hEvZder := xSol_fderiv_apply_z_eventually hF hpos
  have hEvX0 := xSol_z_zero_eventually hF hpos
  have hEvXAna : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (xSol hF hpos) ((q, (0 : ℝ×ℝ))) := by
    have h := (xSol_analytic hF hpos).eventually_analyticAt
    have hc : ContinuousAt (fun q : ℝ × ℝ => ((q, (0 : ℝ×ℝ)))) 0 :=
      ContinuousAt.prodMk continuousAt_id continuousAt_const
    simpa using hc.eventually h
  filter_upwards [hEvZder, hEvX0, hEvXAna] with q hzder hx0q hxAna
  let p0 : P2 := (q, (0 : ℝ × ℝ))
  let gq : (ℝ × ℝ) → V := fun z => xSol hF hpos (q, z)
  have hgq_diff : DifferentiableAt ℝ gq 0 := by
    have hxDiff : DifferentiableAt ℝ (xSol hF hpos) p0 := hxAna.differentiableAt
    have hmap : HasFDerivAt (fun z : ℝ × ℝ => (q, z))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) 0 := by
      simpa using hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) q 0
    have hcomp := hxDiff.hasFDerivAt.comp 0 hmap
    simpa [gq, Function.comp_def] using hcomp.differentiableAt
  have hgq_deriv : fderiv ℝ gq 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have hxDiff : DifferentiableAt ℝ (xSol hF hpos) p0 := hxAna.differentiableAt
    have hmap : HasFDerivAt (fun z : ℝ × ℝ => (q, z))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) 0 := by
      simpa using hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) q 0
    have hcomp := hxDiff.hasFDerivAt.comp 0 hmap
    have hfd := hcomp.fderiv
    have hval : fderiv ℝ gq 0 z =
        fderiv ℝ (xSol hF hpos) p0
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) z) := by
      have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] V => L z) hfd
      simpa [gq, p0, Function.comp_def] using this
    rw [hval]
    change fderiv ℝ (xSol hF hpos) p0 ((0 : ℝ × ℝ), z) = 0
    exact hzder z
  have hgq0 : gq 0 = 0 := by
    simp [gq, p0, hx0q]
  have hfd0 : HasFDerivAt gq (0 : (ℝ × ℝ) →L[ℝ] V) 0 := by
    have h := hgq_diff.hasFDerivAt
    rwa [hgq_deriv] at h
  have hlit : gq =o[𝓝 0] (fun z : ℝ × ℝ => z) := by
    have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd0
    simpa [hgq0] using h
  let c : ℝ := 1 / (4 * (‖U‖ + 1))
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖gq z‖ ≤ c * ‖z‖ :=
    Asymptotics.isLittleO_iff.mp hlit (c := c) hc
  filter_upwards [hev] with z hz
  have hU : ‖Wgen (F := F) hF hpos q z‖ ≤ ‖U‖ * ‖gq z‖ := by
    have h : Wgen (F := F) hF hpos q z = U (gq z) := rfl
    rw [h]
    exact U.le_opNorm _
  have hcoef : ‖U‖ * c ≤ 1 / 4 := by
    dsimp [c]
    have hU0 : 0 ≤ ‖U‖ := norm_nonneg _
    rw [show ‖U‖ * (1 / (4 * (‖U‖ + 1))) = ‖U‖ / (4 * (‖U‖ + 1)) by ring]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (‖U‖ + 1))]
    nlinarith
  calc ‖Wgen (F := F) hF hpos q z‖ ≤ ‖U‖ * ‖gq z‖ := hU
    _ ≤ ‖U‖ * (c * ‖z‖) := by gcongr
    _ = (‖U‖ * c) * ‖z‖ := by ring
    _ ≤ (1 / 4) * ‖z‖ := by gcongr

end Sphere.Work.M612.M2
