import SphereWork.M612.M2CrossAt
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

lemma iteratedDeriv_two_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun r => (f r, g r)) 0 =
      (iteratedDeriv 2 f 0, iteratedDeriv 2 g 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_prodMk hf hg (by norm_num)]
  rfl

lemma hasDerivAt_radial_line (q : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => (q, (r, (0 : ℝ))))
      ((0 : ℝ × ℝ), ((1 : ℝ), (0 : ℝ))) 0 := by
  have hq : HasDerivAt (fun _ : ℝ => q) (0 : ℝ × ℝ) 0 := hasDerivAt_const 0 q
  have h1 : HasDerivAt (fun r : ℝ => r) (1 : ℝ) 0 := hasDerivAt_id 0
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 (0 : ℝ)
  have hp : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    h1.prodMk h2
  exact hq.prodMk hp

/-- The chart energy along the radial critical direction has second derivative
`20 * criticalD`. -/
lemma radial_chart_second {F : (ℝ × ℝ) → ℝ → ℝ} {q : ℝ × ℝ}
    (hq : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ (F q) t) :
    iteratedDeriv 2 (fun r : ℝ => Energy (dot (F q)) (pentChart (r, 0) 0)) 0 =
      20 * criticalD (F q) := by
  have hdiffq : ∀ i j : Fin 7, i < j →
      ContDiffAt ℝ 2 (F q) ⟪bipyramid i, bipyramid j⟫ := by
    intro i j hij
    exact (hq _ ⟨i, j, hij, rfl⟩).contDiffAt
  have hline : (fun r : ℝ => Energy (dot (F q)) (pentChart (r, 0) 0)) =
      fun r : ℝ => Energy (dot (F q)) (pentChart 0 (r • criticalMode ((1 : ℝ), (0 : ℝ)))) := by
    funext r
    have hr : ((r, (0 : ℝ)) : ℝ × ℝ) = r • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hr, pentChart_zero_of, criticalMode_smul, add_zero]
  rw [hline]
  rw [iteratedDeriv_two_chart_energy (F q) (criticalMode ((1 : ℝ), (0 : ℝ))) hdiffq]
  have hzeroStable : inStableBlock (0 : Points 7) := by
    refine ⟨⟨fun i => by simp [Tangent], fun v hv => by simp⟩, fun z' => by simp⟩
  have hsplit := split_all (F q) ((1 : ℝ), (0 : ℝ)) 0 hzeroStable
  have hsv0 : secondVar (F q) bipyramid (0 : Points 7) = 0 := by
    simpa [bip_eq] using sv_zero (F q)
  rw [hsv0, add_zero] at hsplit
  rw [hsplit]
  ring

/-- The reduced energy along the radial critical direction has second derivative
`20 * criticalD`, uniformly for parameters near the origin. -/
theorem radial_psi_second_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      iteratedDeriv 2 (fun r : ℝ => Energy (dot (F q))
        (pentChart ((r, (0 : ℝ))) (Wgen (F := F) hF hpos q (r, (0 : ℝ))))) 0 =
        20 * criticalD (F q) := by
  have hEvFq := eventually_analyticAt_F hF
  have hEvZder := xSol_fderiv_apply_z_eventually hF hpos
  have hEvX0 := xSol_z_zero_eventually hF hpos
  have hEvGrad0 := grad_z_zero_eventually hF
  have hEvAnΦ : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (Φc F) (((q, (0 : ℝ × ℝ))), (0 : V)) := by
    have h := (Φc_analytic hF).eventually_analyticAt
    have hc : ContinuousAt (fun q : ℝ × ℝ => (((q, (0 : ℝ × ℝ))), (0 : V))) 0 := by
      apply ContinuousAt.prodMk
      · exact ContinuousAt.prodMk continuousAt_id continuousAt_const
      · exact continuousAt_const
    simpa using hc.eventually h
  have hEvXAna : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (xSol hF hpos) ((q, (0 : ℝ × ℝ))) := by
    have h := (xSol_analytic hF hpos).eventually_analyticAt
    have hc : ContinuousAt (fun q : ℝ × ℝ => ((q, (0 : ℝ × ℝ)))) 0 := by
      exact ContinuousAt.prodMk continuousAt_id continuousAt_const
    simpa using hc.eventually h
  filter_upwards [hEvFq, hEvZder, hEvX0, hEvGrad0, hEvAnΦ, hEvXAna] with
    q hqF hzder hx0q hgrad0 hAn0 hxAna
  let p0 : P2 := (q, (0 : ℝ × ℝ))
  let e : P2 := ((0 : ℝ × ℝ), ((1 : ℝ), (0 : ℝ)))
  let base : P2 × V := (p0, (0 : V))
  let pcurve : ℝ → P2 := fun r => (q, ((r, (0 : ℝ))))
  let φ1 : ℝ → P2 × V := fun r => (pcurve r, xSol hF hpos (pcurve r))
  let φ0 : ℝ → P2 × V := fun r => (pcurve r, (0 : V))
  have hpc0 : pcurve 0 = p0 := by simp [pcurve, p0]
  have hpcd : HasDerivAt pcurve e 0 := by
    simpa [pcurve, e] using hasDerivAt_radial_line q
  have hpcC : ContDiffAt ℝ 2 pcurve 0 := by
    have h : ContDiff ℝ 2 pcurve := by
      unfold pcurve
      fun_prop
    exact h.contDiffAt
  have hxcomp : HasDerivAt (fun r => xSol hF hpos (pcurve r))
      (fderiv ℝ (xSol hF hpos) p0 e) 0 := by
    have hxDiff : DifferentiableAt ℝ (xSol hF hpos) p0 := hxAna.differentiableAt
    have hxDiff' : DifferentiableAt ℝ (xSol hF hpos) (pcurve 0) := by
      simpa [hpc0] using hxDiff
    have h := hxDiff'.hasFDerivAt.comp_hasDerivAt 0 hpcd
    simpa [Function.comp_def, hpc0] using h
  have hxC : ContDiffAt ℝ 2 (fun r => xSol hF hpos (pcurve r)) 0 := by
    have hx2 : ContDiffAt ℝ 2 (xSol hF hpos) (pcurve 0) := by
      simpa [hpc0] using hxAna.contDiffAt
    have h := hx2.comp 0 hpcC
    simpa [Function.comp_def] using h
  have hφ1C : ContDiffAt ℝ 2 φ1 0 := by
    have h := hpcC.prodMk hxC
    simpa [φ1] using h
  have hφ0C : ContDiffAt ℝ 2 φ0 0 := by
    have h := hpcC.prodMk (contDiffAt_const (c := (0 : V)))
    simpa [φ0] using h
  have hz0 : fderiv ℝ (xSol hF hpos) p0 e = 0 := by
    simpa [e, p0] using hzder ((1 : ℝ), (0 : ℝ))
  have hφ1d : deriv φ1 0 = (e, (0 : V)) := by
    have h := (hpcd.prodMk hxcomp).deriv
    rw [hz0] at h
    simpa [φ1] using h
  have hφ0d : deriv φ0 0 = (e, (0 : V)) := by
    have h := (hpcd.prodMk (hasDerivAt_const (0 : ℝ) (0 : V))).deriv
    simpa [φ0] using h
  have hx0p0 : xSol hF hpos p0 = 0 := by simpa [p0] using hx0q
  have hφ1zero : φ1 0 = base := by simp [φ1, hpc0, hx0p0, base]
  have hφ0zero : φ0 0 = base := by simp [φ0, hpc0, base]
  have hAnC : ContDiffAt ℝ 2 (Φc F) base := by
    simpa [base, p0] using hAn0.contDiffAt
  have hAnφ1 : ContDiffAt ℝ 2 (Φc F) (φ1 0) := by simpa [hφ1zero] using hAnC
  have hAnφ0 : ContDiffAt ℝ 2 (Φc F) (φ0 0) := by simpa [hφ0zero] using hAnC
  have hv1 := iteratedDeriv_vcomp_two (g := Φc F) (f := φ1) (x := 0) hAnφ1 hφ1C
  have hv0 := iteratedDeriv_vcomp_two (g := Φc F) (f := φ0) (x := 0) hAnφ0 hφ0C
  rw [hφ1zero] at hv1
  rw [hφ0zero] at hv0
  have hid1 : iteratedDeriv 2 φ1 0 =
      (iteratedDeriv 2 pcurve 0, iteratedDeriv 2 (fun r => xSol hF hpos (pcurve r)) 0) := by
    have := iteratedDeriv_two_prodMk (f := pcurve)
      (g := fun r => xSol hF hpos (pcurve r)) hpcC hxC
    simpa [φ1] using this
  have hid0 : iteratedDeriv 2 φ0 0 =
      (iteratedDeriv 2 pcurve 0, (0 : V)) := by
    have := iteratedDeriv_two_prodMk (f := pcurve)
      (g := fun _ : ℝ => (0 : V)) hpcC (contDiffAt_const (c := (0 : V)))
    have h0 : iteratedDeriv 2 (fun _ : ℝ => (0 : V)) 0 = 0 := by
      simp [iteratedDeriv]
    simpa [φ0, h0] using this
  have hdiff : iteratedDeriv 2 φ1 0 - iteratedDeriv 2 φ0 0 =
      (0, iteratedDeriv 2 (fun r => xSol hF hpos (pcurve r)) 0) := by
    rw [hid1, hid0]
    simp
  have hfd_diff : fderiv ℝ (Φc F) base (iteratedDeriv 2 φ1 0 - iteratedDeriv 2 φ0 0) = 0 := by
    rw [hdiff]
    have hgrad_base : grad F base = 0 := by
      simpa [base, p0] using hgrad0
    change fderiv ℝ (Φc F) base
      (ContinuousLinearMap.inr ℝ P2 V (iteratedDeriv 2 (fun r => xSol hF hpos (pcurve r)) 0)) = 0
    rw [← grad_apply]
    rw [hgrad_base]
    rfl
  have hφ1eq : (fun r : ℝ => Energy (dot (F q))
        (pentChart ((r, (0 : ℝ))) (Wgen (F := F) hF hpos q (r, (0 : ℝ))))) =
      fun r : ℝ => Φc F (φ1 r) := by
    funext r
    simp [φ1, pcurve, Wgen, Φc, Phi, chart]
  have hφ0eq : (fun r : ℝ => Energy (dot (F q)) (pentChart (r, (0 : ℝ)) (0 : Points 7))) =
      fun r : ℝ => Φc F (φ0 r) := by
    funext r
    simp [φ0, pcurve, Φc, Phi, chart]
  have h1' : iteratedDeriv 2 (fun r => Φc F (φ1 r)) 0 =
      iteratedFDeriv ℝ 2 (Φc F) base (fun _ => deriv φ1 0) +
        fderiv ℝ (Φc F) base (iteratedDeriv 2 φ1 0) := by
    simpa [Function.comp_def] using hv1
  have h0' : iteratedDeriv 2 (fun r => Φc F (φ0 r)) 0 =
      iteratedFDeriv ℝ 2 (Φc F) base (fun _ => deriv φ0 0) +
        fderiv ℝ (Φc F) base (iteratedDeriv 2 φ0 0) := by
    simpa [Function.comp_def] using hv0
  have hfd1 : fderiv ℝ (Φc F) base (iteratedDeriv 2 φ1 0) =
      fderiv ℝ (Φc F) base (iteratedDeriv 2 φ0 0) := by
    have := hfd_diff
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  have heqΦ : iteratedDeriv 2 (fun r => Φc F (φ1 r)) 0 =
      iteratedDeriv 2 (fun r => Φc F (φ0 r)) 0 := by
    rw [h1', h0', hφ1d, hφ0d, hfd1]
  calc iteratedDeriv 2 (fun r : ℝ => Energy (dot (F q))
        (pentChart ((r, (0 : ℝ))) (Wgen (F := F) hF hpos q (r, (0 : ℝ))))) 0
      = iteratedDeriv 2 (fun r => Φc F (φ1 r)) 0 := by rw [hφ1eq]
    _ = iteratedDeriv 2 (fun r => Φc F (φ0 r)) 0 := heqΦ
    _ = iteratedDeriv 2 (fun r : ℝ => Energy (dot (F q)) (pentChart (r, (0 : ℝ)) (0 : Points 7))) 0 := by rw [hφ0eq]
    _ = 20 * criticalD (F q) := radial_chart_second hqF

lemma deriv_radialCurve :
    deriv (fun r : ℝ => ((r ^ 2, r ^ 10) : ℝ × ℝ)) =
      fun r => ((2 * r : ℝ), (10 * r ^ 9 : ℝ)) := by
  funext r
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun r : ℝ => r ^ 10) (10 * r ^ 9) r := by
    convert hasDerivAt_pow 10 r using 1
  exact (h1.prodMk h2).deriv

lemma iteratedDeriv_two_radialCurve :
    iteratedDeriv 2 (fun r : ℝ => ((r ^ 2, r ^ 10) : ℝ × ℝ)) 0 =
      ((2 : ℝ), (0 : ℝ)) := by
  have h2 : iteratedDeriv 2 (fun r : ℝ => ((r ^ 2, r ^ 10) : ℝ × ℝ)) =
      deriv (deriv (fun r : ℝ => ((r ^ 2, r ^ 10) : ℝ × ℝ))) := by
    simp [iteratedDeriv_succ]
  rw [h2, deriv_radialCurve]
  have h1 : HasDerivAt (fun r : ℝ => (2 * r : ℝ)) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have h2' : HasDerivAt (fun r : ℝ => (10 * r ^ 9 : ℝ)) 0 0 := by
    have := (hasDerivAt_pow 9 (0 : ℝ)).const_mul (10 : ℝ)
    simpa using this
  exact (h1.prodMk h2').deriv

/-- Second derivative of `P(r^2,r^10)` at the origin in terms of the first
derivative of `s ↦ P(s,0)`. -/
lemma radial_second_of_analytic {P : (ℝ × ℝ) → ℝ} (hP : AnalyticAt ℝ P 0) :
    iteratedDeriv 2 (fun r : ℝ => P (r ^ 2, r ^ 10)) 0 =
      2 * deriv (fun s : ℝ => P (s, 0)) 0 := by
  let curve : ℝ → ℝ × ℝ := fun r => (r ^ 2, r ^ 10)
  have hcurveC : ContDiffAt ℝ 2 curve 0 := by
    unfold curve
    fun_prop
  have hPC : ContDiffAt ℝ 2 P 0 := hP.contDiffAt
  have hc0 : curve 0 = 0 := by simp [curve]
  have hPC' : ContDiffAt ℝ 2 P (curve 0) := by simpa [hc0] using hPC
  have h := iteratedDeriv_vcomp_two (g := P) (f := curve) (x := 0) hPC' hcurveC
  have hd0 : deriv curve 0 = 0 := by
    rw [show curve = fun r : ℝ => ((r ^ 2, r ^ 10) : ℝ × ℝ) from rfl, deriv_radialCurve]
    simp
  have hd2 : iteratedDeriv 2 curve 0 = ((2 : ℝ), (0 : ℝ)) := by
    simpa [curve] using iteratedDeriv_two_radialCurve
  rw [hd0, hd2, hc0] at h
  rw [show (fun r : ℝ => P (r ^ 2, r ^ 10)) = P ∘ curve from rfl]
  rw [h]
  have hzero : iteratedFDeriv ℝ 2 P 0 (fun _ : Fin 2 => (0 : ℝ × ℝ)) = 0 := by
    rw [iteratedFDeriv_two_apply]
    simp
  rw [hzero, zero_add]
  have hlin : fderiv ℝ P 0 ((2 : ℝ), (0 : ℝ)) =
      2 * fderiv ℝ P 0 ((1 : ℝ), (0 : ℝ)) := by
    have : ((2 : ℝ), (0 : ℝ)) = (2 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [this, map_smul, smul_eq_mul]
  rw [hlin]
  congr 1
  have hfd := fderiv_apply_eq_deriv_line (g := P) (x := (0 : ℝ × ℝ))
    (v := ((1 : ℝ), (0 : ℝ))) hP.differentiableAt
  rw [hfd]
  congr 1
  funext t
  simp

end Sphere.Work.M612.M2
