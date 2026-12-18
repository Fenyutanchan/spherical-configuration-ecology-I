import SphereWork.M612.M2W
import SphereWork.M612.M1HessianBridge
import SphereWork.M612.M1AnalyticMin
import SphereWork.M612.M1ReducedComparison
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Metric

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks
open Sphere.Work.M612
open Sphere.Work.M612.M2

/-- Analyticity of the stable-coordinate gradient at every analytic point. -/
lemma grad_analyticAt {F : (ℝ × ℝ) → ℝ → ℝ} {r : P2 × V}
    (hA : AnalyticAt ℝ (Φc F) r) :
    AnalyticAt ℝ (grad F) r := by
  have hfd : AnalyticAt ℝ (fderiv ℝ (Φc F)) r := hA.fderiv
  have hT : AnalyticAt ℝ precompInr (fderiv ℝ (Φc F) r) := precompInr.analyticAt _
  have h := AnalyticAt.comp (g := precompInr) (f := fderiv ℝ (Φc F)) hT hfd
  change AnalyticAt ℝ (fun r : P2 × V =>
    (fderiv ℝ (Φc F) r).comp (ContinuousLinearMap.inr ℝ P2 V)) r
  simpa [precompInr, ContinuousLinearMap.compL_apply, Function.comp_def] using h

/-- Second derivative of the stable gradient in the stable directions at any point. -/
lemma fderiv_grad_apply_eq_at {F : (ℝ × ℝ) → ℝ → ℝ} {r : P2 × V}
    (hA : AnalyticAt ℝ (Φc F) r) (x v : V) :
    fderiv ℝ (grad F) r (ContinuousLinearMap.inr ℝ P2 V x) v =
      fderiv ℝ (fderiv ℝ (Φc F)) r
        (ContinuousLinearMap.inr ℝ P2 V x)
        (ContinuousLinearMap.inr ℝ P2 V v) := by
  have hgrad_diff : DifferentiableAt ℝ (grad F) r := (grad_analyticAt hA).differentiableAt
  have hc_diff : DifferentiableAt ℝ (fderiv ℝ (Φc F)) r := hA.fderiv.differentiableAt
  have h1 := fderiv_clm_apply (c := grad F) (u := fun _ : P2 × V => v)
    hgrad_diff (differentiableAt_const (c := v))
  have h1' : fderiv ℝ (fun y : P2 × V => grad F y v) r =
      (fderiv ℝ (grad F) r).flip v := by
    simpa using h1
  have e1 : fderiv ℝ (fun y : P2 × V => grad F y v) r
        (ContinuousLinearMap.inr ℝ P2 V x) =
      fderiv ℝ (grad F) r (ContinuousLinearMap.inr ℝ P2 V x) v := by
    rw [h1']
    simp [ContinuousLinearMap.flip_apply]
  have e2 : (fun y : P2 × V => grad F y v) =
      fun y : P2 × V => fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v) := by
    funext y
    rfl
  have h2 := fderiv_clm_apply (c := fderiv ℝ (Φc F))
    (u := fun _ : P2 × V => ContinuousLinearMap.inr ℝ P2 V v)
    hc_diff (differentiableAt_const (c := ContinuousLinearMap.inr ℝ P2 V v))
  have h2' : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) r =
      (fderiv ℝ (fderiv ℝ (Φc F)) r).flip (ContinuousLinearMap.inr ℝ P2 V v) := by
    simpa using h2
  have e3 : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) r
        (ContinuousLinearMap.inr ℝ P2 V x) =
      fderiv ℝ (fderiv ℝ (Φc F)) r
        (ContinuousLinearMap.inr ℝ P2 V x)
        (ContinuousLinearMap.inr ℝ P2 V v) := by
    rw [h2']
    simp [ContinuousLinearMap.flip_apply]
  rw [← e1, e2, e3]




/-- The derivative of a slice equals the derivative in the stable direction
(vector-valued version). -/
lemma fderiv_slice_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : P2 × V → F} {r : P2 × V} (hΨ : DifferentiableAt ℝ Ψ r) (v : V) :
    fderiv ℝ (fun y : V => Ψ (r.1, y)) r.2 v =
      fderiv ℝ Ψ r (ContinuousLinearMap.inr ℝ P2 V v) := by
  have hline : HasFDerivAt (fun y : V => (r.1, y)) (ContinuousLinearMap.inr ℝ P2 V) r.2 :=
    hasFDerivAt_prodMk_right r.1 r.2
  have hcomp := hΨ.hasFDerivAt.comp r.2 hline
  simpa [Function.comp_def] using congrArg (fun L : V →L[ℝ] F => L v) hcomp.fderiv

/-- The partial Hessian in the stable variables equals the second derivative of
the stable gradient. -/
lemma partial_iteratedFDeriv_eq_fderiv_grad {F : (ℝ × ℝ) → ℝ → ℝ} {p : P2} {y : V}
    (hA : AnalyticAt ℝ (Φc F) (p, y)) (v : V) :
    iteratedFDeriv ℝ 2 (fun y' : V => Phi F p.1 p.2 y') y (fun _ : Fin 2 => v) =
      fderiv ℝ (grad F) (p, y) (ContinuousLinearMap.inr ℝ P2 V v) v := by
  let g : V → ℝ := fun y' => Phi F p.1 p.2 y'
  have hslice_cont : ContinuousAt (fun y' : V => (p, y')) y := by fun_prop
  have hAnear : ∀ᶠ y' in 𝓝 y, AnalyticAt ℝ (Φc F) (p, y') :=
    hslice_cont.eventually hA.eventually_analyticAt
  have hfg : (fderiv ℝ g) =ᶠ[𝓝 y]
      (fun y' : V => grad F (p, y')) := by
    filter_upwards [hAnear] with y' hy'
    have hslice_diff : DifferentiableAt ℝ (fun y'' : V => (p, y'')) y' := by fun_prop
    have hslice_deriv : fderiv ℝ (fun y'' : V => (p, y'')) y' =
        ContinuousLinearMap.inr ℝ P2 V :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := P2) (F := V) p y').fderiv
    have hcomp := hy'.differentiableAt.hasFDerivAt.comp y' hslice_diff.hasFDerivAt
    rw [hslice_deriv] at hcomp
    have hfd : fderiv ℝ g y' =
        (fderiv ℝ (Φc F) (p, y')).comp (ContinuousLinearMap.inr ℝ P2 V) := by
      simpa [g, Φc, Function.comp_def] using hcomp.fderiv
    exact hfd
  have hgrad_diff : DifferentiableAt ℝ (grad F) (p, y) := (grad_analyticAt hA).differentiableAt
  calc iteratedFDeriv ℝ 2 g y (fun _ : Fin 2 => v)
      = fderiv ℝ (fderiv ℝ g) y v v := by
        rw [iteratedFDeriv_two_apply]
    _ = fderiv ℝ (fun y' : V => grad F (p, y')) y v v := by
        rw [hfg.fderiv_eq]
    _ = fderiv ℝ (grad F) (p, y) (ContinuousLinearMap.inr ℝ P2 V v) v := by
        rw [fderiv_slice_gen (F := Dual) hgrad_diff v]


/-- Uniform positive definiteness of the partial Hessian in a neighborhood of
the origin, assuming positive definiteness at the origin. -/
theorem uniform_partial_hessian_pos
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w : Points 7, inStableBlock w → w ≠ 0 →
      0 < secondVar (F 0) bipyramid w) :
    ∃ c > 0, ∃ r > 0, ∀ p : P2, ‖p‖ < r → ∀ y : V, ‖y‖ < r → ∀ v : V,
      c * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun x : V => Phi F p.1 p.2 x) y (fun _ : Fin 2 => v) := by
  obtain ⟨c0, hc0, hbound0⟩ := stable_hessian_Phi_bound hF hpos
  have hA0 : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  have hQ0 : ∀ v : V, c0 * ‖v‖ ^ 2 ≤
      fderiv ℝ (grad F) 0 (ContinuousLinearMap.inr ℝ P2 V v) v := by
    intro v
    have h := partial_iteratedFDeriv_eq_fderiv_grad (F := F) (p := 0) (y := 0) hA0 v
    have h0 : fderiv ℝ (grad F) ((0 : P2), (0 : V))
        (ContinuousLinearMap.inr ℝ P2 V v) v =
        iteratedFDeriv ℝ 2 (fun y' : V => Phi F 0 0 y') 0 (fun _ : Fin 2 => v) := by
      simpa [Φc] using h.symm
    have h0' : fderiv ℝ (grad F) 0 (ContinuousLinearMap.inr ℝ P2 V v) v =
        iteratedFDeriv ℝ 2 (fun y' : V => Phi F 0 0 y') 0 (fun _ : Fin 2 => v) := by
      exact h0
    rw [h0']
    exact hbound0 v
  have hfdA : AnalyticAt ℝ (fderiv ℝ (grad F)) 0 := (grad_analyticAt hA0).fderiv
  obtain ⟨r1, hr1, hclose⟩ := Metric.continuousAt_iff.mp hfdA.continuousAt (c0 / 2) (by positivity)
  obtain ⟨r2, hr2, hAnear⟩ := Metric.eventually_nhds_iff.mp hA0.eventually_analyticAt
  refine ⟨c0 / 2, by positivity, min r1 r2, lt_min hr1 hr2, ?_⟩
  intro p hp y hy v
  have hρ_norm : ‖(p, y)‖ < min r1 r2 := by
    rw [Prod.norm_def]
    exact max_lt hp hy
  have hρ_r1 : dist (p, y) 0 < r1 := by
    rw [dist_zero_right]
    exact hρ_norm.trans_le (min_le_left _ _)
  have hρ_r2 : dist (p, y) 0 < r2 := by
    rw [dist_zero_right]
    exact hρ_norm.trans_le (min_le_right _ _)
  have hAρ : AnalyticAt ℝ (Φc F) (p, y) := hAnear hρ_r2
  have hpeq := partial_iteratedFDeriv_eq_fderiv_grad (F := F) (p := p) (y := y) hAρ v
  rw [hpeq]
  have hdiff : ‖fderiv ℝ (grad F) (p, y) - fderiv ℝ (grad F) 0‖ < c0 / 2 := by
    have := hclose hρ_r1
    simpa [dist_eq_norm] using this
  by_cases hv : v = 0
  · subst hv
    have hzero : iteratedFDeriv ℝ 2 (fun x : V => Phi F p.1 p.2 x) y
        (fun _ : Fin 2 => (0 : V)) = 0 := by
      have h := iteratedFDeriv_two_diag_smul (fun x : V => Phi F p.1 p.2 x) y (0 : ℝ) (0 : V)
      simpa using h
    simp [hzero]
  · let Aρ := fderiv ℝ (grad F) (p, y)
    let A0 := fderiv ℝ (grad F) 0
    have hsplit : Aρ (ContinuousLinearMap.inr ℝ P2 V v) v =
        A0 (ContinuousLinearMap.inr ℝ P2 V v) v +
          (Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v) v := by simp
    have hnorm_inr : ‖ContinuousLinearMap.inr ℝ P2 V v‖ = ‖v‖ := by
      simp [Prod.norm_def]
    have hnormdiff : ‖(Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v) v‖ ≤
        ‖Aρ - A0‖ * ‖v‖ ^ 2 := by
      have h1 : ‖(Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v)‖ ≤
          ‖Aρ - A0‖ * ‖ContinuousLinearMap.inr ℝ P2 V v‖ :=
        (Aρ - A0).le_opNorm _
      have h2 : ‖((Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v)) v‖ ≤
          ‖(Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v)‖ * ‖v‖ :=
        ((Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v)).le_opNorm v
      calc ‖((Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v)) v‖
          ≤ (‖Aρ - A0‖ * ‖ContinuousLinearMap.inr ℝ P2 V v‖) * ‖v‖ :=
            h2.trans (by gcongr)
        _ = ‖Aρ - A0‖ * ‖v‖ ^ 2 := by rw [hnorm_inr]; ring
    have hvpos : 0 < ‖v‖ ^ 2 := by
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
    have hstrict : ‖Aρ - A0‖ * ‖v‖ ^ 2 < (c0 / 2) * ‖v‖ ^ 2 :=
      mul_lt_mul_of_pos_right (by simpa [Aρ, A0] using hdiff) hvpos
    have hneg : -((c0 / 2) * ‖v‖ ^ 2) ≤
        (Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v) v := by
      have h1 : ‖(Aρ - A0) (ContinuousLinearMap.inr ℝ P2 V v) v‖ <
          (c0 / 2) * ‖v‖ ^ 2 := hnormdiff.trans_lt hstrict
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using h1.le)).1
    have hlow0 : c0 * ‖v‖ ^ 2 ≤ A0 (ContinuousLinearMap.inr ℝ P2 V v) v := by
      simpa [A0] using hQ0 v
    rw [hsplit]
    linarith


/-- The strict-minimum part of `reducedPent` for an analytic family of critical
points `x` in the stable coordinates, assuming the strict positivity hypothesis
of M612 at the origin. -/
theorem reducedPent_comparison_of_critical
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w : Points 7, inStableBlock w → w ≠ 0 →
      0 < secondVar (F 0) bipyramid w)
    {x : P2 → V} (hx0 : x 0 = 0) (hxcont : ContinuousAt x 0)
    (hcrit : ∀ᶠ p in 𝓝 (0 : P2),
      fderiv ℝ (fun y : V => Phi F p.1 p.2 y) (x p) = 0) :
    ∃ δ > 0, ∀ p : P2, ∀ w : Points 7, ‖p‖ < δ → inStableBlock w → ‖w‖ < δ →
      w ≠ U (x p) →
        Phi F p.1 p.2 (x p) < Energy (dot (F p.1)) (pentChart p.2 w) := by
  obtain ⟨c, hc, r0, hr0, hpos_ball⟩ := uniform_partial_hessian_pos hF hpos
  have hA0 : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  obtain ⟨ran, hran, hAn⟩ := Metric.eventually_nhds_iff.mp hA0.eventually_analyticAt
  obtain ⟨rcrit, hrcrit, hcrit_ball⟩ := Metric.eventually_nhds_iff.mp hcrit
  let R : ℝ := min (min r0 ran) rcrit
  have hR : 0 < R := lt_min (lt_min hr0 hran) hrcrit
  have hR_r0 : R ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hR_ran : R ≤ ran := (min_le_left _ _).trans (min_le_right _ _)
  have hR_rcrit : R ≤ rcrit := min_le_right _ _
  obtain ⟨rx, hrx, hxball⟩ := Metric.continuousAt_iff.mp hxcont (R / 8) (by positivity)
  have hC2 : ∀ p : P2, ‖p‖ < R → ContDiffOn ℝ 2
      (fun y : V => Phi F p.1 p.2 y) (Metric.ball 0 R) := by
    intro p hp y hy
    have hy_norm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hρ : ‖(p, y)‖ < ran := by
      rw [Prod.norm_def]
      exact max_lt (hp.trans_le hR_ran) (hy_norm.trans_le hR_ran)
    have hAnp : AnalyticAt ℝ (Φc F) (p, y) :=
      hAn (by simpa [dist_zero_right] using hρ)
    have hlin : AnalyticAt ℝ (fun y' : V => (p, y')) y := by
      simpa using (analyticAt_const (v := p)).prod analyticAt_id
    have hcomp := AnalyticAt.comp (g := Φc F) (f := fun y' : V => (p, y')) hAnp hlin
    have hslic : AnalyticAt ℝ (fun y' : V => Phi F p.1 p.2 y') y := by
      simpa [Φc, Function.comp_def] using hcomp
    exact hslic.contDiffAt.contDiffWithinAt
  have hposR : ∀ p : P2, ‖p‖ < R → ∀ y ∈ Metric.ball 0 R, ∀ v : V,
      c * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun y' : V => Phi F p.1 p.2 y') y (fun _ : Fin 2 => v) := by
    intro p hp y hy v
    have hy_norm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact hpos_ball p (hp.trans_le hR_r0) y (hy_norm.trans_le hR_r0) v
  have hcritR : ∀ p : P2, ‖p‖ < R →
      fderiv ℝ (fun y : V => Phi F p.1 p.2 y) (x p) = 0 := by
    intro p hp
    exact hcrit_ball (by rw [dist_zero_right]; exact hp.trans_le hR_rcrit)
  -- norm equivalence between the stable block and its coordinates
  let L : H →L[ℝ] V := coordEquiv.toContinuousLinearMap
  let C : ℝ := ‖L‖ + 1
  have hCpos : 0 < C := by positivity
  have hC1 : 1 ≤ C := by
    have hL : 0 ≤ ‖L‖ := norm_nonneg L
    dsimp [C]; linarith
  let δ : ℝ := min (min R rx) (R / (4 * C))
  have hδ : 0 < δ := by
    apply lt_min
    · exact lt_min hR hrx
    · positivity
  refine ⟨δ, hδ, ?_⟩
  intro p w hp hwstable hwnorm hne
  have hpR : ‖p‖ < R := by
    have : δ ≤ min R rx := min_le_left _ _ 
    exact lt_of_lt_of_le hp (this.trans (min_le_left _ _))
  have hpx : ‖x p‖ < R / 4 := by
    have hprx : ‖p‖ < rx :=
      lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _))
    have h := hxball (by rw [dist_zero_right]; exact hprx)
    have hx0' : x 0 = 0 := hx0
    rw [hx0', dist_zero_right] at h
    linarith
  let wh : H := ⟨w, hwstable⟩
  let y : V := coordEquiv wh
  have hyU : U y = w := by
    simpa [y, wh] using U_coordEquiv wh
  have hy_norm : ‖y‖ < R / 2 := by
    have h1 : ‖y‖ ≤ ‖L‖ * ‖w‖ := by
      simpa [y, wh, L] using norm_U_coordEquiv_le wh
    have h2 : ‖L‖ * ‖w‖ ≤ ‖L‖ * δ :=
      mul_le_mul_of_nonneg_left hwnorm.le (norm_nonneg L)
    have hδC : δ ≤ R / (4 * C) := (min_le_right _ _)
    have h3 : ‖L‖ * δ ≤ ‖L‖ * (R / (4 * C)) :=
      mul_le_mul_of_nonneg_left hδC (norm_nonneg L)
    have h4 : ‖L‖ * (R / (4 * C)) < R / 2 := by
      have hn : ‖L‖ < C := by dsimp [C]; linarith
      have hposR : 0 < R / (4 * C) := by positivity
      calc ‖L‖ * (R / (4 * C))
          < C * (R / (4 * C)) := by gcongr
        _ = R / 4 := by field_simp [ne_of_gt hCpos]
        _ < R / 2 := by linarith
    have h12 : ‖y‖ ≤ ‖L‖ * (R / (4 * C)) := h1.trans (h2.trans h3)
    linarith
  have hxballR : x p ∈ Metric.ball (0 : V) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hyballR : y ∈ Metric.ball (0 : V) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1,
      x p + t • (y - x p) ∈ Metric.ball (0 : V) R := by
    intro t ht
    have hrepr : x p + t • (y - x p) = (1 - t) • x p + t • y := by module
    rw [hrepr]
    exact convex_ball (0 : V) R hxballR hyballR
      (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  have hne_y : y ≠ x p := by
    intro hy
    apply hne
    rw [← hyU, hy]
  have hlow := taylor_lower_bound
    (Φ := fun y' : V => Phi F p.1 p.2 y')
    (U := Metric.ball (0 : V) R) (Metric.isOpen_ball)
    (hC2 p hpR) hc (hposR p hpR) hconv
  have hsum : x p + (y - x p) = y := by abel
  rw [hsum, hcritR p hpR] at hlow
  simp only [zero_apply] at hlow
  have hposdist : 0 < c / 2 * ‖y - x p‖ ^ 2 := by
    have hn : 0 < ‖y - x p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_y)
    positivity
  have hlt : Phi F p.1 p.2 (x p) < Phi F p.1 p.2 y := by linarith
  have hPhi : Phi F p.1 p.2 y = Energy (dot (F p.1)) (pentChart p.2 w) := by
    simp [Phi, chart, hyU]
  rw [hPhi] at hlt
  exact hlt


/-- The comparison half of `reducedPent` obtained from the local inverse of the
gradient map `Psi F`. -/
theorem reducedPent_comparison_of_localSolution
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w : Points 7, inStableBlock w → w ≠ 0 →
      0 < secondVar (F 0) bipyramid w) :
    ∃ g : P2 × Dual → P2 × V,
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ r in 𝓝 (0 : P2 × V), g (Psi F r) = r) ∧
      (∀ᶠ y in 𝓝 (0 : P2 × Dual), Psi F (g y) = y) ∧
      ∃ δ > 0, ∀ p : P2, ∀ w : Points 7, ‖p‖ < δ → inStableBlock w → ‖w‖ < δ →
        w ≠ U ((g (p, 0)).2) →
          Phi F p.1 p.2 ((g (p, 0)).2) < Energy (dot (F p.1)) (pentChart p.2 w) := by
  obtain ⟨g, hg_an, hg0, hleft, hright⟩ := exists_localSolution hF hpos
  refine ⟨g, hg_an, hg0, hleft, hright, ?_⟩
  let x : P2 → V := fun p => (g (p, 0)).2
  have hx0 : x 0 = 0 := by
    change (g (0 : P2 × Dual)).2 = 0
    rw [hg0]
    rfl
  have hg_cont : ContinuousAt g (0 : P2 × Dual) := hg_an.continuousAt
  have hslice_cont : ContinuousAt (fun p : P2 => (p, (0 : Dual))) (0 : P2) := by fun_prop
  have hg0' : g ((0 : P2), (0 : Dual)) = 0 := by
    change g (0 : P2 × Dual) = 0
    exact hg0
  have hg_cont' : ContinuousAt g ((0 : P2), (0 : Dual)) := by
    change ContinuousAt g (0 : P2 × Dual)
    exact hg_cont
  have hcomp_cont : ContinuousAt (fun p : P2 => g (p, (0 : Dual))) (0 : P2) :=
    ContinuousAt.comp (g := g) (f := fun p : P2 => (p, (0 : Dual))) hg_cont' hslice_cont
  have hxcont : ContinuousAt x 0 := continuous_snd.continuousAt.comp hcomp_cont
  have hcrit : ∀ᶠ p in 𝓝 (0 : P2),
      fderiv ℝ (fun y : V => Phi F p.1 p.2 y) (x p) = 0 := by
    have hA0 : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
    have hnearPsi : ∀ᶠ p in 𝓝 (0 : P2), Psi F (g (p, 0)) = (p, (0 : Dual)) :=
      hslice_cont.eventually hright
    have hnearAn : ∀ᶠ p in 𝓝 (0 : P2), AnalyticAt ℝ (Φc F) (g (p, 0)) := by
      have ht : Tendsto (fun p : P2 => g (p, (0 : Dual))) (𝓝 0)
          (𝓝 (0 : P2 × V)) := by
        have h := hcomp_cont.tendsto
        have h0 : g ((0 : P2), (0 : Dual)) = 0 := hg0'
        simpa [h0] using h
      exact ht.eventually hA0.eventually_analyticAt
    filter_upwards [hnearPsi, hnearAn] with p hp hA
    have hp1 : (g (p, 0)).1 = p := by
      have := congrArg Prod.fst hp
      simpa [Psi] using this
    have hgrad0 : grad F (g (p, 0)) = 0 := by
      have := congrArg Prod.snd hp
      simpa [Psi] using this
    have hdiff : DifferentiableAt ℝ (Φc F) (g (p, 0)) := hA.differentiableAt
    ext v
    have hslice := fderiv_slice_gen (F := ℝ) (Ψ := Φc F) (r := g (p, 0)) hdiff v
    have hslice' : fderiv ℝ (fun y : V => Phi F p.1 p.2 y) (x p) v =
        fderiv ℝ (Φc F) (g (p, 0)) (ContinuousLinearMap.inr ℝ P2 V v) := by
      have hfun : (fun y : V => Phi F p.1 p.2 y) =
          (fun y : V => Φc F ((g (p, 0)).1, y)) := by
        funext y
        rw [hp1]
        rfl
      have hxeq : x p = (g (p, 0)).2 := rfl
      rw [hfun, hxeq]
      exact hslice
    rw [hslice']
    have hgradv : grad F (g (p, 0)) v = 0 := by
      rw [hgrad0]
      rfl
    rw [grad_apply] at hgradv
    simpa using hgradv
  exact reducedPent_comparison_of_critical hF hpos hx0 hxcont hcrit

end Sphere.Work.M612.M1
