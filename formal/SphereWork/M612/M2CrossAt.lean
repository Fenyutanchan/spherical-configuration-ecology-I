import SphereWork.M612.M2Cross
import SphereWork.M612.M1FamilyComparison

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

/-- Second derivative along an arbitrary translated line. -/
lemma iteratedDeriv_two_line_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {x v : E} (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun t : ℝ => g (x + t • v)) 0 =
      iteratedFDeriv ℝ 2 g x (fun _ : Fin 2 => v) := by
  let line : ℝ → E := fun t => x + t • v
  have hlineC : ContDiffAt ℝ 2 line 0 := by fun_prop
  have hg0 : ContDiffAt ℝ 2 g (line 0) := by simpa [line] using hg
  have h := iteratedDeriv_vcomp_two (g := g) (f := line) (x := 0) hg0 hlineC
  have hderiv : deriv line 0 = v := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa [line] using h1.deriv
  have hsecond : iteratedDeriv 2 line 0 = 0 := by
    have h2 : iteratedDeriv 2 line = deriv (deriv line) := by simp [iteratedDeriv_succ]
    rw [h2]
    have hd : deriv line = fun _ => v := by
      funext t
      have h1 := ((hasDerivAt_id t).smul_const v).const_add x
      simpa [line] using h1.deriv
    rw [hd]
    simp
  rw [hderiv, hsecond] at h
  simpa [line, Function.comp_def] using h

lemma iteratedFDeriv_two_self_eq_at {F : (ℝ × ℝ) → ℝ → ℝ} (x0 u : P2 × V) :
    iteratedFDeriv ℝ 2 (Φc F) x0 (fun _ : Fin 2 => u) =
      fderiv ℝ (fderiv ℝ (Φc F)) x0 u u := by
  simpa using iteratedFDeriv_two_apply (f := Φc F) (z := x0)
    (m := fun _ : Fin 2 => u)

lemma iteratedFDeriv_two_cons_eq_at {F : (ℝ × ℝ) → ℝ → ℝ} (x0 u v : P2 × V) :
    iteratedFDeriv ℝ 2 (Φc F) x0 (fun k : Fin 2 => if k = 0 then u else v) =
      fderiv ℝ (fderiv ℝ (Φc F)) x0 u v := by
  simpa using iteratedFDeriv_two_apply (f := Φc F) (z := x0)
    (m := fun k : Fin 2 => if k = 0 then u else v)

/-- Parametric version of the vanishing mixed Hessian at `(q,0,0)`. -/
lemma mixed_second_zero_at {F : (ℝ × ℝ) → ℝ → ℝ}
    (q : ℝ × ℝ) (hq : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ (F q) t)
    (hAn : AnalyticAt ℝ (Φc F) (((q, (0 : ℝ × ℝ))), (0 : V)))
    (z : ℝ × ℝ) (v : V) :
    fderiv ℝ (fderiv ℝ (Φc F)) (((q, (0 : ℝ × ℝ))), (0 : V))
      (ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z))
      (ContinuousLinearMap.inr ℝ P2 V v) = 0 := by
  let base : P2 × V := (((q, (0 : ℝ × ℝ))), (0 : V))
  let a : P2 × V := ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z)
  let b : P2 × V := ContinuousLinearMap.inr ℝ P2 V v
  let L : (P2 × V) →L[ℝ] ((P2 × V) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (Φc F)) base
  have hAnC2 : ContDiffAt ℝ 2 (Φc F) base := hAn.contDiffAt
  have hAnCω : ContDiffAt ℝ ω (Φc F) base := hAn.contDiffAt
  have hsymm : L b a = L a b := by
    have hs := hAnCω.isSymmSndFDerivAt_of_omega.iteratedFDeriv_cons (x := base)
      (v := a) (w := b)
    have h1 := iteratedFDeriv_two_cons_eq_at (F := F) base a b
    have h2 := iteratedFDeriv_two_cons_eq_at (F := F) base b a
    have hcons : (![a, b] : Fin 2 → P2 × V) = fun k => if k = 0 then a else b := by
      funext k; fin_cases k <;> rfl
    have hcons' : (![b, a] : Fin 2 → P2 × V) = fun k => if k = 0 then b else a := by
      funext k; fin_cases k <;> rfl
    rw [hcons, hcons'] at hs
    rw [h1, h2] at hs
    exact hs.symm
  have hdiag : L (a + b) (a + b) = L a a + L a b + L b a + L b b := by
    simp only [map_add, add_apply]
    ring
  have hdiffq : ∀ i j : Fin 7, i < j →
      ContDiffAt ℝ 2 (F q) ⟪bipyramid i, bipyramid j⟫ := by
    intro i j hij
    exact (hq _ ⟨i, j, hij, rfl⟩).contDiffAt
  have hline_a : (fun t : ℝ => Φc F (base + t • a)) =
      fun t : ℝ => Energy (dot (F q)) (pentChart 0 (t • criticalMode z)) := by
    funext t
    have ht : base + t • a = (((q, t • z)), (0 : V)) := by
      ext <;> simp [base, a, ContinuousLinearMap.inl_apply]
    rw [ht]
    dsimp [Φc, Phi, chart]
    rw [pentChart_zero_of, criticalMode_smul]
    simp
  have hline_b : (fun t : ℝ => Φc F (base + t • b)) =
      fun t : ℝ => Energy (dot (F q)) (pentChart 0 (t • U v)) := by
    funext t
    have ht : base + t • b = (((q, (0 : ℝ × ℝ))), (t • v)) := by
      ext <;> simp [base, b, ContinuousLinearMap.inr_apply]
    rw [ht]
    dsimp [Φc, Phi, chart]
    simp [U.map_smul]
  have hline_ab : (fun t : ℝ => Φc F (base + t • (a + b))) =
      fun t : ℝ => Energy (dot (F q)) (pentChart 0 (t • (criticalMode z + U v))) := by
    funext t
    have ht : base + t • (a + b) = (((q, t • z)), (t • v)) := by
      ext <;> simp [base, a, b, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [ht]
    dsimp [Φc, Phi, chart]
    have hchart : pentChart (t • z) (U (t • v)) =
        pentChart 0 (t • (criticalMode z + U v)) := by
      rw [pentChart_zero_of, criticalMode_smul (c := t) z, U.map_smul t v, ← smul_add]
    rw [hchart]
  have hdiag_deriv (u : P2 × V) :
      iteratedFDeriv ℝ 2 (Φc F) base (fun _ : Fin 2 => u) =
        iteratedDeriv 2 (fun t : ℝ => Φc F (base + t • u)) 0 := by
    rw [iteratedDeriv_two_line_at hAnC2]
  have hLaa : L a a = 4 * secondVar (F q) bipyramid (criticalMode z) := by
    rw [← iteratedFDeriv_two_self_eq_at (F := F) base a]
    rw [hdiag_deriv a]
    rw [hline_a]
    apply iteratedDeriv_two_chart_energy (F q) (criticalMode z) hdiffq
  have hLbb : L b b = 4 * secondVar (F q) bipyramid (U v) := by
    rw [← iteratedFDeriv_two_self_eq_at (F := F) base b]
    rw [hdiag_deriv b]
    rw [hline_b]
    apply iteratedDeriv_two_chart_energy (F q) (U v) hdiffq
  have hLaabb : L (a + b) (a + b) =
      4 * secondVar (F q) bipyramid (criticalMode z + U v) := by
    rw [← iteratedFDeriv_two_self_eq_at (F := F) base (a + b)]
    rw [hdiag_deriv (a + b)]
    rw [hline_ab]
    apply iteratedDeriv_two_chart_energy (F q) (criticalMode z + U v) hdiffq
  have hsplit := split_all (F q) z (U v) (U_mem_stable v)
  have hzeroStable : inStableBlock (0 : Points 7) := by
    refine ⟨⟨fun i => by simp [Tangent], fun v hv => by simp⟩, fun z' => by simp⟩
  have hsplit0 := split_all (F q) z 0 hzeroStable
  have hsv0 : secondVar (F q) bipyramid (0 : Points 7) = 0 := by
    simpa [bip_eq] using sv_zero (F q)
  rw [hsv0, add_zero] at hsplit0
  have hEq : L (a + b) (a + b) = L a a + L b b := by
    rw [hLaabb, hLaa, hLbb, hsplit, hsplit0]
    ring
  have h2 : 2 * L a b = 0 := by
    rw [hsymm] at hdiag
    linarith
  linarith

lemma fderiv_grad_apply_general_at {F : (ℝ × ℝ) → ℝ → ℝ} {r : P2 × V}
    (hA : AnalyticAt ℝ (Φc F) r) (u : P2 × V) (v : V) :
    fderiv ℝ (grad F) r u v =
      fderiv ℝ (fderiv ℝ (Φc F)) r u (ContinuousLinearMap.inr ℝ P2 V v) := by
  have hgrad_diff : DifferentiableAt ℝ (grad F) r :=
    (Sphere.Work.M612.M1.grad_analyticAt hA).differentiableAt
  have hc_diff : DifferentiableAt ℝ (fderiv ℝ (Φc F)) r := hA.fderiv.differentiableAt
  have h1 := fderiv_clm_apply (c := grad F) (u := fun _ : P2 × V => v)
    hgrad_diff (differentiableAt_const (c := v))
  have h1' : fderiv ℝ (fun y : P2 × V => grad F y v) r =
      (fderiv ℝ (grad F) r).flip v := by
    simpa using h1
  have e1 : fderiv ℝ (fun y : P2 × V => grad F y v) r u =
      fderiv ℝ (grad F) r u v := by
    rw [h1']; simp [ContinuousLinearMap.flip_apply]
  have e2 : (fun y : P2 × V => grad F y v) =
      fun y : P2 × V => fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v) := by
    funext y; rfl
  have h2 := fderiv_clm_apply (c := fderiv ℝ (Φc F))
    (u := fun _ : P2 × V => ContinuousLinearMap.inr ℝ P2 V v)
    hc_diff (differentiableAt_const (c := ContinuousLinearMap.inr ℝ P2 V v))
  have h2' : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) r =
      (fderiv ℝ (fderiv ℝ (Φc F)) r).flip (ContinuousLinearMap.inr ℝ P2 V v) := by
    simpa using h2
  have e3 : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) r u =
      fderiv ℝ (fderiv ℝ (Φc F)) r u (ContinuousLinearMap.inr ℝ P2 V v) := by
    rw [h2']; simp [ContinuousLinearMap.flip_apply]
  rw [← e1, e2, e3]

lemma xSol_z_zero_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, xSol hF hpos ((q, (0 : ℝ × ℝ))) = 0 := by
  filter_upwards [Wgen_z_zero_eventually hF hpos] with q hq
  have hU : U (xSol hF hpos (q, (0 : ℝ × ℝ))) = 0 := by
    simpa [Wgen] using hq
  exact U_injective (by rw [hU, map_zero])

/-- Parametrically, the stable solution has zero derivative in the critical `z` directions
at `z = 0`, uniformly for parameters `q` near `0`. -/
lemma xSol_fderiv_apply_z_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ z : ℝ × ℝ,
      fderiv ℝ (xSol hF hpos) ((q, (0 : ℝ × ℝ))) ((0 : ℝ × ℝ), z) = 0 := by
  obtain ⟨c, hc, r0, hr0, hhess⟩ :=
    Sphere.Work.M612.M1.uniform_partial_hessian_pos hF hpos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (xSol_critical hF hpos)
  have hEvAnΦ : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (Φc F) (((q, (0 : ℝ × ℝ))), (0 : V)) := by
    have h := (Φc_analytic hF).eventually_analyticAt
    have hc : ContinuousAt (fun q : ℝ × ℝ => (((q, (0 : ℝ × ℝ))), (0 : V))) 0 := by
      apply ContinuousAt.prodMk
      · exact ContinuousAt.prodMk continuousAt_id continuousAt_const
      · exact continuousAt_const
    simpa using hc.eventually h
  have hEvFq := eventually_analyticAt_F hF
  have hEvXAna : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (xSol hF hpos) ((q, (0 : ℝ × ℝ))) := by
    have h := (xSol_analytic hF hpos).eventually_analyticAt
    have hc : ContinuousAt (fun q : ℝ × ℝ => ((q, (0 : ℝ × ℝ)))) 0 := by
      exact ContinuousAt.prodMk continuousAt_id continuousAt_const
    simpa using hc.eventually h
  have hEvX0 := xSol_z_zero_eventually hF hpos
  filter_upwards [hEvAnΦ, hEvFq, hEvXAna, hEvX0,
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (show (0:ℝ) < min (r0/2) (ε/2) by positivity)))] with
    q hAn0 hqF hxAna hx0q hqnorm
  intro z
  let p0 : P2 := (q, (0 : ℝ × ℝ))
  let dir : P2 := ((0 : ℝ × ℝ), z)
  let base : P2 × V := (p0, (0 : V))
  have hp0norm : ‖p0‖ < r0 := by
    have h1 : ‖p0‖ = ‖q‖ := by simp [p0, Prod.norm_def]
    have h2 : ‖q‖ < r0 / 2 := lt_of_lt_of_le hqnorm (min_le_left _ _)
    rw [h1]; linarith
  have hp0dist : dist p0 0 < ε / 2 := by
    rw [dist_zero_right]
    have h2 : ‖q‖ < ε / 2 := lt_of_lt_of_le hqnorm (min_le_right _ _)
    simpa [p0, Prod.norm_def] using h2
  have hcrit_local : (fun p : P2 => grad F (p, xSol hF hpos p)) =ᶠ[𝓝 p0]
      (fun _ => (0 : Dual)) := by
    filter_upwards [Metric.ball_mem_nhds p0 (by positivity : 0 < ε / 2)] with p hp
    have hdist : dist p 0 < ε := by
      have h1 : dist p p0 < ε / 2 := by
        simpa [Metric.mem_ball] using hp
      calc dist p 0 ≤ dist p p0 + dist p0 0 := dist_triangle p p0 0
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    exact hball hdist
  have hfd_zero : fderiv ℝ (fun p : P2 => grad F (p, xSol hF hpos p)) p0 = 0 := by
    rw [hcrit_local.fderiv_eq]
    simp
  let φ : P2 → P2 × V := fun p => (p, xSol hF hpos p)
  have hxDiff : DifferentiableAt ℝ (xSol hF hpos) p0 := hxAna.differentiableAt
  have hφ_diff : DifferentiableAt ℝ φ p0 := by
    simpa [φ] using (differentiableAt_id (x := p0)).prodMk hxDiff
  have hφp0 : φ p0 = base := by simp [φ, base, p0, hx0q]
  have hgrad_diff : DifferentiableAt ℝ (grad F) (φ p0) := by
    rw [hφp0]
    exact (Sphere.Work.M612.M1.grad_analyticAt hAn0).differentiableAt
  have hchain := fderiv_comp (g := grad F) (f := φ) (x := p0) hgrad_diff hφ_diff
  rw [hφp0] at hchain
  have hcomp_eq : (fun p : P2 => grad F (p, xSol hF hpos p)) = grad F ∘ φ := rfl
  rw [hcomp_eq, hchain] at hfd_zero
  have hp_eval : fderiv ℝ (grad F) base (fderiv ℝ φ p0 dir) = 0 := by
    have := congrArg (fun L : P2 →L[ℝ] Dual => L dir) hfd_zero
    simpa using this
  have hφderiv : fderiv ℝ φ p0 dir = (dir, fderiv ℝ (xSol hF hpos) p0 dir) := by
    have h := (differentiableAt_id (x := p0)).fderiv_prodMk hxDiff
    have := congrArg (fun L : P2 →L[ℝ] (P2 × V) => L dir) h
    simpa [φ, fderiv_id, ContinuousLinearMap.prod_apply] using this
  rw [hφderiv] at hp_eval
  have hdecomp : (dir, fderiv ℝ (xSol hF hpos) p0 dir) =
      ContinuousLinearMap.inl ℝ P2 V dir +
        ContinuousLinearMap.inr ℝ P2 V (fderiv ℝ (xSol hF hpos) p0 dir) := by
    ext <;> simp
  rw [hdecomp, map_add] at hp_eval
  have hA : fderiv ℝ (grad F) base (ContinuousLinearMap.inl ℝ P2 V dir) = 0 := by
    ext v
    change fderiv ℝ (grad F) base
        (ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z)) v = 0
    rw [fderiv_grad_apply_general_at hAn0]
    exact mixed_second_zero_at (F := F) q hqF hAn0 z v
  rw [hA, zero_add] at hp_eval
  let dx : V := fderiv ℝ (xSol hF hpos) p0 dir
  have hdx_eval : fderiv ℝ (grad F) base (ContinuousLinearMap.inr ℝ P2 V dx) dx = 0 := by
    change fderiv ℝ (grad F) base (ContinuousLinearMap.inr ℝ P2 V dx) dx = 0
    simpa using congrArg (fun L : Dual => L dx) hp_eval
  have hpeq := Sphere.Work.M612.M1.partial_iteratedFDeriv_eq_fderiv_grad
    (F := F) (p := p0) (y := (0 : V)) hAn0 dx
  -- hpeq : iteratedFDeriv 2 slice 0 (fun _=>dx) = fderiv grad base (inr dx) dx
  have hlow : c * ‖dx‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 (fun y : V => Phi F p0.1 p0.2 y) 0 (fun _ : Fin 2 => dx) := by
    apply hhess p0 hp0norm (0 : V)
    simpa using hr0
  rw [hpeq, hdx_eval] at hlow
  have hdx : dx = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖dx‖ ^ 2 := by
      have : 0 < ‖dx‖ := norm_pos_iff.mpr hne
      positivity
    nlinarith [hc, hposnorm, hlow]
  exact hdx

end Sphere.Work.M612.M2
