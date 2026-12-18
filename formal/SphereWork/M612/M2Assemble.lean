import SphereWork.M612.M2Reduced
import SphereWork.M612.M1FamilyComparison

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

/-- The reduced energy as a function of the joint parameter `(q,z)`. -/
def PsiRed {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (p : P2) : ℝ :=
  Φc F (p, xSol hF hpos p)

lemma PsiRed_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    AnalyticAt ℝ (PsiRed hF hpos) 0 := by
  have hΦ := Φc_analytic hF
  have hx := xSol_analytic hF hpos
  have hmap : AnalyticAt ℝ (fun p : P2 => (p, xSol hF hpos p)) 0 := by
    simpa using (analyticAt_id (𝕜 := ℝ) (E := P2)).prod hx
  have hx0 : xSol hF hpos 0 = 0 := xSol_zero hF hpos
  have hpt : (((0 : P2), xSol hF hpos 0)) = (0 : P2 × V) := by
    simp [hx0]
  have hΦ' : AnalyticAt ℝ (Φc F) (((0 : P2), xSol hF hpos 0)) := by
    rw [hpt]; exact hΦ
  have h := AnalyticAt.comp (g := Φc F) (f := fun p : P2 => (p, xSol hF hpos p)) hΦ' hmap
  change AnalyticAt ℝ (fun p : P2 => Φc F (p, xSol hF hpos p)) 0
  simpa [Function.comp_def] using h

lemma PsiRed_apply {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (p : P2) :
    PsiRed hF hpos p =
      Energy (dot (F p.1)) (pentChart p.2 (Wgen (F := F) hF hpos p.1 p.2)) := by
  simp [PsiRed, Φc, Phi, chart, Wgen]

lemma Phi_xSol_eq_energy_Wgen {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (q z : ℝ × ℝ) :
    Phi F q z (xSol hF hpos (q, z)) =
      Energy (dot (F q)) (pentChart z (Wgen (F := F) hF hpos q z)) := by
  simp [Phi, chart, Wgen]

lemma P_analytic_slice_eventually {P : P2 → ℝ} (hP : AnalyticAt ℝ P 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, AnalyticAt ℝ (fun s : ℝ × ℝ => P (q, s)) 0 := by
  have hEv : ∀ᶠ p : P2 in 𝓝 0, AnalyticAt ℝ P p := hP.eventually_analyticAt
  have hc : ContinuousAt (fun q : ℝ × ℝ => (q, (0 : ℝ × ℝ))) 0 :=
    ContinuousAt.prodMk continuousAt_id continuousAt_const
  filter_upwards [hc.eventually hEv] with q hq
  have hlin : AnalyticAt ℝ (fun s : ℝ × ℝ => (q, s)) 0 := by
    have hq0 : AnalyticAt ℝ (fun _ : ℝ × ℝ => q) 0 := analyticAt_const
    simpa using hq0.prod (analyticAt_id (𝕜 := ℝ) (E := ℝ × ℝ))
  have hcomp := AnalyticAt.comp (g := P) (f := fun s : ℝ × ℝ => (q, s)) hq hlin
  simpa [Function.comp_def] using hcomp

/-- Conditional assembly: given an analytic descent `P` of the reduced energy to
the two invariants, we get the eventual `reducedPent` and the radial derivative formula. -/
theorem m612_reduced_and_radial {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    {P : P2 → ℝ} (hP_an : AnalyticAt ℝ P 0)
    (hP_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      P (q, pentInvariant z) = PsiRed hF hpos (q, z)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      reducedPent (F q) (fun z : ℝ × ℝ => Wgen (F := F) hF hpos q z)
        (fun s : ℝ × ℝ => P (q, s)) ∧
      radialDer (fun s : ℝ × ℝ => P (q, s)) 1 = 10 * criticalD (F q) := by
  obtain ⟨δ₀, hδ₀, hcomp⟩ :=
    Sphere.Work.M612.M1.reducedPent_comparison_of_critical (F := F) hF hpos
      (x := xSol hF hpos) (xSol_zero hF hpos)
      (xSol_analytic hF hpos).continuousAt (xSol_slice_critical hF hpos)
  have hWan := Wgen_analytic_z_eventually hF hpos
  have hW0 := Wgen_z_zero_eventually hF hpos
  have hWsmall := Wgen_norm_little_eventually hF hpos
  have hpsi2 := radial_psi_second_eventually (F := F) hF hpos
  have hPslice := P_analytic_slice_eventually hP_an
  have hqsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖q‖ < δ₀ / 2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using by positivity : 0 < δ₀ / 2))
  filter_upwards [hWan, hW0, hWsmall, hpsi2, hPslice, hP_eq, hqsmall] with
    q hWanq hW0q hWsmallq hpsi2q hPsliceq hPeqq hqsmallq
  -- prepare positive radii for the two eventual statements in z
  obtain ⟨δ1, hδ1, hsmallz⟩ := Metric.eventually_nhds_iff.mp hWsmallq
  obtain ⟨δ2, hδ2, hPeqz⟩ := Metric.eventually_nhds_iff.mp hPeqq
  have hred : reducedPent (F q) (fun z : ℝ × ℝ => Wgen (F := F) hF hpos q z)
      (fun s : ℝ × ℝ => P (q, s)) := by
    refine ⟨hW0q, hWanq, hPsliceq, ?_⟩
    refine ⟨min (min δ1 δ2) (δ₀ / 2), by positivity, ?_⟩
    intro z hz
    have hzδ1 : ‖z‖ < δ1 := by
      have : min (min δ1 δ2) (δ₀ / 2) ≤ δ1 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      exact lt_of_lt_of_le hz this
    have hzδ2 : ‖z‖ < δ2 := by
      have : min (min δ1 δ2) (δ₀ / 2) ≤ δ2 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      exact lt_of_lt_of_le hz this
    have hzδ0 : ‖z‖ < δ₀ / 2 := by
      have : min (min δ1 δ2) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
      exact lt_of_lt_of_le hz this
    have hδpos : 0 < min (min δ1 δ2) (δ₀ / 2) := by positivity
    have hpnorm : ‖(q, z)‖ < δ₀ := by
      rw [Prod.norm_def]
      apply max_lt
      · simpa using (lt_trans hqsmallq (by linarith : δ₀ / 2 < δ₀))
      · have : ‖z‖ < δ₀ := by linarith
        simpa using this
    have hWnorm : ‖Wgen (F := F) hF hpos q z‖ < min (min δ1 δ2) (δ₀ / 2) := by
      have hb := hsmallz (by simpa [dist_zero_right] using hzδ1)
      have hznonneg : 0 ≤ ‖z‖ := norm_nonneg _
      have hzlt : ‖z‖ < min (min δ1 δ2) (δ₀ / 2) := hz
      linarith
    refine ⟨Wgen_mem_stable hF hpos q z, hWnorm, ?_, ?_⟩
    · -- equality
      have heq := hPeqz (by simpa [dist_zero_right] using hzδ2)
      rw [PsiRed_apply] at heq
      exact heq
    · -- strict comparison
      intro w hwstable hwnorm hne
      have hneU : w ≠ U (xSol hF hpos (q, z)) := by
        intro h
        apply hne
        simpa [Wgen] using h
      have hwnormδ0 : ‖w‖ < δ₀ := by
        have : min (min δ1 δ2) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
        have h1 : ‖w‖ < δ₀ / 2 := lt_of_lt_of_le hwnorm this
        linarith
      have hlt := hcomp (q, z) w hpnorm hwstable hwnormδ0 hneU
      have hlt' : Energy (dot (F q)) (pentChart z (Wgen (F := F) hF hpos q z)) <
          Energy (dot (F q)) (pentChart z w) := by
        simpa [Phi_xSol_eq_energy_Wgen hF hpos q z] using hlt
      have heq' : P (q, pentInvariant z) =
          Energy (dot (F q)) (pentChart z (Wgen (F := F) hF hpos q z)) := by
        have h := hPeqz (by simpa [dist_zero_right] using hzδ2)
        simpa [PsiRed_apply] using h
      change P (q, pentInvariant z) < Energy (dot (F q)) (pentChart z w)
      rw [heq']
      exact hlt'
  refine ⟨hred, ?_⟩
  -- radial derivative
  have hPq_an : AnalyticAt ℝ (fun s : ℝ × ℝ => P (q, s)) 0 := hPsliceq
  -- equality along z=(r,0)
  have hline : ∀ᶠ r : ℝ in 𝓝 0,
      P (q, pentInvariant (r, (0 : ℝ))) =
        PsiRed hF hpos (q, (r, (0 : ℝ))) := by
    have hcont : ContinuousAt (fun r : ℝ => (r, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact hcont.eventually hPeqq
  have hpent : ∀ r : ℝ, pentInvariant (r, (0 : ℝ)) = (r ^ 2, r ^ 10) := by
    intro r
    simp [pentInvariant, tenthHarmonic]
  have hleft : iteratedDeriv 2 (fun r : ℝ => P (q, pentInvariant (r, (0 : ℝ)))) 0 =
      iteratedDeriv 2 (fun r : ℝ => P (q, (r ^ 2, r ^ 10))) 0 := by
    congr 1
    funext r
    rw [hpent r]
  have hright : iteratedDeriv 2 (fun r : ℝ => PsiRed hF hpos (q, (r, (0 : ℝ)))) 0 =
      20 * criticalD (F q) := by
    have h := hpsi2q
    simpa [PsiRed_apply] using h
  have hline2 : (fun r : ℝ => P (q, pentInvariant (r, (0 : ℝ)))) =ᶠ[𝓝 0]
      fun r : ℝ => PsiRed hF hpos (q, (r, (0 : ℝ))) := hline
  have hEq_iter := hline2.iteratedDeriv 2
  have hEq_iter0 : iteratedDeriv 2 (fun r : ℝ => P (q, pentInvariant (r, (0 : ℝ)))) 0 =
      iteratedDeriv 2 (fun r : ℝ => PsiRed hF hpos (q, (r, (0 : ℝ)))) 0 :=
    mem_of_mem_nhds hEq_iter
  have hsecond_eq : iteratedDeriv 2 (fun r : ℝ => P (q, (r ^ 2, r ^ 10))) 0 =
      20 * criticalD (F q) := by
    rw [← hleft, hEq_iter0, hright]
  have hradial_second := radial_second_of_analytic (P := fun s : ℝ × ℝ => P (q, s)) hPq_an
  have hderiv : deriv (fun t : ℝ => P (q, (t, (0 : ℝ)))) 0 =
      10 * criticalD (F q) := by
    have h2 : 2 * deriv (fun t : ℝ => P (q, (t, (0 : ℝ)))) 0 =
        20 * criticalD (F q) := by
      rw [← hradial_second]
      exact hsecond_eq
    linarith
  have hrad : radialDer (fun s : ℝ × ℝ => P (q, s)) 1 = 10 * criticalD (F q) := by
    rw [radialDer]
    simpa [iteratedDeriv_one] using hderiv
  exact hrad

end Sphere.Work.M612.M2
