import SphereWork.M529.ContactV.CurveV
import SphereWork.M529.Contact.VertexSupport

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

lemma softExp_hasDerivAt {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  have h0 := (((hasDerivAt_id t).const_mul s).exp.sub_const 1).div_const s
  refine h0.congr_deriv ?_
  simp only [id, mul_one]
  field_simp [hs]

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_energy_curve_of_hasDerivAt {s : ℝ} (hs : 0 < s)
    {γ : ℝ → Points 7} {v : Points 7}
    (hγ : ∀ i, HasDerivAt (fun t : ℝ => γ t i) (v i) 0) :
    HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (γ t))
      (firstVar (softExp s) (γ 0) v) 0 := by
  unfold Energy dot firstVar
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j hj
  have hinner : HasDerivAt (fun t : ℝ => ⟪γ t i, γ t j⟫) (edgeD (γ 0) v i j) 0 := by
    have := (hγ i).inner ℝ (hγ j)
    simpa [edgeD, add_comm] using this
  have hcomp := (softExp_hasDerivAt hs.ne' ⟪γ 0 i, γ 0 j⟫).comp 0 hinner
  simpa [Function.comp_def, deriv_softExp_eq hs.ne'] using hcomp

set_option maxHeartbeats 1000000 in
lemma vCurve_component_hasDerivAt (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : codeM + δ < 1 / 4)
    (hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (vertexGaps δ i) ∧
      sectorDepth (codeM + δ) (vertexGaps δ i) < 0.689)
    (dir : Vec 3) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir) i)
      (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir)) i) 0 := by
  have hdiff := vCurve_components_differentiableAt δ hδ hδsmall hdep dir
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir) i) 0 :=
    (differentiableAt_pi.mp hdiff) i
  simpa [cvel] using hcomp.hasDerivAt

set_option maxHeartbeats 1000000 in
lemma vCurve_inner_hasDerivAt (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : codeM + δ < 1 / 4)
    (hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (vertexGaps δ i) ∧
      sectorDepth (codeM + δ) (vertexGaps δ i) < 0.689)
    (dir : Vec 3) (i j : Fin 7) :
    HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • dir) i,
        gapPoints (codeM + δ) (vertexGaps δ + t • dir) j⟫)
      (edgeD (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir))) i j) 0 := by
  have hi := vCurve_component_hasDerivAt δ hδ hδsmall hdep dir i
  have hj := vCurve_component_hasDerivAt δ hδ hδsmall hdep dir j
  have := hi.inner ℝ hj
  simpa [edgeD, add_comm, vCurvePlus, vCurveMinus] using this

set_option maxHeartbeats 1000000 in
lemma vCurve_cvel_tangent (δ : ℝ) (hδ : 0 < δ)
    (hM0 : 0 < codeM + δ) (hM1 : codeM + δ < 1 / 4)
    (hδsmall : codeM + δ < 1 / 4)
    (hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (vertexGaps δ i) ∧
      sectorDepth (codeM + δ) (vertexGaps δ i) < 0.689)
    (dir : Vec 3) :
    Tangent (gapPoints (codeM + δ) (vertexGaps δ))
      (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir))) := by
  intro i
  have hconst : (fun t : ℝ =>
      ⟪gapPoints (codeM + δ) (vertexGaps δ + t • dir) i,
        gapPoints (codeM + δ) (vertexGaps δ + t • dir) i⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards with t
    rw [real_inner_self_eq_norm_sq, gapPoints_unit hM0 hM1 i]
    norm_num
  have hc0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have hc := hc0.congr_of_eventuallyEq hconst
  have hder := (vCurve_inner_hasDerivAt δ hδ hδsmall hdep dir i i).unique hc
  simp only [edgeD] at hder
  rw [real_inner_comm (gapPoints (codeM + δ) (vertexGaps δ) i)
    (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir)) i)] at hder
  have h2 : (2 : ℝ) * ⟪gapPoints (codeM + δ) (vertexGaps δ) i,
      cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir)) i⟫ = 0 := by
    rw [two_mul]
    exact hder
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

set_option maxHeartbeats 1000000 in
lemma deriv_ge_of_eventually_ge {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ g t - g 0) : c ≤ d := by
  have hs := hg.tendsto_slope_zero_right
  apply ge_of_tendsto hs
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  rw [zero_add, smul_eq_mul]
  have hdiv : c ≤ (g t - g 0) / t := by
    rw [le_div_iff₀ htpos]
    exact ht
  simpa [div_eq_inv_mul, mul_comm] using hdiv

lemma deriv_le_of_eventually_le {g : ℝ → ℝ} {d c : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t - g 0 ≤ c * t) : d ≤ c := by
  have hs := hg.tendsto_slope_zero_right
  apply le_of_tendsto hs
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  rw [zero_add, smul_eq_mul]
  have hdiv : (g t - g 0) / t ≤ c := by
    rw [div_le_iff₀ htpos]
    exact ht
  simpa [div_eq_inv_mul, mul_comm] using hdiv

lemma facetEnergy_eq_gap_local (s : ℝ) (p : Facet) :
    facetEnergy s p = Energy (dot (softExp s))
      (gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2)) := by
  rw [facetEnergy, liftBase_apply, facetLift_apply]
  exact (gapEnergy_reduced (softExp s) (codeM + p.1)
    (facetPoint p.2.1 p.2.2) (facetPoint_sum _ _)).symm

set_option maxHeartbeats 1000000 in
lemma vCurvePlus_energy_eq_facet (s : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      Energy (dot (softExp s)) (vCurvePlus δ t) =
        facetEnergy s (rootParam δ + t • plusDir) := by
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hsym] with δ hδ
  intro t
  have hroot : rootParam δ = (δ, vertexWidth δ, vertexWidth δ) := hδ
  let w := vertexWidth δ
  have hpt : rootParam δ + t • plusDir = (δ, (w + t, w + t)) := by
    rw [hroot]
    apply Prod.ext
    · simp [plusDir]
    · apply Prod.ext <;> simp [plusDir, w] <;> ring
  rw [hpt, facetEnergy_eq_gap_local]
  have harg : vCurvePlus δ t = gapPoints (codeM + δ) (facetPoint (w + t) (w + t)) := by
    unfold vCurvePlus
    congr 1
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_plus_line]
  rw [harg]

set_option maxHeartbeats 1000000 in
lemma vCurveMinus_energy_eq_facet (s : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      Energy (dot (softExp s)) (vCurveMinus δ t) =
        facetEnergy s (rootParam δ + t • minusDir) := by
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hsym] with δ hδ
  intro t
  have hroot : rootParam δ = (δ, vertexWidth δ, vertexWidth δ) := hδ
  let w := vertexWidth δ
  have hpt : rootParam δ + t • minusDir = (δ, (w + t, w - t)) := by
    rw [hroot]
    apply Prod.ext
    · simp [minusDir]
    · apply Prod.ext <;> simp [minusDir, w] <;> ring
  rw [hpt, facetEnergy_eq_gap_local]
  have harg : vCurveMinus δ t = gapPoints (codeM + δ) (facetPoint (w + t) (w - t)) := by
    unfold vCurveMinus
    congr 1
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_minus_line]
  rw [harg]

lemma fderiv_facet_plus (s : ℝ) (p : Facet) :
    fderiv ℝ (facetEnergy s) p plusDir = gapDX s p + gapDY s p := by
  have h : plusDir = dirX + dirY := by
    apply Prod.ext
    · simp [plusDir, dirX, dirY]
    · apply Prod.ext <;> simp [plusDir, dirX, dirY]
  rw [h, map_add]
  rfl

lemma fderiv_facet_minus (s : ℝ) (p : Facet) :
    fderiv ℝ (facetEnergy s) p minusDir = gapDX s p - gapDY s p := by
  have h : minusDir = dirX - dirY := by
    apply Prod.ext
    · simp [minusDir, dirX, dirY]
    · apply Prod.ext <;> simp [minusDir, dirX, dirY]
  rw [h, map_sub]
  rfl


set_option maxHeartbeats 1600000 in
lemma vCurvePlus_firstVar_eq_eventually {s : ℝ} (hs : 0 < s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ)) =
        gapDX s (rootParam δ) + gapDY s (rootParam δ) := by
  have hfac : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (facetEnergy s) (rootParam δ) := by
    have hroot0 : Tendsto rootParam (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      rootParam_lim.mono_left nhdsWithin_le_nhds
    exact hroot0.eventually (facetEnergy_analytic_zero s).eventually_analyticAt
      |>.mono fun δ h => h.differentiableAt
  have hdep := Filter.eventually_all.mpr (fun i : Fin 3 =>
    Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i (w := vertexWidth) vertexWidth_lim)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    change δ < 1 / 4 - codeM at hδ
    linarith
  filter_upwards [vCurvePlus_energy_eq_facet s, hfac, hdep, hsmall, self_mem_nhdsWithin]
    with δ hE hfd hdepδ hsmallδ hδmem
  have hδ : 0 < δ := hδmem
  have hcompDeriv : ∀ i : Fin 7,
      HasDerivAt (fun t : ℝ => vCurvePlus δ t i) (cvel (vCurvePlus δ) i) 0 := by
    intro i
    change HasDerivAt
      (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) i)
      (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)) i) 0
    exact vCurve_component_hasDerivAt δ hδ hsmallδ hdepδ gapDirPlus i
  have hderE := hasDerivAt_energy_curve_of_hasDerivAt hs hcompDeriv
  have hXeq : vCurvePlus δ 0 = vertexZ δ := by
    unfold vCurvePlus
    rw [zero_smul, add_zero]
    exact (vertexZ_eq_gapPoints δ).symm
  have hderE' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus δ t))
      (firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ))) 0 := by
    simpa [hXeq] using hderE
  have hderF : HasDerivAt (fun t : ℝ => facetEnergy s (rootParam δ + t • plusDir))
      (fderiv ℝ (facetEnergy s) (rootParam δ) plusDir) 0 :=
    facet_affine_line_deriv hfd plusDir
  have hderF' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus δ t))
      (fderiv ℝ (facetEnergy s) (rootParam δ) plusDir) 0 :=
    hderF.congr_of_eventuallyEq (Eventually.of_forall fun t => hE t)
  have huniq := hderE'.unique hderF'
  rw [fderiv_facet_plus] at huniq
  exact huniq

set_option maxHeartbeats 1600000 in
lemma vCurveMinus_firstVar_eq_eventually {s : ℝ} (hs : 0 < s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ)) =
        gapDX s (rootParam δ) - gapDY s (rootParam δ) := by
  have hfac : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (facetEnergy s) (rootParam δ) := by
    have hroot0 : Tendsto rootParam (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      rootParam_lim.mono_left nhdsWithin_le_nhds
    exact hroot0.eventually (facetEnergy_analytic_zero s).eventually_analyticAt
      |>.mono fun δ h => h.differentiableAt
  have hdep := Filter.eventually_all.mpr (fun i : Fin 3 =>
    Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i (w := vertexWidth) vertexWidth_lim)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    change δ < 1 / 4 - codeM at hδ
    linarith
  filter_upwards [vCurveMinus_energy_eq_facet s, hfac, hdep, hsmall, self_mem_nhdsWithin]
    with δ hE hfd hdepδ hsmallδ hδmem
  have hδ : 0 < δ := hδmem
  have hcompDeriv : ∀ i : Fin 7,
      HasDerivAt (fun t : ℝ => vCurveMinus δ t i) (cvel (vCurveMinus δ) i) 0 := by
    intro i
    change HasDerivAt
      (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) i)
      (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)) i) 0
    exact vCurve_component_hasDerivAt δ hδ hsmallδ hdepδ gapDirMinus i
  have hderE := hasDerivAt_energy_curve_of_hasDerivAt hs hcompDeriv
  have hXeq : vCurveMinus δ 0 = vertexZ δ := by
    unfold vCurveMinus
    rw [zero_smul, add_zero]
    exact (vertexZ_eq_gapPoints δ).symm
  have hderE' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurveMinus δ t))
      (firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ))) 0 := by
    simpa [hXeq] using hderE
  have hderF : HasDerivAt (fun t : ℝ => facetEnergy s (rootParam δ + t • minusDir))
      (fderiv ℝ (facetEnergy s) (rootParam δ) minusDir) 0 :=
    facet_affine_line_deriv hfd minusDir
  have hderF' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurveMinus δ t))
      (fderiv ℝ (facetEnergy s) (rootParam δ) minusDir) 0 :=
    hderF.congr_of_eventuallyEq (Eventually.of_forall fun t => hE t)
  have huniq := hderE'.unique hderF'
  rw [fderiv_facet_minus] at huniq
  exact huniq

set_option maxHeartbeats 1600000 in
lemma vCurvePlus_firstVar_neg (hM523 : M523) {s : ℝ} (hs : 0 < s) (hslt : s < sevenThreshold) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ)) < 0 := by
  have hA : sevenCoef 2 s codeM < 0 := sevenCoef2_neg_of_lt hM523 hs hslt
  obtain ⟨a, η, ha, hη, hcone⟩ := gradient_cone_near_mirror hA
  have hclose : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖δ⁻¹ • rootParam δ - mirrorUnit‖ < η := by
    have h := rootParam_scaled_tendsto.eventually (Metric.ball_mem_nhds mirrorUnit hη)
    filter_upwards [h] with δ hδ
    simpa [Metric.mem_ball, dist_eq_norm] using hδ
  filter_upwards [vCurvePlus_firstVar_eq_eventually hs, hcone, hclose,
    self_mem_nhdsWithin] with δ heq hc hcl hδmem
  have hδpos : 0 < δ := hδmem
  obtain ⟨-, hx, hx2, hy, hy2⟩ := hc (rootParam δ) hcl
  rw [heq]
  nlinarith

set_option maxHeartbeats 1000000 in
lemma gapDX_eq_gapDY_rootParam_eventually (s : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), gapDX s (rootParam δ) = gapDY s (rootParam δ) := by
  have hfac : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (facetEnergy s) (rootParam δ) := by
    have hroot0 : Tendsto rootParam (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      rootParam_lim.mono_left nhdsWithin_le_nhds
    exact hroot0.eventually (facetEnergy_analytic_zero s).eventually_analyticAt
      |>.mono fun δ h => h.differentiableAt
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hfac, hsym] with δ hfd hδ
  have hp : rootParam δ = (δ, vertexWidth δ, vertexWidth δ) := hδ
  have hfix : reflectFacet (rootParam δ) = rootParam δ := by rw [hp]; rfl
  have hdir : reflectFacet dirX = dirY := rfl
  have hfx := facet_affine_line_deriv (f := facetEnergy s) hfd dirX
  have hfy := facet_affine_line_deriv (f := facetEnergy s) hfd dirY
  have hfun : (fun t : ℝ => facetEnergy s (rootParam δ + t • dirX)) =
      fun t : ℝ => facetEnergy s (rootParam δ + t • dirY) := by
    funext t
    have hmap : reflectFacet (rootParam δ + t • dirX) = rootParam δ + t • dirY := by
      rw [map_add, map_smul, hfix, hdir]
    calc facetEnergy s (rootParam δ + t • dirX)
        = facetEnergy s (reflectFacet (rootParam δ + t • dirX)) := (facetEnergy_reflect s _).symm
      _ = facetEnergy s (rootParam δ + t • dirY) := by rw [hmap]
  have hfy' : HasDerivAt (fun t : ℝ => facetEnergy s (rootParam δ + t • dirX))
      (fderiv ℝ (facetEnergy s) (rootParam δ) dirY) 0 :=
    hfy.congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun hfun t)
  have huniq := hfx.unique hfy'
  exact huniq

set_option maxHeartbeats 1000000 in
lemma vCurveMinus_firstVar_zero (hM523 : M523) {s : ℝ} (hs : 0 < s) (hslt : s < sevenThreshold) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ)) = 0 := by
  filter_upwards [vCurveMinus_firstVar_eq_eventually hs,
    gapDX_eq_gapDY_rootParam_eventually s] with δ heq hxy
  rw [heq, hxy, sub_self]

set_option maxHeartbeats 1000000 in
lemma vertexGaps_cos_pos :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin 3, 0 < Real.cos (sectorAngle (vertexGaps δ i) / 2) := by
  have h0 : 0 < Real.cos (sectorAngle (0 : ℝ) / 2) := by
    have harg : sectorAngle (0 : ℝ) / 2 = Real.pi / 3 := by
      unfold sectorAngle; ring
    rw [harg, Real.cos_pi_div_three]
    norm_num
  have hlim (i : Fin 3) :
      Tendsto (fun δ : ℝ => Real.cos (sectorAngle (vertexGaps δ i) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos (sectorAngle (0 : ℝ) / 2))) := by
    have hc : Continuous (fun p : Vec 3 => Real.cos (sectorAngle (p i) / 2)) := by
      unfold sectorAngle; fun_prop
    exact (hc.tendsto 0).comp vertexGaps_tendsto_zero
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin 3 =>
    (hlim i).eventually (Ioi_mem_nhds h0))] with δ hδ i
  exact hδ i

set_option maxHeartbeats 1600000 in
lemma vCurve_inner_eq_M_eventually (δ : ℝ) (hM0 : 0 < codeM + δ)
    (hM1 : codeM + δ < 1 / 4)
    (hcos : ∀ i : Fin 3, 0 < Real.cos (sectorAngle (vertexGaps δ i) / 2))
    (dir : Vec 3) (hdirsum : (∑ i, dir i) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Fin 7 × Fin 7, p ∈ S9f →
      ⟪gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.1,
        gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.2⟫ = codeM + δ := by
  have hsumvg : (∑ i : Fin 3, vertexGaps δ i) = 0 := by
    change (∑ i : Fin 3, facetPoint (vertexWidth δ) (vertexWidth δ) i) = 0
    exact facetPoint_sum _ _
  have hsum_t (t : ℝ) : (∑ i : Fin 3, (vertexGaps δ + t • dir) i) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hsumvg,
      zero_add]
    rw [← Finset.mul_sum, hdirsum, mul_zero]
  have hnear : ∀ i : Fin 3,
      ∀ᶠ t in 𝓝 (0 : ℝ),
        sectorNear (codeM + δ) ((vertexGaps δ + t • dir) i) = codeM + δ := by
    intro i
    have hcontarg : ContinuousAt
        (fun t : ℝ => sectorAngle ((vertexGaps δ + t • dir) i) / 2) 0 := by
      unfold sectorAngle
      fun_prop
    have hcoscont : ContinuousAt
        (fun t : ℝ => Real.cos (sectorAngle ((vertexGaps δ + t • dir) i) / 2)) 0 :=
      Real.continuous_cos.continuousAt.comp hcontarg
    have hcos0 : 0 < Real.cos (sectorAngle ((vertexGaps δ + (0 : ℝ) • dir) i) / 2) := by
      simpa using hcos i
    filter_upwards [hcoscont.eventually (Ioi_mem_nhds hcos0)] with t ht
    exact sectorNear_contact hM0 hM1 ht.le
  filter_upwards [Filter.eventually_all.mpr hnear] with t ht p hp
  have hsum := hsum_t t
  have hd := gapPair_data (codeM + δ) (vertexGaps δ + t • dir) hsum
  have hp' : p = (0,1) ∨ p = (0,3) ∨ p = (0,5) ∨ p = (1,2) ∨ p = (1,6) ∨
      p = (2,3) ∨ p = (3,4) ∨ p = (4,5) ∨ p = (5,6) := by
    simpa [S9f, S9list] using hp
  change gapPair (codeM + δ) (vertexGaps δ + t • dir) p.1 p.2 = codeM + δ
  rcases hp' with h | h | h | h | h | h | h | h | h
  · rw [h]; exact hd.e01
  · rw [h]; exact hd.e03
  · rw [h]; exact hd.e05
  · rw [h]; exact hd.e12.trans (ht 0)
  · rw [h]; exact hd.e16.trans (ht 2)
  · rw [h]; exact hd.e23.trans (ht 0)
  · rw [h]; exact hd.e34.trans (ht 1)
  · rw [h]; exact hd.e45.trans (ht 1)
  · rw [h]; exact hd.e56.trans (ht 2)

set_option maxHeartbeats 1600000 in
lemma vCurve_edgeD_S9f_zero (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : codeM + δ < 1 / 4)
    (hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (vertexGaps δ i) ∧
      sectorDepth (codeM + δ) (vertexGaps δ i) < 0.689)
    (hcos : ∀ i : Fin 3, 0 < Real.cos (sectorAngle (vertexGaps δ i) / 2))
    (dir : Vec 3) (hdirsum : (∑ i, dir i) = 0)
    {p : Fin 7 × Fin 7} (hp : p ∈ S9f) :
    edgeD (gapPoints (codeM + δ) (vertexGaps δ))
      (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir))) p.1 p.2 = 0 := by
  have hinner := vCurve_inner_hasDerivAt δ hδ hδsmall hdep dir p.1 p.2
  have hconst := vCurve_inner_eq_M_eventually δ (add_pos codeM_pos hδ) hδsmall hcos dir hdirsum
  have hconstp : (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.1,
      gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.2⟫) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => codeM + δ := hconst.mono fun t ht => ht p hp
  have hder0 : HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.1,
      gapPoints (codeM + δ) (vertexGaps δ + t • dir) p.2⟫) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := codeM + δ)).congr_of_eventuallyEq hconstp
  exact hinner.unique hder0

lemma rootParam_add_plus {δ : ℝ} (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ))
    (t : ℝ) :
    rootParam δ + t • plusDir = (δ, (vertexWidth δ + t, vertexWidth δ + t)) := by
  rw [hδ]
  apply Prod.ext
  · simp [plusDir]
  · apply Prod.ext <;> simp [plusDir] <;> ring

lemma rootParam_add_minus {δ : ℝ} (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ))
    (t : ℝ) :
    rootParam δ + t • minusDir = (δ, (vertexWidth δ + t, vertexWidth δ - t)) := by
  rw [hδ]
  apply Prod.ext
  · simp [minusDir]
  · apply Prod.ext <;> simp [minusDir] <;> ring

lemma slackMap_second_eq_lowerChord (p : Facet) :
    (slackMap p).2.2 =
      (codeM + p.1) - lowerChord (codeM + p.1) (facetPoint p.2.1 p.2.2) 2 := by
  change -movingLowerGap codeM 2 (facetLift p) = _
  unfold movingLowerGap
  rw [facetLift_apply]
  ring

lemma slackMap_first_eq_lowerChord (p : Facet) :
    (slackMap p).2.1 =
      (codeM + p.1) - lowerChord (codeM + p.1) (facetPoint p.2.1 p.2.2) 1 := by
  change -movingLowerGap codeM 1 (facetLift p) = _
  unfold movingLowerGap
  rw [facetLift_apply]
  ring

set_option maxHeartbeats 1600000 in
lemma vCurvePlus_inner24_eq_slack {δ : ℝ}
    (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ)) (t : ℝ) :
    ⟪vCurvePlus δ t 2, vCurvePlus δ t 4⟫ =
      codeM + δ - (slackMap (rootParam δ + t • plusDir)).2.2 := by
  let w := vertexWidth δ
  have hp := rootParam_add_plus hδ t
  have hp' : rootParam δ + t • plusDir = (δ, (w + t, w + t)) := hp
  have hz : vertexGaps δ + t • gapDirPlus = facetPoint (w + t) (w + t) := by
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_plus_line]
  have hsum : (∑ i : Fin 3, facetPoint (w + t) (w + t) i) = 0 := facetPoint_sum _ _
  have hinner : ⟪vCurvePlus δ t 2, vCurvePlus δ t 4⟫ =
      lowerChord (codeM + δ) (facetPoint (w + t) (w + t)) 2 := by
    unfold vCurvePlus
    rw [hz]
    exact (lowerChord_two (codeM + δ) _ hsum).symm
  have hsl := slackMap_second_eq_lowerChord (rootParam δ + t • plusDir)
  rw [hinner]
  rw [hp'] at hsl ⊢
  simp only [Prod.fst, Prod.snd] at hsl ⊢
  rw [hsl]
  ring

set_option maxHeartbeats 1600000 in
lemma vCurvePlus_inner26_eq_slack {δ : ℝ}
    (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ)) (t : ℝ) :
    ⟪vCurvePlus δ t 2, vCurvePlus δ t 6⟫ =
      codeM + δ - (slackMap (rootParam δ + t • plusDir)).2.1 := by
  let w := vertexWidth δ
  have hp := rootParam_add_plus hδ t
  have hp' : rootParam δ + t • plusDir = (δ, (w + t, w + t)) := hp
  have hz : vertexGaps δ + t • gapDirPlus = facetPoint (w + t) (w + t) := by
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_plus_line]
  have hsum : (∑ i : Fin 3, facetPoint (w + t) (w + t) i) = 0 := facetPoint_sum _ _
  have hinner : ⟪vCurvePlus δ t 2, vCurvePlus δ t 6⟫ =
      lowerChord (codeM + δ) (facetPoint (w + t) (w + t)) 1 := by
    unfold vCurvePlus
    rw [hz]
    exact (lowerChord_one (codeM + δ) _ hsum).symm
  have hsl := slackMap_first_eq_lowerChord (rootParam δ + t • plusDir)
  rw [hinner]
  rw [hp'] at hsl ⊢
  simp only [Prod.fst, Prod.snd] at hsl ⊢
  rw [hsl]
  ring

set_option maxHeartbeats 1600000 in
lemma vCurveMinus_inner24_eq_slack {δ : ℝ}
    (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ)) (t : ℝ) :
    ⟪vCurveMinus δ t 2, vCurveMinus δ t 4⟫ =
      codeM + δ - (slackMap (rootParam δ + t • minusDir)).2.2 := by
  let w := vertexWidth δ
  have hp := rootParam_add_minus hδ t
  have hp' : rootParam δ + t • minusDir = (δ, (w + t, w - t)) := hp
  have hz : vertexGaps δ + t • gapDirMinus = facetPoint (w + t) (w - t) := by
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_minus_line]
  have hsum : (∑ i : Fin 3, facetPoint (w + t) (w - t) i) = 0 := facetPoint_sum _ _
  have hinner : ⟪vCurveMinus δ t 2, vCurveMinus δ t 4⟫ =
      lowerChord (codeM + δ) (facetPoint (w + t) (w - t)) 2 := by
    unfold vCurveMinus
    rw [hz]
    exact (lowerChord_two (codeM + δ) _ hsum).symm
  have hsl := slackMap_second_eq_lowerChord (rootParam δ + t • minusDir)
  rw [hinner]
  rw [hp'] at hsl ⊢
  simp only [Prod.fst, Prod.snd] at hsl ⊢
  rw [hsl]
  ring

set_option maxHeartbeats 1600000 in
lemma vCurveMinus_inner26_eq_slack {δ : ℝ}
    (hδ : rootParam δ = (δ, vertexWidth δ, vertexWidth δ)) (t : ℝ) :
    ⟪vCurveMinus δ t 2, vCurveMinus δ t 6⟫ =
      codeM + δ - (slackMap (rootParam δ + t • minusDir)).2.1 := by
  let w := vertexWidth δ
  have hp := rootParam_add_minus hδ t
  have hp' : rootParam δ + t • minusDir = (δ, (w + t, w - t)) := hp
  have hz : vertexGaps δ + t • gapDirMinus = facetPoint (w + t) (w - t) := by
    rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_minus_line]
  have hsum : (∑ i : Fin 3, facetPoint (w + t) (w - t) i) = 0 := facetPoint_sum _ _
  have hinner : ⟪vCurveMinus δ t 2, vCurveMinus δ t 6⟫ =
      lowerChord (codeM + δ) (facetPoint (w + t) (w - t)) 1 := by
    unfold vCurveMinus
    rw [hz]
    exact (lowerChord_one (codeM + δ) _ hsum).symm
  have hsl := slackMap_first_eq_lowerChord (rootParam δ + t • minusDir)
  rw [hinner]
  rw [hp'] at hsl ⊢
  simp only [Prod.fst, Prod.snd] at hsl ⊢
  rw [hsl]
  ring

set_option maxHeartbeats 2000000 in
lemma vCurvePlus_edgeD_new_pos :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < edgeD (vertexZ δ) (cvel (vCurvePlus δ)) 2 4 ∧
        0 < edgeD (vertexZ δ) (cvel (vCurvePlus δ)) 2 6 := by
  have hdep := Filter.eventually_all.mpr (fun i : Fin 3 =>
    Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
      (w := vertexWidth) vertexWidth_lim)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    change δ < 1 / 4 - codeM at hδ
    linarith
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [slackMap_plus_neg, hdep, hsmall, hsym, rootParam_slackMap_eventually,
    self_mem_nhdsWithin] with δ hsl hdepδ hsmallδ hsymδ hslroot hδmem
  have hδ : 0 < δ := hδmem
  have hd : 0 < lowerD codeM := lowerD_pos codeM_pos codeM_quarter
  have hs0 : (slackMap (rootParam δ)).2.2 = 0 := by
    rw [hslroot]; rfl
  have hs1 : (slackMap (rootParam δ)).2.1 = 0 := by
    rw [hslroot]; rfl
  have h24_0 : ⟪vCurvePlus δ 0 2, vCurvePlus δ 0 4⟫ = codeM + δ := by
    have h := vCurvePlus_inner24_eq_slack hsymδ 0
    simp only [zero_smul, add_zero] at h
    rw [h, hs0, sub_zero]
  have h26_0 : ⟪vCurvePlus δ 0 2, vCurvePlus δ 0 6⟫ = codeM + δ := by
    have h := vCurvePlus_inner26_eq_slack hsymδ 0
    simp only [zero_smul, add_zero] at h
    rw [h, hs1, sub_zero]
  have hineq24 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (2 * lowerD codeM / 3) * t ≤
        ⟪vCurvePlus δ t 2, vCurvePlus δ t 4⟫ - ⟪vCurvePlus δ 0 2, vCurvePlus δ 0 4⟫ := by
    filter_upwards [hsl] with t ht
    rw [vCurvePlus_inner24_eq_slack hsymδ t, h24_0]
    linarith [ht.2]
  have hineq26 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (2 * lowerD codeM / 3) * t ≤
        ⟪vCurvePlus δ t 2, vCurvePlus δ t 6⟫ - ⟪vCurvePlus δ 0 2, vCurvePlus δ 0 6⟫ := by
    filter_upwards [hsl] with t ht
    rw [vCurvePlus_inner26_eq_slack hsymδ t, h26_0]
    linarith [ht.1]
  have hder24 : HasDerivAt (fun t : ℝ => ⟪vCurvePlus δ t 2, vCurvePlus δ t 4⟫)
      (edgeD (vertexZ δ) (cvel (vCurvePlus δ)) 2 4) 0 := by
    rw [vertexZ_eq_gapPoints δ]
    change HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) 2,
      gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) 4⟫)
      (edgeD (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus))) 2 4) 0
    exact vCurve_inner_hasDerivAt δ hδ hsmallδ hdepδ gapDirPlus 2 4
  have hder26 : HasDerivAt (fun t : ℝ => ⟪vCurvePlus δ t 2, vCurvePlus δ t 6⟫)
      (edgeD (vertexZ δ) (cvel (vCurvePlus δ)) 2 6) 0 := by
    rw [vertexZ_eq_gapPoints δ]
    change HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) 2,
      gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) 6⟫)
      (edgeD (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus))) 2 6) 0
    exact vCurve_inner_hasDerivAt δ hδ hsmallδ hdepδ gapDirPlus 2 6
  have hle24 := deriv_ge_of_eventually_ge hder24 hineq24
  have hle26 := deriv_ge_of_eventually_ge hder26 hineq26
  constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
lemma vCurveMinus_edgeD_new_sign :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 4 < 0 ∧
        0 < edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 6 := by
  have hdep := Filter.eventually_all.mpr (fun i : Fin 3 =>
    Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
      (w := vertexWidth) vertexWidth_lim)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    change δ < 1 / 4 - codeM at hδ
    linarith
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [slackMap_minus_sign, hdep, hsmall, hsym, rootParam_slackMap_eventually,
    self_mem_nhdsWithin] with δ hsl hdepδ hsmallδ hsymδ hslroot hδmem
  have hδ : 0 < δ := hδmem
  have hd : 0 < lowerD codeM := lowerD_pos codeM_pos codeM_quarter
  have hs0 : (slackMap (rootParam δ)).2.2 = 0 := by
    rw [hslroot]; rfl
  have hs1 : (slackMap (rootParam δ)).2.1 = 0 := by
    rw [hslroot]; rfl
  have h24_0 : ⟪vCurveMinus δ 0 2, vCurveMinus δ 0 4⟫ = codeM + δ := by
    have h := vCurveMinus_inner24_eq_slack hsymδ 0
    simp only [zero_smul, add_zero] at h
    rw [h, hs0, sub_zero]
  have h26_0 : ⟪vCurveMinus δ 0 2, vCurveMinus δ 0 6⟫ = codeM + δ := by
    have h := vCurveMinus_inner26_eq_slack hsymδ 0
    simp only [zero_smul, add_zero] at h
    rw [h, hs1, sub_zero]
  have hineq24 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ⟪vCurveMinus δ t 2, vCurveMinus δ t 4⟫ - ⟪vCurveMinus δ 0 2, vCurveMinus δ 0 4⟫ ≤
        -(2 * lowerD codeM / 3) * t := by
    filter_upwards [hsl] with t ht
    rw [vCurveMinus_inner24_eq_slack hsymδ t, h24_0]
    linarith [ht.2]
  have hineq26 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (2 * lowerD codeM / 3) * t ≤
        ⟪vCurveMinus δ t 2, vCurveMinus δ t 6⟫ - ⟪vCurveMinus δ 0 2, vCurveMinus δ 0 6⟫ := by
    filter_upwards [hsl] with t ht
    rw [vCurveMinus_inner26_eq_slack hsymδ t, h26_0]
    linarith [ht.1]
  have hder24 : HasDerivAt (fun t : ℝ => ⟪vCurveMinus δ t 2, vCurveMinus δ t 4⟫)
      (edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 4) 0 := by
    rw [vertexZ_eq_gapPoints δ]
    change HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) 2,
      gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) 4⟫)
      (edgeD (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus))) 2 4) 0
    exact vCurve_inner_hasDerivAt δ hδ hsmallδ hdepδ gapDirMinus 2 4
  have hder26 : HasDerivAt (fun t : ℝ => ⟪vCurveMinus δ t 2, vCurveMinus δ t 6⟫)
      (edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 6) 0 := by
    rw [vertexZ_eq_gapPoints δ]
    change HasDerivAt (fun t : ℝ => ⟪gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) 2,
      gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) 6⟫)
      (edgeD (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus))) 2 6) 0
    exact vCurve_inner_hasDerivAt δ hδ hsmallδ hdepδ gapDirMinus 2 6
  have hle24 : edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 4 ≤ -(2 * lowerD codeM / 3) :=
    deriv_le_of_eventually_le hder24 hineq24
  have hle26 : 2 * lowerD codeM / 3 ≤ edgeD (vertexZ δ) (cvel (vCurveMinus δ)) 2 6 :=
    deriv_ge_of_eventually_ge hder26 hineq26
  constructor <;> nlinarith

lemma S11f_split_eq : S11f = S9f ∪ ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)) := by
  decide

lemma sum_S11_split (G : Fin 7 × Fin 7 → ℝ) :
    (∑ q : S11Idx, G q.1) =
      (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f}, G q.1) + G (2,4) + G (2,6) := by
  rw [Finset.sum_coe_sort (s := S11f) (f := G)]
  rw [S11f_split_eq]
  have hdisj : Disjoint S9f ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)) := by decide
  rw [Finset.sum_union hdisj]
  rw [← Finset.sum_coe_sort (s := S9f) (f := G)]
  have hpair : (∑ p ∈ ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)), G p) = G (2,4) + G (2,6) := by
    simp
  rw [hpair]
  ring

lemma W0S11_pos_of_mem_S9f {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : S11Idx} (hq : q.1 ∈ S9f) : 0 < W0S11 a b q := by
  have hq' : q.1 = (0,1) ∨ q.1 = (0,3) ∨ q.1 = (0,5) ∨ q.1 = (1,2) ∨
      q.1 = (1,6) ∨ q.1 = (2,3) ∨ q.1 = (3,4) ∨ q.1 = (4,5) ∨ q.1 = (5,6) := by
    simpa [S9f, S9list] using hq
  rcases hq' with h | h | h | h | h | h | h | h | h
  · simp [W0S11, W0S11Amb, h, ha]
  · simp [W0S11, W0S11Amb, h, ha]
  · simp [W0S11, W0S11Amb, h, ha]
  · simp [W0S11, W0S11Amb, h, hb]
  · simp [W0S11, W0S11Amb, h, hb]
  · simp [W0S11, W0S11Amb, h, hb]
  · simp [W0S11, W0S11Amb, h, hb]
  · simp [W0S11, W0S11Amb, h, hb]
  · simp [W0S11, W0S11Amb, h, hb]

lemma W0S11_new_eq_zero {a b : ℝ} {q : S11Idx}
    (hq : q.1 = (2,4) ∨ q.1 = (2,6)) : W0S11 a b q = 0 := by
  rcases hq with h | h <;> simp [W0S11, W0S11Amb, h]

lemma S9f_subset_S11f : S9f ⊆ S11f := by decide

lemma sum_S11_subtype_split (F : S11Idx → ℝ) :
    (∑ q : S11Idx, F q) =
      (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f}, F ⟨q.1, S9f_subset_S11f q.2⟩) +
      F ⟨(2,4), by decide⟩ + F ⟨(2,6), by decide⟩ := by
  classical
  let G : Fin 7 × Fin 7 → ℝ := fun p => if h : p ∈ S11f then F ⟨p,h⟩ else 0
  have h1 : (∑ q : S11Idx, F q) = ∑ p ∈ S11f, G p := by
    rw [← Finset.sum_coe_sort (s := S11f) (f := G)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [G, q.2]
  have h2 : (∑ p ∈ S11f, G p) =
      (∑ p ∈ S9f, G p) + G (2,4) + G (2,6) := by
    rw [show S11f = S9f ∪ ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)) from S11f_split_eq]
    have hdisj : Disjoint S9f ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)) := by decide
    rw [Finset.sum_union hdisj]
    have hpair : (∑ p ∈ ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)), G p) =
        G (2,4) + G (2,6) := by simp
    rw [hpair]
    ring
  have hGsum : (∑ p ∈ S9f, G p) =
      ∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f}, F ⟨q.1, S9f_subset_S11f q.2⟩ := by
    rw [← Finset.sum_coe_sort (s := S9f) (f := G)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [G, S9f_subset_S11f q.2]
  rw [h1, h2, hGsum]
  have h24 : (2,4) ∈ S11f := by decide
  have h26 : (2,6) ∈ S11f := by decide
  simp only [G, dif_pos h24, dif_pos h26]

lemma sum_edgeD_eq_neg_firstVar {s : ℝ} {δ : ℝ} {u : S11Idx → ℝ}
    (hsol : edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ))
    {v : Points 7} (hv : Tangent (vertexZ δ) v) :
    (∑ q : S11Idx, u q * edgeD (vertexZ δ) v q.1.1 q.1.2) =
      - firstVar (softExp s) (vertexZ δ) v := by
  have h := congrArg (fun z : Points 7 => pInner z v) hsol
  rw [pInner_edgeMap, pInner_neg_left, inner_firstRiesz, tangentProj_of_tangent hv] at h
  exact h

lemma sum_pair_filter_eq (g : Fin 7 × Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g (i,j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), g p := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type (fun p : Fin 7 × Fin 7 => if p.1 < p.2 then g p else 0)]

set_option maxHeartbeats 4000000 in
theorem positiveContact7_vertex_eventually (hM521 : M521) (hM523 : M523) (hM527 : M527) :
    ∀ s : ℝ, 0 < s → s < sevenThreshold → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      positiveContact7 (vertexZ δ) (codeM + δ) (softExp s) := by
  intro s hs hslt
  obtain ⟨a, b, u, ha, hb, hsol_u, hulim⟩ := exists_weight_family hM521 hM523 hM527 hs hslt
  -- positivity on the nine old contacts from the limit
  have hS9pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ q : S11Idx, q.1 ∈ S9f → 0 < u δ q := by
    have hper : ∀ q : S11Idx, q.1 ∈ S9f → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < u δ q := by
      intro q hq
      have hlimq := (tendsto_pi_nhds.mp hulim) q
      exact hlimq.eventually (Ioi_mem_nhds (W0S11_pos_of_mem_S9f ha hb hq))
    have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ q : {q : S11Idx // q.1 ∈ S9f}, 0 < u δ q.1 :=
      Filter.eventually_all.mpr fun q => hper q.1 q.2
    filter_upwards [hall] with δ hδ q hq
    exact hδ ⟨q, hq⟩
  have hdep := Filter.eventually_all.mpr (fun i : Fin 3 =>
    Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
      (w := vertexWidth) vertexWidth_lim)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    change δ < 1 / 4 - codeM at hδ
    linarith
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsumPlusDir : (∑ i : Fin 3, gapDirPlus i) = 0 := by
    norm_num [gapDirPlus, Fin.sum_univ_three]
  have hsumMinusDir : (∑ i : Fin 3, gapDirMinus i) = 0 := by
    norm_num [gapDirMinus, Fin.sum_univ_three]
  -- positivity of the two new contacts
  have hnew : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < u δ ⟨(2,4), by decide⟩ ∧ 0 < u δ ⟨(2,6), by decide⟩ := by
    filter_upwards [hsol_u, hdep, hsmall, hsym, rootParam_slackMap_eventually,
      vertexGaps_cos_pos, vCurvePlus_firstVar_neg hM523 hs hslt,
      vCurvePlus_edgeD_new_pos, vCurveMinus_firstVar_zero hM523 hs hslt,
      vCurveMinus_edgeD_new_sign, self_mem_nhdsWithin] with δ hsolδ hdepδ hsmallδ
      hsymδ hslroot hcosδ hpneg hppos hmzero hmneg hδmem
    set X := vertexZ δ with hXdef
    have hδ : 0 < δ := hδmem
    have hM0 : 0 < codeM + δ := add_pos codeM_pos hδ
    have hnn : ∀ q : S11Idx, 0 ≤ u δ q := hsolδ.1
    have heq := hsolδ.2
    -- tangent vectors and sum identities
    have htanP : Tangent X (cvel (vCurvePlus δ)) := by
      rw [hXdef, vertexZ_eq_gapPoints δ]
      change Tangent (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)))
      exact vCurve_cvel_tangent δ hδ hM0 hsmallδ hsmallδ hdepδ gapDirPlus
    have htanM : Tangent X (cvel (vCurveMinus δ)) := by
      rw [hXdef, vertexZ_eq_gapPoints δ]
      change Tangent (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)))
      exact vCurve_cvel_tangent δ hδ hM0 hsmallδ hsmallδ hdepδ gapDirMinus
    have hsumP := sum_edgeD_eq_neg_firstVar (s := s) heq htanP
    have hsumM := sum_edgeD_eq_neg_firstVar (s := s) heq htanM
    -- zero on S9f
    have hzeroS9P : (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f},
        u δ ⟨q.1, S9f_subset_S11f q.2⟩ *
          edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hz := vCurve_edgeD_S9f_zero δ hδ hsmallδ hdepδ hcosδ gapDirPlus hsumPlusDir q.2
      have hz' : edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2 = 0 := by
        rw [hXdef, vertexZ_eq_gapPoints δ]
        change edgeD (gapPoints (codeM + δ) (vertexGaps δ))
          (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)))
          q.1.1 q.1.2 = 0
        exact hz
      rw [hz']; ring
    have hzeroS9M : (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f},
        u δ ⟨q.1, S9f_subset_S11f q.2⟩ *
          edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hz := vCurve_edgeD_S9f_zero δ hδ hsmallδ hdepδ hcosδ gapDirMinus hsumMinusDir q.2
      have hz' : edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2 = 0 := by
        rw [hXdef, vertexZ_eq_gapPoints δ]
        change edgeD (gapPoints (codeM + δ) (vertexGaps δ))
          (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)))
          q.1.1 q.1.2 = 0
        exact hz
      rw [hz']; ring
    -- split the plus identity
    let q24 : S11Idx := ⟨(2,4), by decide⟩
    let q26 : S11Idx := ⟨(2,6), by decide⟩
    have hsplitP := sum_S11_subtype_split
      (fun q : S11Idx => u δ q * edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2)
    rw [hsplitP, hzeroS9P, zero_add] at hsumP
    have hsplitM := sum_S11_subtype_split
      (fun q : S11Idx => u δ q * edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2)
    rw [hsplitM, hzeroS9M, zero_add] at hsumM
    have hJ24P : 0 < edgeD X (cvel (vCurvePlus δ)) 2 4 := by simpa [X] using hppos.1
    have hJ26P : 0 < edgeD X (cvel (vCurvePlus δ)) 2 6 := by simpa [X] using hppos.2
    have hJ24M : edgeD X (cvel (vCurveMinus δ)) 2 4 < 0 := by simpa [X] using hmneg.1
    have hJ26M : 0 < edgeD X (cvel (vCurveMinus δ)) 2 6 := by simpa [X] using hmneg.2
    -- firstVar terms
    have hfp : firstVar (softExp s) X (cvel (vCurvePlus δ)) < 0 := by
      simpa [X] using hpneg
    have hfm : firstVar (softExp s) X (cvel (vCurveMinus δ)) = 0 := by
      simpa [X] using hmzero
    have hsumPpos : 0 < u δ q24 * edgeD X (cvel (vCurvePlus δ)) 2 4 +
        u δ q26 * edgeD X (cvel (vCurvePlus δ)) 2 6 := by
      have hEq : u δ q24 * edgeD X (cvel (vCurvePlus δ)) 2 4 +
          u δ q26 * edgeD X (cvel (vCurvePlus δ)) 2 6 =
          - firstVar (softExp s) X (cvel (vCurvePlus δ)) := by
        simpa [q24, q26] using hsumP
      rw [hEq]; linarith
    have hsumMzero : u δ q24 * edgeD X (cvel (vCurveMinus δ)) 2 4 +
        u δ q26 * edgeD X (cvel (vCurveMinus δ)) 2 6 = 0 := by
      have hEq : u δ q24 * edgeD X (cvel (vCurveMinus δ)) 2 4 +
          u δ q26 * edgeD X (cvel (vCurveMinus δ)) 2 6 =
          - firstVar (softExp s) X (cvel (vCurveMinus δ)) := by
        simpa [q24, q26] using hsumM
      rw [hEq, hfm]; ring
    have hnn24 : 0 ≤ u δ q24 := hnn q24
    have hnn26 : 0 ≤ u δ q26 := hnn q26
    have hu24pos : 0 < u δ q24 := by
      rcases eq_or_lt_of_le hnn24 with h0 | hpos
      · exfalso
        have hu26zero : u δ q26 = 0 := by
          have h := hsumMzero
          rw [← h0] at h
          have := (mul_eq_zero.mp (by linarith : u δ q26 * edgeD X (cvel (vCurveMinus δ)) 2 6 = 0)).resolve_right (ne_of_gt hJ26M)
          exact this
        have := hsumPpos
        rw [← h0, hu26zero] at this
        simp at this
      · exact hpos
    have hu26pos : 0 < u δ q26 := by
      rcases eq_or_lt_of_le hnn26 with h0 | hpos
      · exfalso
        have hu24zero : u δ q24 = 0 := by
          have h := hsumMzero
          rw [← h0] at h
          have := (mul_eq_zero.mp (by linarith : u δ q24 * edgeD X (cvel (vCurveMinus δ)) 2 4 = 0)).resolve_right (ne_of_lt hJ24M)
          exact this
        have := hsumPpos
        rw [← h0, hu24zero] at this
        simp at this
      · exact hpos
    exact ⟨hu24pos, hu26pos⟩
  -- assemble the final weight function
  filter_upwards [hsol_u, hS9pos, hnew, vertexZ_config_cap, vertexZ_fullRank,
    vertexZ_rowMap11_surj, vertexZ_active_eventually, self_mem_nhdsWithin] with δ hsolδ
    hS9δ hnewδ hcfgcap hfull hsurj hact hδmem
  set X := vertexZ δ with hXdef
  have hδpos : 0 < δ := hδmem
  let q24 : S11Idx := ⟨(2,4), by decide⟩
  let q26 : S11Idx := ⟨(2,6), by decide⟩
  have hu24 : 0 < u δ q24 := by simpa [q24] using hnewδ.1
  have hu26 : 0 < u δ q26 := by simpa [q26] using hnewδ.2
  have hu_pos_all : ∀ q : S11Idx, 0 < u δ q := by
    intro q
    by_cases hq : q.1 ∈ S9f
    · exact hS9δ q hq
    · have hmem : q.1 = (2,4) ∨ q.1 = (2,6) := by
        have hp : (q.1.1, q.1.2) = (0,1) ∨ (q.1.1, q.1.2) = (0,3) ∨
            (q.1.1, q.1.2) = (0,5) ∨ (q.1.1, q.1.2) = (1,2) ∨
            (q.1.1, q.1.2) = (1,6) ∨ (q.1.1, q.1.2) = (2,3) ∨
            (q.1.1, q.1.2) = (2,4) ∨ (q.1.1, q.1.2) = (2,6) ∨
            (q.1.1, q.1.2) = (3,4) ∨ (q.1.1, q.1.2) = (4,5) ∨
            (q.1.1, q.1.2) = (5,6) := by
          simpa [S11f, S11list] using q.2
        rcases hp with h | h | h | h | h | h | h | h | h | h | h
        · exact absurd (by
            have hq1 : q.1 = (0,1) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (0,3) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (0,5) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (1,2) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (1,6) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (2,3) := by simpa using h
            rw [hq1]; decide) hq
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (by
            have hq1 : q.1 = (3,4) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (4,5) := by simpa using h
            rw [hq1]; decide) hq
        · exact absurd (by
            have hq1 : q.1 = (5,6) := by simpa using h
            rw [hq1]; decide) hq
      rcases hmem with h | h
      · have hqeq : q = q24 := Subtype.ext h
        rw [hqeq]; exact hu24
      · have hqeq : q = q26 := Subtype.ext h
        rw [hqeq]; exact hu26
  let W : Fin 7 → Fin 7 → ℝ := fun i j =>
    if h : i < j ∧ (i,j) ∈ S11f then u δ ⟨(i,j), h.2⟩ else 0
  have hposW : ∀ i j, i < j → ⟪X i, X j⟫ = codeM + δ → 0 < W i j := by
    intro i j hij heq
    have hmem : (i,j) ∈ S11f := (hact i j hij).mp heq
    have hW : W i j = u δ ⟨(i,j), hmem⟩ := by simp [W, hij, hmem]
    rw [hW]
    exact hu_pos_all ⟨(i,j), hmem⟩
  have hzeroW : ∀ i j, i < j → ⟪X i, X j⟫ ≠ codeM + δ → W i j = 0 := by
    intro i j hij hne
    have hmemnot : (i,j) ∉ S11f := fun h => hne ((hact i j hij).mpr h)
    simp [W, hij, hmemnot]
  have hfirstW : ∀ v : Points 7, Tangent X v →
      firstVar (softExp s) X v +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          W i j * edgeD X v i j = 0 := by
    intro v hv
    let G : Fin 7 × Fin 7 → ℝ := fun p =>
      if h : p.1 < p.2 ∧ p ∈ S11f then u δ ⟨p, h.2⟩ * edgeD X v p.1 p.2 else 0
    have hWsum : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        W i j * edgeD X v i j) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), G p := by
      rw [← sum_pair_filter_eq (fun p : Fin 7 × Fin 7 =>
        if h : p.1 < p.2 ∧ p ∈ S11f then u δ ⟨p, h.2⟩ * edgeD X v p.1 p.2 else 0)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      simp [W, hij]
    have hsub : S11f ⊆ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2) := by
      intro p hp
      simp [S11f_lt p hp]
    have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), G p) =
        ∑ p ∈ S11f, G p := by
      refine (Finset.sum_subset hsub ?_).symm
      intro p hp hnot
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [G, hp', hnot]
    have h2 : (∑ p ∈ S11f, G p) =
        ∑ q : S11Idx, u δ q * edgeD X v q.1.1 q.1.2 := by
      rw [← Finset.sum_coe_sort (s := S11f) (f := G)]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [G, q.2, S11f_lt q.1 q.2]
    have hsumEq := sum_edgeD_eq_neg_firstVar (s := s) hsolδ.2 hv
    rw [hWsum, h1, h2, hsumEq]
    ring
  exact positiveContact7_of_vertex_weights hcfgcap.1 hfull hsurj hact W hposW hzeroW hfirstW


end Sphere.Work.M529
