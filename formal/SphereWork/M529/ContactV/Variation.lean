import SphereWork.M529.ContactV.Limit

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- Linear inverse of `inverseLinear` (the derivative of `slackMap` at 0). -/
def slackLinL : Facet →L[ℝ] Facet :=
  LinearMap.toContinuousLinearMap
  { toFun := fun p : Facet =>
      (p.1, (lowerD codeM * (sevenL * p.1 - p.2.1),
        lowerD codeM * (sevenL * p.1 - p.2.2)))
    map_add' := by
      intro p q
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp <;> ring
    map_smul' := by
      intro c p
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp <;> ring }

lemma slackLinL_apply (p : Facet) :
    slackLinL p = (p.1, (lowerD codeM * (sevenL * p.1 - p.2.1),
      lowerD codeM * (sevenL * p.1 - p.2.2))) := rfl

lemma inverseLinear_slackLinL (p : Facet) : inverseLinear (slackLinL p) = p := by
  have hD : lowerD codeM ≠ 0 := (lowerD_pos codeM_pos codeM_quarter).ne'
  rw [inverseLinear_apply, slackLinL_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> field_simp [hD] <;> ring

lemma slackLinL_inverseLinear (p : Facet) : slackLinL (inverseLinear p) = p := by
  have hD : lowerD codeM ≠ 0 := (lowerD_pos codeM_pos codeM_quarter).ne'
  rw [inverseLinear_apply, slackLinL_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> field_simp [hD] <;> ring

def axisRayFacet (δ : ℝ) : Facet := (δ, ((0 : ℝ), (0 : ℝ)))

lemma axisRay_norm (δ : ℝ) : ‖axisRayFacet δ‖ = |δ| := by
  rw [axisRayFacet, Prod.norm_def]
  simp [Prod.norm_def, Real.norm_eq_abs]

lemma rootParam_slackMap_eventually :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), slackMap (rootParam δ) = axisRayFacet δ := by
  have hsym := rootParam_symmetric.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hcont := vertex_exact_contacts.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hsym, hcont] with δ hs hc
  have hr : rootParam δ = (δ, vertexWidth δ, vertexWidth δ) := hs
  rw [hr]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [slackMap, facetLift_apply]
      change -movingLowerGap codeM 1 (δ, facetPoint (vertexWidth δ) (vertexWidth δ)) = 0
      unfold movingLowerGap
      have h1 := hc.1
      simp only [add_sub_cancel_left]
      linarith
    · simp only [slackMap, facetLift_apply]
      change -movingLowerGap codeM 2 (δ, facetPoint (vertexWidth δ) (vertexWidth δ)) = 0
      unfold movingLowerGap
      have h2 := hc.2
      simp only [add_sub_cancel_left]
      linarith

lemma slack_analytic_at_zero (i : Fin 3) :
    AnalyticAt ℝ (fun p : Facet => -movingLowerGap codeM i (facetLift p)) 0 := by
  have hbase : AnalyticAt ℝ liftBase (0 : Facet) :=
    analyticAt_const.add (facetLift.analyticAt 0)
  have hbase0 : liftBase 0 = (codeM, (0 : Vec 3)) := by simp [liftBase]
  have h : AnalyticAt ℝ ((fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase) 0 :=
    (lowerChord_analytic_at_center i).comp_of_eq hbase hbase0
  have hv : (fun p : Facet => lowerChord (codeM + p.1) (facetLift p).2 i) =
      (fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase := by
    funext p
    rw [Function.comp_apply, liftBase_apply]
  have hM : AnalyticAt ℝ (fun p : Facet => codeM + p.1) 0 :=
    analyticAt_const.add (ContinuousLinearMap.analyticAt
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0)
  rw [← hv] at h
  exact (h.sub hM).neg

lemma slackMap_analyticAt_zero : AnalyticAt ℝ slackMap 0 := by
  unfold slackMap
  refine AnalyticAt.prod ?_ (AnalyticAt.prod (slack_analytic_at_zero 1)
    (slack_analytic_at_zero 2))
  exact ContinuousLinearMap.analyticAt (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0

set_option maxHeartbeats 1200000 in
/-- Quantitative derivative bound for `slackMap` at the vertex parameter. -/
lemma slackMap_line_bound {h : Facet} (hh1 : h.1 = 0)
    (hLh : ‖slackLinL h‖ ≤ lowerD codeM) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖slackMap (rootParam δ + t • h) - axisRayFacet δ - t • slackLinL h‖ ≤
          (lowerD codeM / 3) * t) := by
  let L := slackLinL
  have hDpos : 0 < lowerD codeM := lowerD_pos codeM_pos codeM_quarter
  let ε : ℝ := 1 / (4 * (‖L‖ + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r, hr, hbound⟩ := inverse_two_point hε
  have hLε : ‖L‖ * ε ≤ 1 / 4 := by
    have hN : 0 < ‖L‖ + 1 := by positivity
    calc ‖L‖ * ε = ‖L‖ / (4 * (‖L‖ + 1)) := by dsimp [ε]; ring
      _ ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg L]
  obtain ⟨r1, hr1, hball1⟩ := Metric.eventually_nhds_iff_ball.mp slack_inverse_left
  have hball1' : ∀ p : Facet, ‖p‖ < r1 → slackInverse (slackMap p) = p := by
    intro p hp
    exact hball1 p (by simpa [Metric.mem_ball, dist_zero_right] using hp)
  have hroot0 : Tendsto rootParam (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    rootParam_lim.mono_left nhdsWithin_le_nhds
  have hrootball : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖rootParam δ‖ < r1 / 2 := by
    have h := hroot0.eventually (Metric.ball_mem_nhds (0 : Facet) (by positivity : 0 < r1 / 2))
    simpa [Metric.mem_ball, dist_zero_right] using h
  have hslackcont : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ContinuousAt slackMap (rootParam δ) := by
    have hev := slackMap_analyticAt_zero.eventually_analyticAt
    exact hroot0.eventually hev |>.mono fun δ h => h.continuousAt
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min (r / 2) 1 := by
    have hpos : 0 < min (r / 2) 1 := lt_min (by positivity) one_pos
    exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hδsmall, hrootball, rootParam_slackMap_eventually,
    hslackcont] with δ hδmem hδlt hroot hrootSlack hcontδ
  have hδpos : 0 < δ := hδmem
  have hδr : δ < r / 2 := (lt_min_iff.mp hδlt).1
  have hδ1 : δ < 1 := (lt_min_iff.mp hδlt).2
  let t0 : ℝ := min (r1 / (2 * (‖h‖ + 1))) (r / (4 * ‖h‖ + 1))
  have ht0pos : 0 < t0 := by
    dsimp [t0]
    exact lt_min (by positivity) (by positivity)
  have hcontZ : Tendsto (fun t : ℝ => slackMap (rootParam δ + t • h)) (𝓝[>] (0 : ℝ))
      (𝓝 (slackMap (rootParam δ))) := by
    have hlin : Tendsto (fun t : ℝ => rootParam δ + t • h) (𝓝[>] (0 : ℝ))
        (𝓝 (rootParam δ)) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h1 : Tendsto (fun t : ℝ => t • h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Facet)) := by
        simpa using hid.smul_const h
      simpa using h1.const_add (rootParam δ)
    exact hcontδ.tendsto.comp hlin
  have hzball : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖slackMap (rootParam δ + t • h)‖ < r := by
    have hy0norm : ‖slackMap (rootParam δ)‖ < r / 2 := by
      rw [hrootSlack]
      rw [axisRayFacet, Prod.norm_def]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hδpos, abs_zero]
      have hmax : max δ (max (0 : ℝ) 0) = δ := by
        simp [max_eq_left hδpos.le]
      rw [hmax]
      exact hδr
    have hball : Metric.ball (slackMap (rootParam δ)) (r / 2) ∈
        𝓝 (slackMap (rootParam δ)) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hcontZ.eventually hball] with t ht
    have hdist : ‖slackMap (rootParam δ + t • h) - slackMap (rootParam δ)‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
    calc ‖slackMap (rootParam δ + t • h)‖
        ≤ ‖slackMap (rootParam δ + t • h) - slackMap (rootParam δ)‖ +
            ‖slackMap (rootParam δ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (slackMap (rootParam δ + t • h) -
            slackMap (rootParam δ)) (slackMap (rootParam δ))
      _ < r := by linarith
  have htbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t < r1 / (2 * (‖h‖ + 1)) ∧ t < r / (4 * ‖h‖ + 1) := by
    have hI : Set.Iio t0 ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht0pos)
    filter_upwards [hI] with t ht
    exact ⟨lt_of_lt_of_le ht (min_le_left _ _), lt_of_lt_of_le ht (min_le_right _ _)⟩
  filter_upwards [self_mem_nhdsWithin, htbound, hzball] with t htpos htlt hz
  have ht0pos' : 0 < t := htpos
  have htp : t < r1 / (2 * (‖h‖ + 1)) := htlt.1
  have htR : t < r / (4 * ‖h‖ + 1) := htlt.2
  have hpt_ball : ‖rootParam δ + t • h‖ < r1 := by
    have hadd := norm_add_le (rootParam δ) (t • h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0pos'] at hadd
    have hbound_t : t * ‖h‖ < r1 / 2 := by
      have hden : 0 < 2 * (‖h‖ + 1) := by positivity
      rw [lt_div_iff₀ hden] at htp
      nlinarith
    linarith
  have hslack_pt : slackInverse (slackMap (rootParam δ + t • h)) = rootParam δ + t • h :=
    hball1' _ hpt_ball
  have hy0_ball : ‖axisRayFacet δ‖ < r := by
    rw [axisRayFacet, Prod.norm_def]
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hδpos, abs_zero]
    have hmax : max δ (max (0 : ℝ) 0) = δ := by
      simp [max_eq_left hδpos.le]
    rw [hmax]
    exact hδr.trans (half_lt_self hr)
  have hslack_y0 : slackInverse (axisRayFacet δ) = rootParam δ := by
    rw [← hrootSlack]
    exact hball1' _ (by
      have h := hroot
      linarith)
  let z : Facet := slackMap (rootParam δ + t • h)
  let y0 : Facet := axisRayFacet δ
  have hres0 := hbound y0 z hy0_ball hz
  have hres : ‖t • L h - (z - y0)‖ ≤ ‖L‖ * ε * ‖z - y0‖ := by
    have heq : t • L h - (z - y0) =
        L (slackInverse z - slackInverse y0 - inverseLinear (z - y0)) := by
      rw [show slackInverse z = rootParam δ + t • h by simpa [z] using hslack_pt]
      rw [show slackInverse y0 = rootParam δ by simpa [y0] using hslack_y0]
      have h1 : (rootParam δ + t • h) - rootParam δ = t • h := by abel
      calc t • L h - (z - y0)
          = L (t • h) - L (inverseLinear (z - y0)) := by
              rw [map_smul, slackLinL_inverseLinear]
          _ = L ((rootParam δ + t • h) - rootParam δ - inverseLinear (z - y0)) := by
              rw [h1]
              exact (map_sub L (t • h) (inverseLinear (z - y0))).symm
    rw [heq]
    calc ‖L (slackInverse z - slackInverse y0 - inverseLinear (z - y0))‖
        ≤ ‖L‖ * ‖slackInverse z - slackInverse y0 - inverseLinear (z - y0)‖ :=
          ContinuousLinearMap.le_opNorm L _
      _ ≤ ‖L‖ * (ε * ‖z - y0‖) := mul_le_mul_of_nonneg_left hres0 (norm_nonneg L)
      _ = ‖L‖ * ε * ‖z - y0‖ := by ring
  -- bound ‖z - y0‖
  have hdiff_le : ‖z - y0‖ ≤ ‖L‖ * ε * ‖z - y0‖ + t * ‖L h‖ := by
    have hsplit : z - y0 = (z - y0 - t • L h) + t • L h := by abel
    have h1 : ‖z - y0 - t • L h‖ ≤ ‖L‖ * ε * ‖z - y0‖ := by
      have := hres
      rwa [norm_sub_rev] at this
    have htri := norm_add_le (z - y0 - t • L h) (t • L h)
    have heq' : (z - y0 - t • L h) + t • L h = z - y0 := by abel
    rw [heq'] at htri
    calc ‖z - y0‖ ≤ ‖z - y0 - t • L h‖ + ‖t • L h‖ := htri
      _ ≤ ‖L‖ * ε * ‖z - y0‖ + t * ‖L h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0pos']; linarith
  have hcoef : 1 - ‖L‖ * ε ≥ 3 / 4 := by linarith
  have hzd : ‖z - y0‖ ≤ (4 / 3) * (t * ‖L h‖) := by
    have hnonneg : 0 ≤ ‖z - y0‖ := norm_nonneg _
    nlinarith
  have hfinal : ‖z - y0 - t • L h‖ ≤ (lowerD codeM / 3) * t := by
    have h1 : ‖z - y0 - t • L h‖ ≤ ‖L‖ * ε * ‖z - y0‖ := by
      have := hres
      rwa [norm_sub_rev] at this
    have h2 : ‖L‖ * ε * ‖z - y0‖ ≤ (1 / 4) * ((4 / 3) * (t * ‖L h‖)) := by
      apply mul_le_mul _ hzd (norm_nonneg _) (by positivity)
      exact hLε
    have h3 : ‖L h‖ ≤ lowerD codeM := hLh
    nlinarith [ht0pos']
  simpa [z, y0, L] using hfinal


def plusDir : Facet := (0, ((1 : ℝ), (1 : ℝ)))
def minusDir : Facet := (0, ((1 : ℝ), (-1 : ℝ)))

lemma slackLinL_plus : slackLinL plusDir =
    (0, ((-lowerD codeM), (-lowerD codeM))) := by
  rw [slackLinL_apply]
  simp [plusDir]

lemma slackLinL_minus : slackLinL minusDir =
    (0, ((-lowerD codeM), (lowerD codeM))) := by
  rw [slackLinL_apply]
  simp [minusDir]

lemma slackLinL_plus_norm : ‖slackLinL plusDir‖ ≤ lowerD codeM := by
  have hd := lowerD_pos codeM_pos codeM_quarter
  rw [slackLinL_plus, Prod.norm_def]
  simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd, hd.le]

lemma slackLinL_minus_norm : ‖slackLinL minusDir‖ ≤ lowerD codeM := by
  have hd := lowerD_pos codeM_pos codeM_quarter
  rw [slackLinL_minus, Prod.norm_def]
  simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd, hd.le]

lemma abs_comp_fst_le_norm (p : Facet) : |p.1| ≤ ‖p‖ := by
  have h : ‖p.1‖ ≤ ‖p‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  simpa [Real.norm_eq_abs] using h

lemma abs_comp_snd_fst_le_norm (p : Facet) : |p.2.1| ≤ ‖p‖ := by
  have h1 : ‖p.2.1‖ ≤ ‖p.2‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h2 : ‖p.2‖ ≤ ‖p‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact (by simpa [Real.norm_eq_abs] using h1.trans h2)

lemma abs_comp_snd_snd_le_norm (p : Facet) : |p.2.2| ≤ ‖p‖ := by
  have h1 : ‖p.2.2‖ ≤ ‖p.2‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  have h2 : ‖p.2‖ ≤ ‖p‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact (by simpa [Real.norm_eq_abs] using h1.trans h2)

lemma slackMap_plus_neg :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (slackMap (rootParam δ + t • plusDir)).2.1 ≤ -(2 * lowerD codeM / 3) * t ∧
          (slackMap (rootParam δ + t • plusDir)).2.2 ≤ -(2 * lowerD codeM / 3) * t := by
  have hd := lowerD_pos codeM_pos codeM_quarter
  filter_upwards [slackMap_line_bound (h := plusDir) (by rfl) slackLinL_plus_norm] with δ hδ
  filter_upwards [self_mem_nhdsWithin, hδ] with t htmem ht
  have htpos : 0 < t := htmem
  let w := slackMap (rootParam δ + t • plusDir) - axisRayFacet δ - t • slackLinL plusDir
  have hw : ‖w‖ ≤ (lowerD codeM / 3) * t := ht
  have hcomp1 : |w.2.1| ≤ ‖w‖ := abs_comp_snd_fst_le_norm w
  have hcomp2 : |w.2.2| ≤ ‖w‖ := abs_comp_snd_snd_le_norm w
  have hw1 : (slackMap (rootParam δ + t • plusDir)).2.1 + lowerD codeM * t ≤
      (lowerD codeM / 3) * t := by
    have h := (abs_le.mp (hcomp1.trans hw)).2
    have h' : w.2.1 = (slackMap (rootParam δ + t • plusDir)).2.1 + lowerD codeM * t := by
      simp [w, axisRayFacet, slackLinL_plus]
      ring
    rwa [h'] at h
  have hw2 : (slackMap (rootParam δ + t • plusDir)).2.2 + lowerD codeM * t ≤
      (lowerD codeM / 3) * t := by
    have h := (abs_le.mp (hcomp2.trans hw)).2
    have h' : w.2.2 = (slackMap (rootParam δ + t • plusDir)).2.2 + lowerD codeM * t := by
      simp [w, axisRayFacet, slackLinL_plus]
      ring
    rwa [h'] at h
  constructor <;> nlinarith [hw1, hw2, htpos, hd]

lemma slackMap_minus_sign :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (slackMap (rootParam δ + t • minusDir)).2.1 ≤ -(2 * lowerD codeM / 3) * t ∧
          (2 * lowerD codeM / 3) * t ≤ (slackMap (rootParam δ + t • minusDir)).2.2 := by
  have hd := lowerD_pos codeM_pos codeM_quarter
  filter_upwards [slackMap_line_bound (h := minusDir) (by rfl) slackLinL_minus_norm] with δ hδ
  filter_upwards [self_mem_nhdsWithin, hδ] with t htmem ht
  have htpos : 0 < t := htmem
  let w := slackMap (rootParam δ + t • minusDir) - axisRayFacet δ - t • slackLinL minusDir
  have hw : ‖w‖ ≤ (lowerD codeM / 3) * t := ht
  have hcomp1 : |w.2.1| ≤ ‖w‖ := abs_comp_snd_fst_le_norm w
  have hcomp2 : |w.2.2| ≤ ‖w‖ := abs_comp_snd_snd_le_norm w
  have hw1 : (slackMap (rootParam δ + t • minusDir)).2.1 + lowerD codeM * t ≤
      (lowerD codeM / 3) * t := by
    have h := (abs_le.mp (hcomp1.trans hw)).2
    have h' : w.2.1 = (slackMap (rootParam δ + t • minusDir)).2.1 + lowerD codeM * t := by
      simp [w, axisRayFacet, slackLinL_minus]
      ring
    rwa [h'] at h
  have hw2 : (2 * lowerD codeM / 3) * t ≤
      (slackMap (rootParam δ + t • minusDir)).2.2 := by
    have h := (abs_le.mp (hcomp2.trans hw)).1
    have h' : w.2.2 = (slackMap (rootParam δ + t • minusDir)).2.2 - lowerD codeM * t := by
      simp [w, axisRayFacet, slackLinL_minus]
      ring
    rw [h'] at h
    linarith
  constructor
  · nlinarith [hw1, htpos, hd]
  · nlinarith [hw2, htpos, hd]

end Sphere.Work.M529
