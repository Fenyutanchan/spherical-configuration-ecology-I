import SphereWork.M529.Geo.SlackDescent
import SphereWork.M529.Geo.GlobalGlue

namespace Sphere.Proofs.M529Work.M2Vertex

open Sphere Sphere.Tasks Sphere.Proofs.M529Work.Geo Filter Set
open scoped BigOperators Topology

noncomputable section

private lemma facetEnergy_eq_gap (s : ℝ) (p : Facet) :
    facetEnergy s p =
      Energy (dot (softExp s)) (gapPoints (codeM+p.1) (facetPoint p.2.1 p.2.2)) := by
  rw [facetEnergy,liftBase_apply,facetLift_apply]
  exact (gapEnergy_reduced _ _ _ (facetPoint_sum _ _)).symm

private lemma facet_normalized_dist {δ : ℝ} (hδ : 0 < δ) (z : Vec 3) :
    ‖δ⁻¹ • ((δ,(z 1,z 2)) : Facet)-mirrorUnit‖ ≤ ‖δ⁻¹ • z-idealVertex sevenL 0‖ := by
  have hx := norm_le_pi_norm (δ⁻¹ • z-idealVertex sevenL 0) 1
  have hy := norm_le_pi_norm (δ⁻¹ • z-idealVertex sevenL 0) 2
  have hx' : ‖δ⁻¹*z 1-sevenL‖ ≤ ‖δ⁻¹ • z-idealVertex sevenL 0‖ := by
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,idealVertex,
      if_neg (by decide : (1 : Fin 3) ≠ 0)] using hx
  have hy' : ‖δ⁻¹*z 2-sevenL‖ ≤ ‖δ⁻¹ • z-idealVertex sevenL 0‖ := by
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,idealVertex,
      if_neg (by decide : (2 : Fin 3) ≠ 0)] using hy
  rw [Prod.norm_def,Prod.norm_def]
  change max ‖δ⁻¹*δ-1‖ (max ‖δ⁻¹*z 1-sevenL‖ ‖δ⁻¹*z 2-sevenL‖) ≤ _
  rw [inv_mul_cancel₀ hδ.ne',sub_self,norm_zero]
  exact max_le (norm_nonneg _) (max_le hx' hy')

private lemma local_mirror_no_positive_slack {s : ℝ} (hA : sevenCoef 2 s codeM < 0) :
    ∃ η : ℝ, 0 < η ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ i, z i) = 0 →
        ‖δ⁻¹ • z-idealVertex sevenL 0‖ < η →
        capMin (softExp s) (codeM+δ) (gapPoints (codeM+δ) z) →
        z = vertexGaps δ := by
  obtain ⟨a,ηg,ha,hηg,hgrad⟩ := gradient_cone_near_mirror hA
  obtain ⟨ηt,hηt,hthird⟩ := facetThird_model_neg
  let D := lowerD codeM
  have hD : 0 < D := lowerD_pos codeM_pos codeM_quarter
  have hEZ : 0 < 1/(16*D) := div_pos one_pos (mul_pos (by norm_num) hD)
  obtain ⟨rI,hrI,hI⟩ := inverse_two_point hEZ
  obtain ⟨rR,hrR,hR⟩ := Metric.eventually_nhds_iff_ball.mp slack_inverse_right
  let r := min rI rR
  have hr : 0 < r := lt_min hrI hrR
  have hright (y : Facet) (hy : ‖y‖ < r) : slackMap (slackInverse y) = y := by
    apply hR
    rw [Metric.mem_ball,dist_zero_right]
    exact hy.trans_le (min_le_right _ _)
  have hinv (y w : Facet) (hy : ‖y‖ < r) (hw : ‖w‖ < r) :
      ‖slackInverse w-slackInverse y-inverseLinear (w-y)‖ ≤
        (1/(16*D))*‖w-y‖ :=
    hI y w (hy.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  have hslim : Tendsto slackMap (𝓝 (0 : Facet)) (𝓝 0) := by
    simpa only [slackMap_zero] using slackMap_continuousAt_zero.tendsto
  have hsmallY : ∀ᶠ p in 𝓝 (0 : Facet), ‖slackMap p‖ < r := by
    have hy := hslim.eventually (Metric.ball_mem_nhds (0 : Facet) hr)
    filter_upwards [hy] with p hp
    rwa [dist_zero_right] at hp
  have hlift0 : liftBase 0 = (codeM,(0 : Vec 3)) := by simp [liftBase]
  have hlift : Tendsto liftBase (𝓝 (0 : Facet)) (𝓝 (codeM,(0 : Vec 3))) := by
    rw [← hlift0]
    exact (continuous_const.add facetLift.continuous).continuousAt.tendsto
  have hgood := slack_inverse_left.and (hsmallY.and (hlift.eventually eventual_gap_feasible))
  obtain ⟨rp,hrp,hgoodBall⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  let B := ‖mirrorUnit‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  let η := min 1 (min ηg ηt)
  refine ⟨η,lt_min one_pos (lt_min hηg hηt),?_⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < rp/B :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hrp hB))
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  filter_upwards [hgrad,hthird,hsmall,self_mem_nhdsWithin,rootParam_symmetric.filter_mono hsub]
    with δ hgd htd hδB hδ hsymmetric
  have hδp : 0 < δ := hδ
  have hball (p : Facet) (hp : ‖δ⁻¹ • p-mirrorUnit‖ < η) : p ∈ Metric.ball (0 : Facet) rp := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_of_scaled_close hδp (hp.le.trans (min_le_left _ _))).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hδB)
  intro z hz hnorm hMin
  let p : Facet := (δ,(z 1,z 2))
  have hzP : facetPoint p.2.1 p.2.2 = z := facetPoint_of_sum z hz
  have hp : p.1 = δ := rfl
  have hnear : ‖δ⁻¹ • p-mirrorUnit‖ < η :=
    (facet_normalized_dist hδp z).trans_lt hnorm
  have hpηg : ‖δ⁻¹ • p-mirrorUnit‖ < ηg :=
    hnear.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hdiff,hx₁,hx₂,hy₁,hy₂⟩ := hgd p hpηg
  obtain ⟨hleft,hY,_⟩ := hgoodBall p (hball p hnear)
  have hS (i : Fin 3) : 0 ≤ -movingLowerGap codeM i (facetLift p) := by
    have H := lowerChord_le_of_cap hz hMin.2.1 i
    rw [facetLift_apply,movingLowerGap]
    change 0 ≤ -(lowerChord (codeM+p.1) (facetPoint p.2.1 p.2.2) i-(codeM+p.1))
    rw [hp,hzP]
    linarith only [H]
  have hslack : 0 ≤ (slackMap p).2.1 ∧ 0 ≤ (slackMap p).2.2 := ⟨hS 1,hS 2⟩
  have imposible (left : Bool)
      (hpos : 0 < if left then (slackMap p).2.1 else (slackMap p).2.2) : False := by
    obtain ⟨p',hp',hnear',h1,h2,hBetter⟩ :=
      exists_decreasing_pulse hδp ha hp hnear hdiff hx₁ hx₂ hy₁ hy₂ hY hleft hright hinv
        left hpos hslack
    let z' := facetPoint p'.2.1 p'.2.2
    have hz' : (∑ i, z' i) = 0 := facetPoint_sum _ _
    have hthird' := htd p' (hnear'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h0 : lowerChord (codeM+δ) z' 0 ≤ codeM+δ := by
      rw [facetThird,movingLowerGap,facetLift_apply] at hthird'
      change lowerChord (codeM+p'.1) z' 0-(codeM+p'.1) < 0 at hthird'
      rw [hp'] at hthird'
      linarith only [hthird']
    have h1' : lowerChord (codeM+δ) z' 1 ≤ codeM+δ := by
      change 0 ≤ -movingLowerGap codeM 1 (facetLift p') at h1
      rw [movingLowerGap,facetLift_apply] at h1
      change 0 ≤ -(lowerChord (codeM+p'.1) z' 1-(codeM+p'.1)) at h1
      rw [hp'] at h1
      linarith only [h1]
    have h2' : lowerChord (codeM+δ) z' 2 ≤ codeM+δ := by
      change 0 ≤ -movingLowerGap codeM 2 (facetLift p') at h2
      rw [movingLowerGap,facetLift_apply] at h2
      change 0 ≤ -(lowerChord (codeM+p'.1) z' 2-(codeM+p'.1)) at h2
      rw [hp'] at h2
      linarith only [h2]
    have hLow (i : Fin 3) : lowerChord (codeM+δ) z' i ≤ codeM+δ := by
      fin_cases i
      · exact h0
      · exact h1'
      · exact h2'
    have hnew := (hgoodBall p' (hball p' hnear')).2.2
    rw [liftBase_apply,facetLift_apply,hp'] at hnew
    obtain ⟨hc',hm'⟩ := hnew hz' hLow
    have hcompare := hMin.2.2 (gapPoints (codeM+δ) z') hc' hm'
    rw [facetEnergy_eq_gap,facetEnergy_eq_gap,hp',hp,hzP] at hBetter
    exact hBetter.not_ge hcompare
  have h1 : (slackMap p).2.1 = 0 :=
    le_antisymm (le_of_not_gt (fun h => imposible true h)) hslack.1
  have h2 : (slackMap p).2.2 = 0 :=
    le_antisymm (le_of_not_gt (fun h => imposible false h)) hslack.2
  have hm : slackMap p = (δ,(0,0)) := by
    apply Prod.ext
    · exact hp
    · exact Prod.ext h1 h2
  have hpRoot : p = rootParam δ := by
    calc
      p = slackInverse (slackMap p) := hleft.symm
      _ = slackInverse (δ,(0,0)) := congrArg slackInverse hm
      _ = rootParam δ := rfl
  have hEq := congrArg (fun q : Facet => facetPoint q.2.1 q.2.2) (hpRoot.trans hsymmetric)
  exact hzP.symm.trans hEq

theorem verifiedM527_vertexWidth (hM522 : M522) (hM523 : M523) (hM525 : M525) : M527 := by
  intro s hs hslow
  have hA : sevenCoef 2 s codeM < 0 := ((hM523.2.2.2 s hs).1).mpr hslow
  obtain ⟨η,hη,hloc⟩ := local_mirror_no_positive_slack hA
  refine ⟨vertexWidth,vertexWidth_lim,?_⟩
  filter_upwards [vertexWidth_positive,global_of_local_mirror hM522 hM523 hs hslow hη hloc] with δ hp hg
  exact ⟨hp,fun X _ => hg X⟩

theorem vertexWidth_classification (hM522 : M522) (hM523 : M523) (hM525 : M525) :
    ∀ s : ℝ, 0 < s → s < sevenThreshold → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < vertexWidth δ ∧
      ∀ X : Points 7, Configuration X →
        (capMin (softExp s) (codeM + δ) X ↔
          shape X = shape (gapLine (codeM + δ) (-vertexWidth δ))) := by
  intro s hs hslow
  have hA : sevenCoef 2 s codeM < 0 := ((hM523.2.2.2 s hs).1).mpr hslow
  obtain ⟨η,hη,hloc⟩ := local_mirror_no_positive_slack hA
  filter_upwards [vertexWidth_positive, global_of_local_mirror hM522 hM523 hs hslow hη hloc] with δ hp hg
  exact ⟨hp, fun X _ => hg X⟩

end

end Sphere.Proofs.M529Work.M2Vertex
