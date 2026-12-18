import SphereWork.M529.Geo.Smooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped Topology

noncomputable section

private lemma sqrt_analytic_pos {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t :=
  (Real.contDiffAt_sqrt ht.ne').analyticAt

private lemma exp_analytic (t : ℝ) : AnalyticAt ℝ Real.exp t :=
  Real.contDiff_exp.contDiffAt.analyticAt

private def firstR : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private def secondR : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

lemma sectorDepth_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => sectorDepth p.1 p.2) (m,0) := by
  let T : ℝ × ℝ → ℝ := fun p => (1-p.1^2)*(Real.cos (sectorAngle p.2/2))^2
  have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (m,0) := firstR.analyticAt (m,0)
  have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (m,0) := secondR.analyticAt (m,0)
  have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => sectorAngle p.2/2) (m,0) := by
    unfold sectorAngle
    exact (analyticAt_const.add h2).div analyticAt_const (by norm_num)
  have hc := Real.analyticAt_cos.comp ht
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1^2) (m,0) := h1.pow 2
  have hT : AnalyticAt ℝ T (m,0) := (analyticAt_const.sub hs).mul (hc.pow 2)
  have hd : (T (m,0)) + m^2 ≠ 0 := by
    have hm2 : 0 < 1-m^2 := by nlinarith [hm,hm']
    have ht0 : sectorAngle 0/2 = Real.pi/3 := by unfold sectorAngle; ring
    simp only [T, ht0, Real.cos_pi_div_three]
    positivity
  exact (hT.sub hs).div (hT.add hs) hd

lemma sectorRadius_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => sectorRadius p.1 p.2) (m,0) := by
  have hd := sectorDepth_analytic m hm hm'
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => 1-sectorDepth p.1 p.2^2) (m,0) :=
    analyticAt_const.sub (hd.pow 2)
  have hb := pow_lt_pow_left₀ (depth_lt_one hm) (depth_pos hm hm').le
    (show (2 : ℕ) ≠ 0 by decide)
  have hpos : 0 < 1-(sectorDepth m 0)^2 := by
    rw [sectorDepth_zero]
    simpa using sub_pos.mpr hb
  exact (sqrt_analytic_pos hpos).comp_of_eq hs rfl

private lemma real_analytic_div_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → ℝ} {a : W} (h : AnalyticAt ℝ f a) (c : ℝ) :
    AnalyticAt ℝ (fun x => f x/c) a := by
  have he : (fun x => f x/c) = f*(fun _ => c⁻¹) := by
    funext x
    simp only [div_eq_mul_inv,Pi.mul_apply]
  rw [he]
  exact h.mul analyticAt_const

private lemma analytic_softExp (s t : ℝ) : AnalyticAt ℝ (softExp s) t := by
  have hlin : AnalyticAt ℝ (fun x : ℝ => s*x) t := analyticAt_const.mul analyticAt_id
  exact real_analytic_div_const (((exp_analytic (s*t)).comp_of_eq hlin rfl).sub analyticAt_const) s

private abbrev AW := ℝ × Vec 3
private def aM : AW → ℝ := Prod.fst
private def aZ (i : Fin 3) : AW → ℝ := fun p => p.2 i
private def aPair (i : Fin 3) : AW → ℝ×ℝ := fun p => (aM p,aZ i p)
private def aRad : AW → ℝ := upperRadius ∘ aM
private def aDep (i : Fin 3) : AW → ℝ := fun p => sectorDepth (aM p) (aZ i p)
private def aLowRad (i : Fin 3) : AW → ℝ := fun p => sectorRadius (aM p) (aZ i p)
private def aTheta (i : Fin 3) : AW → ℝ := sectorAngle ∘ aZ i
private def aCos (g : AW → ℝ) : AW → ℝ := Real.cos ∘ g
private def aHalf (g : AW → ℝ) : AW → ℝ := fun p => g p/2
private def aUp (i : Fin 3) : AW → ℝ := fun p => sectorUp (aM p) (aZ i p)
private def aNear (i : Fin 3) : AW → ℝ := fun p => sectorNear (aM p) (aZ i p)
private def aLower (i j k : Fin 3) : AW → ℝ :=
  fun p => sectorLower (aM p) (aZ i p) (aZ j p) (aZ k p)
private def aFar (i j k : Fin 3) : AW → ℝ :=
  fun p => sectorFar (aM p) (aZ i p) (aZ j p) (aZ k p)

private lemma aM_analytic (p : AW) : AnalyticAt ℝ aM p :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec 3)).analyticAt p

private lemma aZ_analytic (p : AW) (i : Fin 3) : AnalyticAt ℝ (aZ i) p :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec 3))).analyticAt p

private lemma aPair_analytic (p : AW) (i : Fin 3) : AnalyticAt ℝ (aPair i) p := by
  let M : AW →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec 3)
  let Z : AW →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec 3))
  exact (M.prod Z).analyticAt p

private lemma aRad_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ aRad (m,0) := by
  let p : AW := (m,0)
  let G : AW → ℝ := (fun _ => 1) - aM^2
  have hG : AnalyticAt ℝ G p := analyticAt_const.sub ((aM_analytic p).pow 2)
  have hpos : 0 < G p := by
    change 0 < 1-m^2
    nlinarith [hm,hm']
  change AnalyticAt ℝ (Real.sqrt ∘ G) p
  exact (sqrt_analytic_pos hpos).comp hG

private lemma aDep_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (aDep i) (m,0) := by
  change AnalyticAt ℝ ((fun q : ℝ×ℝ => sectorDepth q.1 q.2) ∘ aPair i) (m,0)
  exact (sectorDepth_analytic m hm hm').comp_of_eq (aPair_analytic (m,0) i) rfl

private lemma aLowRad_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (aLowRad i) (m,0) := by
  change AnalyticAt ℝ ((fun q : ℝ×ℝ => sectorRadius q.1 q.2) ∘ aPair i) (m,0)
  exact (sectorRadius_analytic m hm hm').comp_of_eq (aPair_analytic (m,0) i) rfl

private lemma aTheta_analytic (p : AW) (i : Fin 3) : AnalyticAt ℝ (aTheta i) p := by
  change AnalyticAt ℝ ((fun _ => 2*Real.pi/3) + aZ i) p
  exact analyticAt_const.add (aZ_analytic p i)

private lemma aCos_analytic {p : AW} {g : AW → ℝ} (h : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (aCos g) p := by
  have he : AnalyticAt ℝ Real.cos (g p) := Real.analyticAt_cos
  exact he.comp h

private lemma aHalf_analytic {p : AW} {g : AW→ℝ} (h : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (aHalf g) p := real_analytic_div_const h 2

private lemma aUp_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (aUp i) (m,0) := by
  change AnalyticAt ℝ ((aRad*aRad)*aCos (aTheta i)+aM*aM) (m,0)
  have hr := aRad_analytic m hm hm'
  have hc := aCos_analytic (aTheta_analytic (m,0) i)
  exact ((hr.mul hr).mul hc).add ((aM_analytic (m,0)).mul (aM_analytic (m,0)))

private lemma aNear_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i : Fin 3) :
    AnalyticAt ℝ (aNear i) (m,0) := by
  change AnalyticAt ℝ ((aRad*aLowRad i)*aCos (aHalf (aTheta i)) - aM*aDep i) (m,0)
  have hc := aCos_analytic (aHalf_analytic (aTheta_analytic (m,0) i))
  exact (((aRad_analytic m hm hm').mul (aLowRad_analytic m hm hm' i)).mul hc).sub
    ((aM_analytic (m,0)).mul (aDep_analytic m hm hm' i))

private lemma aLower_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i j k : Fin 3) :
    AnalyticAt ℝ (aLower i j k) (m,0) := by
  change AnalyticAt ℝ (aDep j*aDep k-(aLowRad j*aLowRad k)*aCos (aHalf (aTheta i))) (m,0)
  have hc := aCos_analytic (aHalf_analytic (aTheta_analytic (m,0) i))
  exact ((aDep_analytic m hm hm' j).mul (aDep_analytic m hm hm' k)).sub
    (((aLowRad_analytic m hm hm' j).mul (aLowRad_analytic m hm hm' k)).mul hc)

private lemma aFar_analytic (m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i j k : Fin 3) :
    AnalyticAt ℝ (aFar i j k) (m,0) := by
  change AnalyticAt ℝ (-((aRad*aLowRad i)*aCos (aHalf (aTheta j-aTheta k))) -
    aM*aDep i) (m,0)
  have hθ := (aTheta_analytic (m,0) j).sub (aTheta_analytic (m,0) k)
  have hc := aCos_analytic (aHalf_analytic hθ)
  exact ((((aRad_analytic m hm hm').mul (aLowRad_analytic m hm hm' i)).mul hc).neg).sub
    ((aM_analytic (m,0)).mul (aDep_analytic m hm hm' i))

private def aSoft (s : ℝ) (g : AW → ℝ) : AW → ℝ := softExp s ∘ g
private lemma aSoft_analytic (s : ℝ) {p : AW} {g : AW → ℝ} (h : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (aSoft s g) p := (analytic_softExp s (g p)).comp h

private lemma analytic_sector_eval (s m : ℝ) (hm : 0 < m) (hm' : m < 1/4) (i j k : Fin 3) :
    AnalyticAt ℝ (fun p : AW => sector (softExp s) p.1 (p.2 i) (p.2 j) (p.2 k)) (m,0) := by
  change AnalyticAt ℝ (aSoft s (-aDep i) + aSoft s (aUp i) +
    (fun _ => 2)*aSoft s (aNear i) + aSoft s (aLower i j k) + aSoft s (aFar i j k)) (m,0)
  have h0 := aSoft_analytic s (aDep_analytic m hm hm' i).neg
  have h1 := aSoft_analytic s (aUp_analytic m hm hm' i)
  have h2 := aSoft_analytic s (aNear_analytic m hm hm' i)
  have h3 := aSoft_analytic s (aLower_analytic m hm hm' i j k)
  have h4 := aSoft_analytic s (aFar_analytic m hm hm' i j k)
  exact ((((h0.add h1).add (analyticAt_const.mul h2)).add h3).add h4)

lemma reducedEnergy_analytic (s m : ℝ) (hm : 0 < m) (hm' : m < 1/4) :
    AnalyticAt ℝ (reducedEnergy s) (m,0) := by
  let L : (ℝ × Vec 3) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec 3)
  have hL := L.analyticAt (m,(0 : Vec 3))
  have h0 : AnalyticAt ℝ (fun p : ℝ × Vec 3 => 3*softExp s p.1) (m,0) :=
    analyticAt_const.mul ((analytic_softExp s m).comp_of_eq hL rfl)
  let part (i j k : Fin 3) : (ℝ × Vec 3) → ℝ :=
    fun p => sector (softExp s) p.1 (p.2 i) (p.2 j) (p.2 k)
  have h01 : AnalyticAt ℝ (part 0 1 2) (m,0) := analytic_sector_eval s m hm hm' 0 1 2
  have h12 : AnalyticAt ℝ (part 1 2 0) (m,0) := analytic_sector_eval s m hm hm' 1 2 0
  have h20 : AnalyticAt ℝ (part 2 0 1) (m,0) := analytic_sector_eval s m hm hm' 2 0 1
  have he : reducedEnergy s =
      (fun p : ℝ × Vec 3 => 3*softExp s p.1) + part 0 1 2 + part 1 2 0 + part 2 0 1 := rfl
  rw [he]
  exact ((h0.add h01).add h12).add h20

private lemma nonactive_at_center :
    -sectorDepth codeM 0 < codeM ∧ sectorUp codeM 0 < codeM ∧
    sectorFar codeM 0 0 0 < codeM ∧ 0 < Real.cos (sectorAngle 0/2) := by
  have hm := codeM_pos
  have hq := codeM_quarter
  have hb : sectorDepth codeM 0 = depth codeM := by
    simp only [sectorDepth,sectorAngle,add_zero,depth]
  have hdp : 0 < depth codeM := depth_pos hm hq
  have hcos : Real.cos (sectorAngle 0) = -(1/2) := by
    rw [show sectorAngle 0 = Real.pi-Real.pi/3 by unfold sectorAngle; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hhalf : Real.cos (sectorAngle 0/2) = 1/2 := by
    rw [show sectorAngle 0/2 = Real.pi/3 by unfold sectorAngle; ring, Real.cos_pi_div_three]
  have hR : (upperRadius codeM)^2 = 1-codeM^2 := Real.sq_sqrt (by nlinarith only [hm,hq])
  have hprod : 0 ≤ upperRadius codeM*sectorRadius codeM 0 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hb]
    linarith only [hdp,hm]
  · rw [sectorUp,hcos,← sq,hR]
    nlinarith only [hm,hq]
  · rw [sectorFar,sub_self,zero_div,Real.cos_zero,mul_one,hb]
    nlinarith only [hprod,hdp,hm]
  · rw [hhalf]
    norm_num

/-- The nine inactive edges and the positive-half-cosine normalization
    retain their inequalities in an actual neighborhood, not only asymptotically. -/
lemma nonactive_gap_nearby :
    ∀ᶠ p : ℝ×Vec 3 in 𝓝 (codeM,(0 : Vec 3)),
      0 < p.1 ∧ p.1 < 1/4 ∧
      (∀ i : Fin 3, -sectorDepth p.1 (p.2 i) < p.1) ∧
      (∀ i : Fin 3, sectorUp p.1 (p.2 i) < p.1) ∧
      (∀ i j k : Fin 3, sectorFar p.1 (p.2 i) (p.2 j) (p.2 k) < p.1) ∧
      (∀ i : Fin 3, 0 < Real.cos (sectorAngle (p.2 i)/2)) := by
  let p₀ : AW := (codeM,0)
  have hp : Tendsto aM (𝓝 p₀) (𝓝 (aM p₀)) :=
    (aM_analytic p₀).continuousAt.tendsto
  have hl : ∀ᶠ p in 𝓝 p₀, (0 : ℝ) < aM p :=
    tendsto_const_nhds.eventually_lt hp codeM_pos
  have hr : ∀ᶠ p in 𝓝 p₀, aM p < (1/4 : ℝ) :=
    hp.eventually_lt tendsto_const_nhds codeM_quarter
  have hd : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin 3, -aDep i p < aM p := by
    refine eventually_all.mpr fun i => ?_
    have hb : -aDep i p₀ < aM p₀ := nonactive_at_center.1
    exact ((aDep_analytic codeM codeM_pos codeM_quarter i).neg.continuousAt.tendsto).eventually_lt hp hb
  have hu : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin 3, aUp i p < aM p := by
    refine eventually_all.mpr fun i => ?_
    have hb : aUp i p₀ < aM p₀ := nonactive_at_center.2.1
    exact ((aUp_analytic codeM codeM_pos codeM_quarter i).continuousAt.tendsto).eventually_lt hp hb
  have hf : ∀ᶠ p in 𝓝 p₀, ∀ i j k : Fin 3, aFar i j k p < aM p := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    have hb : aFar i j k p₀ < aM p₀ := nonactive_at_center.2.2.1
    exact ((aFar_analytic codeM codeM_pos codeM_quarter i j k).continuousAt.tendsto).eventually_lt hp hb
  have hc : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin 3, 0 < aCos (aHalf (aTheta i)) p := by
    refine eventually_all.mpr fun i => ?_
    have hb : 0 < aCos (aHalf (aTheta i)) p₀ := nonactive_at_center.2.2.2
    exact tendsto_const_nhds.eventually_lt
      (aCos_analytic (aHalf_analytic (aTheta_analytic p₀ i))).continuousAt.tendsto hb
  filter_upwards [hl,hr,hd,hu,hf,hc] with p hpl hpr hpd hpu hpf hpc
  exact ⟨hpl,hpr,hpd,hpu,hpf,hpc⟩

lemma lowerChord_analytic_at_center (i : Fin 3) :
    AnalyticAt ℝ (fun p : ℝ×Vec 3 => lowerChord p.1 p.2 i) (codeM,0) := by
  change AnalyticAt ℝ (aLower i (i+1) (i+2)) (codeM,0)
  exact aLower_analytic codeM codeM_pos codeM_quarter i (i+1) (i+2)

end

end Sphere.Proofs.M529Work.Geo
