import SphereWork.M612.M2Equiv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M4
open Sphere Sphere.Tasks
open Sphere.Work.M612.M2
open Sphere.Work.M612.M1 (phaseMirror)

/-- Real four-space as the coordinate model of `P2 = (ℝ×ℝ)×(ℝ×ℝ)`. -/
abbrev R4 := Fin 4 → ℝ

/-- The linear map `(q,z) ↦ (q₁,q₂,z₁,z₂)`. -/
def p2ToR4Lin : P2 →ₗ[ℝ] R4 where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  map_add' p r := by
    funext i
    fin_cases i <;> simp
  map_smul' c p := by
    funext i
    fin_cases i <;> simp

/-- The inverse linear map `(q₁,q₂,z₁,z₂) ↦ ((q₁,q₂),(z₁,z₂))`. -/
def r4ToP2Lin : R4 →ₗ[ℝ] P2 where
  toFun x := ((x 0, x 1), (x 2, x 3))
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

def p2EquivLin : P2 ≃ₗ[ℝ] R4 where
  toFun := p2ToR4Lin
  invFun := r4ToP2Lin
  map_add' := p2ToR4Lin.map_add
  map_smul' := p2ToR4Lin.map_smul
  left_inv := by
    intro x
    ext <;> simp [p2ToR4Lin, r4ToP2Lin]
  right_inv := by
    intro p
    funext i
    fin_cases i <;> simp [p2ToR4Lin, r4ToP2Lin]

def p2Equiv : P2 ≃L[ℝ] R4 := p2EquivLin.toContinuousLinearEquiv

@[simp] lemma p2Equiv_apply (p : P2) :
    p2Equiv p = ![p.1.1, p.1.2, p.2.1, p.2.2] := rfl

@[simp] lemma p2Equiv_symm_apply (x : R4) :
    p2Equiv.symm x = ((x 0, x 1), (x 2, x 3)) := rfl

lemma analyticAt_p2_comp_iff (f : P2 → ℝ) :
    AnalyticAt ℝ f 0 ↔ AnalyticAt ℝ (fun x : R4 => f (p2Equiv.symm x)) 0 := by
  constructor
  · intro hf
    have h0 : p2Equiv.symm (0 : R4) = 0 := by simp
    have hf' : AnalyticAt ℝ f (p2Equiv.symm 0) := by simpa [h0] using hf
    simpa [Function.comp_def] using
      hf'.compContinuousLinearMap (u := (p2Equiv.symm : R4 →L[ℝ] P2)) (x := (0 : R4))
  · intro hf
    have h0 : p2Equiv (0 : P2) = 0 := by simp
    have hf' : AnalyticAt ℝ (fun x : R4 => f (p2Equiv.symm x)) (p2Equiv 0) := by
      simpa [h0] using hf
    have h := hf'.compContinuousLinearMap (u := (p2Equiv : P2 →L[ℝ] R4)) (x := (0 : P2))
    simpa [Function.comp_def] using h

/-- Rotation by `a` in the critical plane as a linear map. -/
def turnLin (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (Real.cos a * z.1 - Real.sin a * z.2, Real.sin a * z.1 + Real.cos a * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

/-- Reflection in the critical plane as a linear map. -/
def mirrorLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1, -z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp

def turnCLM (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (turnLin a).toContinuousLinearMap
def mirrorCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := mirrorLin.toContinuousLinearMap

@[simp] lemma turnCLM_apply (a : ℝ) (z : ℝ × ℝ) :
    turnCLM a z = phaseTurn a z := by
  ext <;> simp [turnCLM, turnLin, phaseTurn]

@[simp] lemma mirrorCLM_apply (z : ℝ × ℝ) :
    mirrorCLM z = phaseMirror z := by
  ext <;> simp [mirrorCLM, mirrorLin, phaseMirror]

lemma turnCLM_zero (a : ℝ) : turnCLM a 0 = 0 := by
  ext <;> simp [turnCLM, turnLin]

lemma mirrorCLM_zero : mirrorCLM 0 = 0 := by
  ext <;> simp [mirrorCLM, mirrorLin]

/-- The induced rotation on `P2`, keeping the parameter `q` fixed. -/
def turnP2 (a : ℝ) : P2 →L[ℝ] P2 :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (turnCLM a)

/-- The induced reflection on `P2`, keeping the parameter `q` fixed. -/
def mirrorP2 : P2 →L[ℝ] P2 :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap mirrorCLM

@[simp] lemma turnP2_apply (a : ℝ) (p : P2) :
    turnP2 a p = (p.1, phaseTurn a p.2) := by
  ext <;> simp [turnP2, turnCLM, turnLin, phaseTurn]

@[simp] lemma mirrorP2_apply (p : P2) :
    mirrorP2 p = (p.1, phaseMirror p.2) := by
  ext <;> simp [mirrorP2, mirrorCLM, mirrorLin, phaseMirror]

lemma turnP2_zero (a : ℝ) : turnP2 a 0 = 0 := by
  ext <;> simp [turnP2, turnCLM, phaseTurn]

lemma mirrorP2_zero : mirrorP2 0 = 0 := by
  ext <;> simp [mirrorP2, mirrorCLM, phaseMirror]

/-- Upgrade a slicewise eventual invariance of an analytic germ to an eventual invariance in
the joint variable `(q,z)`. -/
lemma eventually_prod_of_slice_invariance
    {f : P2 → ℝ} (hf : AnalyticAt ℝ f 0)
    (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hT0 : T 0 = 0)
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      f (q, T z) = f (q, z)) :
    ∀ᶠ p : P2 in 𝓝 0, f (p.1, T p.2) = f p := by
  have hana_ev : ∀ᶠ p : P2 in 𝓝 0, AnalyticAt ℝ f p := hf.eventually_analyticAt
  obtain ⟨ρ, hρpos, hana⟩ := Metric.eventually_nhds_iff.mp hana_ev
  have hQ := Filter.eventually_iff_exists_mem.mp hinv
  rcases hQ with ⟨Q, hQmem, hQp⟩
  have hQball : ∃ δq > 0, ball (0 : ℝ × ℝ) δq ⊆ Q := by
    rcases Metric.mem_nhds_iff.mp hQmem with ⟨δq, hδqpos, hsub⟩
    exact ⟨δq, hδqpos, hsub⟩
  rcases hQball with ⟨δq, hδqpos, hQsub⟩
  have hTcont : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖T z‖ < ρ / 2 := by
    have hc : ContinuousAt (fun z : ℝ × ℝ => ‖T z‖) 0 :=
      T.continuous.norm.continuousAt
    have h0 : ‖T 0‖ < ρ / 2 := by simpa [hT0] using (by positivity : (0:ℝ) < ρ/2)
    exact hc.eventually (gt_mem_nhds h0)
  obtain ⟨δT, hδTpos, hδT⟩ := Metric.eventually_nhds_iff.mp hTcont
  let δ : ℝ := min (ρ / 2) δT
  have hδpos : 0 < δ := by positivity
  have hδρ2 : δ ≤ ρ / 2 := min_le_left _ _
  have hδTle : δ ≤ δT := min_le_right _ _
  let R0 : ℝ := min δq δ
  have hR0pos : 0 < R0 := lt_min hδqpos hδpos
  have hρ2pos : 0 < ρ / 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : P2) hR0pos] with p hp
  have hpnorm : ‖p‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hqnorm : ‖p.1‖ < δq := by
    have : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hle : ‖p.1‖ < R0 := lt_of_le_of_lt this hpnorm
    exact lt_of_lt_of_le hle (min_le_left _ _)
  have hqQ : p.1 ∈ Q := hQsub (by simpa [Metric.mem_ball, dist_zero_right] using hqnorm)
  have hzinv : ∀ᶠ z : ℝ × ℝ in 𝓝 0, f (p.1, T z) = f (p.1, z) := hQp p.1 hqQ
  have hAn1 : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => f (p.1, T z)) (ball (0 : ℝ × ℝ) δ) := by
    intro z hz
    have hzn : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hTz : ‖T z‖ < ρ / 2 := by
      have := hδT (by
        show dist z 0 < δT
        rw [dist_zero_right]
        exact lt_of_lt_of_le hzn hδTle)
      simpa using this
    have hqsmall : ‖p.1‖ < ρ / 2 := by
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.1‖ < R0 := lt_of_le_of_lt h1 hpnorm
      have h3 : R0 ≤ δ := min_le_right _ _
      exact lt_of_lt_of_le (lt_of_lt_of_le h2 h3) hδρ2
    have hpt : ‖(p.1, T z)‖ < ρ := by
      rw [Prod.norm_def]
      exact max_lt (by linarith) (by linarith)
    have hAn : AnalyticAt ℝ f (p.1, T z) := hana (by simpa [Metric.mem_ball, dist_zero_right] using hpt)
    have hmap : AnalyticAt ℝ (fun z : ℝ × ℝ => (p.1, T z)) z := by
      have hqconst : AnalyticAt ℝ (fun _ : ℝ × ℝ => p.1) z := analyticAt_const
      have hT : AnalyticAt ℝ (T : (ℝ × ℝ) → (ℝ × ℝ)) z := T.analyticAt z
      exact hqconst.prod hT
    exact AnalyticAt.comp (g := f) (f := fun z : ℝ × ℝ => (p.1, T z)) hAn hmap
  have hAn2 : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => f (p.1, z)) (ball (0 : ℝ × ℝ) δ) := by
    intro z hz
    have hzn : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hqsmall : ‖p.1‖ < ρ / 2 := by
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.1‖ < R0 := lt_of_le_of_lt h1 hpnorm
      have h3 : R0 ≤ δ := min_le_right _ _
      exact lt_of_lt_of_le (lt_of_lt_of_le h2 h3) hδρ2
    have hpt : ‖(p.1, z)‖ < ρ := by
      rw [Prod.norm_def]
      exact max_lt (by linarith) (by linarith)
    have hAn : AnalyticAt ℝ f (p.1, z) := hana (by simpa [Metric.mem_ball, dist_zero_right] using hpt)
    have hmap : AnalyticAt ℝ (fun z : ℝ × ℝ => (p.1, z)) z := by
      have hqconst : AnalyticAt ℝ (fun _ : ℝ × ℝ => p.1) z := analyticAt_const
      exact hqconst.prod (analyticAt_id (𝕜 := ℝ) (E := ℝ × ℝ))
    exact AnalyticAt.comp (g := f) (f := fun z : ℝ × ℝ => (p.1, z)) hAn hmap
  have heqball := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAn1 hAn2
    (isPreconnected_ball (x := (0 : ℝ × ℝ)) (r := δ))
    (by simpa using hδpos) hzinv
  have hp2ball : p.2 ∈ ball (0 : ℝ × ℝ) δ := by
    have h1 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have h2 : ‖p.2‖ < R0 := lt_of_le_of_lt h1 hpnorm
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  exact heqball hp2ball

lemma PsiRed_turn_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    PsiRed hF hpos ∘ turnP2 (Real.pi / 5) =ᶠ[𝓝 (0 : P2)] PsiRed hF hpos := by
  have h := (PsiRed_invariance_dihedral (F := F) hF hpos).1
  have h' := eventually_prod_of_slice_invariance (hf := PsiRed_analytic hF hpos)
    (T := turnCLM (Real.pi / 5)) (turnCLM_zero _) h
  filter_upwards [h'] with p hp
  simpa [Function.comp_def, turnP2_apply] using hp

lemma PsiRed_mirror_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    PsiRed hF hpos ∘ mirrorP2 =ᶠ[𝓝 (0 : P2)] PsiRed hF hpos := by
  have h := (PsiRed_invariance_dihedral (F := F) hF hpos).2
  have h' := eventually_prod_of_slice_invariance (hf := PsiRed_analytic hF hpos)
    (T := mirrorCLM) mirrorCLM_zero h
  filter_upwards [h'] with p hp
  simpa [Function.comp_def, mirrorP2_apply] using hp

end Sphere.Work.M612.M4
