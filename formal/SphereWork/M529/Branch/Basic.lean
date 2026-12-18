import SphereTasks.Part5
import SphereWork.M529.Geo.VertexCap
import SphereWork.M529.Geo.Cap
import SphereWork.M529.Geo.Center
import SphereWork.M529.Geo526.Center
import SphereWork.M529.Numeric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.Numeric

set_option maxHeartbeats 600000

namespace Sphere.Work.M529

/-- Center branch configuration at relaxation δ. -/
def centerZ (δ : ℝ) : Points 7 := gapLine (codeM + δ) 0

/-- Vertex branch configuration at relaxation δ. -/
def vertexZ (δ : ℝ) : Points 7 := gapLine (codeM + δ) (-(vertexWidth δ))

lemma codeM_isRoot_local : isCodeRoot codeM := M517_proved.1

lemma codeM_pos_local : 0 < codeM := by linarith [codeM_isRoot_local.1]

lemma codeM_quarter_local : codeM < 1 / 4 := by linarith [codeM_isRoot_local.2.1]

lemma centerZ_eq_gapPoints (δ : ℝ) :
    centerZ δ = gapPoints (codeM + δ) 0 := by
  unfold centerZ gapLine
  congr 1
  funext i
  fin_cases i <;> simp

lemma vertexZ_eq_gapPoints (δ : ℝ) :
    vertexZ δ = gapPoints (codeM + δ) (vertexGaps δ) := by
  unfold vertexZ
  exact (vertexGaps_line (codeM + δ) δ).symm

lemma centerZ_config_cap :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (centerZ δ) ∧ MaxLe (centerZ δ) (codeM + δ) := by
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local]))
  filter_upwards [hs, self_mem_nhdsWithin] with δ hδ hδpos
  have hm : 0 < codeM + δ := add_pos codeM_pos_local hδpos
  have hq : codeM + δ < 1 / 4 := by linarith
  have hmax : MaxLe (gapPoints (codeM + δ) 0) (codeM + δ) := by
    rw [← centerZ_eq_gapPoints]
    exact Sphere.Proofs.M529Work.Geo526.center_cap (le_add_of_nonneg_right hδpos.le) hq
  have hunit : UnitPoints (gapPoints (codeM + δ) 0) := by
    intro i
    exact Sphere.Proofs.M529Work.Geo.gapPoints_unit hm hq i
  have hcfg : Configuration (gapPoints (codeM + δ) 0) :=
    Sphere.Proofs.M529Work.Geo.configOfCap hunit hmax (by linarith [codeM_quarter_local])
  rw [centerZ_eq_gapPoints]
  exact ⟨hcfg, hmax⟩

lemma vertexZ_config_cap :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (vertexZ δ) ∧ MaxLe (vertexZ δ) (codeM + δ) := by
  filter_upwards [vertex_true_cap, self_mem_nhdsWithin] with δ h hδ
  rw [vertexZ_eq_gapPoints]
  exact h

lemma gapDepth_continuousAt {m a : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    ContinuousAt (fun p : ℝ × ℝ => gapDepth p.1 p.2) (m, a) := by
  let t : ℝ × ℝ → ℝ := fun p => (1 - p.1 ^ 2) * Real.cos (p.2 / 2) ^ 2
  have ht : ContinuousAt t (m, a) := by
    unfold t
    fun_prop
  have hden : t (m, a) + m ^ 2 ≠ 0 := by
    have hc : 0 ≤ Real.cos (a / 2) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ 1 - m ^ 2 := by nlinarith
    have h2 : 0 ≤ (1 - m ^ 2) * Real.cos (a / 2) ^ 2 := mul_nonneg h1 hc
    have h3 : 0 < m ^ 2 := sq_pos_of_pos hm
    dsimp [t]
    linarith
  have hnum : ContinuousAt (fun p : ℝ × ℝ => t p - p.1 ^ 2) (m, a) :=
    ht.sub (by fun_prop)
  have hden' : ContinuousAt (fun p : ℝ × ℝ => t p + p.1 ^ 2) (m, a) :=
    ht.add (by fun_prop)
  change ContinuousAt (fun p : ℝ × ℝ => (t p - p.1 ^ 2) / (t p + p.1 ^ 2)) (m, a)
  exact hnum.div hden' (by simpa using hden)

private lemma polar_continuousAt (z a : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => polar p.1 p.2) (z, a) := by
  unfold polar xyz
  fun_prop

lemma gapPoints_continuousAt {m : ℝ} (hm : 0 < m) (hm1 : m < 1/4) (z : Vec 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => gapPoints p.1 p.2) (m, z) := by
  have hd : ∀ a : ℝ, 0 < 1 - m ^ 2 := by
    intro a; nlinarith [hm, hm1, sq_nonneg m]
  have hgd (a : Fin 3) : ContinuousAt (fun p : ℝ × Vec 3 =>
      gapDepth p.1 (2 * Real.pi / 3 + p.2 a)) (m, z) := by
    have harg : ContinuousAt (fun p : ℝ × Vec 3 => (p.1, (2 * Real.pi / 3 + p.2 a))) (m, z) := by
      fun_prop
    exact ContinuousAt.comp (f := fun p : ℝ × Vec 3 => (p.1, 2 * Real.pi / 3 + p.2 a))
      (g := fun q : ℝ × ℝ => gapDepth q.1 q.2)
      (by simpa using gapDepth_continuousAt (m := m) (a := 2 * Real.pi / 3 + z a) hm (by linarith)) harg
  have hpol (f g : ℝ × Vec 3 → ℝ) (hf : ContinuousAt f (m,z)) (hg : ContinuousAt g (m,z)) :
      ContinuousAt (fun p => polar (f p) (g p)) (m,z) := by
    have h1 : ContinuousAt (fun p => 1 - (f p)^2) (m,z) := by
      exact continuousAt_const.sub (hf.pow 2)
    have hs : ContinuousAt (fun p => Real.sqrt (1 - (f p)^2)) (m,z) := h1.sqrt
    have hcos : ContinuousAt (fun p => Real.cos (g p)) (m,z) :=
      Real.continuous_cos.continuousAt.comp' hg
    have hsin : ContinuousAt (fun p => Real.sin (g p)) (m,z) :=
      Real.continuous_sin.continuousAt.comp' hg
    have hxyz : Continuous (fun q : ℝ × ℝ × ℝ => xyz q.1 q.2.1 q.2.2) := by
      unfold xyz
      fun_prop
    exact hxyz.continuousAt.comp' ((hs.mul hcos).prodMk ((hs.mul hsin).prodMk hf))
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun p : ℝ × Vec 3 => xyz 0 0 1) (m,z)
    fun_prop
  · change ContinuousAt (fun p : ℝ × Vec 3 => polar p.1 0) (m,z)
    exact hpol (fun p => p.1) (fun _ => 0) (by fun_prop) continuousAt_const
  · change ContinuousAt (fun p : ℝ × Vec 3 =>
      polar (-(gapDepth p.1 (2*Real.pi/3 + p.2 0))) ((2*Real.pi/3 + p.2 0)/2)) (m,z)
    exact hpol _ _ (hgd 0).neg (by fun_prop)
  · change ContinuousAt (fun p : ℝ × Vec 3 => polar p.1 (2*Real.pi/3 + p.2 0)) (m,z)
    exact hpol _ _ (by fun_prop) (by fun_prop)
  · change ContinuousAt (fun p : ℝ × Vec 3 =>
      polar (-(gapDepth p.1 (2*Real.pi/3 + p.2 1)))
        ((2*Real.pi/3 + p.2 0) + (2*Real.pi/3 + p.2 1)/2)) (m,z)
    have h0 := gapDepth_sq_le_one hm hm1 (θ := 2*Real.pi/3 + z 1)
    exact hpol _ _ (hgd 1).neg (by fun_prop)
  · change ContinuousAt (fun p : ℝ × Vec 3 =>
      polar p.1 ((2*Real.pi/3 + p.2 0) + (2*Real.pi/3 + p.2 1))) (m,z)
    exact hpol _ _ (by fun_prop) (by fun_prop)
  · change ContinuousAt (fun p : ℝ × Vec 3 =>
      polar (-(gapDepth p.1 (2*Real.pi/3 + p.2 2)))
        ((2*Real.pi/3 + p.2 0) + (2*Real.pi/3 + p.2 1) + (2*Real.pi/3 + p.2 2)/2)) (m,z)
    have h0 := gapDepth_sq_le_one hm hm1 (θ := 2*Real.pi/3 + z 2)
    exact hpol _ _ (hgd 2).neg (by fun_prop)

lemma centerZ_tendsto : Tendsto centerZ (𝓝[>] (0 : ℝ)) (𝓝 optSeven) := by
  have hp : Tendsto (fun δ : ℝ => (codeM + δ, (0 : Vec 3))) (𝓝[>] (0 : ℝ)) (𝓝 (codeM, 0)) := by
    have h : Continuous (fun δ : ℝ => (codeM + δ, (0 : Vec 3))) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun p : ℝ × Vec 3 => gapPoints p.1 p.2) (codeM, 0) :=
    gapPoints_continuousAt codeM_pos_local codeM_quarter_local 0
  have hcomp := hcont.tendsto.comp hp
  have hcomp' : Tendsto (fun δ : ℝ => gapPoints (codeM + δ) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (gapPoints codeM 0)) := by
    simpa only [Function.comp_def] using hcomp
  have hfun : (fun δ : ℝ => gapPoints (codeM + δ) 0) = centerZ := by
    funext δ; exact (centerZ_eq_gapPoints δ).symm
  rw [hfun] at hcomp'
  simpa only [show gapPoints codeM 0 = optSeven from rfl] using hcomp' 

lemma vertexZ_tendsto : Tendsto vertexZ (𝓝[>] (0 : ℝ)) (𝓝 optSeven) := by
  have hpair : Tendsto (fun δ : ℝ => (codeM + δ, facetPoint (vertexWidth δ) (vertexWidth δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (codeM, 0)) :=
    vertex_nearby.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hcont : ContinuousAt (fun p : ℝ × Vec 3 => gapPoints p.1 p.2) (codeM, 0) :=
    gapPoints_continuousAt codeM_pos_local codeM_quarter_local 0
  have hp' : Tendsto (fun δ : ℝ => (codeM + δ, vertexGaps δ)) (𝓝[>] (0 : ℝ)) (𝓝 (codeM, 0)) := hpair
  have hcomp := hcont.tendsto.comp hp'
  have hcomp' : Tendsto (fun δ : ℝ => gapPoints (codeM + δ) (vertexGaps δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (gapPoints codeM 0)) := by
    simpa only [Function.comp_def] using hcomp
  have hfun : (fun δ : ℝ => gapPoints (codeM + δ) (vertexGaps δ)) = vertexZ := by
    funext δ; exact (vertexZ_eq_gapPoints δ).symm
  rw [hfun] at hcomp'
  simpa only [show gapPoints codeM 0 = optSeven from rfl] using hcomp' 

end Sphere.Work.M529
