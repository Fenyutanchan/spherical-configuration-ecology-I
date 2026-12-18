import SphereTasks.Part5
import SphereWork.M529.Geo.FeasibleGap
import SphereWork.M529.Geo.SlackChart
import SphereWork.M529.Geo.VertexCap
import SphereWork.M529.Numeric.M517
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Sphere.Proofs.M529Work.M2Types

open Sphere Sphere.Tasks Sphere.Proofs.M529Work.Geo
open Filter Topology
open scoped RealInnerProductSpace BigOperators

noncomputable section

lemma contAt_gapDepth {α : Type*} [TopologicalSpace α] {f g : α → ℝ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < f x) (hlt : f x < 1) :
    ContinuousAt (fun y => gapDepth (f y) (g y)) x := by
  unfold gapDepth
  have hnum : ContinuousAt (fun y => (1 - f y ^ 2) * Real.cos (g y / 2) ^ 2 - f y ^ 2) x := by fun_prop
  have hden : ContinuousAt (fun y => (1 - f y ^ 2) * Real.cos (g y / 2) ^ 2 + f y ^ 2) x := by fun_prop
  refine hnum.div hden ?_
  have hc : 0 ≤ Real.cos (g x/2)^2 := sq_nonneg _
  have h1 : 0 < 1 - (f x)^2 := by nlinarith [hpos, hlt]
  have h2 : 0 ≤ (1-f x^2)*Real.cos (g x/2)^2 := mul_nonneg h1.le hc
  have hp : 0 < (1 - f x ^ 2) * Real.cos (g x / 2) ^ 2 + f x ^ 2 := by
    nlinarith [sq_pos_of_pos hpos]
  exact hp.ne'

lemma continuousAt_sectorDepth (i : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorDepth (codeM + p.1) (p.2 i)) 0 := by
  unfold sectorDepth sectorAngle
  refine contAt_gapDepth (f := fun p : ℝ × Vec 3 => codeM + p.1)
    (g := fun p : ℝ × Vec 3 => 2 * Real.pi / 3 + p.2 i) (x := 0) ?_ ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · show 0 < codeM + (0 : ℝ × Vec 3).1
    simp only [Prod.fst_zero, add_zero]
    exact codeM_pos
  · show codeM + (0 : ℝ × Vec 3).1 < 1
    simp only [Prod.fst_zero, add_zero]
    have hq := codeM_quarter
    have h1 : (1:ℝ)/4 < 1 := by norm_num
    linarith

lemma continuousAt_sectorAngle (i : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorAngle (p.2 i)) 0 := by
  unfold sectorAngle
  fun_prop

lemma continuousAt_upperRadius :
    ContinuousAt (fun p : ℝ × Vec 3 => upperRadius (codeM + p.1)) 0 := by
  unfold upperRadius
  have h1 : ContinuousAt (fun p : ℝ × Vec 3 => codeM + p.1) 0 := by fun_prop
  exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (h1.pow 2))

lemma continuousAt_sectorRadius (i : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorRadius (codeM + p.1) (p.2 i)) 0 := by
  unfold sectorRadius
  have hd := continuousAt_sectorDepth i
  exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hd.pow 2))

lemma continuousAt_sectorUp (i : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorUp (codeM + p.1) (p.2 i)) 0 := by
  unfold sectorUp
  have hu := continuousAt_upperRadius
  have ha := (continuousAt_sectorAngle i).div_const 2
  have hc : ContinuousAt (fun p : ℝ × Vec 3 => Real.cos (sectorAngle (p.2 i))) 0 :=
    Real.continuous_cos.continuousAt.comp (continuousAt_sectorAngle i)
  exact (hu.mul hu).mul hc |>.add (by fun_prop : ContinuousAt (fun p : ℝ × Vec 3 => (codeM + p.1) * (codeM + p.1)) 0)

lemma continuousAt_sectorNear (i : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorNear (codeM + p.1) (p.2 i)) 0 := by
  unfold sectorNear
  have hu := continuousAt_upperRadius
  have hr := continuousAt_sectorRadius i
  have hd := continuousAt_sectorDepth i
  have hh := (continuousAt_sectorAngle i).div_const 2
  have hc : ContinuousAt (fun p : ℝ × Vec 3 => Real.cos (sectorAngle (p.2 i) / 2)) 0 :=
    Real.continuous_cos.continuousAt.comp hh
  have h1 : ContinuousAt (fun p : ℝ × Vec 3 => upperRadius (codeM + p.1) * sectorRadius (codeM + p.1) (p.2 i)) 0 := hu.mul hr
  have h2 : ContinuousAt (fun p : ℝ × Vec 3 => (codeM + p.1) * sectorDepth (codeM + p.1) (p.2 i)) 0 := by fun_prop
  exact (h1.mul hc).sub h2

lemma continuousAt_sectorLower (i j k : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorLower (codeM + p.1) (p.2 i) (p.2 j) (p.2 k)) 0 := by
  unfold sectorLower
  have hdj := continuousAt_sectorDepth j
  have hdk := continuousAt_sectorDepth k
  have hrj := continuousAt_sectorRadius j
  have hrk := continuousAt_sectorRadius k
  have hh := (continuousAt_sectorAngle i).div_const 2
  have hc : ContinuousAt (fun p : ℝ × Vec 3 => Real.cos (sectorAngle (p.2 i) / 2)) 0 :=
    Real.continuous_cos.continuousAt.comp hh
  exact (hdj.mul hdk).sub ((hrj.mul hrk).mul hc)

lemma continuousAt_sectorFar (i j k : Fin 3) :
    ContinuousAt (fun p : ℝ × Vec 3 => sectorFar (codeM + p.1) (p.2 i) (p.2 j) (p.2 k)) 0 := by
  unfold sectorFar
  have hu := continuousAt_upperRadius
  have hri := continuousAt_sectorRadius i
  have hdi := continuousAt_sectorDepth i
  have haj := continuousAt_sectorAngle j
  have hak := continuousAt_sectorAngle k
  have hh : ContinuousAt (fun p : ℝ × Vec 3 => (sectorAngle (p.2 j) - sectorAngle (p.2 k)) / 2) 0 :=
    (haj.sub hak).div_const 2
  have hc : ContinuousAt (fun p : ℝ × Vec 3 => Real.cos ((sectorAngle (p.2 j) - sectorAngle (p.2 k)) / 2)) 0 :=
    Real.continuous_cos.continuousAt.comp hh
  have h1 : ContinuousAt (fun p : ℝ × Vec 3 => -(upperRadius (codeM + p.1) * sectorRadius (codeM + p.1) (p.2 i) * Real.cos ((sectorAngle (p.2 j) - sectorAngle (p.2 k)) / 2))) 0 :=
    (((hu.mul hri).mul hc).neg)
  have h2 : ContinuousAt (fun p : ℝ × Vec 3 => (codeM + p.1) * sectorDepth (codeM + p.1) (p.2 i)) 0 := by fun_prop
  exact h1.sub h2

/-! ### Numeric bounds near the coding value -/

lemma codeM_bounds : 0.21 < codeM ∧ codeM < 0.211 := by
  have h := Sphere.Proofs.M529Work.Geo.codeM_isRoot
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

lemma sqrt_gt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : a^2 < x^2) :
    a < x := by
  by_contra hle
  push Not at hle
  nlinarith

lemma depth_bounds_center {M : ℝ} (h1 : 0.21 < M) (h2 : M < 0.211) :
    0.68 < depth M ∧ depth M < 0.689 := by
  rw [depth_formula]
  have hd : 0 < 1 + 3*M^2 := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith [sq_nonneg M]
  · rw [div_lt_iff₀ hd]; nlinarith [sq_nonneg M]

lemma up_bounds_center {M : ℝ} (h1 : 0.21 < M) (h2 : M < 0.211) :
    -0.5 < (3*M^2 - 1)/2 ∧ (3*M^2 - 1)/2 < -0.42 := by
  constructor <;> nlinarith [sq_nonneg M]

lemma far_lt_center {M : ℝ} (h1 : 0.21 < M) (h2 : M < 0.211) :
    -M * depth M - Real.sqrt (1 - M^2) * Real.sqrt (1 - depth M^2) < -0.85 := by
  obtain ⟨hb1,hb2⟩ := depth_bounds_center h1 h2
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < depth M := by linarith
  have hM2 : 0 < 1 - M^2 := by nlinarith
  have hb2' : 0 < 1 - depth M^2 := by nlinarith
  have hr2 : Real.sqrt (1 - M^2)^2 = 1 - M^2 := Real.sq_sqrt hM2.le
  have hR2 : Real.sqrt (1 - depth M^2)^2 = 1 - depth M^2 := Real.sq_sqrt hb2'.le
  have hr_gt : 0.977 < Real.sqrt (1 - M^2) := by
    apply sqrt_gt_of_sq_lt (by norm_num) (Real.sqrt_nonneg _)
    rw [hr2]; nlinarith
  have hR_gt : 0.724 < Real.sqrt (1 - depth M^2) := by
    apply sqrt_gt_of_sq_lt (by norm_num) (Real.sqrt_nonneg _)
    rw [hR2]; nlinarith
  have hprod : 0.7073 < Real.sqrt (1-M^2) * Real.sqrt (1-depth M^2) := by
    have := mul_lt_mul'' hr_gt hR_gt (by norm_num : (0:ℝ) ≤ 0.977) (by norm_num : (0:ℝ) ≤ 0.724)
    norm_num at this
    linarith
  have hMb : 0.1428 < M*depth M := by nlinarith
  linarith

lemma low_bounds_center {M : ℝ} (h1 : 0.21 < M) (h2 : M < 0.211) :
    0.04 < (3*depth M^2 - 1)/2 := by
  obtain ⟨hb1,_⟩ := depth_bounds_center h1 h2
  nlinarith

lemma depth_decrease_center {a M : ℝ} (ha : 0 ≤ a) (h : a ≤ M) :
    depth M ≤ depth a := by
  rw [depth_formula, depth_formula]
  have hda : 0 < 1 + 3*a^2 := by positivity
  have hdM : 0 < 1 + 3*M^2 := by positivity
  apply (div_le_div_iff₀ hdM hda).2
  have hs := pow_le_pow_left₀ ha h 2
  nlinarith only [hs, hda, hdM]

lemma low_lt_M {M : ℝ} (hbase : codeM ≤ M) (hM' : M < 1/4) :
    (3*depth M^2 - 1)/2 ≤ codeM := by
  have hde := depth_decrease_center codeM_pos.le hbase
  have hMpos : 0 < M := codeM_pos.trans_le hbase
  have h1 : 0 ≤ depth M := (Sphere.Proofs.M529Work.Geo.depth_pos hMpos hM').le
  have hh := pow_le_pow_left₀ h1 hde 2
  have hv := Sphere.Proofs.M529Work.Geo.centerLower_code
  nlinarith only [hh, hv, hbase]

/-! ### Vertex path continuity -/

lemma facetPoint_zero : facetPoint (0:ℝ) 0 = (0 : Vec 3) := by
  funext i
  fin_cases i <;> simp [facetPoint]

lemma continuousAt_facetPoint_pair :
    ContinuousAt (fun p : ℝ × ℝ => facetPoint p.1 p.2) 0 := by
  unfold facetPoint
  fun_prop

lemma tendsto_vertex_path {w : ℝ → ℝ}
    (hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => (δ, facetPoint (w δ) (w δ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hfac : Tendsto (fun δ : ℝ => facetPoint (w δ) (w δ)) (𝓝[>] (0:ℝ)) (𝓝 (0:Vec 3)) := by
    have h := continuousAt_facetPoint_pair.tendsto.comp (hw0.prodMk_nhds hw0)
    simpa [Function.comp_def, facetPoint_zero] using h
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact hid.prodMk_nhds hfac

lemma tendsto_vertex_sectorDepth (i : Fin 3) {w : ℝ → ℝ}
    (hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => sectorDepth (codeM + δ) (facetPoint (w δ) (w δ) i))
      (𝓝[>] (0:ℝ)) (𝓝 (sectorDepth codeM 0)) := by
  have h := (continuousAt_sectorDepth i).tendsto.comp (tendsto_vertex_path hw0)
  simpa [Function.comp_def, Prod.fst_zero] using h

lemma tendsto_vertex_sectorUp (i : Fin 3) {w : ℝ → ℝ}
    (hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => sectorUp (codeM + δ) (facetPoint (w δ) (w δ) i))
      (𝓝[>] (0:ℝ)) (𝓝 (sectorUp codeM 0)) := by
  have h := (continuousAt_sectorUp i).tendsto.comp (tendsto_vertex_path hw0)
  simpa [Function.comp_def, Prod.fst_zero] using h

lemma tendsto_vertex_sectorFar (i j k : Fin 3) {w : ℝ → ℝ}
    (hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => sectorFar (codeM + δ) (facetPoint (w δ) (w δ) i)
        (facetPoint (w δ) (w δ) j) (facetPoint (w δ) (w δ) k))
      (𝓝[>] (0:ℝ)) (𝓝 (sectorFar codeM 0 0 0)) := by
  have h := (continuousAt_sectorFar i j k).tendsto.comp (tendsto_vertex_path hw0)
  simpa [Function.comp_def, Prod.fst_zero] using h

lemma tendsto_vertex_sectorLower (i j k : Fin 3) {w : ℝ → ℝ}
    (hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => sectorLower (codeM + δ) (facetPoint (w δ) (w δ) i)
        (facetPoint (w δ) (w δ) j) (facetPoint (w δ) (w δ) k))
      (𝓝[>] (0:ℝ)) (𝓝 (sectorLower codeM 0 0 0)) := by
  have h := (continuousAt_sectorLower i j k).tendsto.comp (tendsto_vertex_path hw0)
  simpa [Function.comp_def, Prod.fst_zero] using h

/-! ### Slope and strict third lower gap for the mirror branch -/

lemma tendsto_w_zero {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun δ : ℝ => (w δ / δ) * δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := hw.mul hδ
    simpa using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact div_mul_cancel₀ _ (ne_of_gt hδ)

lemma tendsto_slope_comp {F : ℝ × Vec 3 → ℝ} {d : (ℝ × Vec 3) →L[ℝ] ℝ}
    (hF : HasFDerivAt F d 0)
    {g : ℝ → ℝ × Vec 3} {v : ℝ × Vec 3}
    (hglim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0))
    (hslope : Tendsto (fun δ : ℝ => δ⁻¹ • g δ) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    Tendsto (fun δ : ℝ => δ⁻¹ • (F (g δ) - F 0)) (𝓝[>] (0:ℝ)) (𝓝 (d v)) := by
  have h := (hF.hasFDerivWithinAt (s := Set.univ)).lim (l := 𝓝[>] (0:ℝ))
    (c := fun δ : ℝ => δ⁻¹) (d := g) (v := v) hglim (by simp) hslope
  simpa using h

lemma facetPoint_diag_smul (w : ℝ) :
    facetPoint w w = w • facetPoint (1:ℝ) 1 := by
  funext i
  fin_cases i <;> simp [facetPoint] <;> ring

lemma tendsto_vertex_scaled_path {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    Tendsto (fun δ : ℝ => δ⁻¹ • ((δ, facetPoint (w δ) (w δ)) : ℝ × Vec 3))
      (𝓝[>] (0:ℝ)) (𝓝 ((1, facetPoint sevenL sevenL) : ℝ × Vec 3)) := by
  have hfac : Tendsto (fun δ : ℝ => δ⁻¹ • facetPoint (w δ) (w δ))
      (𝓝[>] (0:ℝ)) (𝓝 (facetPoint sevenL sevenL)) := by
    have h1 : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL) := hw
    have h2 : Tendsto (fun δ : ℝ => (w δ / δ) • facetPoint (1:ℝ) 1)
        (𝓝[>] (0:ℝ)) (𝓝 (sevenL • facetPoint (1:ℝ) 1)) := h1.smul tendsto_const_nhds
    have heq : (fun δ : ℝ => (w δ / δ) • facetPoint (1:ℝ) 1) =ᶠ[𝓝[>] (0:ℝ)]
        fun δ : ℝ => δ⁻¹ • facetPoint (w δ) (w δ) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [facetPoint_diag_smul (w δ), smul_smul]
      congr 1
      simp only [div_eq_mul_inv, mul_comm]
    have h3 := h2.congr' heq
    simpa [← facetPoint_diag_smul] using h3
  have hfst : Tendsto (fun δ : ℝ => δ⁻¹ • δ) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (inv_mul_cancel₀ (ne_of_gt hδ)).symm
  exact hfst.prodMk_nhds hfac

lemma vertex_lowerChord_zero_lt {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      lowerChord (codeM + δ) (facetPoint (w δ) (w δ)) 0 < codeM + δ := by
  have hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_w_zero hw
  have hpath := tendsto_vertex_path hw0
  have hscaled := tendsto_vertex_scaled_path hw
  have hF := lowerGap_deriv codeM_pos codeM_quarter 0
  have hslope := tendsto_slope_comp (F := movingLowerGap codeM 0) hF hpath hscaled
  have hv : edgeLinear codeM 0 ((1, facetPoint sevenL sevenL) : ℝ × Vec 3) =
      -3*lowerD codeM*sevenL := by
    rw [edgeLinear_plane 0 (facetPoint sevenL sevenL) (facetPoint_sum _ _)]
    change lowerD codeM * facetPoint sevenL sevenL 0 -
      (1-3*depth codeM*depthM codeM)*1 = _
    have h0 : facetPoint sevenL sevenL 0 = -2*sevenL := by simp [facetPoint]; ring
    rw [h0, ← sevenL_identity]; ring
  rw [hv] at hslope
  have hneg : -3*lowerD codeM*sevenL < 0 := by
    have hD := lowerD_pos codeM_pos codeM_quarter
    have hL := sevenL_pos
    nlinarith
  have hsmall := hslope.eventually (Iio_mem_nhds hneg)
  filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδ hδmem
  have hδpos : 0 < δ := hδmem
  have hz0 := lowerGap_zero 0
  rw [hz0, sub_zero] at hδ
  have hFδ : movingLowerGap codeM 0 (δ, facetPoint (w δ) (w δ)) < 0 := by
    have h := mul_lt_mul_of_pos_left hδ hδpos
    rw [smul_eq_mul] at h
    simp only [mul_zero] at h
    have h2 : δ * (δ⁻¹ * movingLowerGap codeM 0 (δ, facetPoint (w δ) (w δ))) =
        movingLowerGap codeM 0 (δ, facetPoint (w δ) (w δ)) := by
      field_simp [ne_of_gt hδpos]
    rwa [h2] at h
  simp only [movingLowerGap] at hFδ
  linarith

/-! ### Explicit values at the center and eventual vertex bounds -/

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1/2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

lemma sectorUp_zero {m : ℝ} (hm : m^2 ≤ 1) : sectorUp m 0 = (3*m^2 - 1)/2 := by
  unfold sectorUp upperRadius sectorAngle
  rw [add_zero, cos_two_pi_div_three]
  have hsq : Real.sqrt (1 - m^2) * Real.sqrt (1 - m^2) = 1 - m^2 := by
    rw [← sq, Real.sq_sqrt (by linarith)]
  rw [hsq]
  ring

lemma sectorDepth_zero' (m : ℝ) : sectorDepth m 0 = depth m := by
  simp [sectorDepth, sectorAngle, depth]

lemma sectorRadius_zero (m : ℝ) : sectorRadius m 0 = Real.sqrt (1 - depth m^2) := by
  simp [sectorRadius, sectorDepth_zero']

lemma sectorFar_zero {m : ℝ} (hm : m^2 ≤ 1) :
    sectorFar m 0 0 0 = -m*depth m - Real.sqrt (1-m^2)*Real.sqrt (1-depth m^2) := by
  unfold sectorFar upperRadius sectorRadius sectorAngle
  rw [sectorDepth_zero']
  simp
  ring

lemma sectorLower_zero {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1/4) :
    sectorLower m 0 0 0 = (3*depth m^2 - 1)/2 := by
  have hpos := Sphere.Proofs.M529Work.Geo.depth_pos hm0 hm1
  have hlt := Sphere.Proofs.M529Work.Geo.depth_lt_one hm0
  unfold sectorLower sectorRadius sectorAngle
  rw [sectorDepth_zero']
  have hc : Real.cos ((2*Real.pi/3 + 0)/2) = (1/2:ℝ) := by
    rw [show (2*Real.pi/3 + 0)/2 = Real.pi/3 by ring, Real.cos_pi_div_three]
  rw [hc]
  have hsq : Real.sqrt (1 - depth m ^ 2) * Real.sqrt (1 - depth m ^ 2) = 1 - depth m^2 := by
    rw [← sq, Real.sq_sqrt (by nlinarith)]
  rw [hsq]
  ring

lemma lowerChord_eq_sectorLower (m : ℝ) (z : Vec 3) (i : Fin 3) :
    lowerChord m z i = sectorLower m (z i) (z (i+1)) (z (i+2)) := by
  simp only [lowerChord, sectorLower, ringDepth, ringRadius, gapAngle, sectorDepth, sectorRadius,
    sectorAngle]

lemma codeM_lt_211 : codeM < 0.211 := by
  have h := Sphere.Proofs.M529Work.Geo.codeM_isRoot
  linarith [h.2.1]

lemma sectorNear_zero {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) : sectorNear m 0 = m := by
  apply sectorNear_contact hm hm'
  rw [show sectorAngle 0 / 2 = Real.pi/3 by simp [sectorAngle]; ring, Real.cos_pi_div_three]
  norm_num

lemma eventually_center_depth_bounds :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0.68 < depth (codeM + δ) ∧ depth (codeM + δ) < 0.689 := by
  have hq : (0:ℝ) < 0.211 - codeM := by linarith [codeM_lt_211]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ hδlt
  have hδpos : 0 < δ := hδ
  have hδ' : δ < 0.211 - codeM := hδlt
  exact depth_bounds_center (by linarith [codeM_bounds.1, hδpos]) (by linarith)

lemma eventually_vertex_depth_bounds (i : Fin 3) {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0.68 < sectorDepth (codeM + δ) (facetPoint (w δ) (w δ) i) ∧
        sectorDepth (codeM + δ) (facetPoint (w δ) (w δ) i) < 0.689 := by
  have hw0 := tendsto_w_zero hw
  have h0 := depth_bounds_center codeM_bounds.1 codeM_lt_211
  have hlim := tendsto_vertex_sectorDepth i hw0
  rw [sectorDepth_zero'] at hlim
  exact hlim.eventually (Ioo_mem_nhds h0.1 h0.2)

lemma eventually_vertex_up_bounds (i : Fin 3) {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      -0.5 < sectorUp (codeM + δ) (facetPoint (w δ) (w δ) i) ∧
        sectorUp (codeM + δ) (facetPoint (w δ) (w δ) i) < -0.42 := by
  have hw0 := tendsto_w_zero hw
  have h0 := up_bounds_center codeM_bounds.1 codeM_lt_211
  have hm : codeM^2 ≤ 1 := by nlinarith [codeM_bounds.1, codeM_bounds.2]
  have hlim := tendsto_vertex_sectorUp i hw0
  rw [sectorUp_zero hm] at hlim
  exact hlim.eventually (Ioo_mem_nhds h0.1 h0.2)

lemma eventually_vertex_far_bounds (i j k : Fin 3) {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      sectorFar (codeM + δ) (facetPoint (w δ) (w δ) i)
        (facetPoint (w δ) (w δ) j) (facetPoint (w δ) (w δ) k) < -0.8 := by
  have hw0 := tendsto_w_zero hw
  have hm : codeM^2 ≤ 1 := by nlinarith [codeM_bounds.1, codeM_bounds.2]
  have hfar := far_lt_center codeM_bounds.1 codeM_lt_211
  rw [← sectorFar_zero hm] at hfar
  have hlim := tendsto_vertex_sectorFar i j k hw0
  exact hlim.eventually (Iio_mem_nhds (by linarith))

lemma eventually_vertex_lower_bounds (i j k : Fin 3) {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0.03 < sectorLower (codeM + δ) (facetPoint (w δ) (w δ) i)
        (facetPoint (w δ) (w δ) j) (facetPoint (w δ) (w δ) k) := by
  have hw0 := tendsto_w_zero hw
  have hlow := low_bounds_center codeM_bounds.1 codeM_lt_211
  rw [← sectorLower_zero codeM_pos codeM_quarter] at hlow
  have hlim := tendsto_vertex_sectorLower i j k hw0
  exact hlim.eventually (Ioi_mem_nhds (by linarith))

lemma eventually_vertex_near_eq (i : Fin 3) {w : ℝ → ℝ}
    (hw : Tendsto (fun δ : ℝ => w δ / δ) (𝓝[>] (0:ℝ)) (𝓝 sevenL)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      sectorNear (codeM + δ) (facetPoint (w δ) (w δ) i) = codeM + δ := by
  have hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_w_zero hw
  have hpath := tendsto_vertex_path (w := w) hw0
  have hc0 : Continuous (fun p : ℝ × Vec 3 => sectorAngle (p.2 i)) := by
    unfold sectorAngle; fun_prop
  have hangle : Tendsto (fun δ : ℝ => sectorAngle (facetPoint (w δ) (w δ) i))
      (𝓝[>] (0:ℝ)) (𝓝 (sectorAngle 0)) := by
    have h := hc0.continuousAt.tendsto.comp hpath
    simpa [Function.comp_def] using h
  have hcosp : Tendsto (fun δ : ℝ =>
      Real.cos (sectorAngle (facetPoint (w δ) (w δ) i) / 2))
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have h := ((Real.continuous_cos.continuousAt).tendsto).comp (hangle.div_const 2)
    have h0 : sectorAngle 0 / 2 = Real.pi/3 := by
      simp only [sectorAngle, zero_add]
      ring
    simpa [Function.comp_def, h0, Real.cos_pi_div_three] using h
  have hc : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 ≤ Real.cos (sectorAngle (facetPoint (w δ) (w δ) i) / 2) :=
    (hcosp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => h.le
  have hMpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < codeM + δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    linarith [codeM_pos, hδpos]
  have hMlt : ∀ᶠ δ in 𝓝[>] (0:ℝ), codeM + δ < 1/4 := by
    have hq : (0:ℝ) < 1/4 - codeM := by linarith [codeM_quarter]
    have hopen : Set.Iio (1/4 - codeM) ∈ 𝓝 (0:ℝ) := Iio_mem_nhds hq
    filter_upwards [nhdsWithin_le_nhds hopen] with δ hδ
    have hδ' : δ < 1/4 - codeM := hδ
    linarith
  filter_upwards [hc, hMpos, hMlt] with δ hc hpos hlt
  exact sectorNear_contact hpos hlt hc

/-! ### Full rank via a three-point Gram minor -/

lemma fullRank_of_three_indep {X : Points 7} {a b c : Fin 7}
    (h : LinearIndependent ℝ ![X a, X b, X c]) : FullRank X := by
  rw [FullRank]
  let v : Fin 3 → E := ![X a, X b, X c]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply h.span_eq_top_of_card_eq_finrank
    simp [E]
  rw [eq_top_iff, ← hspan]
  apply Submodule.span_mono
  rintro x ⟨k, rfl⟩
  fin_cases k <;> simp [v]

lemma linearIndependent_three_of_gram_det {X : Points 7} {a b c : Fin 7}
    (h : (Matrix.gram ℝ ![X a, X b, X c]).det ≠ 0) :
    LinearIndependent ℝ ![X a, X b, X c] :=
  Matrix.linearIndependent_of_det_gram_ne_zero h

lemma center_fullRank {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1/4) :
    FullRank (gapLine m 0) := by
  apply fullRank_of_three_indep (a := 0) (b := 1) (c := 3)
  apply linearIndependent_three_of_gram_det
  have hline : gapLine m 0 = gapPoints m 0 := by
    unfold gapLine
    congr 1
    funext i; fin_cases i <;> simp
  have T := gapPair_data m 0 (by simp)
  have hnear : sectorNear m 0 = m := sectorNear_zero hm0 hm1
  have hup : sectorUp m 0 = (3*m^2 - 1)/2 := by
    apply sectorUp_zero
    nlinarith
  have hsub : (1 - m^2) = Real.sqrt (1 - m^2) * Real.sqrt (1 - m^2) := by
    rw [← sq, Real.sq_sqrt (by nlinarith)]
  have hdet : (Matrix.gram ℝ ![gapLine m 0 0, gapLine m 0 1, gapLine m 0 3]).det =
      (1 - (3*m^2-1)/2) * (1 + (3*m^2-1)/2 - 2*m^2) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.gram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val]
    -- use table values
    have e00 : ⟪gapLine m 0 0, gapLine m 0 0⟫ = 1 := by
      rw [hline, real_inner_self_eq_norm_sq]
      have hu := gapPoints_unit (m := m) (z := 0) hm0 hm1 0
      rw [hu]; norm_num
    have e11 : ⟪gapLine m 0 1, gapLine m 0 1⟫ = 1 := by
      rw [hline, real_inner_self_eq_norm_sq]
      have hu := gapPoints_unit (m := m) (z := 0) hm0 hm1 1
      rw [hu]; norm_num
    have e33 : ⟪gapLine m 0 3, gapLine m 0 3⟫ = 1 := by
      rw [hline, real_inner_self_eq_norm_sq]
      have hu := gapPoints_unit (m := m) (z := 0) hm0 hm1 3
      rw [hu]; norm_num
    have e01 : ⟪gapLine m 0 0, gapLine m 0 1⟫ = m := by
      rw [hline]; simpa [gapPair] using T.e01
    have e10 : ⟪gapLine m 0 1, gapLine m 0 0⟫ = m := by rw [real_inner_comm, e01]
    have e03 : ⟪gapLine m 0 0, gapLine m 0 3⟫ = m := by
      rw [hline]; simpa [gapPair] using T.e03
    have e30 : ⟪gapLine m 0 3, gapLine m 0 0⟫ = m := by rw [real_inner_comm, e03]
    have e13 : ⟪gapLine m 0 1, gapLine m 0 3⟫ = (3*m^2-1)/2 := by
      rw [hline]; simpa [gapPair, hup] using T.e13
    have e31 : ⟪gapLine m 0 3, gapLine m 0 1⟫ = (3*m^2-1)/2 := by rw [real_inner_comm, e13]
    rw [e00,e11,e33,e01,e10,e03,e30,e13,e31]
    ring
  rw [hdet]
  have h1 : 0 < 1 - (3*m^2-1)/2 := by nlinarith
  have h2 : 0 < 1 + (3*m^2-1)/2 - 2*m^2 := by nlinarith
  positivity

lemma gapLine_zero_eq (m : ℝ) : gapLine m 0 = gapPoints m 0 := by
  unfold gapLine
  congr 1
  funext i; fin_cases i <;> simp

lemma gapLine_neg_eq_facet (m w : ℝ) :
    gapLine m (-w) = gapPoints m (facetPoint w w) := by
  unfold gapLine facetPoint
  congr 1
  funext i; fin_cases i <;> simp <;> ring

end

end Sphere.Proofs.M529Work.M2Types
