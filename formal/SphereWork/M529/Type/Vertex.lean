import SphereWork.M529.Type.Basic
import SphereWork.M529.M2.HasType
import SphereWork.M529.Branch.Basic
import SphereWork.M529.Geo.SlackChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Type
open Sphere.Proofs.M529Work.M2Types
open Sphere.Proofs.M529Work.Geo

namespace Sphere.Proofs.M529Work.Type

private lemma fin7_casesV (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma fin3_casesV (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### Coordinates of the mirror-vertex branch -/

lemma vertexZ_coords_all (δ : ℝ) :
    Sphere.Work.M529.vertexZ δ 0 = xyz 0 0 1 ∧
    Sphere.Work.M529.vertexZ δ 1 = polar (codeM + δ) 0 ∧
    Sphere.Work.M529.vertexZ δ 2 =
      polar (-(gapDepth (codeM + δ) (2 * Real.pi / 3 - 2 * vertexWidth δ)))
        (Real.pi / 3 - vertexWidth δ) ∧
    Sphere.Work.M529.vertexZ δ 3 = polar (codeM + δ) (2 * Real.pi / 3 - 2 * vertexWidth δ) ∧
    Sphere.Work.M529.vertexZ δ 4 =
      polar (-(gapDepth (codeM + δ) (2 * Real.pi / 3 + vertexWidth δ)))
        (Real.pi - 3 * vertexWidth δ / 2) ∧
    Sphere.Work.M529.vertexZ δ 5 = polar (codeM + δ) (4 * Real.pi / 3 - vertexWidth δ) ∧
    Sphere.Work.M529.vertexZ δ 6 =
      polar (-(gapDepth (codeM + δ) (2 * Real.pi / 3 + vertexWidth δ)))
        (5 * Real.pi / 3 - vertexWidth δ / 2) := by
  rw [Sphere.Work.M529.vertexZ_eq_gapPoints]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gapPoints, vertexGaps, facetPoint, gapAngle, ringDepth] <;> ring

lemma swap13_46_apply (i : Fin 7) :
    M2Types.swap13_46 i =
      (match i with
       | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 5 | 6 => 4) := by
  fin_cases i <;> decide

lemma turn_zero_neg_rot (φ : ℝ) (p : E) :
    turn 0 (-1) 1 (turn (-φ) 1 1 p) = turn φ (-1) 1 p := by
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_neg, Real.sin_neg] <;> ring

lemma turn_conj_refl (φ : ℝ) (p : E) :
    turn 0 (-1) 1 (turn (-φ) 1 1 p) =
      turn (-φ) 1 1 (turn (2 * φ) (-1) 1 p) := by
  rw [turn_zero_neg_rot, turn_neg_comp (2 * φ), ← turn_add_pos (-φ) (2 * φ)]
  rw [show -φ + 2 * φ = φ by ring]
  exact turn_neg_comp φ p

/-! ### Reflection symmetry of the mirror-vertex branch -/

lemma vertexZ_refl (δ : ℝ) (i : Fin 7) :
    turn (2 * (Real.pi / 3 - vertexWidth δ)) (-1) 1
        (Sphere.Work.M529.vertexZ δ i) =
      Sphere.Work.M529.vertexZ δ (M2Types.swap13_46 i) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := vertexZ_coords_all δ
  rw [swap13_46_apply i]
  rcases fin7_casesV i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, turn_xyz_north]
  · rw [h1, turn_polar_neg, sub_zero, h3]
    congr 1
    ring
  · rw [h2, turn_polar_neg,
      show 2 * (Real.pi / 3 - vertexWidth δ) - (Real.pi / 3 - vertexWidth δ) =
        Real.pi / 3 - vertexWidth δ by ring]
  · rw [h3, turn_polar_neg, h1,
      show 2 * (Real.pi / 3 - vertexWidth δ) - (2 * Real.pi / 3 - 2 * vertexWidth δ) = 0 by ring]
  · rw [h4, turn_polar_neg,
      show 2 * (Real.pi / 3 - vertexWidth δ) - (Real.pi - 3 * vertexWidth δ / 2) =
        (5 * Real.pi / 3 - vertexWidth δ / 2) - 2 * Real.pi by ring,
      polar_sub_two_pi, h6]
  · rw [h5, turn_polar_neg,
      show 2 * (Real.pi / 3 - vertexWidth δ) - (4 * Real.pi / 3 - vertexWidth δ) =
        (4 * Real.pi / 3 - vertexWidth δ) - 2 * Real.pi by ring,
      polar_sub_two_pi]
  · rw [h6, turn_polar_neg,
      show 2 * (Real.pi / 3 - vertexWidth δ) - (5 * Real.pi / 3 - vertexWidth δ / 2) =
        (Real.pi - 3 * vertexWidth δ / 2) - 2 * Real.pi by ring,
      polar_sub_two_pi, h4]

lemma vertexZ_rot_refl_action (δ : ℝ) (i : Fin 7) :
    let Q : O := turnO (-(Real.pi / 3 - vertexWidth δ)) 1 (Or.inl rfl)
    turn 0 (-1) 1 (Q (Sphere.Work.M529.vertexZ δ i)) =
      Q (Sphere.Work.M529.vertexZ δ (M2Types.swap13_46 i)) := by
  dsimp only
  let φ := Real.pi / 3 - vertexWidth δ
  let Q : O := turnO (-φ) 1 (Or.inl rfl)
  have hQ : (Q : E → E) = turn (-φ) 1 1 := rfl
  change turn 0 (-1) 1 ((Q : E → E) (Sphere.Work.M529.vertexZ δ i)) =
    (Q : E → E) (Sphere.Work.M529.vertexZ δ (M2Types.swap13_46 i))
  rw [hQ, turn_conj_refl φ]
  congr 1
  have h2φ : 2 * φ = 2 * (Real.pi / 3 - vertexWidth δ) := rfl
  rw [h2φ]
  exact vertexZ_refl δ i


lemma vertexZ_inner_eq_gapPair (δ : ℝ) (i j : Fin 7) :
    ⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ =
      gapPair (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) i j := by
  rw [Sphere.Work.M529.vertexZ_eq_gapPoints]
  rfl

lemma gapDepth_lt_of_cos_sq {m θ1 θ2 : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (h : Real.cos (θ2 / 2) ^ 2 < Real.cos (θ1 / 2) ^ 2) :
    gapDepth m θ2 < gapDepth m θ1 := by
  unfold gapDepth
  set t1 := (1 - m ^ 2) * Real.cos (θ1 / 2) ^ 2
  set t2 := (1 - m ^ 2) * Real.cos (θ2 / 2) ^ 2
  have h1m : 0 < 1 - m ^ 2 := by nlinarith
  have ht : t2 < t1 := by
    dsimp [t1, t2]
    nlinarith
  have ht2nonneg : 0 ≤ t2 := by
    dsimp [t2]
    positivity
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hd2 : 0 < t2 + m ^ 2 := by linarith
  have hd1 : 0 < t1 + m ^ 2 := by linarith
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith [sq_pos_of_pos hm0]

lemma eventually_vertex_depth_order :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      sectorDepth (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 1) <
        sectorDepth (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 0) := by
  have hwlim := Geo.vertexWidth_lim
  have hw0 := M2Types.tendsto_w_zero hwlim
  have hwpos := Geo.vertexWidth_positive
  have hsmallw : ∀ᶠ δ in 𝓝[>] (0 : ℝ), vertexWidth δ < Real.pi / 12 := by
    have := hw0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 12))
    filter_upwards [this] with δ hδ
    exact hδ
  have hMpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < codeM + δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact add_pos codeM_pos_local hδ
  have hMlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 := by
    have hq : (0 : ℝ) < 1 - codeM := by linarith [codeM_quarter_local]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    have hδ' : δ < 1 - codeM := hδ
    linarith
  filter_upwards [hwpos, hsmallw, hMpos, hMlt] with δ hwposδ hwsmall hM0 hM1
  let w := vertexWidth δ
  let M := codeM + δ
  have hw : 0 < w := hwposδ
  have hwle : w ≤ Real.pi / 12 := hwsmall.le
  have h1 : sectorAngle (facetPoint w w 1) / 2 = Real.pi / 3 + w / 2 := by
    simp [sectorAngle, facetPoint]; ring
  have h0 : sectorAngle (facetPoint w w 0) / 2 = Real.pi / 3 - w := by
    simp [sectorAngle, facetPoint]; ring
  have hcos_lt : Real.cos (sectorAngle (facetPoint w w 1) / 2) <
      Real.cos (sectorAngle (facetPoint w w 0) / 2) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · rw [h0]; linarith
    · rw [h1]; linarith
    · rw [h0, h1]; linarith
  have hcosypos : 0 < Real.cos (sectorAngle (facetPoint w w 1) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [h1]
    constructor <;> linarith
  have hsq : Real.cos (sectorAngle (facetPoint w w 1) / 2) ^ 2 <
      Real.cos (sectorAngle (facetPoint w w 0) / 2) ^ 2 := by
    nlinarith
  have hgd := gapDepth_lt_of_cos_sq (m := M) hM0 hM1 hsq
  simpa [sectorDepth, M, w] using hgd

def VertexData (δ : ℝ) : Prop :=
  0 < codeM + δ ∧ codeM + δ < 1 / 4 ∧ 0 < vertexWidth δ ∧
  (∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ)
      (facetPoint (vertexWidth δ) (vertexWidth δ) i) ∧
    sectorDepth (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) i) < 0.689) ∧
  (∀ i : Fin 3, -0.5 < sectorUp (codeM + δ)
      (facetPoint (vertexWidth δ) (vertexWidth δ) i) ∧
    sectorUp (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) i) < -0.42) ∧
  (∀ i j k : Fin 3, sectorFar (codeM + δ)
      (facetPoint (vertexWidth δ) (vertexWidth δ) i)
      (facetPoint (vertexWidth δ) (vertexWidth δ) j)
      (facetPoint (vertexWidth δ) (vertexWidth δ) k) < -0.8) ∧
  (∀ i j k : Fin 3, 0.03 < sectorLower (codeM + δ)
      (facetPoint (vertexWidth δ) (vertexWidth δ) i)
      (facetPoint (vertexWidth δ) (vertexWidth δ) j)
      (facetPoint (vertexWidth δ) (vertexWidth δ) k)) ∧
  (∀ i : Fin 3, sectorNear (codeM + δ)
      (facetPoint (vertexWidth δ) (vertexWidth δ) i) = codeM + δ) ∧
  lowerChord (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 1 = codeM + δ ∧
  lowerChord (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 2 = codeM + δ ∧
  lowerChord (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 0 < codeM + δ ∧
  sectorDepth (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 1) <
    sectorDepth (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 0)

lemma eventually_vertexData :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), VertexData δ := by
  have hwlim := Geo.vertexWidth_lim
  have hMpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < codeM + δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact add_pos codeM_pos_local hδ
  have hMq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeM + δ < 1 / 4 := by
    have hq : (0 : ℝ) < 1 / 4 - codeM := by linarith [codeM_quarter_local]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with δ hδ
    have hδ' : δ < 1 / 4 - codeM := hδ
    linarith
  have hdep := Filter.eventually_all.mpr fun i => M2Types.eventually_vertex_depth_bounds i hwlim
  have hup := Filter.eventually_all.mpr fun i => M2Types.eventually_vertex_up_bounds i hwlim
  have hfar := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun k => M2Types.eventually_vertex_far_bounds i j k hwlim
  have hlow := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun k => M2Types.eventually_vertex_lower_bounds i j k hwlim
  have hnear := Filter.eventually_all.mpr fun i => M2Types.eventually_vertex_near_eq i hwlim
  have hcont : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      lowerChord (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 1 = codeM + δ ∧
        lowerChord (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 2 = codeM + δ :=
    Geo.vertex_exact_contacts.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hthird := Geo.vertex_third_strict
  have hord := eventually_vertex_depth_order
  filter_upwards [hMpos, hMq, Geo.vertexWidth_positive, hdep, hup, hfar, hlow, hnear,
    hcont, hthird, hord] with δ hMpos hMq hw hdep hup hfar hlow hnear hcont hthird hord
  exact ⟨hMpos, hMq, hw, hdep, hup, hfar, hlow, hnear, hcont.1, hcont.2, hthird, hord⟩


private lemma vertexData_P12_lt {δ : ℝ} (hd : VertexData δ) :
    ∀ i j : Fin 7, i < j →
      (0 < ⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ ↔ P12 i j) := by
  have hfun := fun i j => vertexZ_inner_eq_gapPair δ i j
  rcases hd with ⟨hMpos, hMq, hwpos, hdep, hup, hfar, hlow, hnear, hc1, hc2, hc3, hord⟩
  let z := facetPoint (vertexWidth δ) (vertexWidth δ)
  have hzsum : (∑ t, z t) = 0 := facetPoint_sum _ _
  have hpair := gapPair_data (codeM + δ) z hzsum
  intro i j hij
  rw [hfun i j]
  change (0 < gapPair (codeM + δ) z i j ↔ P12 i j)
  rcases fin7_casesV i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_casesV j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exact absurd hij (by decide))
  all_goals
    simp only [hpair.e01, hpair.e02, hpair.e03, hpair.e04, hpair.e05, hpair.e06,
      hpair.e12, hpair.e13, hpair.e14, hpair.e15, hpair.e16, hpair.e23, hpair.e24,
      hpair.e25, hpair.e26, hpair.e34, hpair.e35, hpair.e36, hpair.e45, hpair.e46,
      hpair.e56]
    simp [P12, C9]
    first
      | (intro h; linarith [hMpos, hMq, hwpos, hdep 0, hdep 1, hdep 2, hup 0, hup 1, hup 2,
          hfar 1 2 0, hfar 0 1 2, hfar 2 0 1, hlow 2 0 1, hlow 1 2 0, hlow 0 1 2,
          hnear 0, hnear 1, hnear 2, hc1, hc2, hc3, hord, h])
      | linarith [hMpos, hMq, hwpos, hdep 0, hdep 1, hdep 2, hup 0, hup 1, hup 2,
          hfar 1 2 0, hfar 0 1 2, hfar 2 0 1, hlow 2 0 1, hlow 1 2 0, hlow 0 1 2,
          hnear 0, hnear 1, hnear 2, hc1, hc2, hc3, hord]

private lemma vertexData_A3_lt {δ : ℝ} (hd : VertexData δ) :
    ∀ i j : Fin 7, i < j →
      (⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ ∈
        Set.Ioo (-0.689 : ℝ) (-0.68) ↔ A3 i j) := by
  have hfun := fun i j => vertexZ_inner_eq_gapPair δ i j
  rcases hd with ⟨hMpos, hMq, hwpos, hdep, hup, hfar, hlow, hnear, hc1, hc2, hc3, hord⟩
  let z := facetPoint (vertexWidth δ) (vertexWidth δ)
  have hzsum : (∑ t, z t) = 0 := facetPoint_sum _ _
  have hpair := gapPair_data (codeM + δ) z hzsum
  intro i j hij
  rw [hfun i j]
  change (gapPair (codeM + δ) z i j ∈ Set.Ioo (-0.689 : ℝ) (-0.68) ↔ A3 i j)
  rcases fin7_casesV i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_casesV j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exact absurd hij (by decide))
  all_goals
    simp only [hpair.e01, hpair.e02, hpair.e03, hpair.e04, hpair.e05, hpair.e06,
      hpair.e12, hpair.e13, hpair.e14, hpair.e15, hpair.e16, hpair.e23, hpair.e24,
      hpair.e25, hpair.e26, hpair.e34, hpair.e35, hpair.e36, hpair.e45, hpair.e46,
      hpair.e56]
    simp [A3, Set.mem_Ioo]
    first
      | (intro h; linarith [hMpos, hMq, hwpos, hdep 0, hdep 1, hdep 2, hup 0, hup 1, hup 2,
          hfar 1 2 0, hfar 0 1 2, hfar 2 0 1, hlow 2 0 1, hlow 1 2 0, hlow 0 1 2,
          hnear 0, hnear 1, hnear 2, hc1, hc2, hc3, hord, h])
      | (constructor <;> linarith [hMpos, hMq, hwpos, hdep 0, hdep 1, hdep 2, hup 0, hup 1, hup 2,
          hfar 1 2 0, hfar 0 1 2, hfar 2 0 1, hlow 2 0 1, hlow 1 2 0, hlow 0 1 2,
          hnear 0, hnear 1, hnear 2, hc1, hc2, hc3, hord])
      | linarith [hMpos, hMq, hwpos, hdep 0, hdep 1, hdep 2, hup 0, hup 1, hup 2,
          hfar 1 2 0, hfar 0 1 2, hfar 2 0 1, hlow 2 0 1, hlow 1 2 0, hlow 0 1 2,
          hnear 0, hnear 1, hnear 2, hc1, hc2, hc3, hord]

lemma vertexData_gram_pattern {δ : ℝ} (hd : VertexData δ) :
    (∀ i j : Fin 7, i ≠ j →
      (⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ ∈
        Set.Ioo (-0.689 : ℝ) (-0.68) ↔ A3 i j)) ∧
    (∀ i j : Fin 7, i ≠ j →
      (0 < ⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ ↔ P12 i j)) ∧
    (⟪Sphere.Work.M529.vertexZ δ 0, Sphere.Work.M529.vertexZ δ 2⟫ <
      ⟪Sphere.Work.M529.vertexZ δ 0, Sphere.Work.M529.vertexZ δ 4⟫) ∧
    (⟪Sphere.Work.M529.vertexZ δ 0, Sphere.Work.M529.vertexZ δ 4⟫ =
      ⟪Sphere.Work.M529.vertexZ δ 0, Sphere.Work.M529.vertexZ δ 6⟫) := by
  have hltP := vertexData_P12_lt hd
  have hltA := vertexData_A3_lt hd
  rcases hd with ⟨hMpos, hMq, hwpos, hdep, hup, hfar, hlow, hnear, hc1, hc2, hc3, hord⟩
  let z := facetPoint (vertexWidth δ) (vertexWidth δ)
  have hzsum : (∑ t, z t) = 0 := facetPoint_sum _ _
  have hpair := gapPair_data (codeM + δ) z hzsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hltA i j h
    · rw [real_inner_comm]
      have h' := hltA j i h
      rw [h']
      exact ⟨A3_symm, A3_symm⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hltP i j h
    · rw [real_inner_comm]
      have h' := hltP j i h
      rw [h']
      exact ⟨P12_symm, P12_symm⟩
  · have h02 := hpair.e02
    have h04 := hpair.e04
    rw [vertexZ_inner_eq_gapPair, vertexZ_inner_eq_gapPair]
    change gapPair (codeM + δ) z 0 2 < gapPair (codeM + δ) z 0 4
    rw [h02, h04]
    linarith [hord]
  · rw [vertexZ_inner_eq_gapPair, vertexZ_inner_eq_gapPair]
    change gapPair (codeM + δ) z 0 4 = gapPair (codeM + δ) z 0 6
    rw [hpair.e04, hpair.e06]
    rfl

end Sphere.Proofs.M529Work.Type
