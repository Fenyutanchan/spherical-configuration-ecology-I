import SphereWork.M529.Branch.Cap
import SphereWork.M529.Branch.RankPersist
import SphereWork.M529.M2.Types
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.Numeric
open Sphere.Proofs.M529Work.M2Types

set_option maxHeartbeats 1200000

namespace Sphere.Work.M529

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

/-- At the center branch, the active contacts are exactly the nine edges `S9f`. -/
lemma centerZ_active_eventually :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin 7, i < j →
      (⟪centerZ δ i, centerZ δ j⟫ = codeM + δ ↔ (i, j) ∈ S9f) := by
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 0.211 - codeM := by
    have hq : (0 : ℝ) < 0.211 - codeM := by
      have := Sphere.Proofs.M529Work.M2Types.codeM_lt_211
      linarith
    exact nhdsWithin_le_nhds (Iio_mem_nhds hq)
  filter_upwards [hδsmall, self_mem_nhdsWithin] with δ hδ hδpos
  have hδ0 : 0 < δ := hδpos
  have hcm21 : 0.21 < codeM := by linarith [codeM_isRoot_local.1]
  have hM0 : 0 < codeM + δ := add_pos codeM_pos_local hδ0
  have hMq : codeM + δ < 1 / 4 := by linarith [codeM_quarter_local, hδpos]
  have hM1 : 0.21 < codeM + δ := by linarith
  have hM2 : codeM + δ < 0.211 := by linarith
  have hup := (Sphere.Proofs.M529Work.M2Types.up_bounds_center hM1 hM2).2
  have hfar : sectorFar (codeM + δ) 0 0 0 < -0.85 := by
    rw [sectorFar_zero (by nlinarith [hM0, hMq])]
    exact Sphere.Proofs.M529Work.M2Types.far_lt_center hM1 hM2
  have hlow : (3 * Sphere.Proofs.M529Work.Geo.depth (codeM + δ) ^ 2 - 1) / 2 < codeM + δ := by
    have hb := Sphere.Proofs.M529Work.M2Types.low_lt_M (le_add_of_nonneg_right hδ0.le) hMq
    linarith
  have hd := gapPair_data (codeM + δ) (0 : Vec 3) (by simp)
  intro i j hij
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact absurd hij (by decide)
  · have hval : gapPair (codeM + δ) 0 0 1 = codeM + δ := by rw [hd.e01]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 1 = codeM + δ ↔ (0, 1) ∈ S9f
    rw [hval]
    simp [show (0, 1) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 0 2 < codeM + δ := by rw [hd.e02]; change -sectorDepth (codeM + δ) 0 < codeM + δ; rw [sectorDepth_zero']; linarith [Sphere.Proofs.M529Work.Geo.depth_pos hM0 hMq, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 2 = codeM + δ ↔ (0, 2) ∈ S9f
    have hnot : ¬ ((0, 2) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 0 3 = codeM + δ := by rw [hd.e03]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 3 = codeM + δ ↔ (0, 3) ∈ S9f
    rw [hval]
    simp [show (0, 3) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 0 4 < codeM + δ := by rw [hd.e04]; change -sectorDepth (codeM + δ) 0 < codeM + δ; rw [sectorDepth_zero']; linarith [Sphere.Proofs.M529Work.Geo.depth_pos hM0 hMq, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 4 = codeM + δ ↔ (0, 4) ∈ S9f
    have hnot : ¬ ((0, 4) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 0 5 = codeM + δ := by rw [hd.e05]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 5 = codeM + δ ↔ (0, 5) ∈ S9f
    rw [hval]
    simp [show (0, 5) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 0 6 < codeM + δ := by rw [hd.e06]; change -sectorDepth (codeM + δ) 0 < codeM + δ; rw [sectorDepth_zero']; linarith [Sphere.Proofs.M529Work.Geo.depth_pos hM0 hMq, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 0 6 = codeM + δ ↔ (0, 6) ∈ S9f
    have hnot : ¬ ((0, 6) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 1 2 = codeM + δ := by rw [hd.e12]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 1 2 = codeM + δ ↔ (1, 2) ∈ S9f
    rw [hval]
    simp [show (1, 2) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 1 3 < codeM + δ := by rw [hd.e13]; change sectorUp (codeM + δ) 0 < codeM + δ; rw [sectorUp_zero (by nlinarith [hM0, hMq])]; linarith [hup, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 1 3 = codeM + δ ↔ (1, 3) ∈ S9f
    have hnot : ¬ ((1, 3) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) 0 1 4 < codeM + δ := by rw [hd.e14]; change sectorFar (codeM + δ) 0 0 0 < codeM + δ; linarith [hfar, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 1 4 = codeM + δ ↔ (1, 4) ∈ S9f
    have hnot : ¬ ((1, 4) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) 0 1 5 < codeM + δ := by rw [hd.e15]; change sectorUp (codeM + δ) 0 < codeM + δ; rw [sectorUp_zero (by nlinarith [hM0, hMq])]; linarith [hup, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 1 5 = codeM + δ ↔ (1, 5) ∈ S9f
    have hnot : ¬ ((1, 5) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 1 6 = codeM + δ := by rw [hd.e16]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 1 6 = codeM + δ ↔ (1, 6) ∈ S9f
    rw [hval]
    simp [show (1, 6) ∈ S9f by decide]
  · have hval : gapPair (codeM + δ) 0 2 3 = codeM + δ := by rw [hd.e23]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 2 3 = codeM + δ ↔ (2, 3) ∈ S9f
    rw [hval]
    simp [show (2, 3) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 2 4 < codeM + δ := by rw [hd.e24]; change sectorLower (codeM + δ) 0 0 0 < codeM + δ; rw [sectorLower_zero hM0 hMq]; linarith [hlow]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 2 4 = codeM + δ ↔ (2, 4) ∈ S9f
    have hnot : ¬ ((2, 4) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) 0 2 5 < codeM + δ := by rw [hd.e25]; change sectorFar (codeM + δ) 0 0 0 < codeM + δ; linarith [hfar, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 2 5 = codeM + δ ↔ (2, 5) ∈ S9f
    have hnot : ¬ ((2, 5) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) 0 2 6 < codeM + δ := by rw [hd.e26]; change sectorLower (codeM + δ) 0 0 0 < codeM + δ; rw [sectorLower_zero hM0 hMq]; linarith [hlow]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 2 6 = codeM + δ ↔ (2, 6) ∈ S9f
    have hnot : ¬ ((2, 6) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 3 4 = codeM + δ := by rw [hd.e34]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 3 4 = codeM + δ ↔ (3, 4) ∈ S9f
    rw [hval]
    simp [show (3, 4) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 3 5 < codeM + δ := by rw [hd.e35]; change sectorUp (codeM + δ) 0 < codeM + δ; rw [sectorUp_zero (by nlinarith [hM0, hMq])]; linarith [hup, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 3 5 = codeM + δ ↔ (3, 5) ∈ S9f
    have hnot : ¬ ((3, 5) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) 0 3 6 < codeM + δ := by rw [hd.e36]; change sectorFar (codeM + δ) 0 0 0 < codeM + δ; linarith [hfar, hM0]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 3 6 = codeM + δ ↔ (3, 6) ∈ S9f
    have hnot : ¬ ((3, 6) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 4 5 = codeM + δ := by rw [hd.e45]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 4 5 = codeM + δ ↔ (4, 5) ∈ S9f
    rw [hval]
    simp [show (4, 5) ∈ S9f by decide]
  · have hlt : gapPair (codeM + δ) 0 4 6 < codeM + δ := by rw [hd.e46]; change sectorLower (codeM + δ) 0 0 0 < codeM + δ; rw [sectorLower_zero hM0 hMq]; linarith [hlow]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 4 6 = codeM + δ ↔ (4, 6) ∈ S9f
    have hnot : ¬ ((4, 6) ∈ S9f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) 0 5 6 = codeM + δ := by rw [hd.e56]; change sectorNear (codeM + δ) 0 = codeM + δ; rw [sectorNear_zero hM0 hMq]
    simp only [centerZ_eq_gapPoints]
    change gapPair (codeM + δ) 0 5 6 = codeM + δ ↔ (5, 6) ∈ S9f
    rw [hval]
    simp [show (5, 6) ∈ S9f by decide]

/-- At the mirror vertex branch, the active contacts are exactly the eleven edges `S11f`. -/
lemma vertexZ_active_eventually :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin 7, i < j →
      (⟪vertexZ δ i, vertexZ δ j⟫ = codeM + δ ↔ (i, j) ∈ S11f) := by
  have hwlim : Tendsto (fun δ : ℝ => vertexWidth δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 sevenL) :=
    vertexWidth_lim
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local]))
  have hnear (i : Fin 3) := eventually_vertex_near_eq i (w := vertexWidth) hwlim
  have hdepth (i : Fin 3) := eventually_vertex_depth_bounds i (w := vertexWidth) hwlim
  have hup (i : Fin 3) := eventually_vertex_up_bounds i (w := vertexWidth) hwlim
  have hfar (i j k : Fin 3) := eventually_vertex_far_bounds i j k (w := vertexWidth) hwlim
  have hcont : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 1 = codeM+δ ∧
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 2 = codeM+δ :=
    vertex_exact_contacts.filter_mono nhdsWithin_le_nhds
  have hthird : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      lowerChord (codeM+δ) (facetPoint (vertexWidth δ) (vertexWidth δ)) 0 < codeM+δ :=
    vertex_third_strict
  filter_upwards [hδsmall, self_mem_nhdsWithin, hnear 0, hnear 1, hnear 2,
    hdepth 0, hdepth 1, hdepth 2, hup 0, hup 1, hup 2,
    hfar 0 0 0, hfar 0 1 2, hfar 1 2 0, hfar 2 0 1, hcont, hthird]
    with δ hδ hδpos hn0 hn1 hn2 hdep0 hdep1 hdep2 hup0 hup1 hup2 hf0 hf1 hf2 hf3 hc ht
  have hδ0 : 0 < δ := hδpos
  have hM0 : 0 < codeM + δ := add_pos codeM_pos_local hδ0
  have hMq : codeM + δ < 1 / 4 := by linarith
  let z := facetPoint (vertexWidth δ) (vertexWidth δ)
  have hzsum : (∑ i, z i) = 0 := facetPoint_sum _ _
  have hd := gapPair_data (codeM + δ) z hzsum
  have hn : ∀ i : Fin 3, sectorNear (codeM + δ) (z i) = codeM + δ := by
    intro i; fin_cases i
    · simpa [z] using hn0
    · simpa [z] using hn1
    · simpa [z] using hn2
  have hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (z i) := by
    intro i; fin_cases i
    · simpa [z] using hdep0.1
    · simpa [z] using hdep1.1
    · simpa [z] using hdep2.1
  have hup' : ∀ i : Fin 3, sectorUp (codeM + δ) (z i) < -0.42 := by
    intro i; fin_cases i
    · simpa [z] using hup0.2
    · simpa [z] using hup1.2
    · simpa [z] using hup2.2
  intro i j hij
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact absurd hij (by decide)
  · have hval : gapPair (codeM + δ) z 0 1 = codeM + δ := by rw [hd.e01]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 1 = codeM + δ ↔ (0, 1) ∈ S11f
    rw [hval]
    simp [show (0, 1) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 0 2 < codeM + δ := by rw [hd.e02]; have := hdep 0; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 2 = codeM + δ ↔ (0, 2) ∈ S11f
    have hnot : ¬ ((0, 2) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 0 3 = codeM + δ := by rw [hd.e03]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 3 = codeM + δ ↔ (0, 3) ∈ S11f
    rw [hval]
    simp [show (0, 3) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 0 4 < codeM + δ := by rw [hd.e04]; have := hdep 1; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 4 = codeM + δ ↔ (0, 4) ∈ S11f
    have hnot : ¬ ((0, 4) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 0 5 = codeM + δ := by rw [hd.e05]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 5 = codeM + δ ↔ (0, 5) ∈ S11f
    rw [hval]
    simp [show (0, 5) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 0 6 < codeM + δ := by rw [hd.e06]; have := hdep 2; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 0 6 = codeM + δ ↔ (0, 6) ∈ S11f
    have hnot : ¬ ((0, 6) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 1 2 = codeM + δ := by rw [hd.e12, hn 0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 1 2 = codeM + δ ↔ (1, 2) ∈ S11f
    rw [hval]
    simp [show (1, 2) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 1 3 < codeM + δ := by rw [hd.e13]; have := hup' 0; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 1 3 = codeM + δ ↔ (1, 3) ∈ S11f
    have hnot : ¬ ((1, 3) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) z 1 4 < codeM + δ := by
        rw [hd.e14]
        have hb : sectorFar (codeM + δ) (z 1) (z 2) (z 0) < -0.8 := by
          change sectorFar (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 1) (facetPoint (vertexWidth δ) (vertexWidth δ) 2) (facetPoint (vertexWidth δ) (vertexWidth δ) 0) < -0.8
          exact hf2
        linarith [hb, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 1 4 = codeM + δ ↔ (1, 4) ∈ S11f
    have hnot : ¬ ((1, 4) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) z 1 5 < codeM + δ := by rw [hd.e15]; have := hup' 2; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 1 5 = codeM + δ ↔ (1, 5) ∈ S11f
    have hnot : ¬ ((1, 5) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 1 6 = codeM + δ := by rw [hd.e16, hn 2]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 1 6 = codeM + δ ↔ (1, 6) ∈ S11f
    rw [hval]
    simp [show (1, 6) ∈ S11f by decide]
  · have hval : gapPair (codeM + δ) z 2 3 = codeM + δ := by rw [hd.e23, hn 0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 2 3 = codeM + δ ↔ (2, 3) ∈ S11f
    rw [hval]
    simp [show (2, 3) ∈ S11f by decide]
  · have hval : gapPair (codeM + δ) z 2 4 = codeM + δ := by
        have h2 : lowerChord (codeM + δ) z 2 = sectorLower (codeM + δ) (z 2) (z 0) (z 1) := by
          rw [lowerChord_eq_sectorLower]
          simp only [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
        rw [hd.e24, ← h2]
        exact hc.2
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 2 4 = codeM + δ ↔ (2, 4) ∈ S11f
    rw [hval]
    simp [show (2, 4) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 2 5 < codeM + δ := by
        rw [hd.e25]
        have hb : sectorFar (codeM + δ) (z 0) (z 1) (z 2) < -0.8 := by
          change sectorFar (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 0) (facetPoint (vertexWidth δ) (vertexWidth δ) 1) (facetPoint (vertexWidth δ) (vertexWidth δ) 2) < -0.8
          exact hf1
        linarith [hb, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 2 5 = codeM + δ ↔ (2, 5) ∈ S11f
    have hnot : ¬ ((2, 5) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 2 6 = codeM + δ := by
        have h1 : lowerChord (codeM + δ) z 1 = sectorLower (codeM + δ) (z 1) (z 2) (z 0) := by
          rw [lowerChord_eq_sectorLower]
          simp only [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide]
        rw [hd.e26, ← h1]
        exact hc.1
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 2 6 = codeM + δ ↔ (2, 6) ∈ S11f
    rw [hval]
    simp [show (2, 6) ∈ S11f by decide]
  · have hval : gapPair (codeM + δ) z 3 4 = codeM + δ := by rw [hd.e34, hn 1]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 3 4 = codeM + δ ↔ (3, 4) ∈ S11f
    rw [hval]
    simp [show (3, 4) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 3 5 < codeM + δ := by rw [hd.e35]; have := hup' 1; linarith [this, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 3 5 = codeM + δ ↔ (3, 5) ∈ S11f
    have hnot : ¬ ((3, 5) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hlt : gapPair (codeM + δ) z 3 6 < codeM + δ := by
        rw [hd.e36]
        have hb : sectorFar (codeM + δ) (z 2) (z 0) (z 1) < -0.8 := by
          change sectorFar (codeM + δ) (facetPoint (vertexWidth δ) (vertexWidth δ) 2) (facetPoint (vertexWidth δ) (vertexWidth δ) 0) (facetPoint (vertexWidth δ) (vertexWidth δ) 1) < -0.8
          exact hf3
        linarith [hb, hM0]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 3 6 = codeM + δ ↔ (3, 6) ∈ S11f
    have hnot : ¬ ((3, 6) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 4 5 = codeM + δ := by rw [hd.e45, hn 1]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 4 5 = codeM + δ ↔ (4, 5) ∈ S11f
    rw [hval]
    simp [show (4, 5) ∈ S11f by decide]
  · have hlt : gapPair (codeM + δ) z 4 6 < codeM + δ := by
        have h0 : lowerChord (codeM + δ) z 0 = sectorLower (codeM + δ) (z 0) (z 1) (z 2) := by
          rw [lowerChord_eq_sectorLower]
          simp only [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide]
        rw [hd.e46, ← h0]
        exact ht
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 4 6 = codeM + δ ↔ (4, 6) ∈ S11f
    have hnot : ¬ ((4, 6) ∈ S11f) := by decide
    constructor
    · intro heq; exfalso; linarith
    · intro hmem; exact absurd hmem hnot
  · have hval : gapPair (codeM + δ) z 5 6 = codeM + δ := by rw [hd.e56, hn 2]
    simp only [vertexZ_eq_gapPoints]
    change gapPair (codeM + δ) z 5 6 = codeM + δ ↔ (5, 6) ∈ S11f
    rw [hval]
    simp [show (5, 6) ∈ S11f by decide]

end Sphere.Work.M529
