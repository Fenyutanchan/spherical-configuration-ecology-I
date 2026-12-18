import SphereWork.M529.M2.Types
import SphereWork.M529.M2.VertexExact
import SphereWork.M529.Numeric.M523Proof
import SphereWork.M529.Numeric.M525

namespace Sphere.Proofs.M529Work.M2Types

open Sphere Sphere.Tasks Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M2Vertex
open Filter Topology
open scoped RealInnerProductSpace BigOperators

noncomputable section

lemma facetPoint_diag_norm (w : ℝ) :
    ‖facetPoint w w‖ = |w| * ‖facetPoint (1:ℝ) 1‖ := by
  rw [facetPoint_diag_smul, norm_smul, Real.norm_eq_abs]

lemma exists_capMin_branch (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) (hδ' : codeM + δ < 1) :
    ∃ X : Points 7, capMin (softExp s) (codeM + δ) X := by
  have h := Sphere.Proofs.M529Work.Numeric.M517_proved
  have hc : Configuration optSeven := h.2.2.1
  have hmax : MaxLe optSeven (codeM + δ) := by
    have hcap : MaxLe optSeven codeM := h.2.2.2.1.1
    exact fun i j hij => (hcap i j hij).trans (le_add_of_nonneg_right hδ.le)
  exact existsCapMin hδ' (continuous_softExp s) hc hmax

/-- M522 is a consequence of the two branch classifications M526 and M527. -/
theorem M522_from_branches (hM526 : M526) (hM527 : M527) : M522 := by
  intro s hs
  by_cases hslow : s < sevenThreshold
  · obtain ⟨w, hw, hsite⟩ := hM527 s hs hslow
    let C : ℝ := ‖facetPoint (1:ℝ) 1‖ * (sevenL + 1) + 1
    have hC : 0 < C := by
      have h1 : 0 ≤ ‖facetPoint (1:ℝ) 1‖ := norm_nonneg _
      have h2 : 0 < sevenL := sevenL_pos
      positivity
    refine ⟨C, hC, ?_⟩
    have hratio : ∀ᶠ δ in 𝓝[>] (0:ℝ), |w δ / δ| ≤ sevenL + 1 := by
      have h := hw.eventually (Ioo_mem_nhds (by linarith [sevenL_pos] : sevenL - 1 < sevenL)
        (by linarith [sevenL_pos] : sevenL < sevenL + 1))
      filter_upwards [h] with δ hδ
      rw [abs_le]
      constructor <;> linarith [hδ.1, hδ.2, sevenL_pos]
    filter_upwards [hsite, hratio, self_mem_nhdsWithin] with δ hδ hrat hpos
    intro X hX
    have hδp : 0 < δ := hpos
    have hsh : shape X = shape (gapLine (codeM + δ) (-w δ)) := (hδ.2 X hX.1).mp hX
    refine ⟨facetPoint (w δ) (w δ), facetPoint_sum _ _, ?_, ?_⟩
    · rw [facetPoint_diag_norm]
      have hwb : |w δ| ≤ (sevenL + 1) * δ := by
        have := hrat
        rw [abs_div, abs_of_pos hδp] at this
        have := (div_le_iff₀ hδp).mp this
        linarith
      have hnorm : 0 ≤ ‖facetPoint (1:ℝ) 1‖ := norm_nonneg _
      nlinarith [hC, sevenL_pos]
    · rw [hsh, gapLine_neg_eq_facet]
  · have hge : sevenThreshold ≤ s := le_of_not_gt hslow
    have hsite := hM526 s hge
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hsite, self_mem_nhdsWithin] with δ hδ hpos
    intro X hX
    have hδp : 0 < δ := hpos
    refine ⟨0, by simp, by simpa using mul_nonneg zero_le_one hδp.le, ?_⟩
    have h := (hδ X hX.1).mp hX
    simpa [gapLine_zero_eq] using h

/-- The mirror branch with the canonical `vertexWidth` parametrization. -/
theorem vertexWidth_classification (hM526 : M526) (hM527 : M527) :
    ∀ s : ℝ, 0 < s → s < sevenThreshold → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < vertexWidth δ ∧
      ∀ X : Points 7, Configuration X →
        (capMin (softExp s) (codeM + δ) X ↔
          shape X = shape (gapLine (codeM + δ) (-vertexWidth δ))) := by
  have hM522 : M522 := M522_from_branches hM526 hM527
  have hM523 : M523 := Sphere.Proofs.M529Work.Numeric.M523_proved
  have hM525 : M525 := Sphere.Proofs.M529Work.Numeric.verifiedM525
  exact Sphere.Proofs.M529Work.M2Vertex.vertexWidth_classification hM522 hM523 hM525

end

end Sphere.Proofs.M529Work.M2Types
