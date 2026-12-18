import SphereWork.M529.Geo.FeasibleGap
import SphereWork.M529.Geo.SlackChart

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology

noncomputable section

def vertexGaps (δ : ℝ) : Vec 3 := facetPoint (vertexWidth δ) (vertexWidth δ)

lemma vertexGaps_line (m δ : ℝ) :
    gapPoints m (vertexGaps δ) = gapLine m (-vertexWidth δ) := by
  rw [gapLine]
  congr 1
  funext i
  fin_cases i <;> simp [vertexGaps,facetPoint] <;> ring

lemma vertex_true_cap :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (gapPoints (codeM+δ) (vertexGaps δ)) ∧
      MaxLe (gapPoints (codeM+δ) (vertexGaps δ)) (codeM+δ) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have ht := vertex_nearby.mono_left hsub
  have hf := ht.eventually eventual_gap_feasible
  have he := vertex_exact_contacts.filter_mono hsub
  filter_upwards [hf,he,vertex_third_strict] with δ hp ⟨h1,h2⟩ h0
  apply hp (facetPoint_sum _ _)
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact h2.le

end

end Sphere.Proofs.M529Work.Geo
