import SphereWork.M730.Levels

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


namespace Chart
variable {g : Chart} {v : ℝ}

private theorem bmean_lo (hg : g.Valid) {e : ℝ} (he : 0 ≤ e) (hh : g.H-v ≤ e) :
    baseB v - (1.70711*e+0.0078) ≤ g.bMean := by
  have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+q by linarith [qpos])
  have hq := mul_le_mul_of_nonneg_right qhi he
  rw [meanB hg,baseB,baseB]
  linarith only [hp,hq,hg.bLoss]

private theorem b_common (hg : g.Valid) (hv : Band v) {z : Levels} {c : ℝ}
    (h : baseB v - c ≤ g.bMean)
    (h₀ : ∀ x : ℝ, 1.138 ≤ x → mill z.b₀ * x ≤ x-c-0.135-0.106)
    (h₁ : ∀ x : ℝ, 1.138 ≤ x → mill z.b₁ * x ≤ x-c-0.135)
    (h₂ : ∀ x : ℝ, 1.138 ≤ x → mill z.b * x ≤ x-c) : g.BRatios v z := by
  have he := h₀ _ hv.blo
  have hb := h₁ _ hv.blo
  have hs := splitB g
  have hd := abs_le.mp hg.db_hi
  have h₃ := abs_le.mp hg.wB_hi.1
  have h₄ := abs_le.mp hg.wB_hi.2
  unfold bMean at h
  refine ⟨?_,?_,?_,?_,?_,?_,(h₂ _ hv.blo).trans h⟩ <;> linarith

theorem b_ratios (hg : g.Valid) (hv : Band v) {z : Zone} (hz : g.InZone v z) :
    g.BRatios v z.levels := by
  cases z with
  | core =>
    obtain ⟨_,hh⟩ := hz
    apply b_common hg hv (bmean_lo hg (by norm_num) (hh.trans hg.cut_hi)) <;>
      norm_num [Zone.levels,mill] <;> intros <;> linarith
  | low =>
    obtain ⟨_,hh⟩ := hz
    apply b_common hg hv (bmean_lo hg le_rfl (sub_nonpos.mpr hh)) <;>
      norm_num [Zone.levels,mill] <;> intros <;> linarith
  | near =>
    obtain ⟨_,hh,_⟩ := hz
    apply b_common hg hv (bmean_lo hg le_rfl (sub_nonpos.mpr hh)) <;>
      norm_num [Zone.levels,mill] <;> intros <;> linarith
  | high =>
    obtain ⟨_,_,hh⟩ := hz
    apply b_common hg hv (bmean_lo hg (by norm_num) hh) <;>
      norm_num [Zone.levels,mill] <;> intros <;> linarith
  | far =>
    obtain ⟨he,_⟩ := hz
    have hh : g.H-v ≤ 0.0631 := by linarith [hg.H_hi]
    apply b_common hg hv (bmean_lo hg (by norm_num) hh) <;>
      norm_num [Zone.levels,mill] <;> intros <;> linarith

end Chart

end Sphere.Proofs.M730Work
