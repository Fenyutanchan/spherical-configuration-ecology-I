import SphereWork.M567.Global

/-!
# M567：总装

`designMix H M = 2Mε⁻²·e^{εt} + H⁻¹e^{-H q₀}·e^{Ht}`（`ε = M⁻²`）是两个正指数项之和。
对 M566 给出的大 `H`（商距离平方增长），`global_minima` 给出 `M` 充分大时的唯一非退化
最低类、完整群 `C2v [1,2,4]` 与分组秩 3；`M > H⁻¹ + 1` 时 `0 < M⁻² < H`。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

lemma finite_spectrum {H M : ℝ} (hH : 0 < H) (hM : 0 < M) :
    FiniteSpectrum (designMix H M) 2 := by
  refine ⟨by norm_num,![2 * M / eps M ^ 2,Real.exp (-(H * qRef)) / H],![eps M,H],0,?_,?_⟩
  · intro j
    fin_cases j
    · show 0 < 2 * M / eps M ^ 2 ∧ 0 < eps M
      unfold eps
      constructor <;> positivity
    · show 0 < Real.exp (-(H * qRef)) / H ∧ 0 < H
      exact ⟨by positivity,hH⟩
  · intro t _
    rw [mix_eq]
    simp only [Fin.sum_univ_two,Matrix.cons_val,expPot,designForce,cappedPot,Fin.isValue]
    rw [show H * (t - qRef) = H * t + -(H * qRef) by ring,Real.exp_add]
    ring

theorem m567 (h122 : M122) (h124 : M124) (h309 : M309) (h320 : M320) (h501 : M501)
    (h514 : M514) (h566 : M566) : M567 := by
  filter_upwards [h566,eventually_gt_atTop 0] with H hH566 hH
  obtain ⟨c,hc,grow⟩ := hH566
  have grow' : ∀ X : Points 7, design7 X →
      kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X := grow
  filter_upwards [global_minima h122 h124 h309 h320 h501 h514 hH hc grow',
    eventually_gt_atTop (1/H + 1)] with M hR hM
  have hH1 : 0 < 1/H := by positivity
  have M1 : 1 < M := by linarith
  have M0 : 0 < M := by linarith
  refine ⟨by positivity,?_,finite_spectrum hH M0,hR⟩
  have hMM : M ≤ M^2 := by nlinarith
  have : 1/H < M^2 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hH] at this
  linarith

end Sphere.Work.M567
