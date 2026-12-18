import SphereWork.M567.Model

/-!
# M567：多阶矩罚项判据的一致形式

固定设计势的指数 `H`。若结论对任意小半径与任意大的 `M` 都失败，取 `M_j ≥ j + 1` 与两列
趋于零的驻点，它们满足 M514 的正则条件：强罚项系数 `2M³, M` 与 `√M` 之比趋于零，
`T` 为空，极限 `P H` 在自由方向驻定且正定（`P_flat`、`P_pos`），余项的一、二阶导数由
M124 按 `C/M` 趋于零。M514 给出两列最终相同且 Hessian 正定，矛盾。
论证改编自已合并的 `SphereWork/M564/Uniform.lean`、`Batch.lean`（@inertia42，PR #853，
CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

private lemma first_small {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {X : ℕ → U} {R : ℕ → U → W}
    (h : Tendsto (fun j => ‖iteratedFDeriv ℝ 1 (R j) (X j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => fderiv ℝ (R j) (X j)) atTop (𝓝 0) := by
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_iteratedFDeriv_one] using h)

private lemma second_small {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {X : ℕ → U} {R : ℕ → U → ℝ}
    (h : Tendsto (fun j => ‖iteratedFDeriv ℝ 2 (R j) (X j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (R j)) (X j)) atTop (𝓝 0) := by
  refine first_small (X := X) (R := fun j => fderiv ℝ (R j)) ?_
  simpa only [norm_iteratedFDeriv_fderiv] using h

lemma D_pos {M : ℝ} (hM : 0 < M) (i : Fin 8) : 0 < D M i := by
  unfold D weights eps
  split
  · have : 0 < 2 * M / (1 / M ^ 2) := by positivity
    exact this
  · exact hM

lemma ratio_le {M : ℝ} (hM : 1 ≤ M) (i : Fin 8) : bcoef M / D M i ≤ 1 / Real.sqrt M := by
  have hM0 : 0 < M := by linarith
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hss : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  have d : M ≤ D M i := by
    unfold D weights eps
    split
    · rw [div_div_eq_mul_div,div_one]
      nlinarith [mul_le_mul hM hM zero_le_one hM0.le]
    · exact le_rfl
  unfold bcoef
  rw [div_le_div_iff₀ (D_pos hM0 i) hs]
  nlinarith

lemma rem_small (h124 : M124) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) (k : ℕ)
    (X : ℕ → Points 7) (u : ∀ j, UnitPoints (X j)) :
    Tendsto (fun j => ‖iteratedFDeriv ℝ k (rem (M j)) (X j)‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := rem_bound h124 k
  have ev : ∀ᶠ j in atTop, 1 ≤ M j := hM.eventually (eventually_ge_atTop 1)
  have t : Tendsto (fun j => 2 * C / M j) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hM).const_mul (2 * C)
    simpa [div_eq_mul_inv,Function.comp_def] using this
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ t
  filter_upwards [ev] with j hj using h (M j) hj (X j) (u j)

namespace Coords

variable (C : Coords) (h320 : M320) {H c : ℝ} (hc : 0 < c)
  (grow : ∀ X : Points 7, design7 X → kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X)
include h320 hc grow

lemma regular_family (h124 : M124) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (h1 : ∀ j, 1 ≤ M j) :
    momentReg (fun j => D (M j)) (fun j => bcoef (M j)) T0 (fun j => C.rest H (M j))
      (C.P H) := by
  have hM0 (j : ℕ) : 0 < M j := by linarith [h1 j]
  refine ⟨?_,fun i => ⟨fun j => D_pos (hM0 j) i,?_⟩,contDiffAt_const,
    Eventually.of_forall fun _ => rfl,fun w _ => Subsingleton.elim w 0,C.P_reg H,
    fun y => C.P_flat h320 hc grow y,fun y ne => C.P_pos h320 hc grow y ne,?_,?_⟩
  · exact Real.tendsto_sqrt_atTop.comp hM
  · have t : Tendsto (fun j => 1 / Real.sqrt (M j)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hM)
      simpa [one_div,Function.comp_def] using this
    refine squeeze_zero (fun j => (div_pos (Real.sqrt_pos.mpr (hM0 j)) (D_pos (hM0 j) i)).le)
      (fun j => ratio_le (h1 j) i) t
  · obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp C.rest_near
    refine ⟨r,hr,fun j z hz => ?_⟩
    exact (h hz H (M j)).contDiffWithinAt
  · intro z hz
    refine remainder_limit (R := fun j => rem (M j)) (C.P_reg H) C.pts_reg hz ?_ ?_ ?_
    · exact Eventually.of_forall fun j => (rem_smooth (M j)).contDiffAt
    · exact first_small (R := fun j => rem (M j)) (X := fun j => C.pts (z j))
        (rem_small h124 hM 1 _ (fun _ => C.unit _))
    · exact second_small (R := fun j => rem (M j)) (X := fun j => C.pts (z j))
        (rem_small h124 hM 2 _ (fun _ => C.unit _))

/-- 半径与 `M` 的门槛都不依赖于驻点。 -/
theorem uniform (h124 : M124) (h514 : M514) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ M : ℝ, 1 / r ≤ M → ∀ x y : Z, ‖x‖ < r → ‖y‖ < r →
      fderiv ℝ (C.F H M) x = 0 → fderiv ℝ (C.F H M) y = 0 →
      x = y ∧ ∀ a, a ≠ 0 → 0 < hessAt (C.F H M) x a := by
  by_contra hneg
  push Not at hneg
  have hj (j : ℕ) : (0:ℝ) < 1 / ((j:ℝ) + 1) := by positivity
  have hj1 (j : ℕ) : 1 / ((j:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  choose M hM x y hx hy dx dy bad using fun j : ℕ => hneg (1 / ((j:ℝ) + 1)) (hj j) (hj1 j)
  have hMj (j : ℕ) : (j:ℝ) + 1 ≤ M j := by
    have := hM j
    rwa [one_div_one_div] at this
  have h1 (j : ℕ) : 1 ≤ M j := by linarith [hMj j,(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have tM : Tendsto M atTop atTop :=
    tendsto_atTop_mono hMj (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have t0 : Tendsto (fun j : ℕ => 1 / ((j:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have tx : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hx j).le) t0)
  have ty : Tendsto y atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hy j).le) t0)
  have reg := C.regular_family h320 hc grow h124 tM h1
  have e := h514 _ _ _ _ _ _ _ _ _ reg x y tx ty (fun j => ⟨dx j,dy j⟩)
  obtain ⟨j,e,jp⟩ := e.exists
  obtain ⟨a,ne,le⟩ := bad j e
  exact (jp a ne).not_ge le

end Coords

end Sphere.Work.M567
