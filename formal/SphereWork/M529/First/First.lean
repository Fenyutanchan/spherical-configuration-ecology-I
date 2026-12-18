import SphereWork.M529.First.Local
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# M522：约束极小的一阶必要条件

沿切向量 `v` 取单位化路径 `Y(t)_j = (X_j + t v_j)/√(1 + t²‖v_j‖²)`，它在零处的速度为 `v`，
内积的导数为 `edgeD X v`，能量的导数为 `firstVar f X v`。若所有取到上界 `M` 的边都有
`edgeD < 0`，则小正 `t` 时路径仍可行，极小性给出 `firstVar f X v ≥ 0`。
本文件复制自本人在 PR #826（M537）中的同名文件。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M529.First
open Sphere Sphere.Tasks

variable {n : ℕ}

/-- 沿切向量的单位化路径。 -/
def npath (X v : Points n) (t : ℝ) : Points n :=
  fun j => (Real.sqrt (1 + t ^ 2 * ‖v j‖ ^ 2))⁻¹ • (X j + t • v j)

theorem npath_zero (X v : Points n) : npath X v 0 = X := by
  funext j; simp [npath]

theorem norm_add_tangent {x w : E} (hx : ‖x‖ = 1) (hw : ⟪x, w⟫ = 0) (t : ℝ) :
    ‖x + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, hx, inner_smul_right, hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem npath_norm {X v : Points n} (hX : ∀ j, ‖X j‖ = 1) (hv : Tangent X v) (t : ℝ)
    (j : Fin n) : ‖npath X v t j‖ = 1 := by
  have h1 := norm_add_tangent (hX j) (hv j) t
  have hpos : 0 < 1 + t ^ 2 * ‖v j‖ ^ 2 := by positivity
  have hn : ‖X j + t • v j‖ = Real.sqrt (1 + t ^ 2 * ‖v j‖ ^ 2) := by
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  unfold npath
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos), hn,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

theorem hasDerivAt_scale (a : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * a))⁻¹) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * a) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a).const_add 1
    simpa using this
  have h2 := h1.sqrt (by norm_num)
  have h3 := h2.inv (by simp)
  convert h3 using 1
  simp

theorem hasDerivAt_npath (X v : Points n) (j : Fin n) :
    HasDerivAt (fun t => npath X v t j) (v j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => X j + t • v j) (v j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v j)).const_add (X j)
  have h := (hasDerivAt_scale (‖v j‖ ^ 2)).smul h1
  have e1 : (fun t => npath X v t j) =
      fun t => (Real.sqrt (1 + t ^ 2 * ‖v j‖ ^ 2))⁻¹ • (X j + t • v j) := rfl
  rw [e1]
  convert h using 1
  simp

theorem hasDerivAt_npath_inner (X v : Points n) (i j : Fin n) :
    HasDerivAt (fun t => ⟪npath X v t i, npath X v t j⟫) (edgeD X v i j) 0 := by
  have h := (hasDerivAt_npath X v i).inner ℝ (hasDerivAt_npath X v j)
  rw [npath_zero] at h
  unfold edgeD
  convert h using 1
  ring

theorem hasDerivAt_energy_npath {f : ℝ → ℝ} {X v : Points n}
    (hf : ∀ t, t < 1 → DifferentiableAt ℝ f t) (hX1 : ∀ i j, i < j → ⟪X i, X j⟫ < 1) :
    HasDerivAt (fun t => Energy (dot f) (npath X v t)) (firstVar f X v) 0 := by
  have key : ∀ i j, i < j → HasDerivAt (fun t => f ⟪npath X v t i, npath X v t j⟫)
      (deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := fun i j hij =>
    ((hf _ (hX1 i j hij)).hasDerivAt).comp_of_eq 0 (hasDerivAt_npath_inner X v i j)
      (by show ⟪X i, X j⟫ = ⟪npath X v 0 i, npath X v 0 j⟫; rw [npath_zero])
  have e : (fun t => Energy (dot f) (npath X v t)) = fun t =>
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪npath X v t i, npath X v t j⟫ := rfl
  rw [e]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj =>
    key i j (Finset.mem_filter.mp hj).2

/-! ## 单侧导数 -/

theorem eventually_lt_of_deriv_neg {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  have hs := h.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hs (Iio_mem_nhds hd)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  rw [zero_add, smul_eq_mul] at ht
  have := (mul_neg_iff.mp ht)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · exact absurd h1 (not_lt.mpr (inv_pos.mpr htpos).le)

theorem deriv_nonneg_of_min {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0)
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 ≤ g t) : 0 ≤ d := by
  have hs := h.tendsto_slope_zero_right
  apply ge_of_tendsto hs
  filter_upwards [hmin, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr htpos).le (by linarith)

/-! ## 一阶条件 -/

theorem inj_of_le' {X : Points n} (hX : ∀ i, ‖X i‖ = 1) {M : ℝ} (hM : M < 1)
    (h : MaxLe X M) : Function.Injective X := by
  intro i j hij
  by_contra hne
  have := maxLe_ne h hne
  rw [hij, real_inner_self_eq_norm_sq, hX j] at this
  linarith

/-- 约束极小的一阶必要条件。 -/
theorem first_order {f : ℝ → ℝ} {M : ℝ} {X : Points n} (hX : capMin f M X) (hM : M < 1)
    (hf : ∀ t, t < 1 → DifferentiableAt ℝ f t) (v : Points n) (hv : Tangent X v)
    (hact : ∀ i j, i < j → ⟪X i, X j⟫ = M → edgeD X v i j < 0) : 0 ≤ firstVar f X v := by
  obtain ⟨hcfg, hML, hmin⟩ := hX
  have hX1 : ∀ i j, i < j → ⟪X i, X j⟫ < 1 := fun i j hij =>
    inner_lt_one (hcfg.2 i) (hcfg.2 j) (hcfg.1.ne hij.ne)
  -- 小正 `t` 时可行
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), MaxLe (npath X v t) M := by
    have key : ∀ i j : Fin n, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        i < j → ⟪npath X v t i, npath X v t j⟫ ≤ M := by
      intro i j
      by_cases hij : i < j
      · have hg := hasDerivAt_npath_inner X v i j
        rcases (hML i j hij).lt_or_eq with hlt | heq
        · have hc := hg.continuousAt
          have : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪npath X v t i, npath X v t j⟫ < M := by
            apply hc.eventually_lt continuousAt_const
            rw [npath_zero]; exact hlt
          filter_upwards [nhdsWithin_le_nhds this] with t ht _
          exact ht.le
        · have := eventually_lt_of_deriv_neg hg (hact i j hij heq)
          filter_upwards [this] with t ht _
          rw [npath_zero, heq] at ht
          exact ht.le
      · exact Filter.Eventually.of_forall fun t h => absurd h hij
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      key i j] with t ht i j hij
    exact ht i j hij
  have hcfg' : ∀ᶠ t in 𝓝[>] (0 : ℝ), Configuration (npath X v t) := by
    filter_upwards [hfeas] with t ht
    exact ⟨inj_of_le' (npath_norm hcfg.2 hv t) hM ht, npath_norm hcfg.2 hv t⟩
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Energy (dot f) (npath X v 0) ≤ Energy (dot f) (npath X v t) := by
    filter_upwards [hfeas, hcfg'] with t h1 h2
    rw [npath_zero]
    exact hmin _ h2 h1
  exact deriv_nonneg_of_min (hasDerivAt_energy_npath hf hX1) hge

end Sphere.Work.M529.First
