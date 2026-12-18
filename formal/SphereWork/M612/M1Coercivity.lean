import SphereWork.M612.M2Setup
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Metric

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks

/-- Homogeneity of the second variation in its direction. -/
theorem secondVar_smul (f : ℝ → ℝ) (X : Points 7) (a : ℝ) (v : Points 7) :
    secondVar f X (a • v) = a ^ 2 * secondVar f X v := by
  unfold secondVar edgeD
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : ⟪(a • v) i, X j⟫ + ⟪X i, (a • v) j⟫ =
      a * (⟪v i, X j⟫ + ⟪X i, v j⟫) := by
    simp [inner_smul_left, inner_smul_right]
    ring
  have h2 : 2 * ⟪(a • v) i, (a • v) j⟫ -
      ⟪X i, X j⟫ * (‖(a • v) i‖ ^ 2 + ‖(a • v) j‖ ^ 2) =
      a ^ 2 * (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    simp [inner_smul_left, inner_smul_right, norm_smul, mul_pow]
    ring
  rw [h1, h2]
  ring

theorem secondVar_zero (f : ℝ → ℝ) (X : Points 7) :
    secondVar f X 0 = 0 := by
  simpa using secondVar_smul f X 0 0

lemma continuous_secondVar (f : ℝ → ℝ) (X : Points 7) :
    Continuous (fun v : Points 7 => secondVar f X v) := by
  unfold secondVar edgeD
  fun_prop

/-- Positive definiteness of a continuous quadratic form on a finite-dimensional
subspace yields a uniform quadratic lower bound. -/
theorem quadratic_lower_bound
    (Q : Points 7 → ℝ) (L : Submodule ℝ (Points 7))
    (hQsmul : ∀ (a : ℝ) (v : Points 7), Q (a • v) = a ^ 2 * Q v)
    (hQcont : Continuous Q)
    (hpos : ∀ v : L, v ≠ 0 → 0 < Q (v : Points 7)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : L, c * ‖(v : Points 7)‖ ^ 2 ≤ Q (v : Points 7) := by
  by_cases htriv : ∀ v : L, v = 0
  · refine ⟨1, one_pos, ?_⟩
    intro v
    have hv : (v : Points 7) = 0 := by
      have := congrArg Subtype.val (htriv v)
      simpa using this
    simp [hv]
    -- need Q 0 = 0
    have h0 := hQsmul 0 (0 : Points 7)
    simp only [smul_zero, zero_pow two_ne_zero, zero_mul] at h0
    -- h0 : Q 0 = 0
    simp [h0]
  · push_neg at htriv
    obtain ⟨v0, hv0⟩ := htriv
    let QL : L → ℝ := fun v => Q (v : Points 7)
    have hQLcont : Continuous QL := hQcont.comp continuous_subtype_val
    have hv0n : ‖v0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hsphere : (Metric.sphere (0 : L) (1 : ℝ)).Nonempty := by
      refine ⟨‖v0‖⁻¹ • v0, ?_⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm]
      field_simp [hv0n]
    obtain ⟨m, hmsph, hmin⟩ :=
      (isCompact_sphere (0 : L) (1 : ℝ)).exists_isMinOn hsphere hQLcont.continuousOn
    have hmne : m ≠ 0 := by
      intro hm
      simp [hm] at hmsph
    have hmpos : 0 < Q (m : Points 7) := hpos m hmne
    refine ⟨Q (m : Points 7), hmpos, ?_⟩
    intro v
    by_cases hv : v = 0
    · subst hv
      have h0 := hQsmul 0 (0 : Points 7)
      simp only [smul_zero, zero_pow two_ne_zero, zero_mul] at h0
      simp [h0]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hmem : (‖v‖⁻¹ • v : L) ∈ Metric.sphere (0 : L) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm]
        field_simp [hvn]
      have hle : Q (m : Points 7) ≤ Q ((‖v‖⁻¹ • v : L) : Points 7) := hmin hmem
      have hcoe : ((‖v‖⁻¹ • v : L) : Points 7) = ‖v‖⁻¹ • (v : Points 7) := rfl
      rw [hcoe, hQsmul] at hle
      have hcoene : (v : Points 7) ≠ 0 := fun h => hv (Subtype.ext h)
      have hnormne : ‖(v : Points 7)‖ ≠ 0 := norm_ne_zero_iff.mpr hcoene
      have hsq : 0 < ‖(v : Points 7)‖ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hle hsq.le
      have hnormeq : ‖v‖ = ‖(v : Points 7)‖ := rfl
      rw [hnormeq] at this
      have hsimp : (‖(v : Points 7)‖⁻¹) ^ 2 * ‖(v : Points 7)‖ ^ 2 = 1 := by
        field_simp [hnormne]
      have hrew : ‖(v : Points 7)‖⁻¹ ^ 2 * Q (v : Points 7) * ‖(v : Points 7)‖ ^ 2 =
          Q (v : Points 7) * ((‖(v : Points 7)‖⁻¹) ^ 2 * ‖(v : Points 7)‖ ^ 2) := by ring
      rw [hrew, hsimp, mul_one] at this
      exact this

/-- The uniform coercivity bound for the stable block of the bipyramid. -/
theorem stable_secondVar_lower_bound
    {f : ℝ → ℝ}
    (hf : ∀ w : Points 7, inStableBlock w → w ≠ 0 → 0 < secondVar f bipyramid w) :
    ∃ c : ℝ, 0 < c ∧
      ∀ w : Points 7, inStableBlock w → c * ‖w‖ ^ 2 ≤ secondVar f bipyramid w := by
  have h := quadratic_lower_bound (fun v => secondVar f bipyramid v)
    (Sphere.Work.M612.M2.stableSpace)
    (fun a v => secondVar_smul f bipyramid a v)
    (continuous_secondVar f bipyramid)
    (fun v hv => hf (v : Points 7) v.2 (fun h => hv (Subtype.ext h)))
  obtain ⟨c, hc, hbound⟩ := h
  refine ⟨c, hc, ?_⟩
  intro w hw
  exact hbound ⟨w, hw⟩

end Sphere.Work.M612.M1
