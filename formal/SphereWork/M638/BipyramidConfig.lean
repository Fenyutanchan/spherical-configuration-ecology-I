import SphereTasks.Part6B
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Legality of the standard seven-point bipyramid

This module proves `Configuration bipyramid` directly from the coordinate
definition in `Sphere.Tasks`.  It neither depends on nor uses `SevenInput`, and in
particular does not assume unit length or injectivity of an external source
configuration.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks

namespace Sphere.Work.M638

private lemma coord0 (x y z : ℝ) : xyz x y z 0 = x := rfl
private lemma coord1 (x y z : ℝ) : xyz x y z 1 = y := rfl
private lemma coord2 (x y z : ℝ) : xyz x y z 2 = z := rfl

private lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyz]

private lemma bipyramid_pole_zero (i : Fin 7) (hi : i.val = 0) :
    bipyramid i = xyz 0 0 1 := by
  simp [bipyramid, hi]

private lemma bipyramid_pole_one (i : Fin 7) (hi : i.val = 1) :
    bipyramid i = xyz 0 0 (-1) := by
  simp [bipyramid, hi]

private lemma bipyramid_equator (i : Fin 7) (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1) :
    bipyramid i =
      xyz (Real.cos (((i.val - 2 : ℕ) : ℝ) * (2 * Real.pi / 5)))
          (Real.sin (((i.val - 2 : ℕ) : ℝ) * (2 * Real.pi / 5))) 0 := by
  simp [bipyramid, polar, hi0, hi1]

private lemma equator_angle_abs_lt_two_pi (k l : Fin 5) :
    |(k.val : ℝ) * (2 * Real.pi / 5) - (l.val : ℝ) * (2 * Real.pi / 5)|
      < 2 * Real.pi := by
  have hk : (k.val : ℝ) ≤ 4 := by
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hl : (l.val : ℝ) ≤ 4 := by
    exact_mod_cast Nat.le_of_lt_succ l.isLt
  have hk0 : (0 : ℝ) ≤ k.val := by exact_mod_cast Nat.zero_le k.val
  have hl0 : (0 : ℝ) ≤ l.val := by exact_mod_cast Nat.zero_le l.val
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← sub_mul, abs_mul]
  have hq : 0 ≤ 2 * Real.pi / 5 := by positivity
  rw [abs_of_nonneg hq]
  have habs : |(k.val : ℝ) - (l.val : ℝ)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith

private lemma equator_angle_eq_iff (k l : Fin 5) :
    (k.val : ℝ) * (2 * Real.pi / 5) = (l.val : ℝ) * (2 * Real.pi / 5) ↔
      k = l := by
  constructor
  · intro h
    have hfac : (2 * Real.pi / 5) ≠ 0 := by positivity
    have hcast : (k.val : ℝ) = (l.val : ℝ) := by
      exact (mul_right_cancel₀ hfac h)
    exact Fin.ext (by exact_mod_cast hcast)
  · intro h
    rw [h]

private lemma equator_xyz_injective (k l : Fin 5) :
    xyz (Real.cos ((k.val : ℝ) * (2 * Real.pi / 5)))
        (Real.sin ((k.val : ℝ) * (2 * Real.pi / 5))) 0 =
      xyz (Real.cos ((l.val : ℝ) * (2 * Real.pi / 5)))
          (Real.sin ((l.val : ℝ) * (2 * Real.pi / 5))) 0 → k = l := by
  intro h
  have hc : Real.cos ((k.val : ℝ) * (2 * Real.pi / 5)) =
      Real.cos ((l.val : ℝ) * (2 * Real.pi / 5)) := by
    have := congrArg (fun p : E => p 0) h
    simpa only [coord0] using this
  have hs : Real.sin ((k.val : ℝ) * (2 * Real.pi / 5)) =
      Real.sin ((l.val : ℝ) * (2 * Real.pi / 5)) := by
    have := congrArg (fun p : E => p 1) h
    simpa only [coord1] using this
  have hcircle : circleMap 0 1 ((k.val : ℝ) * (2 * Real.pi / 5)) =
      circleMap 0 1 ((l.val : ℝ) * (2 * Real.pi / 5)) := by
    apply Complex.ext
    · simp [circleMap_zero_re, hc]
    · simp [circleMap_zero_im, hs]
  have hang : (k.val : ℝ) * (2 * Real.pi / 5) =
      (l.val : ℝ) * (2 * Real.pi / 5) :=
    eq_of_circleMap_eq (a := (k.val : ℝ) * (2 * Real.pi / 5))
      (b := (l.val : ℝ) * (2 * Real.pi / 5)) (R := 1) (c := 0)
      one_ne_zero (equator_angle_abs_lt_two_pi k l) hcircle
  exact (equator_angle_eq_iff k l).mp hang

theorem unit_bipyramid (i : Fin 7) : ‖bipyramid i‖ = 1 := by
  have hsq : ‖bipyramid i‖ ^ 2 = 1 := by
    by_cases h0 : i.val = 0
    · simp [bipyramid_pole_zero i h0, norm_xyz_sq]
    · by_cases h1 : i.val = 1
      · simp [bipyramid_pole_one i h1, norm_xyz_sq]
      · rw [bipyramid_equator i h0 h1, norm_xyz_sq]
        have htrig := Real.sin_sq_add_cos_sq
          (((i.val - 2 : ℕ) : ℝ) * (2 * Real.pi / 5))
        nlinarith
  nlinarith [norm_nonneg (bipyramid i)]

theorem injective_bipyramid : Function.Injective bipyramid := by
  intro i j h
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · have h2 := congrArg (fun p : E => p 2) h
      rw [bipyramid_pole_zero i hi0] at h2
      rcases (show j.val = 1 ∨ 2 ≤ j.val by omega) with hj1 | hj2
      · rw [bipyramid_pole_one j hj1] at h2
        simp only [coord2] at h2
        norm_num at h2
      · rw [bipyramid_equator j hj0 (by omega)] at h2
        simp only [coord2] at h2
        norm_num at h2
  · by_cases hi1 : i.val = 1
    · by_cases hj1 : j.val = 1
      · exact Fin.ext (by omega)
      · have h2 := congrArg (fun p : E => p 2) h
        rw [bipyramid_pole_one i hi1] at h2
        rcases (show j.val = 0 ∨ 2 ≤ j.val by omega) with hj0 | hj2
        · rw [bipyramid_pole_zero j hj0] at h2
          simp only [coord2] at h2
          norm_num at h2
        · rw [bipyramid_equator j (by omega) (by omega)] at h2
          simp only [coord2] at h2
          norm_num at h2
    · have hi2 : 2 ≤ i.val := by omega
      by_cases hj0 : j.val = 0
      · have h2 := congrArg (fun p : E => p 2) h
        rw [bipyramid_equator i hi0 hi1, bipyramid_pole_zero j hj0] at h2
        simp only [coord2] at h2
        norm_num at h2
      · by_cases hj1 : j.val = 1
        · have h2 := congrArg (fun p : E => p 2) h
          rw [bipyramid_equator i hi0 hi1, bipyramid_pole_one j hj1] at h2
          simp only [coord2] at h2
          norm_num at h2
        · have hj2 : 2 ≤ j.val := by omega
          rw [bipyramid_equator i hi0 hi1, bipyramid_equator j hj0 hj1] at h
          let k : Fin 5 := ⟨i.val - 2, by omega⟩
          let l : Fin 5 := ⟨j.val - 2, by omega⟩
          have h' : xyz (Real.cos ((k.val : ℝ) * (2 * Real.pi / 5)))
              (Real.sin ((k.val : ℝ) * (2 * Real.pi / 5))) 0 =
              xyz (Real.cos ((l.val : ℝ) * (2 * Real.pi / 5)))
                  (Real.sin ((l.val : ℝ) * (2 * Real.pi / 5))) 0 := by
            simpa only [k, l] using h
          have hkl : k = l := equator_xyz_injective k l h'
          have hsub : i.val - 2 = j.val - 2 := congrArg Fin.val hkl
          exact Fin.ext (by omega)

/-- The standard seven-point bipyramid is a legal spherical configuration. -/
theorem configuration_bipyramid : Configuration bipyramid :=
  ⟨injective_bipyramid, unit_bipyramid⟩

/-- Alias matching the naming used by earlier local M606 development. -/
theorem bipyramid_configuration : Configuration bipyramid :=
  configuration_bipyramid

end Sphere.Work.M638
