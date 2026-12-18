import SphereTasks.Part6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# M610：双锥的坐标

记 `r = √5`，`c₁ = cos 72° = (r - 1)/4`，`c₂ = cos 144° = -(r + 1)/4`，`s₁ = sin 72°`，
`s₂ = sin 144° = s₁ (r - 1)/2`，`s₁² = (5 + r)/8`。双锥的七个点为两极与
`(1, 0)`、`(c₁, s₁)`、`(c₂, s₂)`、`(c₂, -s₂)`、`(c₁, -s₁)`；临界方向在赤道点的竖直分量为
`z₁ cos 2θ + z₂ sin 2θ`。两两内积只取 `-1, 0, c₁, c₂`。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M612
open Sphere Sphere.Tasks Real

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [ip]; rfl

theorem xyz_eta (p : E) : p = xyz (p 0) (p 1) (p 2) := by
  ext k; fin_cases k <;> rfl

theorem ext3 {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  rw [xyz_eta v, xyz_eta w, h0, h1, h2]

/-! ## 常数 -/

/-- `√5`。 -/
def r5 : ℝ := Real.sqrt 5
/-- `sin 72°`。 -/
def s1 : ℝ := Real.sin (2 * π / 5)
def c1 : ℝ := (r5 - 1) / 4
def c2 : ℝ := -(r5 + 1) / 4
def s2 : ℝ := s1 * (r5 - 1) / 2

theorem r5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem r5_pos : 0 < r5 := Real.sqrt_pos.mpr (by norm_num)

theorem r5_bounds : 2.236 < r5 ∧ r5 < 2.2361 := by
  have h := r5_sq
  constructor <;> nlinarith [r5_pos]

theorem cos72 : Real.cos (2 * π / 5) = c1 := by
  have h := Real.cos_pi_div_five
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, h]
  unfold c1 r5
  have h5 := r5_sq
  unfold r5 at h5
  linear_combination (1 / 8 : ℝ) * h5

theorem s1_pos : 0 < s1 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem s1_sq : s1 ^ 2 = (5 + r5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (2 * π / 5)
  rw [cos72] at h
  unfold c1 at h
  unfold s1
  linear_combination h - (1 / 16 : ℝ) * r5_sq

theorem cos144 : Real.cos (2 * (2 * π / 5)) = c2 := by
  rw [Real.cos_two_mul, cos72]
  unfold c1 c2
  linear_combination (1 / 8 : ℝ) * r5_sq

theorem sin144 : Real.sin (2 * (2 * π / 5)) = s2 := by
  rw [Real.sin_two_mul, cos72]
  unfold c1 s2 s1
  ring

/-! ## 双锥 -/

/-- 双锥的显式坐标。 -/
def B : Points 7 :=
  ![xyz 0 0 1, xyz 0 0 (-1), xyz 1 0 0, xyz c1 s1 0, xyz c2 s2 0, xyz c2 (-s2) 0,
    xyz c1 (-s1) 0]

theorem polar_zero (a : ℝ) : polar 0 a = xyz (Real.cos a) (Real.sin a) 0 := by
  simp [polar]

theorem bip_eq : bipyramid = B := by
  funext i
  fin_cases i
  · rfl
  · rfl
  all_goals
    simp only [bipyramid, Fin.reduceFinMk, Fin.isValue]
    norm_num
    rw [polar_zero]
  · rw [Real.cos_zero, Real.sin_zero]; rfl
  · rw [cos72]; rfl
  · rw [cos144, sin144]; rfl
  · rw [show (3 : ℝ) * (2 * π / 5) = 2 * π - 2 * (2 * π / 5) by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos144, sin144]; rfl
  · rw [show (4 : ℝ) * (2 * π / 5) = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos72]; rfl

end Sphere.Work.M612
