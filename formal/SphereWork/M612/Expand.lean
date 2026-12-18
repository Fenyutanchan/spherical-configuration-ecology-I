import SphereWork.M612.Trig
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# M610：内积表、局部坐标与基础核的导数

双锥两两内积的取值表；切向量在每个赤道点写成方位分量 `α` 与竖直分量 `β`，两极写成水平
分量；基础核 `1/(1 - t)` 在 `-1, 0, c₁, c₂` 处的一、二阶导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology

namespace Sphere.Work.M612
open Sphere Sphere.Tasks Real

theorem cs1 : c1 ^ 2 + s1 ^ 2 = 1 := by
  rw [s1_sq]; unfold c1; linear_combination (1 / 16 : ℝ) * r5_sq

theorem cs2 : c2 ^ 2 + s2 ^ 2 = 1 := by
  unfold c2 s2
  linear_combination ((r5 - 1) ^ 2 / 4) * s1_sq + ((r5 + 5) / 32) * r5_sq

/-! ## 内积表 -/

theorem ipB_0_1 : ⟪B 0, B 1⟫ = -1 := by
  show ⟪xyz 0 0 1, xyz 0 0 (-1)⟫ = -1
  rw [inner_xyz]
  ring

theorem ipB_0_2 : ⟪B 0, B 2⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz 1 0 0⟫ = 0
  rw [inner_xyz]
  ring

theorem ipB_0_3 : ⟪B 0, B 3⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c1 s1 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_0_4 : ⟪B 0, B 4⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c2 s2 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_0_5 : ⟪B 0, B 5⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c2 (-s2) 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_0_6 : ⟪B 0, B 6⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c1 (-s1) 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_1_2 : ⟪B 1, B 2⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz 1 0 0⟫ = 0
  rw [inner_xyz]
  ring

theorem ipB_1_3 : ⟪B 1, B 3⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c1 s1 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_1_4 : ⟪B 1, B 4⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c2 s2 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_1_5 : ⟪B 1, B 5⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c2 (-s2) 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_1_6 : ⟪B 1, B 6⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c1 (-s1) 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_2_3 : ⟪B 2, B 3⟫ = c1 := by
  show ⟪xyz 1 0 0, xyz c1 s1 0⟫ = c1
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_2_4 : ⟪B 2, B 4⟫ = c2 := by
  show ⟪xyz 1 0 0, xyz c2 s2 0⟫ = c2
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_2_5 : ⟪B 2, B 5⟫ = c2 := by
  show ⟪xyz 1 0 0, xyz c2 (-s2) 0⟫ = c2
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_2_6 : ⟪B 2, B 6⟫ = c1 := by
  show ⟪xyz 1 0 0, xyz c1 (-s1) 0⟫ = c1
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_3_4 : ⟪B 3, B 4⟫ = c1 := by
  show ⟪xyz c1 s1 0, xyz c2 s2 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (0) * r5_sq + (r5/2 - 1/2) * s1_sq

theorem ipB_3_5 : ⟪B 3, B 5⟫ = c2 := by
  show ⟪xyz c1 s1 0, xyz c2 (-s2) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-1/8) * r5_sq + (1/2 - r5/2) * s1_sq

theorem ipB_3_6 : ⟪B 3, B 6⟫ = c2 := by
  show ⟪xyz c1 s1 0, xyz c1 (-s1) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2
  linear_combination (1/16) * r5_sq + (-1) * s1_sq

theorem ipB_4_5 : ⟪B 4, B 5⟫ = c1 := by
  show ⟪xyz c2 s2 0, xyz c2 (-s2) 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-r5/32 - 1/32) * r5_sq + (-r5^2/4 + r5/2 - 1/4) * s1_sq

theorem ipB_4_6 : ⟪B 4, B 6⟫ = c2 := by
  show ⟪xyz c2 s2 0, xyz c1 (-s1) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-1/8) * r5_sq + (1/2 - r5/2) * s1_sq

theorem ipB_5_6 : ⟪B 5, B 6⟫ = c1 := by
  show ⟪xyz c2 (-s2) 0, xyz c1 (-s1) 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (0) * r5_sq + (r5/2 - 1/2) * s1_sq


theorem norm_xyz_sq (a b c : ℝ) : ‖xyz a b c‖ ^ 2 = a * a + b * b + c * c := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]

/-! ## 局部坐标 -/

/-- 在方向 `(C, S, 0)` 的赤道点处，方位分量 `a`、竖直分量 `b` 的切向量。 -/
def pt (C S a b : ℝ) : E := xyz (-(S * a)) (C * a) b

/-- 方位分量。 -/
def az (C S : ℝ) (p : E) : ℝ := -S * p 0 + C * p 1

/-- 由十四个局部坐标给出的切向量。 -/
def Wloc (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) : Points 7 :=
  ![xyz aN bN 0, xyz aS bS 0, pt 1 0 a0 b0, pt c1 s1 a1 b1, pt c2 s2 a2 b2, pt c2 (-s2) a3 b3,
    pt c1 (-s1) a4 b4]

theorem loc_point {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1) {p : E} (ht : ⟪xyz C S 0, p⟫ = 0) :
    p = pt C S (az C S p) (p 2) := by
  rw [ip] at ht
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at ht
  apply ext3
  · show p 0 = -(S * (-S * p 0 + C * p 1))
    linear_combination C * ht - p 0 * hcs
  · show p 1 = C * (-S * p 0 + C * p 1)
    linear_combination S * ht - p 1 * hcs
  · rfl

theorem loc_pole {p : E} {s : ℝ} (hs : s ≠ 0) (ht : ⟪xyz 0 0 s, p⟫ = 0) :
    p = xyz (p 0) (p 1) 0 := by
  rw [ip] at ht
  simp only [xyz_apply0, xyz_apply1, xyz_apply2, zero_mul, zero_add] at ht
  have : p 2 = 0 := by
    rcases mul_eq_zero.mp ht with h | h
    · exact absurd h hs
    · exact h
  apply ext3 <;> simp [xyz_apply0, xyz_apply1, xyz_apply2, this]

/-- 切向量等于其局部坐标给出的向量。 -/
theorem tangent_loc {v : Points 7} (hv : Tangent B v) :
    v = Wloc (az 1 0 (v 2)) (az c1 s1 (v 3)) (az c2 s2 (v 4)) (az c2 (-s2) (v 5))
      (az c1 (-s1) (v 6)) (v 2 2) (v 3 2) (v 4 2) (v 5 2) (v 6 2) (v 0 0) (v 0 1) (v 1 0)
      (v 1 1) := by
  have h1 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h2 : c2 ^ 2 + (-s2) ^ 2 = 1 := by rw [neg_sq]; exact cs2
  have h3 : c1 ^ 2 + (-s1) ^ 2 = 1 := by rw [neg_sq]; exact cs1
  funext i
  fin_cases i
  · exact loc_pole one_ne_zero (hv 0)
  · exact loc_pole (by norm_num) (hv 1)
  · exact loc_point h1 (hv 2)
  · exact loc_point cs1 (hv 3)
  · exact loc_point cs2 (hv 4)
  · exact loc_point h2 (hv 5)
  · exact loc_point h3 (hv 6)

/-! ## 基础核的导数 -/

theorem invOne_hasDerivAt {t : ℝ} (ht : t ≠ 1) : HasDerivAt invOne (1 / (1 - t) ^ 2) t := by
  have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h := ((hasDerivAt_id' t).const_sub 1).inv h1
  have e : invOne = fun s => (1 - s)⁻¹ := by funext s; simp [invOne, one_div]
  rw [e]
  convert h using 1
  field_simp

theorem deriv_invOne {t : ℝ} (ht : t ≠ 1) : deriv invOne t = 1 / (1 - t) ^ 2 :=
  (invOne_hasDerivAt ht).deriv

theorem deriv2_invOne {t : ℝ} (ht : t < 1) : iteratedDeriv 2 invOne t = 2 / (1 - t) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv invOne =ᶠ[𝓝 t] fun s => 1 / (1 - s) ^ 2 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact deriv_invOne (ne_of_lt hs)
  rw [hev.deriv_eq]
  have h2 : (1 - t) ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht).symm
  have h1 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have hd := hc.pow 2
  have hi := hd.inv h1
  have e : (fun s : ℝ => 1 / (1 - s) ^ 2) = fun s : ℝ => ((1 - s) ^ 2)⁻¹ := by
    funext s; rw [one_div]
  have e2 : (fun s : ℝ => ((1 - s) ^ 2)⁻¹) = ((fun s : ℝ => 1 - s) ^ 2)⁻¹ := by
    funext s; simp [Pi.pow_apply, Pi.inv_apply]
  rw [e, e2, hi.deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem c1_lt : c1 < 1 := by unfold c1; linarith [r5_bounds.2]
theorem c2_lt : c2 < 1 := by unfold c2; linarith [r5_pos]

theorem dv_m1 : deriv invOne (-1) = 1 / 4 := by rw [deriv_invOne (by norm_num)]; norm_num
theorem dv_0 : deriv invOne 0 = 1 := by rw [deriv_invOne (by norm_num)]; norm_num
theorem dv_c1 : deriv invOne c1 = (6 + 2 * r5) / 5 := by
  rw [deriv_invOne c1_lt.ne]
  unfold c1
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith [r5_bounds.2])) (by norm_num)]
  linear_combination (-(r5 - 7) / 8) * r5_sq
theorem dv_c2 : deriv invOne c2 = (6 - 2 * r5) / 5 := by
  rw [deriv_invOne c2_lt.ne]
  unfold c2
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith [r5_pos])) (by norm_num)]
  linear_combination ((r5 + 7) / 8) * r5_sq
theorem d2_m1 : iteratedDeriv 2 invOne (-1) = 1 / 4 := by
  rw [deriv2_invOne (by norm_num)]; norm_num
theorem d2_0 : iteratedDeriv 2 invOne 0 = 2 := by rw [deriv2_invOne (by norm_num)]; norm_num
theorem d2_c1 : iteratedDeriv 2 invOne c1 = 16 / 5 + 32 * r5 / 25 := by
  rw [deriv2_invOne c1_lt]
  unfold c1
  rw [div_eq_iff (pow_ne_zero 3 (by linarith [r5_bounds.2]))]
  linear_combination ((2 * r5 ^ 2 - 25 * r5 + 85) / 100) * r5_sq
theorem d2_c2 : iteratedDeriv 2 invOne c2 = 16 / 5 - 32 * r5 / 25 := by
  rw [deriv2_invOne c2_lt]
  unfold c2
  rw [div_eq_iff (pow_ne_zero 3 (by linarith [r5_pos]))]
  linear_combination ((2 * r5 ^ 2 + 25 * r5 + 85) / 100) * r5_sq

end Sphere.Work.M612
