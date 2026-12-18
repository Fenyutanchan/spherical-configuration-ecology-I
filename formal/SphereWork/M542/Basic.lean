import SphereTasks.Part5

/-!
# M542：`inHalf` 的直角坐标、内积表与能量

把 `inHalf M u v ψ` 写成上环高度 `a, h`、下环深度 `b, e`
及 `c = cos θ, s = sin θ` 的直角坐标八点 `ring8`。列出全部内积，
并按八条同环相邻边、四条对径边与十六条跨环边写出能量。
本文件复制自本人在 PR #820（M538）中的同名文件；坐标辅助引理改编自已合并的 M805 证明。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Basic.lean`（PR #837）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 坐标 -/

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

theorem norm_xyz_of_sq (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]; nlinarith
  nlinarith [norm_nonneg (xyz x y z)]

theorem fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  fin_cases i <;> simp

/-! ## 八点 -/

/-- 纬圈半径。 -/
def R (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

theorem R_sq {t : ℝ} (ht : t ^ 2 ≤ 1) : R t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)

theorem R_nonneg (t : ℝ) : 0 ≤ R t := Real.sqrt_nonneg _

theorem R_pos {t : ℝ} (ht : t ^ 2 < 1) : 0 < R t := Real.sqrt_pos.mpr (by linarith)

/-- `inHalf` 的直角坐标：上环 `a`（`x` 轴）、`h`（`y` 轴），下环 `b, e` 转过 `θ`。 -/
def ring8 (a b h e c s : ℝ) : Points 8 :=
  ![xyz (R a) 0 a, xyz (R b * c) (R b * s) (-b), xyz 0 (R h) h,
    xyz (-(R e * s)) (R e * c) (-e), xyz (-R a) 0 a, xyz (-(R b * c)) (-(R b * s)) (-b),
    xyz 0 (-R h) h, xyz (R e * s) (-(R e * c)) (-e)]

section points
variable (a b h e c s : ℝ)
theorem ring8_0 : ring8 a b h e c s 0 = xyz (R a) 0 a := rfl
theorem ring8_1 : ring8 a b h e c s 1 = xyz (R b * c) (R b * s) (-b) := rfl
theorem ring8_2 : ring8 a b h e c s 2 = xyz 0 (R h) h := rfl
theorem ring8_3 : ring8 a b h e c s 3 = xyz (-(R e * s)) (R e * c) (-e) := rfl
theorem ring8_4 : ring8 a b h e c s 4 = xyz (-R a) 0 a := rfl
theorem ring8_5 : ring8 a b h e c s 5 = xyz (-(R b * c)) (-(R b * s)) (-b) := rfl
theorem ring8_6 : ring8 a b h e c s 6 = xyz 0 (-R h) h := rfl
theorem ring8_7 : ring8 a b h e c s 7 = xyz (R e * s) (-(R e * c)) (-e) := rfl
end points

theorem cos_three_halves : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

theorem sin_three_halves : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

theorem polar_eq (z a : ℝ) : polar z a = xyz (R z * Real.cos a) (R z * Real.sin a) z := rfl

theorem polar_neg (z a : ℝ) :
    polar (-z) a = xyz (R z * Real.cos a) (R z * Real.sin a) (-z) := by
  simp only [polar_eq, R, neg_sq]

/-- `inHalf` 与 `ring8` 相同。 -/
theorem inHalf_ring8 (M u v ψ : ℝ) :
    inHalf M u v ψ = ring8 (Real.sqrt M * Real.exp u) (Real.sqrt M * Real.exp v)
      (Real.sqrt M * Real.exp (-u)) (Real.sqrt M * Real.exp (-v))
      (Real.cos (Real.pi / 4 + ψ)) (Real.sin (Real.pi / 4 + ψ)) := by
  set θ := Real.pi / 4 + ψ
  have c1 : Real.cos (θ + Real.pi / 2) = -Real.sin θ := Real.cos_add_pi_div_two θ
  have s1 : Real.sin (θ + Real.pi / 2) = Real.cos θ := Real.sin_add_pi_div_two θ
  have c2 : Real.cos (θ + Real.pi) = -Real.cos θ := Real.cos_add_pi θ
  have s2 : Real.sin (θ + Real.pi) = -Real.sin θ := Real.sin_add_pi θ
  have c3 : Real.cos (θ + 3 * Real.pi / 2) = Real.sin θ := by
    rw [show θ + 3 * Real.pi / 2 = θ + Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, s2, neg_neg]
  have s3 : Real.sin (θ + 3 * Real.pi / 2) = -Real.cos θ := by
    rw [show θ + 3 * Real.pi / 2 = θ + Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, c2]
  funext i
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change polar _ 0 = _
    rw [polar_eq, ring8_0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  · change polar (-_) θ = _
    rw [polar_neg, ring8_1]
  · change polar _ (Real.pi / 2) = _
    rw [polar_eq, ring8_2, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
  · change polar (-_) (θ + Real.pi / 2) = _
    rw [polar_neg, ring8_3, c1, s1]; congr 1; ring
  · change polar _ Real.pi = _
    rw [polar_eq, ring8_4, Real.cos_pi, Real.sin_pi, mul_zero]; congr 1; ring
  · change polar (-_) (θ + Real.pi) = _
    rw [polar_neg, ring8_5, c2, s2]; congr 1 <;> ring
  · change polar _ (3 * Real.pi / 2) = _
    rw [polar_eq, ring8_6, cos_three_halves, sin_three_halves, mul_zero]; congr 1; ring
  · change polar (-_) (θ + 3 * Real.pi / 2) = _
    rw [polar_neg, ring8_7, c3, s3]; congr 1; ring

/-! ## 内积表 -/

/-- 跨环正号项。 -/
def Qp (i j c : ℝ) : ℝ := -(i * j) + R i * R j * c
/-- 跨环负号项。 -/
def Qm (i j c : ℝ) : ℝ := -(i * j) - R i * R j * c

/-- `ring8` 的内积表。 -/
def tab (a b h e c s : ℝ) (i j : Fin 8) : ℝ :=
  (![![1, Qp a b c, a * h, Qm a e s, 2 * a ^ 2 - 1, Qm a b c, a * h, Qp a e s],
    ![Qp a b c, 1, Qp h b s, b * e, Qm a b c, 2 * b ^ 2 - 1, Qm h b s, b * e],
    ![a * h, Qp h b s, 1, Qp h e c, a * h, Qm h b s, 2 * h ^ 2 - 1, Qm h e c],
    ![Qm a e s, b * e, Qp h e c, 1, Qp a e s, b * e, Qm h e c, 2 * e ^ 2 - 1],
    ![2 * a ^ 2 - 1, Qm a b c, a * h, Qp a e s, 1, Qp a b c, a * h, Qm a e s],
    ![Qm a b c, 2 * b ^ 2 - 1, Qm h b s, b * e, Qp a b c, 1, Qp h b s, b * e],
    ![a * h, Qm h b s, 2 * h ^ 2 - 1, Qm h e c, a * h, Qp h b s, 1, Qp h e c],
    ![Qp a e s, b * e, Qm h e c, 2 * e ^ 2 - 1, Qm a e s, b * e, Qp h e c, 1]] :
    Fin 8 → Fin 8 → ℝ) i j

theorem ip_ring8 {a b h e c s : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hh : h ^ 2 ≤ 1)
    (he : e ^ 2 ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1) (i j : Fin 8) :
    ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = tab a b h e c s i j := by
  have ra := R_sq ha
  have rb := R_sq hb
  have rh := R_sq hh
  have re := R_sq he
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    inner_xyz, tab, Qp, Qm] <;>
  simp <;>
  first
  | ring1
  | linear_combination ra
  | linear_combination (-1 : ℝ) * ra
  | linear_combination R b ^ 2 * hcs + rb
  | linear_combination (-R b ^ 2) * hcs - rb
  | linear_combination rh
  | linear_combination (-1 : ℝ) * rh
  | linear_combination R e ^ 2 * hcs + re
  | linear_combination (-R e ^ 2) * hcs - re

/-- 每个点都是单位向量。 -/
theorem ring8_norm {a b h e c s : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hh : h ^ 2 ≤ 1)
    (he : e ^ 2 ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1) (i : Fin 8) : ‖ring8 a b h e c s i‖ = 1 := by
  have h1 := ip_ring8 ha hb hh he hcs i i
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ‖ring8 a b h e c s i‖ ^ 2 = 1 := by
    rw [h1]
    rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tab]
  nlinarith [norm_nonneg (ring8 a b h e c s i)]

/-! ## 能量 -/

/-- 二十八条边的展开。 -/
theorem sum_pairs_eight (F : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 + F 1 2 + F 1 3 + F 1 4 +
      F 1 5 + F 1 6 + F 1 7 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 + F 3 4 + F 3 5 +
      F 3 6 + F 3 7 + F 4 5 + F 4 6 + F 4 7 + F 5 6 + F 5 7 + F 6 7 := by
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num
  ring

/-- 按边型合并的能量。 -/
def chord (f : ℝ → ℝ) (a b h e c s : ℝ) : ℝ :=
  4 * f (a * h) + 4 * f (b * e) + f (2 * a ^ 2 - 1) + f (2 * b ^ 2 - 1) +
    f (2 * h ^ 2 - 1) + f (2 * e ^ 2 - 1) +
    2 * (f (Qp a b c) + f (Qm a b c) + f (Qp a e s) + f (Qm a e s) +
      f (Qp h b s) + f (Qm h b s) + f (Qp h e c) + f (Qm h e c))

theorem energy_ring8 (f : ℝ → ℝ) {a b h e c s : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hh : h ^ 2 ≤ 1) (he : e ^ 2 ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    Energy (dot f) (ring8 a b h e c s) = chord f a b h e c s := by
  unfold Energy dot
  rw [sum_pairs_eight]
  simp only [ip_ring8 ha hb hh he hcs]
  simp only [tab, chord]
  simp
  ring

end Sphere.Work.M542
