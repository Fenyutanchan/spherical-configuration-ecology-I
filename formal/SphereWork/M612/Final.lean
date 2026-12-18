import SphereWork.M612.Ident

/-!
# M610：临界方向、切片条件与合并

临界方向的显式坐标；切片条件（与三个无穷小旋转正交）和稳定块条件（再与两个临界方向正交）
在局部坐标下化为五个线性等式；由 `sv_inv` 的分块正定形式与 Fourier 反演得到稳定块上的
严格正定性。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M612
open Sphere Sphere.Tasks Real

/-! ## 临界方向 -/

theorem cm_eq (z : ℝ × ℝ) : criticalMode z =
    ![0, 0, xyz 0 0 z.1, xyz 0 0 (z.1 * c2 + z.2 * s2), xyz 0 0 (z.1 * c1 + z.2 * -s1),
      xyz 0 0 (z.1 * c1 + z.2 * s1), xyz 0 0 (z.1 * c2 + z.2 * -s2)] := by
  funext i
  fin_cases i
  · simp [criticalMode]
  · simp [criticalMode]
  · simp [criticalMode]
  · simp only [criticalMode]
    norm_num
    rw [cos144, sin144]
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (2 * (2 * π / 5)) = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos72]
    congr 1; simp only [s1]; ring
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (3 * (2 * π / 5)) = 2 * π / 5 + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi, cos72]
    rfl
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (4 * (2 * π / 5)) = (2 * π - 2 * (2 * π / 5)) + 2 * π by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos144, sin144]
    congr 1; ring

theorem cm_add (z : ℝ × ℝ) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) :
    criticalMode z + Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS =
      Wloc a0 a1 a2 a3 a4 (b0 + z.1) (b1 + (z.1 * c2 + z.2 * s2)) (b2 + (z.1 * c1 + z.2 * -s1))
        (b3 + (z.1 * c1 + z.2 * s1)) (b4 + (z.1 * c2 + z.2 * -s2)) aN bN aS bS := by
  rw [cm_eq]
  funext i
  fin_cases i <;>
    apply ext3 <;>
    simp [Wloc, pt, xyz_apply0, xyz_apply1, xyz_apply2] <;> ring

/-- 临界方向本身的局部坐标。 -/
theorem cm_loc (z : ℝ × ℝ) : criticalMode z =
    Wloc 0 0 0 0 0 z.1 (z.1 * c2 + z.2 * s2) (z.1 * c1 + z.2 * -s1) (z.1 * c1 + z.2 * s1)
      (z.1 * c2 + z.2 * -s2) 0 0 0 0 := by
  have h := cm_add z 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  have h0 : Wloc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
    funext i; fin_cases i <;> apply ext3 <;> simp [Wloc, pt, xyz_apply0, xyz_apply1, xyz_apply2]
  rw [h0, add_zero] at h
  rw [h]
  congr 1 <;> ring

/-! ## 三个无穷小旋转 -/

def Ax : E →ₗ[ℝ] E where
  toFun p := xyz 0 (-p 2) (p 1)
  map_add' p q := by
    apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply ext3 <;>
      simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring

def Ay : E →ₗ[ℝ] E where
  toFun p := xyz (p 2) 0 (-p 0)
  map_add' p q := by
    apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply ext3 <;>
      simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring

def Az : E →ₗ[ℝ] E where
  toFun p := xyz (-p 1) (p 0) 0
  map_add' p q := by
    apply ext3 <;> simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply ext3 <;>
      simp only [xyz_apply0, xyz_apply1, xyz_apply2, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring

theorem rot_of (A : E →ₗ[ℝ] E) (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    Rotational bipyramid (fun i => A (bipyramid i)) := ⟨A, hA, fun _ => rfl⟩

theorem Ax_skew (x y : E) : ⟪Ax x, y⟫ + ⟪x, Ax y⟫ = 0 := by
  rw [ip, ip]; simp only [Ax, LinearMap.coe_mk, AddHom.coe_mk, xyz_apply0, xyz_apply1,
    xyz_apply2]; ring
theorem Ay_skew (x y : E) : ⟪Ay x, y⟫ + ⟪x, Ay y⟫ = 0 := by
  rw [ip, ip]; simp only [Ay, LinearMap.coe_mk, AddHom.coe_mk, xyz_apply0, xyz_apply1,
    xyz_apply2]; ring
theorem Az_skew (x y : E) : ⟪Az x, y⟫ + ⟪x, Az y⟫ = 0 := by
  rw [ip, ip]; simp only [Az, LinearMap.coe_mk, AddHom.coe_mk, xyz_apply0, xyz_apply1,
    xyz_apply2]; ring

/-- 切片条件在局部坐标下的三个等式。 -/
theorem rot_loc {w : Points 7} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ}
    (hW : w = Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS)
    (hrot : ∀ v, Rotational bipyramid v → (∑ i, ⟪w i, v i⟫) = 0) :
    -bN + bS + (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4) = 0 ∧
      aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) = 0 ∧
      a0 + a1 + a2 + a3 + a4 = 0 := by
  have hx := hrot _ (rot_of Ax Ax_skew)
  have hy := hrot _ (rot_of Ay Ay_skew)
  have hz := hrot _ (rot_of Az Az_skew)
  rw [bip_eq, hW] at hx hy hz
  simp only [Fin.sum_univ_seven, Wloc, B, pt, Ax, Ay, Az, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, xyz_apply0, xyz_apply1,
    xyz_apply2, inner_xyz] at hx hy hz
  refine ⟨by linear_combination hx, by linear_combination hy, ?_⟩
  linear_combination hz - (a1 + a4) * cs1 - (a2 + a3) * cs2

/-- 稳定块条件中与临界方向正交的两个等式。 -/
theorem crit_loc {w : Points 7} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ}
    (hW : w = Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS)
    (hcrit : ∀ z, (∑ i, ⟪w i, criticalMode z i⟫) = 0) :
    b0 + c2 * b1 + c1 * b2 + c1 * b3 + c2 * b4 = 0 ∧ s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4 = 0 := by
  have h1 := hcrit (1, 0)
  have h2 := hcrit (0, 1)
  rw [cm_eq, hW] at h1 h2
  simp only [Fin.sum_univ_seven, Wloc, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, inner_xyz, inner_zero_right] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- 分块正定：二次型不大于零时九个坐标全为零。 -/
theorem q_zero {B0 A1c A1s B1c B1s A2c A2s P R : ℝ}
    (h : 8 / 5 * B0 ^ 2 + 16 / 5 * A1c ^ 2 + 2 * A1c * R + 16 / 5 * A1s ^ 2 - 2 * A1s * P +
      81 / 10 * (B1c ^ 2 + B1s ^ 2) + 36 / 5 * (A2c ^ 2 + A2s ^ 2) + 11 / 4 * (P ^ 2 + R ^ 2) ≤ 0) :
    B0 = 0 ∧ A1c = 0 ∧ A1s = 0 ∧ B1c = 0 ∧ B1s = 0 ∧ A2c = 0 ∧ A2s = 0 ∧ P = 0 ∧ R = 0 := by
  have e : 8 / 5 * B0 ^ 2 + 16 / 5 * A1c ^ 2 + 2 * A1c * R + 16 / 5 * A1s ^ 2 - 2 * A1s * P +
      81 / 10 * (B1c ^ 2 + B1s ^ 2) + 36 / 5 * (A2c ^ 2 + A2s ^ 2) + 11 / 4 * (P ^ 2 + R ^ 2) =
      8 / 5 * B0 ^ 2 + 16 / 5 * (A1c + 5 / 16 * R) ^ 2 + 39 / 16 * R ^ 2 +
      16 / 5 * (A1s - 5 / 16 * P) ^ 2 + 39 / 16 * P ^ 2 + 81 / 10 * B1c ^ 2 + 81 / 10 * B1s ^ 2 +
      36 / 5 * A2c ^ 2 + 36 / 5 * A2s ^ 2 := by ring
  rw [e] at h
  have n1 := sq_nonneg B0
  have n2 := sq_nonneg (A1c + 5 / 16 * R)
  have n3 := sq_nonneg R
  have n4 := sq_nonneg (A1s - 5 / 16 * P)
  have n5 := sq_nonneg P
  have n6 := sq_nonneg B1c
  have n7 := sq_nonneg B1s
  have n8 := sq_nonneg A2c
  have n9 := sq_nonneg A2s
  have z1 : B0 ^ 2 = 0 := by linarith
  have z2 : (A1c + 5 / 16 * R) ^ 2 = 0 := by linarith
  have z3 : R ^ 2 = 0 := by linarith
  have z4 : (A1s - 5 / 16 * P) ^ 2 = 0 := by linarith
  have z5 : P ^ 2 = 0 := by linarith
  have z6 : B1c ^ 2 = 0 := by linarith
  have z7 : B1s ^ 2 = 0 := by linarith
  have z8 : A2c ^ 2 = 0 := by linarith
  have z9 : A2s ^ 2 = 0 := by linarith
  simp only [pow_eq_zero_iff two_ne_zero] at z1 z2 z3 z4 z5 z6 z7 z8 z9
  refine ⟨z1, by linarith, by linarith, z6, z7, z8, z9, z5, z3⟩

/-- Fourier 反演：九个坐标与五个约束全为零时十四个局部坐标全为零。 -/
theorem loc_zero {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ}
    (hB0 : b0 + b1 + b2 + b3 + b4 = 0) (hA1c : a0 + c1 * a1 + c2 * a2 + c2 * a3 + c1 * a4 = 0)
    (hA1s : s1 * a1 + s2 * a2 - s2 * a3 - s1 * a4 = 0)
    (hB1c : b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4 = 0)
    (hB1s : s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4 = 0)
    (hA2c : a0 + c2 * a1 + c1 * a2 + c1 * a3 + c2 * a4 = 0)
    (hA2s : s2 * a1 - s1 * a2 + s1 * a3 - s2 * a4 = 0) (hP : aN + aS = 0) (hR : bN + bS = 0)
    (hx : -bN + bS + (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4) = 0)
    (hy : aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) = 0)
    (hz : a0 + a1 + a2 + a3 + a4 = 0) (hcc : b0 + c2 * b1 + c1 * b2 + c1 * b3 + c2 * b4 = 0)
    (hcs : s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧
      aN = 0 ∧ bN = 0 ∧ aS = 0 ∧ bS = 0 := by
  have ea0 : a0 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hz + (2/5) * hA1c + (0) * hA1s + (2/5) * hA2c + (0) * hA2s +
        (0) * r5_sq + (0) * s1_sq
  have ea1 : a1 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hz + (r5/10 - 1/10) * hA1c + (2*s1/5) * hA1s + (-r5/10 -
        1/10) * hA2c + (r5*s1/5 - s1/5) * hA2s + (-a1*r5/80 - 7*a1/80 + a2/20 + a3/20 + a4*r5/80 -
        a4/80) * r5_sq + (-a1*r5^2/10 + a1*r5/5 - a1/2 + a4*r5^2/10 - a4*r5/5 + a4/2) * s1_sq
  have ea2 : a2 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hz + (-r5/10 - 1/10) * hA1c + (r5*s1/5 - s1/5) * hA1s + (r5/10 -
        1/10) * hA2c + (-2*s1/5) * hA2s + (a1/20 - a2*r5/80 - 7*a2/80 + a3*r5/80 - a3/80 +
        a4/20) * r5_sq + (-a2*r5^2/10 + a2*r5/5 - a2/2 + a3*r5^2/10 - a3*r5/5 + a3/2) * s1_sq
  have ea3 : a3 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hz + (-r5/10 - 1/10) * hA1c + (-r5*s1/5 + s1/5) * hA1s + (r5/10 -
        1/10) * hA2c + (2*s1/5) * hA2s + (a1/20 + a2*r5/80 - a2/80 - a3*r5/80 - 7*a3/80 +
        a4/20) * r5_sq + (a2*r5^2/10 - a2*r5/5 + a2/2 - a3*r5^2/10 + a3*r5/5 - a3/2) * s1_sq
  have ea4 : a4 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hz + (r5/10 - 1/10) * hA1c + (-2*s1/5) * hA1s + (-r5/10 -
        1/10) * hA2c + (-r5*s1/5 + s1/5) * hA2s + (a1*r5/80 - a1/80 + a2/20 + a3/20 - a4*r5/80 -
        7*a4/80) * r5_sq + (a1*r5^2/10 - a1*r5/5 + a1/2 - a4*r5^2/10 + a4*r5/5 - a4/2) * s1_sq
  have eb0 : b0 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hB0 + (2/5) * hB1c + (0) * hB1s + (2/5) * hcc + (0) * hcs +
        (0) * r5_sq + (0) * s1_sq
  have eb1 : b1 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hB0 + (r5/10 - 1/10) * hB1c + (2*s1/5) * hB1s + (-r5/10 -
        1/10) * hcc + (r5*s1/5 - s1/5) * hcs + (-b1*r5/80 - 7*b1/80 + b2/20 + b3/20 + b4*r5/80 -
        b4/80) * r5_sq + (-b1*r5^2/10 + b1*r5/5 - b1/2 + b4*r5^2/10 - b4*r5/5 + b4/2) * s1_sq
  have eb2 : b2 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hB0 + (-r5/10 - 1/10) * hB1c + (r5*s1/5 - s1/5) * hB1s + (r5/10 -
        1/10) * hcc + (-2*s1/5) * hcs + (b1/20 - b2*r5/80 - 7*b2/80 + b3*r5/80 - b3/80 +
        b4/20) * r5_sq + (-b2*r5^2/10 + b2*r5/5 - b2/2 + b3*r5^2/10 - b3*r5/5 + b3/2) * s1_sq
  have eb3 : b3 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hB0 + (-r5/10 - 1/10) * hB1c + (-r5*s1/5 + s1/5) * hB1s + (r5/10 -
        1/10) * hcc + (2*s1/5) * hcs + (b1/20 + b2*r5/80 - b2/80 - b3*r5/80 - 7*b3/80 +
        b4/20) * r5_sq + (b2*r5^2/10 - b2*r5/5 + b2/2 - b3*r5^2/10 + b3*r5/5 - b3/2) * s1_sq
  have eb4 : b4 = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/5) * hB0 + (r5/10 - 1/10) * hB1c + (-2*s1/5) * hB1s + (-r5/10 -
        1/10) * hcc + (-r5*s1/5 + s1/5) * hcs + (b1*r5/80 - b1/80 + b2/20 + b3/20 - b4*r5/80 -
        7*b4/80) * r5_sq + (b1*r5^2/10 - b1*r5/5 + b1/2 - b4*r5^2/10 + b4*r5/5 - b4/2) * s1_sq
  have eaN : aN = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/2) * hP + (1/2) * hy + (1/2) * hB1c + (0) * r5_sq + (0) * s1_sq
  have eaS : aS = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/2) * hP + (-1/2) * hy + (-1/2) * hB1c + (0) * r5_sq + (0) * s1_sq
  have ebN : bN = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/2) * hR + (-1/2) * hx + (1/2) * hB1s + (0) * r5_sq + (0) * s1_sq
  have ebS : bS = 0 := by
    simp only [c1, c2, s2] at *
    linear_combination (1/2) * hR + (1/2) * hx + (-1/2) * hB1s + (0) * r5_sq + (0) * s1_sq
  exact ⟨ea0, ea1, ea2, ea3, ea4, eb0, eb1, eb2, eb3, eb4, eaN, ebN, eaS, ebS⟩

theorem wloc_zero : Wloc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
  funext i; fin_cases i <;> apply ext3 <;> simp [Wloc, pt, xyz_apply0, xyz_apply1, xyz_apply2]

/-- 稳定块上的严格正定（局部坐标形式）。 -/
theorem stable_pos_loc {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ}
    (hx : -bN + bS + (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4) = 0)
    (hy : aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) = 0)
    (hz : a0 + a1 + a2 + a3 + a4 = 0) (hcc : b0 + c2 * b1 + c1 * b2 + c1 * b3 + c2 * b4 = 0)
    (hcs : s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4 = 0)
    (hne : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧
      b4 = 0 ∧ aN = 0 ∧ bN = 0 ∧ aS = 0 ∧ bS = 0)) :
    0 < secondVar invOne B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) := by
  rw [sv_inv, hx, hy, mul_zero, mul_zero, add_zero, add_zero]
  by_contra hle
  push Not at hle
  obtain ⟨hB0, hA1c, hA1s, hB1c, hB1s, hA2c, hA2s, hP, hR⟩ := q_zero hle
  exact hne (loc_zero hB0 hA1c hA1s hB1c hB1s hA2c hA2s hP hR hx hy hz hcc hcs)

/-! ## 吸收临界分量 -/

theorem absorb {b0 b1 b2 b3 b4 aN bN aS bS z1 z2 : ℝ}
    (hx : -bN + bS + (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4) = 0)
    (hy : aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) = 0)
    (hz1 : z1 = 2 / 5 * (b0 + c2 * b1 + c1 * b2 + c1 * b3 + c2 * b4))
    (hz2 : z2 = 2 / 5 * (s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4)) :
    (-bN + bS + (s1 * (b1 - (z1 * c2 + z2 * s2)) + s2 * (b2 - (z1 * c1 + z2 * -s1)) - s2 * (b3 -
        (z1 * c1 + z2 * s1)) - s1 * (b4 - (z1 * c2 + z2 * -s2))) = 0) ∧ (aN - aS - ((b0 - z1) +
        c1 * (b1 - (z1 * c2 + z2 * s2)) + c2 * (b2 - (z1 * c1 + z2 * -s1)) + c2 * (b3 - (z1 * c1 +
        z2 * s1)) + c1 * (b4 - (z1 * c2 + z2 * -s2))) = 0) ∧ ((b0 - z1) + c2 * (b1 - (z1 * c2 +
        z2 * s2)) + c1 * (b2 - (z1 * c1 + z2 * -s1)) + c1 * (b3 - (z1 * c1 + z2 * s1)) + c2 * (b4 -
        (z1 * c2 + z2 * -s2)) = 0) ∧ (s2 * (b1 - (z1 * c2 + z2 * s2)) - s1 * (b2 - (z1 * c1 +
        z2 * -s1)) + s1 * (b3 - (z1 * c1 + z2 * s1)) - s2 * (b4 - (z1 * c2 + z2 * -s2)) = 0) := by
  simp only [c1, c2, s2] at hx hy hz1 hz2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1) * hx + (0) * hz1 + (0) * hz2 + (0) * r5_sq + (0) * s1_sq
  · linear_combination (1) * hy + (5/4 - r5^2/4) * hz1 + (0) * hz2 + (-b0/10 + b1*r5/40 + b1/40 -
      b2*r5/40 + b2/40 - b3*r5/40 + b3/40 + b4*r5/40 + b4/40) * r5_sq + (0) * s1_sq
  · linear_combination (-r5^2/4 - 5/4) * hz1 + (0) * hz2 + (-b0/10 + b1*r5/40 + b1/40 - b2*r5/40 +
      b2/40 - b3*r5/40 + b3/40 + b4*r5/40 + b4/40) * r5_sq + (0) * s1_sq
  · linear_combination (0) * hz1 + (-r5^2*s1^2/2 + r5*s1^2 - 5*s1^2/2) * hz2 + (-b1*r5^2*s1/80 -
      b1*r5*s1/40 + 3*b1*s1/80 + b2*r5*s1/40 + 3*b2*s1/40 - b3*r5*s1/40 - 3*b3*s1/40 +
      b4*r5^2*s1/80 + b4*r5*s1/40 - 3*b4*s1/80) * r5_sq + (-b1*r5^3*s1/10 + 3*b1*r5^2*s1/10 -
      7*b1*r5*s1/10 + b1*s1/2 + b2*r5^2*s1/5 - 2*b2*r5*s1/5 + b2*s1 - b3*r5^2*s1/5 + 2*b3*r5*s1/5 -
      b3*s1 + b4*r5^3*s1/10 - 3*b4*r5^2*s1/10 + 7*b4*r5*s1/10 - b4*s1/2) * s1_sq

theorem sv_zero (f : ℝ → ℝ) : secondVar f B 0 = 0 := by
  simp [secondVar, edgeD]

theorem D_eq (f : ℝ → ℝ) :
    criticalD f = iteratedDeriv 2 f 0 - r5 / 2 * (deriv f c1 - deriv f c2) := rfl

theorem critD_inv : criticalD invOne = 0 := by
  rw [D_eq, d2_0, dv_c1, dv_c2]
  linear_combination (-2 / 5 : ℝ) * r5_sq

theorem D0_inv : iteratedDeriv 2 invOne 0 - r5 / 2 * (deriv invOne c1 - deriv invOne c2) = 0 := by
  rw [← D_eq]; exact critD_inv

/-- 局部坐标下的零空间：二次变分为零的切片向量是临界方向。 -/
theorem kernel_loc {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS z1 z2 : ℝ}
    (hx : -bN + bS + (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4) = 0)
    (hy : aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) = 0)
    (hz : a0 + a1 + a2 + a3 + a4 = 0)
    (hz1 : z1 = 2 / 5 * (b0 + c2 * b1 + c1 * b2 + c1 * b3 + c2 * b4))
    (hz2 : z2 = 2 / 5 * (s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4))
    (h0 : secondVar invOne B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) = 0) :
    Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS = criticalMode (z1, z2) := by
  obtain ⟨hx2, hy2, hcc2, hcs2⟩ := absorb hx hy hz1 hz2
  have hs := sv_split invOne a0 a1 a2 a3 a4 (b0 - z1) (b1 - (z1 * c2 + z2 * s2)) (b2 - (z1 * c1 +
      z2 * -s1)) (b3 - (z1 * c1 + z2 * s1)) (b4 - (z1 * c2 + z2 * -s2)) aN bN aS bS z1 z2
  have harg : Wloc a0 a1 a2 a3 a4 ((b0 - z1) + z1) ((b1 - (z1 * c2 + z2 * s2)) + (z1 * c2 +
      z2 * s2))
      ((b2 - (z1 * c1 + z2 * -s1)) + (z1 * c1 + z2 * -s1)) ((b3 - (z1 * c1 + z2 * s1)) + (z1 * c1 +
          z2 * s1)) ((b4 - (z1 * c2 + z2 * -s2)) + (z1 * c2 + z2 * -s2))
      aN bN aS bS = Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS := by
    congr 1 <;> ring
  rw [harg, h0, D0_inv] at hs
  have hq : secondVar invOne B (Wloc a0 a1 a2 a3 a4 (b0 - z1) (b1 - (z1 * c2 + z2 * s2)) (b2 -
      (z1 * c1 + z2 * -s1)) (b3 - (z1 * c1 + z2 * s1)) (b4 - (z1 * c2 +
      z2 * -s2)) aN bN aS bS) = 0 := by
    linarith
  by_contra hne
  have hpos := stable_pos_loc hx2 hy2 hz hcc2 hcs2 (by
    rintro ⟨e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, g1, g2, g3, g4⟩
    apply hne
    rw [cm_loc, e0, e1, e2, e3, e4, g1, g2, g3, g4]
    congr 1 <;> linarith)
  linarith

theorem stationary_all (f : ℝ → ℝ) : Stationary f bipyramid := by
  intro v hv
  rw [bip_eq] at hv ⊢
  rw [tangent_loc hv]
  exact fv_loc f _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem split_all (f : ℝ → ℝ) (z : ℝ × ℝ) (w : Points 7) (hw : inStableBlock w) :
    secondVar f bipyramid (criticalMode z + w) =
      5 * criticalD f * (z.1 ^ 2 + z.2 ^ 2) + secondVar f bipyramid w := by
  obtain ⟨⟨htan, -⟩, hcrit⟩ := hw
  have htanB : Tangent B w := by rw [← bip_eq]; exact htan
  have hW := tangent_loc htanB
  obtain ⟨hcc, hcs⟩ := crit_loc hW hcrit
  rw [bip_eq, hW, cm_add, sv_split, hcc, hcs, D_eq]
  ring

theorem stable_pos (w : Points 7) (hw : inStableBlock w) (hne : w ≠ 0) :
    0 < secondVar invOne bipyramid w := by
  obtain ⟨⟨htan, hrot⟩, hcrit⟩ := hw
  have htanB : Tangent B w := by rw [← bip_eq]; exact htan
  have hW := tangent_loc htanB
  obtain ⟨hx, hy, hz⟩ := rot_loc hW hrot
  obtain ⟨hcc, hcs⟩ := crit_loc hW hcrit
  rw [bip_eq, hW]
  refine stable_pos_loc hx hy hz hcc hcs ?_
  rintro ⟨e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, g1, g2, g3, g4⟩
  apply hne
  rw [hW, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, g1, g2, g3, g4]
  exact wloc_zero

theorem kernel_all (v : Points 7) (hv : inPentSlice v) :
    secondVar invOne bipyramid v = 0 ↔ ∃ z, v = criticalMode z := by
  obtain ⟨htan, hrot⟩ := hv
  have htanB : Tangent B v := by rw [← bip_eq]; exact htan
  have hW := tangent_loc htanB
  obtain ⟨hx, hy, hz⟩ := rot_loc hW hrot
  constructor
  · intro h0
    rw [bip_eq, hW] at h0
    exact ⟨_, hW.trans (kernel_loc hx hy hz rfl rfl h0)⟩
  · rintro ⟨z, rfl⟩
    rw [bip_eq, cm_loc]
    have hs := sv_split invOne 0 0 0 0 0 0 0 0 0 0 0 0 0 0 z.1 z.2
    simp only [zero_add] at hs
    rw [hs, D0_inv, wloc_zero, sv_zero]
    ring

end Sphere.Work.M612
