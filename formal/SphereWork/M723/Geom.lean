import SphereTasks.Part7
import SphereTasks.Part4

/-!
# M723：四固定点构型的十八组内积

参数 `ω = (ℓ, m, p, q, x, d, f)`，`a = cos ℓ` 等，`y = x + d`，`z = x + d + f`。
当 `ℓ, m, p, q ∈ [0, π]` 时 `rimRadius (cos t) = sin t`，于是 `fourFixed` 的八个点有显式坐标，
二十八个内积按正文第 10.3.1 节的表归成十八组，重数依次为四个 1、十个 2、四个 1。
`inner_xyz`、`rim_sq`、`unit_fourFixed` 等改编自已合并的 `SphereWork/M722/Edges.lean`
（@qq290637843，CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M723
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

open Real

lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁*x₂+y₁*y₂+z₁*z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, xyz]
  ring

lemma rim_sq {a : ℝ} (ha : a^2 ≤ 1) : rimRadius a ^ 2 = 1-a^2 :=
  Real.sq_sqrt (sub_nonneg.mpr ha)

/-- 角在 `[0, π]` 内时，余弦的边缘半径是正弦。 -/
lemma rim_cos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : rimRadius (cos t) = sin t := by
  unfold rimRadius
  rw [show 1 - cos t ^ 2 = sin t ^ 2 by rw [← sin_sq_add_cos_sq t]; ring]
  exact Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h0 h1)

/-- 七个角参数。 -/
structure Ang where
  l : ℝ
  m : ℝ
  p : ℝ
  q : ℝ
  x : ℝ
  d : ℝ
  f : ℝ

namespace Ang
variable (w : Ang)

def y : ℝ := w.x + w.d
def z : ℝ := w.x + w.d + w.f

/-- 角参数给出的八点构型。 -/
def pts : Points 8 := fourFixed (cos w.l) (cos w.m) (cos w.p) (cos w.q) w.x w.y w.z

/-- 十八组内积（第 10.3.1 节的表）。 -/
def tg : Fin 18 → ℝ :=
  ![cos (2*w.l), cos (2*w.m), cos (2*w.p), cos (2*w.q),
    -(cos w.l * cos w.m * cos w.z) + sin w.l * sin w.m,
    -(cos w.l * cos w.m * cos w.z) - sin w.l * sin w.m,
    cos w.l * cos (w.x - w.p), cos w.l * cos (w.x + w.p),
    cos w.m * cos (w.f - w.q), cos w.m * cos (w.f + w.q),
    -(cos w.l * cos (w.y - w.q)), -(cos w.l * cos (w.y + w.q)),
    -(cos w.m * cos (w.d + w.f - w.p)), -(cos w.m * cos (w.d + w.f + w.p)),
    -cos (w.d - (w.p + w.q)), -cos (w.d + (w.p + w.q)),
    -cos (w.d - (w.p - w.q)), -cos (w.d + (w.p - w.q))]

/-- 组的重数。 -/
def wt : Fin 18 → ℕ := ![1,1,1,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1]

end Ang

/-- 显式坐标（各角在 `[0, π]` 内时）。 -/
def explicitPts (w : Ang) : Points 8 :=
  ![xyz (cos w.l) 0 (sin w.l), xyz (cos w.l) 0 (-sin w.l),
    xyz (-(cos w.m * cos w.z)) (-(cos w.m * sin w.z)) (sin w.m),
    xyz (-(cos w.m * cos w.z)) (-(cos w.m * sin w.z)) (-sin w.m),
    xyz (cos (w.x + w.p)) (sin (w.x + w.p)) 0, xyz (cos (w.x - w.p)) (sin (w.x - w.p)) 0,
    xyz (-cos (w.y - w.q)) (-sin (w.y - w.q)) 0, xyz (-cos (w.y + w.q)) (-sin (w.y + w.q)) 0]

/-- 角在主值范围内时的条件。 -/
def Ang.Range (w : Ang) : Prop :=
  0 ≤ w.l ∧ w.l ≤ π ∧ 0 ≤ w.m ∧ w.m ≤ π ∧ 0 ≤ w.p ∧ w.p ≤ π ∧ 0 ≤ w.q ∧ w.q ≤ π

lemma pts_explicit (w : Ang) (h : w.Range) : w.pts = explicitPts w := by
  obtain ⟨l0,l1,m0,m1,p0,p1,q0,q1⟩ := h
  have rl := rim_cos l0 l1
  have rm := rim_cos m0 m1
  have rp := rim_cos p0 p1
  have rq := rim_cos q0 q1
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [Ang.pts, explicitPts, fourFixed, turn, xyz, rl, rm, rp, rq, cos_add, sin_add,
      cos_sub, sin_sub, Ang.y] <;> ring

/-- 二十八条边所在的组（只用 `i < j` 的部分）。 -/
def grp : Fin 8 → Fin 8 → Fin 18 :=
  ![![0,0,4,5,7,6,10,11], ![0,0,5,4,7,6,10,11], ![0,0,0,1,12,13,9,8], ![0,0,0,0,12,13,9,8],
    ![0,0,0,0,0,2,14,16], ![0,0,0,0,0,0,17,15], ![0,0,0,0,0,0,0,3], ![0,0,0,0,0,0,0,0]]

section atoms
variable (w : Ang)

/-- 各组写成原子 `cos z, sin z, cos (x ± p), …` 的多项式。 -/
lemma cos_diff (a b : ℝ) : cos a * cos b + sin a * sin b = cos (a - b) := (cos_sub a b).symm

lemma tg_atoms :
    w.tg 0 = cos w.l * cos w.l - sin w.l * sin w.l ∧
    w.tg 1 = cos w.m * cos w.m * (cos w.z * cos w.z + sin w.z * sin w.z) - sin w.m * sin w.m ∧
    w.tg 2 = cos (w.x + w.p) * cos (w.x - w.p) + sin (w.x + w.p) * sin (w.x - w.p) ∧
    w.tg 3 = cos (w.y - w.q) * cos (w.y + w.q) + sin (w.y - w.q) * sin (w.y + w.q) ∧
    w.tg 8 = cos w.m * (cos w.z * cos (w.y + w.q) + sin w.z * sin (w.y + w.q)) ∧
    w.tg 9 = cos w.m * (cos w.z * cos (w.y - w.q) + sin w.z * sin (w.y - w.q)) ∧
    w.tg 12 = -(cos w.m * (cos w.z * cos (w.x + w.p) + sin w.z * sin (w.x + w.p))) ∧
    w.tg 13 = -(cos w.m * (cos w.z * cos (w.x - w.p) + sin w.z * sin (w.x - w.p))) ∧
    w.tg 14 = -(cos (w.x + w.p) * cos (w.y - w.q) + sin (w.x + w.p) * sin (w.y - w.q)) ∧
    w.tg 15 = -(cos (w.x - w.p) * cos (w.y + w.q) + sin (w.x - w.p) * sin (w.y + w.q)) ∧
    w.tg 16 = -(cos (w.x + w.p) * cos (w.y + w.q) + sin (w.x + w.p) * sin (w.y + w.q)) ∧
    w.tg 17 = -(cos (w.x - w.p) * cos (w.y - w.q) + sin (w.x - w.p) * sin (w.y - w.q)) := by
  simp only [Ang.tg, Matrix.cons_val, cos_diff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq w.l]
  · rw [sub_self, cos_zero, mul_one, cos_two_mul]; nlinarith [sin_sq_add_cos_sq w.m]
  · congr 1; ring
  · rw [show w.y - w.q - (w.y + w.q) = -(2 * w.q) by ring, cos_neg]
  · congr 2; simp only [Ang.y, Ang.z]; ring
  · congr 2; simp only [Ang.y, Ang.z]; ring
  · congr 3; simp only [Ang.z]; ring
  · congr 3; simp only [Ang.z]; ring
  · rw [show w.x + w.p - (w.y - w.q) = -(w.d - (w.p + w.q)) by simp only [Ang.y]; ring, cos_neg]
  · rw [show w.x - w.p - (w.y + w.q) = -(w.d + (w.p + w.q)) by simp only [Ang.y]; ring, cos_neg]
  · rw [show w.x + w.p - (w.y + w.q) = -(w.d - (w.p - w.q)) by simp only [Ang.y]; ring, cos_neg]
  · rw [show w.x - w.p - (w.y - w.q) = -(w.d + (w.p - w.q)) by simp only [Ang.y]; ring, cos_neg]

end atoms

/-- 每条边的内积等于其所在组的值。 -/
theorem ip_grp (w : Ang) (h : w.Range) (i j : Fin 8) (hij : i < j) :
    ⟪w.pts i, w.pts j⟫ = w.tg (grp i j) := by
  obtain ⟨t0,t1,t2,t3,t8,t9,t12,t13,t14,t15,t16,t17⟩ := tg_atoms w
  rw [pts_explicit w h]
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) only at hij <;>
    simp only [explicitPts, grp, Matrix.cons_val, inner_xyz, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, t0, t1, t2, t3, t8, t9, t12, t13, t14, t15, t16, t17] <;>
    (try simp only [Ang.tg, Matrix.cons_val]) <;> ring

end Sphere.Work.M723
