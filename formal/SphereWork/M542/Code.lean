import SphereWork.M542.Slice
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# M542：编码点、切平面标架与光滑性

编码点 `optEight = inHalf q 0 0 0 = ring8 zq zq zq zq cq cq`，各点为单位向量，不同点内积小于一。
单位向量 `x` 处的竖直方向 `Zv = e_z - x₂ x` 与方位方向 `Fv = e_z × x` 都与 `x` 正交。
有限正谱 `f = c + ∑ wⱼ e^{λⱼ t}` 的步距二乘子 `β_f = ∑ wⱼ λⱼ eightBeta λⱼ`。
本文件取自本人已合并的 `SphereWork/M545/` 中 `Code.lean`、`Witness.lean`、`Equal.lean`、
`Norm.lean`、`Grad.lean`、`Lfun.lean` 与 `Smooth.lean`（PR #846）的相应部分。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 编码点的坐标 -/

theorem polar_congr {z z' a a' : ℝ} (hz : z = z') (ha : a = a') : polar z a = polar z' a' := by
  rw [hz, ha]

theorem optEight_inHalf : optEight = inHalf codeQ 0 0 0 := by
  funext j
  fin_cases j <;> refine polar_congr ?_ ?_ <;> simp <;> ring

/-- 编码点的 `ring8` 形式。 -/
def zq : ℝ := Real.sqrt codeQ
def cq : ℝ := Real.sqrt 2 / 2

theorem optEight_ring8 : optEight = ring8 zq zq zq zq cq cq := by
  rw [optEight_inHalf, inHalf_ring8, Real.exp_zero, neg_zero, Real.exp_zero, mul_one, add_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  rfl

theorem zq_sq : zq ^ 2 = codeQ := by unfold zq; exact sq_sqrt_q

theorem zq_pos : 0 < zq := sqrt_q_pos

theorem zq_bounds : 0.511 < zq ∧ zq < 0.5111 := sqrt_q_bounds

theorem Rzq_sq : R zq ^ 2 = 1 - zq ^ 2 := R_sq (by unfold zq; rw [sq_sqrt_q]; linarith [q_bounds.2])

theorem Rzq_pos : 0 < R zq := R_pos (by rw [zq_sq]; linarith [q_bounds.2])

theorem one_sub_zq_pos : 0 < 1 - zq ^ 2 := by
  unfold zq; rw [sq_sqrt_q]; linarith [q_bounds.2]

theorem cq_sq : 2 * cq ^ 2 = 1 := by
  unfold cq
  rw [div_pow, sqrt2_sq]; norm_num

theorem cq_bounds : 0.7071 < cq ∧ cq < 0.70711 := by
  have := sqrt2_bounds
  unfold cq
  constructor <;> linarith

/-- 编码处的全部内积。 -/
theorem code_facts : zq * zq = codeQ ∧ R zq * R zq * cq = 2 * codeQ ∧ zq ^ 2 ≤ 1 ∧
    cq ^ 2 + cq ^ 2 = 1 := by
  have hz2 : zq ^ 2 = codeQ := zq_sq
  refine ⟨by rw [← sq, hz2], ?_, by rw [hz2]; linarith [q_bounds.2], by linarith [cq_sq]⟩
  rw [← sq, Rzq_sq, hz2]
  unfold cq
  exact q_half

theorem optEight_norm (j : Fin 8) : ‖optEight j‖ = 1 := by
  obtain ⟨-, -, hz, hc⟩ := code_facts
  rw [optEight_ring8]
  exact ring8_norm hz hz hz hz hc j

theorem optEight_inner_lt (i j : Fin 8) (hij : i < j) : ⟪optEight i, optEight j⟫ < 1 := by
  obtain ⟨hzz, hRR, hz, hc⟩ := code_facts
  have hq := q_bounds
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [tab, Qp, Qm] <;> nlinarith

/-! ## 构型的内积 -/

theorem inner_lt_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) : ⟪x, y⟫ < 1 := by
  have h := norm_sub_sq_real x y
  rw [hx, hy] at h
  have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  nlinarith

theorem config_inner_lt {n : ℕ} {X : Points n} (hX : Configuration X) :
    ∀ i j, i < j → ⟪X i, X j⟫ < 1 :=
  fun i j hij => inner_lt_one (hX.2 i) (hX.2 j) (hX.1.ne hij.ne)

/-! ## 切平面标架 -/

/-- 竖直方向 `e_z - z_j O_j`。 -/
def Zv (Y : Points 8) (j : Fin 8) : E :=
  xyz (-(Y j 2 * Y j 0)) (-(Y j 2 * Y j 1)) (1 - Y j 2 ^ 2)

/-- 方位方向 `e_z × O_j`。 -/
def Fv (Y : Points 8) (j : Fin 8) : E := xyz (-(Y j 1)) (Y j 0) 0

theorem ip_self (x : E) : ⟪x, x⟫ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [ip]; ring

theorem Zv_tangent {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (j : Fin 8) : ⟪Y j, Zv Y j⟫ = 0 := by
  have h2 := ip_self (Y j)
  rw [real_inner_self_eq_norm_sq, hY j] at h2
  rw [ip]
  simp only [Zv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (Y j 2) * h2

theorem Fv_tangent (Y : Points 8) (j : Fin 8) : ⟪Y j, Fv Y j⟫ = 0 := by
  rw [ip]
  simp only [Fv, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

/-! ## 光滑性 -/

section cd
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

@[fun_prop]
theorem cd_pt (i : Fin 8) : ContDiff ℝ n (fun Y : Points 8 => Y i) :=
  contDiff_apply ℝ (fun _ : Fin 8 => E) i

@[fun_prop]
theorem cd_coord {g : F → E} (hg : ContDiff ℝ n g) (k : Fin 3) :
    ContDiff ℝ n (fun x => g x k) :=
  (EuclideanSpace.proj k : StrongDual ℝ E).contDiff.comp hg

@[fun_prop]
theorem cd_inner {g h : F → E} (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun x => ⟪g x, h x⟫) :=
  hg.inner ℝ hh

theorem xyz_split (a b c : ℝ) :
    xyz a b c = a • xyz 1 0 0 + b • xyz 0 1 0 + c • xyz 0 0 1 := by
  ext k; fin_cases k <;> simp [xyz]

@[fun_prop]
theorem cd_xyz {a b c : F → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b)
    (hc : ContDiff ℝ n c) : ContDiff ℝ n (fun x => xyz (a x) (b x) (c x)) := by
  have e : (fun x => xyz (a x) (b x) (c x)) =
      fun x => a x • xyz 1 0 0 + b x • xyz 0 1 0 + c x • xyz 0 0 1 :=
    funext fun x => xyz_split _ _ _
  rw [e]
  fun_prop

end cd

/-! ## 边微分的线性 -/

theorem edgeD_add (Y u v : Points 8) (i j : Fin 8) :
    edgeD Y (u + v) i j = edgeD Y u i j + edgeD Y v i j := by
  unfold edgeD; simp only [Pi.add_apply, inner_add_left, inner_add_right]; ring

theorem edgeD_sub (Y u v : Points 8) (i j : Fin 8) :
    edgeD Y (u - v) i j = edgeD Y u i j - edgeD Y v i j := by
  unfold edgeD; simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]; ring

theorem edgeD_smul (Y v : Points 8) (a : ℝ) (i j : Fin 8) :
    edgeD Y (a • v) i j = a * edgeD Y v i j := by
  unfold edgeD; simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring

theorem edgeD_symm {n : ℕ} (X v : Points n) (i j : Fin n) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v i), real_inner_comm (X i)]
  ring

/-! ## 有限正谱 -/

section spec
variable {k : ℕ} (w lam : Fin k → ℝ)

/-- 有限正谱的步距二乘子。 -/
def betaF : ℝ := ∑ j, w j * lam j * eightBeta (lam j)

/-- 有限正谱的一阶导数。 -/
def fd (t : ℝ) : ℝ := ∑ j, w j * lam j * Real.exp (lam j * t)

/-- 有限正谱的二阶导数。 -/
def fdd (t : ℝ) : ℝ := ∑ j, w j * lam j ^ 2 * Real.exp (lam j * t)

theorem betaF_pos (hM535 : M535) (hk : 0 < k) (hpos : ∀ j, 0 < w j ∧ 0 < lam j) :
    0 < betaF w lam := by
  unfold betaF
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  exact mul_pos (mul_pos (hpos j).1 (hpos j).2) (hM535 (lam j) (hpos j).2).1

end spec

end Sphere.Work.M542
