import SphereWork.M542.Spec

/-!
# M542：奇方向的二次型与系数参数化

`tau` 是绕竖轴的半转。对点组 `m` 与切向场 `w` 记二次型
`Qf(m, w) = ∑_{i<j} [f''(G) edgeD² + f'(G)(2⟪w_i, w_j⟫ - G(‖w_i‖² + ‖w_j‖²))]
  + β ∑_k (2⟪w_k, w_{k+2}⟫ - G_{k,k+2}(‖w_k‖² + ‖w_{k+2}‖²))`，
以及步距二行平方和 `LA(m, w)`。奇且 `w_0 = 0` 的切向场由六个系数经竖直与方位方向参数化：
`wc m c = (0, V₁, V₂, V₃, 0, -τV₁, -τV₂, -τV₃)`。两者关于系数齐二次，关于 `(m, c)` 连续。
单位向量 `x`（`x₂² < 1`）的切平面由 `Zv`、`Fv` 张成。
本文件复制自本人已合并的 `SphereWork/M545/Odd.lean`（PR #846）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 半转 -/

def tau (x : E) : E := xyz (-(x 0)) (-(x 1)) (x 2)

theorem halfTurn_ez (x : E) : halfTurn (xyz 0 0 1) x = tau x := by
  unfold halfTurn tau
  rw [ip]
  ext k; fin_cases k
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]; ring

theorem tau_tau (x : E) : tau (tau x) = x := by
  unfold tau; ext k; fin_cases k <;> simp [xyz]

theorem inner_tau (x y : E) : ⟪tau x, tau y⟫ = ⟪x, y⟫ := by
  unfold tau; rw [ip, ip]; simp [xyz]

theorem norm_tau (x : E) : ‖tau x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tau]

theorem tau_add (x y : E) : tau (x + y) = tau x + tau y := by
  unfold tau; ext k; fin_cases k <;> simp [xyz] <;> ring

theorem tau_sub (x y : E) : tau (x - y) = tau x - tau y := by
  unfold tau; ext k; fin_cases k <;> simp [xyz] <;> ring

theorem tau_neg (x : E) : tau (-x) = -tau x := by
  unfold tau; ext k; fin_cases k <;> simp [xyz]

theorem tau_smul (r : ℝ) (x : E) : tau (r • x) = r • tau x := by
  unfold tau; ext k; fin_cases k <;> simp [xyz]

theorem tau_zero : tau 0 = 0 := by
  unfold tau; ext k; fin_cases k <;> simp [xyz]

theorem inner_tau_left (x y : E) : ⟪tau x, y⟫ = ⟪x, tau y⟫ := by
  rw [← inner_tau x (tau y), tau_tau]

/-! ## 二次型 -/

section Q
variable {k : ℕ} (w lam : Fin k → ℝ) (β : ℝ)

def Qf (m v : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (fdd w lam ⟪m i, m j⟫ * edgeD m v i j ^ 2 +
    fd w lam ⟪m i, m j⟫ * (2 * ⟪v i, v j⟫ - ⟪m i, m j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) +
  β * ∑ k, (2 * ⟪v k, v (k + 2)⟫ - ⟪m k, m (k + 2)⟫ * (‖v k‖ ^ 2 + ‖v (k + 2)‖ ^ 2))

def LA (m v : Points 8) : ℝ := ∑ k, edgeD m v k (k + 2) ^ 2

theorem Qf_smul (m v : Points 8) (r : ℝ) : Qf w lam β m (r • v) = r ^ 2 * Qf w lam β m v := by
  unfold Qf
  have e1 : ∀ i j, fdd w lam ⟪m i, m j⟫ * edgeD m (r • v) i j ^ 2 +
      fd w lam ⟪m i, m j⟫ * (2 * ⟪(r • v) i, (r • v) j⟫ -
        ⟪m i, m j⟫ * (‖(r • v) i‖ ^ 2 + ‖(r • v) j‖ ^ 2)) =
      r ^ 2 * (fdd w lam ⟪m i, m j⟫ * edgeD m v i j ^ 2 +
        fd w lam ⟪m i, m j⟫ * (2 * ⟪v i, v j⟫ - ⟪m i, m j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) := by
    intro i j
    simp only [edgeD_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have e2 : ∀ k, 2 * ⟪(r • v) k, (r • v) (k + 2)⟫ -
      ⟪m k, m (k + 2)⟫ * (‖(r • v) k‖ ^ 2 + ‖(r • v) (k + 2)‖ ^ 2) =
      r ^ 2 * (2 * ⟪v k, v (k + 2)⟫ - ⟪m k, m (k + 2)⟫ * (‖v k‖ ^ 2 + ‖v (k + 2)‖ ^ 2)) := by
    intro k
    simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [e1, e2, ← mul_sum]
  ring

theorem LA_smul (m v : Points 8) (r : ℝ) : LA m (r • v) = r ^ 2 * LA m v := by
  unfold LA
  simp only [edgeD_smul, mul_pow, mul_sum]

theorem LA_nonneg (m v : Points 8) : 0 ≤ LA m v :=
  sum_nonneg fun _ _ => sq_nonneg _

end Q

/-! ## 系数参数化 -/

def V1 (m : Points 8) (c : Fin 6 → ℝ) : E := c 0 • Zv m 1 + c 3 • Fv m 1
def V2 (m : Points 8) (c : Fin 6 → ℝ) : E := c 1 • Zv m 2 + c 4 • Fv m 2
def V3 (m : Points 8) (c : Fin 6 → ℝ) : E := c 2 • Zv m 3 + c 5 • Fv m 3

def wc (m : Points 8) (c : Fin 6 → ℝ) : Points 8 :=
  ![0, V1 m c, V2 m c, V3 m c, 0, -tau (V1 m c), -tau (V2 m c), -tau (V3 m c)]

theorem wc_smul (m : Points 8) (c : Fin 6 → ℝ) (r : ℝ) : wc m (r • c) = r • wc m c := by
  funext i
  fin_cases i <;> simp [wc, V1, V2, V3, smul_add, smul_smul, tau_add, tau_smul]

theorem wc_odd (m : Points 8) (c : Fin 6 → ℝ) (i : Fin 8) :
    wc m c (i + 4) = -tau (wc m c i) := by
  fin_cases i <;> simp [wc, tau_neg, tau_tau, tau_zero]

/-- 切平面的标架分解。 -/
theorem frame_split {x v : E} (hx : ‖x‖ = 1) (hz : x 2 ^ 2 < 1) (hv : ⟪x, v⟫ = 0) :
    v = (v 2 / (1 - x 2 ^ 2)) • xyz (-(x 2 * x 0)) (-(x 2 * x 1)) (1 - x 2 ^ 2) +
      ((x 0 * v 1 - x 1 * v 0) / (1 - x 2 ^ 2)) • xyz (-(x 1)) (x 0) 0 := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hx
    simp only [one_pow] at this
    rw [← real_inner_self_eq_norm_sq, ip] at this
    linarith
  rw [ip] at hv
  have hd : 1 - x 2 ^ 2 ≠ 0 := by linarith
  have key : (1 - x 2 ^ 2) • v = v 2 • xyz (-(x 2 * x 0)) (-(x 2 * x 1)) (1 - x 2 ^ 2) +
      (x 0 * v 1 - x 1 * v 0) • xyz (-(x 1)) (x 0) 0 := by
    ext k; fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, xyz_apply0]
      linear_combination (x 0) * hv - (v 0) * h1
    · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, xyz_apply1]
      linear_combination (x 1) * hv - (v 1) * h1
    · simp only [Fin.reduceFinMk, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, xyz_apply2]
      ring
  have : v = (1 - x 2 ^ 2)⁻¹ • ((1 - x 2 ^ 2) • v) := by
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  conv_lhs => rw [this, key]
  rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

end Sphere.Work.M542
