import SphereWork.M542.Basic

/-!
# M542：数值界与线性等距

对满足数值界 `Good` 的 `ring8 a b h e c s`：点两两不同、单位长度。另给出坐标翻转、
水平轴半转与竖轴旋转三类线性等距。
本文件取自本人在 PR #820（M538）中的 `GroupBase.lean`（删去完整群部分）；
线性等距的构造改编自已合并的 M805 证明。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Good.lean`（PR #837）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 数值界 -/

/-- 曲线点附近成立的数值界。 -/
structure Good (a b h e c s : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  ph : 0 < h
  pe : 0 < e
  ua : a ^ 2 < 1 / 3
  ub : b ^ 2 < 1 / 3
  uh : h ^ 2 < 1 / 3
  ue : e ^ 2 < 1 / 3
  la : 0.19 < a ^ 2
  lb : 0.19 < b ^ 2
  lh : 0.19 < h ^ 2
  le : 0.19 < e ^ 2
  pc : 0 < c
  ps : 0 < s
  cs : c ^ 2 + s ^ 2 = 1
  q1 : -0.3 < Qp a b c
  q2 : -0.3 < Qp a e s
  q3 : -0.3 < Qp h b s
  q4 : -0.3 < Qp h e c
  m1 : Qm a b c < -0.65
  m2 : Qm a e s < -0.65
  m3 : Qm h b s < -0.65
  m4 : Qm h e c < -0.65

section good
variable {a b h e c s : ℝ}

theorem Good.sa (hG : Good a b h e c s) : a ^ 2 ≤ 1 := by linarith [hG.ua]
theorem Good.sb (hG : Good a b h e c s) : b ^ 2 ≤ 1 := by linarith [hG.ub]
theorem Good.sh (hG : Good a b h e c s) : h ^ 2 ≤ 1 := by linarith [hG.uh]
theorem Good.se (hG : Good a b h e c s) : e ^ 2 ≤ 1 := by linarith [hG.ue]

theorem Good.Ra (hG : Good a b h e c s) : 0 < R a := R_pos (by linarith [hG.ua])
theorem Good.Rb (hG : Good a b h e c s) : 0 < R b := R_pos (by linarith [hG.ub])
theorem Good.Rh (hG : Good a b h e c s) : 0 < R h := R_pos (by linarith [hG.uh])
theorem Good.Re (hG : Good a b h e c s) : 0 < R e := R_pos (by linarith [hG.ue])

theorem Good.ip (hG : Good a b h e c s) (i j : Fin 8) :
    ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = tab a b h e c s i j :=
  ip_ring8 hG.sa hG.sb hG.sh hG.se hG.cs i j

theorem Good.norm (hG : Good a b h e c s) (i : Fin 8) : ‖ring8 a b h e c s i‖ = 1 :=
  ring8_norm hG.sa hG.sb hG.sh hG.se hG.cs i

theorem R_le_one (t : ℝ) : R t ≤ 1 := by
  unfold R
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg t]

theorem Good.c_le (hG : Good a b h e c s) : c ≤ 1 := by nlinarith [hG.cs, sq_nonneg s]
theorem Good.s_le (hG : Good a b h e c s) : s ≤ 1 := by nlinarith [hG.cs, sq_nonneg c]

theorem Qp_lt_one {i j c : ℝ} (hi : 0 < i) (hj : 0 < j) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    Qp i j c < 1 := by
  unfold Qp
  have h1 := R_le_one i
  have h2 := R_le_one j
  have h3 := R_nonneg i
  have h4 := R_nonneg j
  have : R i * R j * c ≤ 1 := by
    calc R i * R j * c ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  nlinarith [mul_pos hi hj]

/-- 非对角内积都严格小于一。 -/
theorem Good.tab_lt (hG : Good a b h e c s) {i j : Fin 8} (hij : i ≠ j) :
    tab a b h e c s i j < 1 := by
  have := hG.pa; have := hG.pb; have := hG.ph; have := hG.pe
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  have qa := Qp_lt_one hG.pa hG.pb hG.pc.le hG.c_le
  have qb := Qp_lt_one hG.pa hG.pe hG.ps.le hG.s_le
  have qc := Qp_lt_one hG.ph hG.pb hG.ps.le hG.s_le
  have qd := Qp_lt_one hG.ph hG.pe hG.pc.le hG.c_le
  have mah : a * h < 1 := by nlinarith
  have mbe : b * e < 1 := by nlinarith
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hij | (simp only [tab]; simp; linarith)

theorem Good.injective (hG : Good a b h e c s) : Function.Injective (ring8 a b h e c s) := by
  intro i j hij
  by_contra hne
  have h1 := hG.ip i j
  rw [hij, real_inner_self_eq_norm_sq, hG.norm j] at h1
  have := hG.tab_lt hne
  linarith

theorem Good.config (hG : Good a b h e c s) : Configuration (ring8 a b h e c s) :=
  ⟨hG.injective, hG.norm⟩

end good

/-! ## 线性等距 -/

theorem xyz_ext {x y z x' y' z' : ℝ} (h0 : x = x') (h1 : y = y') (h2 : z = z') :
    xyz x y z = xyz x' y' z' := by
  subst h0 h1 h2; rfl

def mkO (L : E →ₗ[ℝ] E) (hL : ∀ p, ‖L p‖ = ‖p‖) : O :=
  (LinearIsometry.mk L hL).toLinearIsometryEquiv rfl

theorem mkO_coe (L : E →ₗ[ℝ] E) (hL : ∀ p, ‖L p‖ = ‖p‖) : (mkO L hL : E → E) = L := rfl

theorem norm_of_sq {p q : E} (h : ⟪p, p⟫ = ⟪q, q⟫) : ‖p‖ = ‖q‖ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg p, norm_nonneg q, sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ + ‖q‖)]

/-- 坐标翻转 `diag(e, d, 1)`。 -/
def diagFun (e d : ℝ) : E → E := fun p => xyz (e * p 0) (d * p 1) (p 2)
/-- 绕水平轴的半转：`θ` 的余弦、正弦为 `c, s`，轴在 `θ/2` 方向。 -/
def hturnFun (c s : ℝ) : E → E := fun p => xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2)
/-- 绕竖轴的旋转。 -/
def rotFun (c s : ℝ) : E → E := fun p => xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2)

def diagLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

def hturnLM (c s : ℝ) : E →ₗ[ℝ] E where
  toFun := hturnFun c s
  map_add' p q := by ext k; fin_cases k <;> simp [hturnFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [hturnFun, xyz] <;> ring

def rotLM (c s : ℝ) : E →ₗ[ℝ] E where
  toFun := rotFun c s
  map_add' p q := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring

theorem sign_sq {e : ℝ} (he : Sign e) : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num

theorem diagLM_norm {e d : ℝ} (he : Sign e) (hd : Sign d) (p : E) : ‖diagLM e d p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (e * p 0) (d * p 1) (p 2), xyz (e * p 0) (d * p 1) (p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0) * sign_sq he + (p 1 * p 1) * sign_sq hd

theorem hturnLM_norm {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : E) : ‖hturnLM c s p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2),
    xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0 + p 1 * p 1) * hcs

theorem rotLM_norm {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : E) : ‖rotLM c s p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2),
    xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0 + p 1 * p 1) * hcs

def diagO {e d : ℝ} (he : Sign e) (hd : Sign d) : O := mkO (diagLM e d) (diagLM_norm he hd)
def hturnO {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : O := mkO (hturnLM c s) (hturnLM_norm hcs)
def rotO {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : O := mkO (rotLM c s) (rotLM_norm hcs)

theorem diagO_coe {e d : ℝ} (he : Sign e) (hd : Sign d) : (diagO he hd : E → E) = diagFun e d :=
  rfl
theorem hturnO_coe {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (hturnO hcs : E → E) = hturnFun c s :=
  rfl
theorem rotO_coe {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (rotO hcs : E → E) = rotFun c s := rfl

/-! ## 其他比较 -/

section extra
variable {a b h e c s M : ℝ}

theorem R_mul_R {x y : ℝ} (hx : x ^ 2 ≤ 1) :
    R x * R y = Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
  unfold R; rw [Real.sqrt_mul (by linarith)]

theorem Good.M_pos (hG : Good a b h e c s) (hah : a * h = M) : 0 < M := by
  rw [← hah]; exact mul_pos hG.pa hG.ph

theorem Good.M_lt (hG : Good a b h e c s) (hah : a * h = M) : M < 1 / 3 := by
  have := hG.pa; have := hG.ph; have := hG.ua; have := hG.uh
  rw [← hah]; nlinarith

end extra

end Sphere.Work.M542
