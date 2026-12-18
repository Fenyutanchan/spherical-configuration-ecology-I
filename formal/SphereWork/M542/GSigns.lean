import SphereWork.M542.Signs

/-!
# M542：近端边微分的符号与乘子的线性方程

在 `x = u + v, y = u - v, ψ` 三个方向上，边 `(2,3)` 的微分记 `G₁`，边 `(1,2)` 的微分记 `G₂`，
边 `(3,4)` 的微分记 `G₃`。数值界下 `G₁ₓ ≥ he > 0.19`、`G₂ᵧ ≥ hb > 0.19`，
`G₁ᵧ = (c/2)(h² - e²)/(R(h)R(e))`、`G₂ₓ = (s/2)(h² - b²)/(R(h)R(b))` 的绝对值都小于 `0.12`，
故行列式为正。由此解出两条近端约束的乘子，系数矩阵的逆逐项非负，能量偏导为负时乘子为正。
另给出乘子矩阵只在活跃边上非零、且在活跃边上为正的判据。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section G
variable {a b h e c s : ℝ}

theorem d23_y (hh : h ^ 2 < 1) (he : e ^ 2 < 1) :
    d23 h e c s (1 / 2) (-(1 / 2)) 0 = c / 2 * ((h ^ 2 - e ^ 2) / (R h * R e)) := by
  have rh := R_sq hh.le; have re := R_sq he.le
  have ph := R_pos hh; have pe := R_pos he
  unfold d23
  field_simp
  linear_combination (h ^ 2 * c) * re - (e ^ 2 * c) * rh

theorem d12_x (hb : b ^ 2 < 1) (hh : h ^ 2 < 1) :
    d12 b h c s (1 / 2) (1 / 2) 0 = s / 2 * ((h ^ 2 - b ^ 2) / (R h * R b)) := by
  have rh := R_sq hh.le; have rb := R_sq hb.le
  have ph := R_pos hh; have pb := R_pos hb
  unfold d12
  field_simp
  linear_combination (h ^ 2 * s) * rb - (b ^ 2 * s) * rh

theorem d23_x_ge (hG : Good a b h e c s) : h * e ≤ d23 h e c s (1 / 2) (1 / 2) 0 := by
  have ph := hG.Rh; have pe := hG.Re; have hc := hG.pc
  unfold d23
  have : 0 ≤ h ^ 2 * R e * c / R h := by have := hG.ph; positivity
  have : 0 ≤ e ^ 2 * R h * c / R e := by have := hG.pe; positivity
  linarith

theorem d12_y_ge (hG : Good a b h e c s) : h * b ≤ d12 b h c s (1 / 2) (-(1 / 2)) 0 := by
  have ph := hG.Rh; have pb := hG.Rb; have hs := hG.ps
  unfold d12
  have : 0 ≤ h ^ 2 * R b * s / R h := by have := hG.ph; positivity
  have : 0 ≤ b ^ 2 * R h * s / R b := by have := hG.pb; positivity
  linarith

theorem RR_gt {x y : ℝ} (hx : x ^ 2 < 1 / 3) (hy : y ^ 2 < 1 / 3) : 2 / 3 < R x * R y := by
  have rx := R_sq (show x ^ 2 ≤ 1 by linarith)
  have ry := R_sq (show y ^ 2 ≤ 1 by linarith)
  have px := R_pos (show x ^ 2 < 1 by linarith)
  have py := R_pos (show y ^ 2 < 1 by linarith)
  have : (2 / 3) ^ 2 < (R x * R y) ^ 2 := by rw [mul_pow, rx, ry]; nlinarith
  nlinarith [mul_pos px py]

theorem small_ratio {u v c : ℝ} (hu1 : 0.19 < u ^ 2) (hu2 : u ^ 2 < 1 / 3) (hv1 : 0.19 < v ^ 2)
    (hv2 : v ^ 2 < 1 / 3) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |c / 2 * ((u ^ 2 - v ^ 2) / (R u * R v))| ≤ 0.12 := by
  have hRR := RR_gt hu2 hv2
  have hRRp : 0 < R u * R v := by linarith
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c / 2), abs_div, abs_of_pos hRRp]
  have h1 : |u ^ 2 - v ^ 2| ≤ 0.15 := by rw [abs_le]; constructor <;> norm_num <;> linarith
  have h2 : |u ^ 2 - v ^ 2| / (R u * R v) ≤ 0.15 / (2 / 3) := by
    rw [div_le_div_iff₀ hRRp (by norm_num)]
    nlinarith [abs_nonneg (u ^ 2 - v ^ 2)]
  have h3 : c / 2 ≤ 1 / 2 := by linarith
  have h4 : 0 ≤ |u ^ 2 - v ^ 2| / (R u * R v) := by positivity
  calc c / 2 * (|u ^ 2 - v ^ 2| / (R u * R v)) ≤ 1 / 2 * (0.15 / (2 / 3)) :=
        mul_le_mul h3 h2 h4 (by norm_num)
    _ ≤ 0.12 := by norm_num

theorem d23_y_small (hG : Good a b h e c s) : |d23 h e c s (1 / 2) (-(1 / 2)) 0| ≤ 0.12 := by
  rw [d23_y (by linarith [hG.uh]) (by linarith [hG.ue])]
  exact small_ratio hG.lh hG.uh hG.le hG.ue hG.pc.le hG.c_le

theorem d12_x_small (hG : Good a b h e c s) : |d12 b h c s (1 / 2) (1 / 2) 0| ≤ 0.12 := by
  rw [d12_x (by linarith [hG.ub]) (by linarith [hG.uh])]
  exact small_ratio hG.lh hG.uh hG.lb hG.ub hG.ps.le hG.s_le

theorem prod_gt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx1 : 0.19 < x ^ 2) (hy1 : 0.19 < y ^ 2) :
    0.19 < x * y := by
  have : (0.19 : ℝ) ^ 2 < (x * y) ^ 2 := by rw [mul_pow]; nlinarith
  nlinarith [mul_pos hx hy]

/-- 两条近端约束的行列式为正。 -/
theorem det_pos (hG : Good a b h e c s) :
    0 < d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 -
      d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0 := by
  have g1 := d23_x_ge hG
  have g2 := d12_y_ge hG
  have he := prod_gt hG.ph hG.pe hG.lh hG.le
  have hb := prod_gt hG.ph hG.pb hG.lh hG.lb
  have s1 := d23_y_small hG
  have s2 := d12_x_small hG
  have hab : |d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0| ≤ 0.12 * 0.12 := by
    rw [abs_mul]; exact mul_le_mul s2 s1 (abs_nonneg _) (by norm_num)
  have hprod : 0.19 * 0.19 ≤ d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have := neg_abs_le (d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0)
  have := le_abs_self (d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0)
  nlinarith

/-- `u ≥ v` 时 `G₁ᵧ ≤ 0`。 -/
theorem d23_y_nonpos (hG : Good a b h e c s) (hhe : h ≤ e) :
    d23 h e c s (1 / 2) (-(1 / 2)) 0 ≤ 0 := by
  rw [d23_y (by linarith [hG.uh]) (by linarith [hG.ue])]
  have : h ^ 2 - e ^ 2 ≤ 0 := by nlinarith [hG.ph]
  have hRR : 0 < R h * R e := mul_pos hG.Rh hG.Re
  have : (h ^ 2 - e ^ 2) / (R h * R e) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hRR.le
  have hc : 0 ≤ c / 2 := by linarith [hG.pc]
  nlinarith

/-- `u + v ≥ 0` 时 `G₂ₓ ≤ 0`。 -/
theorem d12_x_nonpos (hG : Good a b h e c s) (hhb : h ≤ b) : d12 b h c s (1 / 2) (1 / 2) 0 ≤ 0 := by
  rw [d12_x (by linarith [hG.ub]) (by linarith [hG.uh])]
  have : h ^ 2 - b ^ 2 ≤ 0 := by nlinarith [hG.ph]
  have hRR : 0 < R h * R b := mul_pos hG.Rh hG.Rb
  have : (h ^ 2 - b ^ 2) / (R h * R b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hRR.le
  have hs : 0 ≤ s / 2 := by linarith [hG.ps]
  nlinarith

end G

/-! ## 两条约束的线性方程 -/

section cramer
variable {Fx Fy G1x G1y G2x G2y : ℝ}

/-- 克拉默法则给出的两个乘子。 -/
def mu1 (Fx Fy G1x G1y G2x G2y : ℝ) : ℝ := (-Fx * G2y + Fy * G2x) / (G1x * G2y - G2x * G1y)
def mu2 (Fx Fy G1x G1y G2x G2y : ℝ) : ℝ := (-Fy * G1x + Fx * G1y) / (G1x * G2y - G2x * G1y)

theorem cramer_x (hd : G1x * G2y - G2x * G1y ≠ 0) :
    Fx + mu1 Fx Fy G1x G1y G2x G2y * G1x + mu2 Fx Fy G1x G1y G2x G2y * G2x = 0 := by
  have hd' : G2y * G1x - G2x * G1y ≠ 0 := by rw [mul_comm]; exact hd
  unfold mu1 mu2
  field_simp
  ring

theorem cramer_y (hd : G1x * G2y - G2x * G1y ≠ 0) :
    Fy + mu1 Fx Fy G1x G1y G2x G2y * G1y + mu2 Fx Fy G1x G1y G2x G2y * G2y = 0 := by
  have hd' : G2y * G1x - G2x * G1y ≠ 0 := by rw [mul_comm]; exact hd
  unfold mu1 mu2
  field_simp
  ring

theorem mu_pos (hFx : Fx < 0) (hFy : Fy < 0) (h1x : 0 < G1x) (h2y : 0 < G2y) (h1y : G1y ≤ 0)
    (h2x : G2x ≤ 0) (hd : 0 < G1x * G2y - G2x * G1y) :
    0 < mu1 Fx Fy G1x G1y G2x G2y ∧ 0 < mu2 Fx Fy G1x G1y G2x G2y := by
  unfold mu1 mu2
  constructor
  · apply div_pos _ hd; nlinarith
  · apply div_pos _ hd; nlinarith

end cramer

/-! ## 乘子矩阵的支撑与正性 -/

set_option hygiene false in
macro "ij_cases" : tactic => `(tactic|
  (rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

section supp
variable {a b h e c s M A0 A1 B0 B1 m12 m23 m34 : ℝ}

/-- 乘子矩阵只在内积为 `M` 的边上非零。 -/
theorem wmat_WM (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (h12 : m12 ≠ 0 → Qp h b s = M) (h23 : m23 ≠ 0 → Qp h e c = M) (h34 : m34 ≠ 0 → Qp a e s = M) :
    ∀ i j, i < j → wmat A0 A1 B0 B1 m12 m23 m34 i j ≠ 0 →
      ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = M := by
  intro i j hij hW
  rw [hG.ip]
  ij_cases <;> simp at hij <;> simp [wmat] at hW <;> simp [tab, hah, hbe] <;>
    first | exact h12 hW | exact h23 hW | exact h34 hW

/-- 内积为 `M` 的边上乘子为正。 -/
theorem wmat_pos (hG : Good a b h e c s) (hM : 0 < M) (hA : 0 < A0 ∧ 0 < A1 ∧ 0 < B0 ∧ 0 < B1)
    (h0 : Qp a b c < M) (h12 : Qp h b s < M ∨ 0 < m12) (h23 : Qp h e c < M ∨ 0 < m23)
    (h34 : Qp a e s < M ∨ 0 < m34) :
    ∀ i j, i < j → ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = M →
      0 < wmat A0 A1 B0 B1 m12 m23 m34 i j := by
  intro i j hij hG2
  rw [hG.ip] at hG2
  obtain ⟨a0, a1, b0, b1⟩ := hA
  have := hG.m1; have := hG.m2; have := hG.m3; have := hG.m4
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  ij_cases <;> simp at hij <;> simp [tab] at hG2 <;> simp [wmat] <;>
    first
    | assumption
    | linarith
    | (rcases h12 with h | h <;> [linarith; exact h])
    | (rcases h23 with h | h <;> [linarith; exact h])
    | (rcases h34 with h | h <;> [linarith; exact h])

end supp

end Sphere.Work.M542
