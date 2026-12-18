import SphereWork.M723.GridSound

/-!
# M723：矩分量的三角式与二阶近似

* `cos1_approx`、`cc_approx`：单个余弦与两余弦之积在线性化处的双侧误差（`R²/2`、`(R+W)²/2`），
  后者由 M432 取 `t = ±1`、第二纬度为零得到。
* 四固定点构型的五个矩分量：`Σ X_i0 = 2H`、`Σ X_i1 = 2K`、`Σ X_i2² = 4 - 2a² - 2b²`、
  `Σ (X_i0² - X_i1²) = 2S`、`Σ X_i0 X_i1 = C`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- 单个余弦的双侧二阶近似。 -/
lemma cos1_approx (v x R : ℝ) (hx : |x| ≤ R) :
    |cos (v + x) - (cos v - x * sin v)| ≤ R ^ 2 / 2 := by
  have h1 := cos_taylor2 v x
  have h2 := cos_taylor2 (v + π) x
  rw [cos_add_pi, sin_add_pi, show v + π + x = (v + x) + π by ring, cos_add_pi] at h2
  have hxx : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [abs_le]; constructor <;> nlinarith

/-- 两余弦之积的双侧二阶近似（M432）。 -/
lemma cc_approx (hM : M432) {v u x z R W : ℝ} (hx : |x| ≤ R) (hz : |z| ≤ W) :
    |cos (v + x) * cos (u + z) - (cos v * cos u - x * (sin v * cos u) - z * (cos v * sin u))| ≤
      (R + W) ^ 2 / 2 := by
  have hl := double_lb hM (t := 1) (Or.inl rfl) hx hz (val := 1 * cos v * cos u)
    (gk := -(1 * sin v * cos u)) (ga := -(1 * cos v * sin u)) (mixed := sin v * sin u)
    (loss := min ((R + W) * (R + W) / 2) ((R * R + W * W) * max 0 (1 * cos v * cos u) / 2 +
      R * W * |sin v * sin u| + (R + W) * (R + W) * (R + W) / 6)) rfl rfl rfl rfl rfl
  have hu := double_lb hM (t := -1) (Or.inr rfl) hx hz (val := -1 * cos v * cos u)
    (gk := -(-1 * sin v * cos u)) (ga := -(-1 * cos v * sin u)) (mixed := sin v * sin u)
    (loss := min ((R + W) * (R + W) / 2) ((R * R + W * W) * max 0 (-1 * cos v * cos u) / 2 +
      R * W * |sin v * sin u| + (R + W) * (R + W) * (R + W) / 6)) rfl rfl rfl rfl rfl
  have m1 := min_le_left ((R + W) * (R + W) / 2) ((R * R + W * W) * max 0 (1 * cos v * cos u) / 2 +
      R * W * |sin v * sin u| + (R + W) * (R + W) * (R + W) / 6)
  have m2 := min_le_left ((R + W) * (R + W) / 2) ((R * R + W * W) * max 0 (-1 * cos v * cos u) / 2 +
      R * W * |sin v * sin u| + (R + W) * (R + W) * (R + W) / 6)
  rw [abs_le]; constructor <;> nlinarith

/-- 余弦与正弦之积（`sin u = cos (u - π/2)`）。 -/
lemma cs_approx (hM : M432) {v u x z R W : ℝ} (hx : |x| ≤ R) (hz : |z| ≤ W) :
    |cos (v + x) * sin (u + z) - (cos v * sin u - x * (sin v * sin u) + z * (cos v * cos u))| ≤
      (R + W) ^ 2 / 2 := by
  have h := cc_approx hM (v := v) (u := u - π / 2) hx hz
  rw [show u - π / 2 + z = (u + z) - π / 2 by ring, cos_sub_pi_div_two, cos_sub_pi_div_two,
    sin_sub_pi_div_two] at h
  convert h using 2; ring

/-- 单个正弦。 -/
lemma sin1_approx (v x R : ℝ) (hx : |x| ≤ R) :
    |sin (v + x) - (sin v + x * cos v)| ≤ R ^ 2 / 2 := by
  have h := cos1_approx (v - π / 2) x R hx
  rw [show v - π / 2 + x = (v + x) - π / 2 by ring, cos_sub_pi_div_two, cos_sub_pi_div_two,
    sin_sub_pi_div_two] at h
  convert h using 2; ring

/-! ## 构型的坐标和 -/

lemma xyz0 (a b c : ℝ) : xyz a b c 0 = a := by simp [xyz]
lemma xyz1 (a b c : ℝ) : xyz a b c 1 = b := by simp [xyz]
lemma xyz2 (a b c : ℝ) : xyz a b c 2 = c := by simp [xyz]

lemma pts_eq {ω : Fin 7 → ℝ} (h : Hyp ω) : (angOf ω).pts = explicitPts (angOf ω) :=
  pts_explicit _ (hyp_range h)

/-- 显式坐标的五个坐标和。 -/
lemma coord_sums (w : Ang) :
    (∑ i, explicitPts w i 0) = 2 * (cos w.l - cos w.m * cos w.z + cos w.p * cos w.x - cos w.q * cos w.y) ∧
    (∑ i, explicitPts w i 1) = 2 * (-(cos w.m * sin w.z) + cos w.p * sin w.x - cos w.q * sin w.y) ∧
    (∑ i, explicitPts w i 2 ^ 2) = 4 - 2 * cos w.l ^ 2 - 2 * cos w.m ^ 2 ∧
    (∑ i, (explicitPts w i 0 ^ 2 - explicitPts w i 1 ^ 2)) = 2 * (cos w.l ^ 2 + cos w.m ^ 2 * cos (2 * w.z) +
      cos (2 * w.p) * cos (2 * w.x) + cos (2 * w.q) * cos (2 * w.y)) ∧
    (∑ i, explicitPts w i 0 * explicitPts w i 1) = cos w.m ^ 2 * sin (2 * w.z) + cos (2 * w.p) * sin (2 * w.x) +
      cos (2 * w.q) * sin (2 * w.y) := by
  simp only [explicitPts, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, xyz0, xyz1, xyz2]
  have hl := sin_sq_add_cos_sq w.l; have hm := sin_sq_add_cos_sq w.m
  have hx := sin_sq_add_cos_sq w.x; have hp := sin_sq_add_cos_sq w.p
  have hy := sin_sq_add_cos_sq w.y; have hq := sin_sq_add_cos_sq w.q
  have hz := sin_sq_add_cos_sq w.z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cos_add, cos_sub, cos_sub, cos_add]; ring
  · rw [sin_add, sin_sub, sin_sub, sin_add]; ring
  · nlinarith
  · rw [cos_two_mul w.z, cos_two_mul w.p, cos_two_mul w.x, cos_two_mul w.q, cos_two_mul w.y,
      cos_add w.x w.p, cos_sub w.x w.p, cos_sub w.y w.q, cos_add w.y w.q,
      sin_add w.x w.p, sin_sub w.x w.p, sin_sub w.y w.q, sin_add w.y w.q]
    have e1 : sin w.z ^ 2 = 1 - cos w.z ^ 2 := by linarith
    have e2 : sin w.p ^ 2 = 1 - cos w.p ^ 2 := by linarith
    have e3 : sin w.x ^ 2 = 1 - cos w.x ^ 2 := by linarith
    have e4 : sin w.q ^ 2 = 1 - cos w.q ^ 2 := by linarith
    have e5 : sin w.y ^ 2 = 1 - cos w.y ^ 2 := by linarith
    ring_nf; rw [e1, e2, e3, e4, e5]; ring
  · rw [sin_two_mul w.z, sin_two_mul w.x, sin_two_mul w.y, cos_two_mul w.p, cos_two_mul w.q,
      sin_add w.x w.p, cos_add w.x w.p, sin_sub w.x w.p, cos_sub w.x w.p, sin_sub w.y w.q,
      cos_sub w.y w.q, sin_add w.y w.q, cos_add w.y w.q]
    have e2 : sin w.p ^ 2 = 1 - cos w.p ^ 2 := by linarith
    have e4 : sin w.q ^ 2 = 1 - cos w.q ^ 2 := by linarith
    ring_nf; rw [e2, e4]; ring

end Sphere.Work.M723
