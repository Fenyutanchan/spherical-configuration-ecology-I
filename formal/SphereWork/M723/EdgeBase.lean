import SphereWork.M723.GeoEq
import SphereWork.M723.Geom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# M723：边内积仿射下界的解析引理

* 单角式：`cos(θ+x) ≥ cos θ - x sin θ - (W²/2)·clamp(cos θ + W/3, 0, 1)`（`|x| ≤ W`），
  由三阶泰勒余项保留中心值的符号，再与通用二阶界取小（原程序 `singleLoss`）。
* 双角式与三角式：M432 分别取第二纬度及增量为零（`doubleLoss`）与一般情形（`tripleLoss`）。

`nonneg_of_deriv_nonneg` 改编自已合并的 `SphereWork/M436/Core.lean`（@qq290637843）。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

/-- 导数非负的函数从零点出发保持非负。 -/
lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s) (hp : ∀ s, 0 ≤ s → 0 ≤ f' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hd s hs0).deriv]
      exact hp s hs0
  exact h0.trans (hm (by simp) ht ht)

/-- 二阶界，`x ≥ 0`。 -/
lemma cos_taylor2_nonneg (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cos θ - x * sin θ - x ^ 2 / 2 ≤ cos (θ + x) := by
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - sin (θ + y) + sin θ := by
    intro y hy
    apply nonneg_of_deriv_nonneg (f := fun y => y - sin (θ + y) + sin θ)
      (f' := fun y => 1 - cos (θ + y))
    · simp
    · intro s _
      have := ((hasDerivAt_id s).fun_sub (((hasDerivAt_id s).const_add θ).sin)).add_const (sin θ)
      convert this using 1
      · simp
      · simp
    · intro s _; linarith [cos_le_one (θ + s)]
    · exact hy
  have h2 : 0 ≤ cos (θ + x) - cos θ + x * sin θ + x ^ 2 / 2 := by
    apply nonneg_of_deriv_nonneg (f := fun y => cos (θ + y) - cos θ + y * sin θ + y ^ 2 / 2)
      (f' := fun y => y - sin (θ + y) + sin θ)
    · simp
    · intro s _
      have hc := ((hasDerivAt_id s).const_add θ).cos
      have hl := (hasDerivAt_id s).mul_const (sin θ)
      have hq := (hasDerivAt_pow 2 s).div_const 2
      have := ((hc.sub_const (cos θ)).fun_add hl).fun_add hq
      convert this using 1
      · simp
      · simp; ring
    · exact h1
    · exact hx
  linarith

/-- 二阶界：`cos(θ+x) ≥ cos θ - x sin θ - x²/2`。 -/
lemma cos_taylor2 (θ x : ℝ) : cos θ - x * sin θ - x ^ 2 / 2 ≤ cos (θ + x) := by
  rcases le_total 0 x with hx | hx
  · exact cos_taylor2_nonneg θ hx
  · have := cos_taylor2_nonneg (-θ) (x := -x) (by linarith)
    rw [cos_neg, sin_neg, show -θ + -x = -(θ + x) by ring, cos_neg] at this
    nlinarith

/-- 三阶界，`x ≥ 0`。 -/
lemma cos_taylor3_nonneg (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cos θ - x * sin θ - x ^ 2 / 2 * cos θ - x ^ 3 / 6 ≤ cos (θ + x) := by
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y + cos θ - cos (θ + y) := by
    intro y hy
    apply nonneg_of_deriv_nonneg (f := fun y => y + cos θ - cos (θ + y)) (f' := fun y => 1 + sin (θ + y))
    · simp
    · intro s _
      have := ((hasDerivAt_id s).add_const (cos θ)).fun_sub (((hasDerivAt_id s).const_add θ).cos)
      convert this using 1
      · simp
      · simp
    · intro s _; linarith [neg_one_le_sin (θ + s)]
    · exact hy
  have h2 : ∀ y, 0 ≤ y → 0 ≤ -sin (θ + y) + sin θ + y * cos θ + y ^ 2 / 2 := by
    intro y hy
    apply nonneg_of_deriv_nonneg (f := fun y => -sin (θ + y) + sin θ + y * cos θ + y ^ 2 / 2)
      (f' := fun y => y + cos θ - cos (θ + y))
    · simp
    · intro s _
      have hs := ((hasDerivAt_id s).const_add θ).sin
      have hl := (hasDerivAt_id s).mul_const (cos θ)
      have hq := (hasDerivAt_pow 2 s).div_const 2
      have := ((hs.fun_neg.add_const (sin θ)).fun_add hl).fun_add hq
      convert this using 1
      · simp
      · simp; ring
    · exact h1
    · exact hy
  have h3 : 0 ≤ cos (θ + x) - cos θ + x * sin θ + x ^ 2 / 2 * cos θ + x ^ 3 / 6 := by
    apply nonneg_of_deriv_nonneg
      (f := fun y => cos (θ + y) - cos θ + y * sin θ + y ^ 2 / 2 * cos θ + y ^ 3 / 6)
      (f' := fun y => -sin (θ + y) + sin θ + y * cos θ + y ^ 2 / 2)
    · simp
    · intro s _
      have hc := ((hasDerivAt_id s).const_add θ).cos
      have hl := (hasDerivAt_id s).mul_const (sin θ)
      have hq := ((hasDerivAt_pow 2 s).div_const 2).mul_const (cos θ)
      have hk := (hasDerivAt_pow 3 s).div_const 6
      have := (((hc.sub_const (cos θ)).fun_add hl).fun_add hq).fun_add hk
      convert this using 1
      · simp
      · simp; ring
    · exact h2
    · exact hx
  linarith

/-- 三阶界：`cos(θ+x) ≥ cos θ - x sin θ - (x²/2)(cos θ + |x|/3)`。 -/
lemma cos_taylor3 (θ x : ℝ) :
    cos θ - x * sin θ - x ^ 2 / 2 * (cos θ + |x| / 3) ≤ cos (θ + x) := by
  rcases le_total 0 x with hx | hx
  · have := cos_taylor3_nonneg θ hx
    rw [abs_of_nonneg hx]; nlinarith
  · have := cos_taylor3_nonneg (-θ) (x := -x) (by linarith)
    rw [cos_neg, sin_neg, show -θ + -x = -(θ + x) by ring, cos_neg] at this
    rw [abs_of_nonpos hx]; nlinarith

/-- 单角式（原程序 `singleLoss`）。 -/
lemma single_lb (θ x W : ℝ) (hx : |x| ≤ W) :
    cos θ - x * sin θ - W * W / 2 * max 0 (min (cos θ + W / 3) 1) ≤ cos (θ + x) := by
  have h2 := cos_taylor2 θ x
  have h3 := cos_taylor3 θ x
  have hW : 0 ≤ W := (abs_nonneg _).trans hx
  have hxx : x ^ 2 ≤ W * W := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  set t := cos θ
  rcases le_total (t + W / 3) 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 (t + W / 3) with h0 | h0
    · rw [max_eq_right h0]
      rcases le_total 0 (t + |x| / 3) with h4 | h4
      · have : x ^ 2 / 2 * (t + |x| / 3) ≤ W * W / 2 * (t + W / 3) := by
          apply mul_le_mul (by linarith) (by linarith) h4 (by positivity)
        linarith
      · have : x ^ 2 / 2 * (t + |x| / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
        nlinarith
    · rw [max_eq_left h0]
      have h4 : t + |x| / 3 ≤ 0 := by linarith
      have : x ^ 2 / 2 * (t + |x| / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
      linarith
  · rw [min_eq_right h1, max_eq_right (by norm_num)]
    linarith

/-! ## M432 的实例 -/

/-- 沿直线的导数。 -/
lemma angleDot_line_deriv (s t v w u x y z : ℝ) :
    deriv (fun h => angleDot s t (v + h * x) (w + h * y) (u + h * z)) 0 =
      t * (-(x * sin v) * cos w * cos u - y * cos v * sin w * cos u - z * cos v * cos w * sin u) +
      s * (x * cos v * sin w + y * sin v * cos w) := by
  have hA : HasDerivAt (fun h : ℝ => v + h * x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add v
  have hB : HasDerivAt (fun h : ℝ => w + h * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add w
  have hC : HasDerivAt (fun h : ℝ => u + h * z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add u
  have h1 := ((hA.cos.const_mul t).fun_mul hB.cos).fun_mul hC.cos
  have h2 := (hA.sin.const_mul s).fun_mul hB.sin
  have h := h1.fun_add h2
  have e : (fun h => angleDot s t (v + h * x) (w + h * y) (u + h * z)) =
      (fun h => t * cos (v + h * x) * cos (w + h * y) * cos (u + h * z) +
        s * sin (v + h * x) * sin (w + h * y)) := by
    funext h; simp only [angleDot]
  rw [e, h.deriv]
  simp only [zero_mul, add_zero]
  ring

/-- M432 的一般形式（导数已代入）。 -/
lemma m432_inst (hM : M432) {s t v w u x y z R S W : ℝ} (hs : Sign s) (ht : Sign t)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    (t * cos v * cos w * cos u + s * sin v * sin w) +
      (t * (-(x * sin v) * cos w * cos u - y * cos v * sin w * cos u - z * cos v * cos w * sin u) +
        s * (x * cos v * sin w + y * sin v * cos w)) -
      min ((R + S + W) ^ 2 / 2)
        ((R ^ 2 + S ^ 2) * max 0 (t * cos v * cos w * cos u + s * sin v * sin w) / 2 +
          W ^ 2 * max 0 (t * cos v * cos w * cos u) / 2 +
          max (-(t * sin v * sin w * cos u + s * cos v * cos w) * R * S +
              |(-t * sin v * cos w * sin u * R * W) + (-t * cos v * sin w * sin u * S * W)|)
            (-(-(t * sin v * sin w * cos u + s * cos v * cos w) * R * S) +
              |(-t * sin v * cos w * sin u * R * W) - (-t * cos v * sin w * sin u * S * W)|) +
          (R + S + W) ^ 3 / 6) ≤
      t * cos (v + x) * cos (w + y) * cos (u + z) + s * sin (v + x) * sin (w + y) := by
  have h := hM s t v w u x y z R S W hs ht hx hy hz
  simp only [angleDot_line_deriv] at h
  simp only [angleDot, zero_mul, add_zero, one_mul] at h
  exact h

/-- 双角式（原程序 `doubleLoss`），`t = ±1`；以抽象参数陈述，便于各组代入。 -/
lemma double_lb (hM : M432) {t : ℝ} (ht : Sign t) {v u x z R W : ℝ} (hx : |x| ≤ R) (hz : |z| ≤ W)
    {val gk ga mixed loss : ℝ} (hval : val = t * cos v * cos u) (hgk : gk = -(t * sin v * cos u))
    (hga : ga = -(t * cos v * sin u)) (hmix : |mixed| = |sin v * sin u|)
    (hloss : loss = min ((R + W) * (R + W) / 2)
      ((R * R + W * W) * max 0 val / 2 + R * W * |mixed| + (R + W) * (R + W) * (R + W) / 6)) :
    val + gk * x + ga * z - loss ≤ t * cos (v + x) * cos (u + z) := by
  have h := m432_inst hM (s := 1) (t := t) (v := v) (w := 0) (u := u) (x := x) (y := 0) (z := z)
    (R := R) (S := 0) (W := W) (Or.inl rfl) ht hx (by simp) hz
  simp only [sin_zero, cos_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
    neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  have hW : 0 ≤ W := (abs_nonneg _).trans hz
  have habs : |-t * sin v * sin u * R * W| = R * W * |mixed| := by
    rw [hmix, show -t * sin v * sin u * R * W = (-t) * (R * W) * (sin v * sin u) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hR hW)]
    rcases ht with rfl | rfl <;> norm_num
  rw [← hval, habs] at h
  have e3 : min ((R + W) ^ 2 / 2)
      (R ^ 2 * max 0 val / 2 + W ^ 2 * max 0 val / 2 + R * W * |mixed| + (R + W) ^ 3 / 6) = loss := by
    rw [hloss]; congr 1 <;> ring
  rw [e3] at h
  rw [hgk, hga]
  linarith

/-- 三角式（原程序 `tripleLoss`），`t = -1`，`s = ±1`。 -/
lemma triple_lb (hM : M432) {s : ℝ} (hs : Sign s) {v w u x y z R S W : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W)
    {val g0 g1 g2 first xy xz yz loss : ℝ}
    (hval : val = -(cos v * cos w * cos u) + s * (sin v * sin w))
    (hg0 : g0 = sin v * cos w * cos u + s * (cos v * sin w))
    (hg1 : g1 = cos v * sin w * cos u + s * (sin v * cos w))
    (hg2 : g2 = cos v * cos w * sin u)
    (hfirst : first = -(cos v * cos w * cos u))
    (hxy : xy = (sin v * sin w * cos u - s * (cos v * cos w)) * R * S)
    (hxz : xz = sin v * cos w * sin u * R * W) (hyz : yz = cos v * sin w * sin u * S * W)
    (hloss : loss = min ((R + S + W) * (R + S + W) / 2)
      ((R * R + S * S) * max 0 val / 2 + W * W * max 0 first / 2 +
        max (xy + |xz + yz|) (-xy + |xz - yz|) + (R + S + W) * (R + S + W) * (R + S + W) / 6)) :
    val + g0 * x + g1 * y + g2 * z - loss ≤
      -(cos (v + x) * cos (w + y) * cos (u + z)) + s * (sin (v + x) * sin (w + y)) := by
  have h := m432_inst hM (s := s) (t := -1) (v := v) (w := w) (u := u) (x := x) (y := y) (z := z)
    (R := R) (S := S) (W := W) hs (Or.inr rfl) hx hy hz
  have e0 : -1 * cos v * cos w * cos u + s * sin v * sin w = val := by rw [hval]; ring
  have e1 : -1 * (-(x * sin v) * cos w * cos u - y * cos v * sin w * cos u - z * cos v * cos w * sin u) +
      s * (x * cos v * sin w + y * sin v * cos w) = g0 * x + g1 * y + g2 * z := by
    rw [hg0, hg1, hg2]; ring
  have e2 : -1 * cos (v + x) * cos (w + y) * cos (u + z) + s * sin (v + x) * sin (w + y) =
      -(cos (v + x) * cos (w + y) * cos (u + z)) + s * (sin (v + x) * sin (w + y)) := by ring
  have q2 : -1 * cos v * cos w * cos u = first := by rw [hfirst]; ring
  have qa : -(-1 * sin v * sin w * cos u + s * cos v * cos w) * R * S = xy := by rw [hxy]; ring
  have qb : - -1 * sin v * cos w * sin u * R * W = xz := by rw [hxz]; ring
  have qc : - -1 * cos v * sin w * sin u * S * W = yz := by rw [hyz]; ring
  rw [e0, e1, e2, q2, qa, qb, qc] at h
  have e3 : min ((R + S + W) ^ 2 / 2)
      ((R ^ 2 + S ^ 2) * max 0 val / 2 + W ^ 2 * max 0 first / 2 +
        max (xy + |xz + yz|) (-xy + |xz - yz|) + (R + S + W) ^ 3 / 6) = loss := by
    rw [hloss]; congr 1 <;> ring
  rw [e3] at h
  linarith

end Sphere.Work.M723
