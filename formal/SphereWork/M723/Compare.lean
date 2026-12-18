import SphereWork.M723.Energy

/-!
# M723：幂和比较的解析部分

* `fail_bound`：若某次数 `k ≥ a` 的比较失败，M430 给出 `Σ w ŷ t ≤ supportPower a S β v (a/k)`；
* `conv_interp`：凸函数在区间上不超过任一斜率的仿射上界（取两端截距的较大者）；
* `sp_one`、`sp_ratio`、`sp_zero`：`supportPower` 在 `r = 1`、`r = a/b`、`r = 0` 的取值。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped BigOperators

/-- 二十八条边所在的组。 -/
def eg : Fin 28 → Fin 18 :=
  ![0, 4, 5, 7, 6, 10, 11, 5, 4, 7, 6, 10, 11, 1, 12, 13, 9, 8, 12, 13, 9, 8, 2, 14, 16, 17, 15, 3]

/-- 按组求和。 -/
lemma sum_edges (F : Fin 18 → ℝ) : ∑ e : Fin 28, F (eg e) = ∑ g : Fin 18, wR g * F g := by
  simp [Fin.sum_univ_succ, eg, wR, Ang.wt]
  ring

/-- `squareEnergy` 关于函数是线性的。 -/
lemma squareEnergy_smul (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    squareEnergy (fun t => c * f t) v = c * squareEnergy f v := by
  unfold squareEnergy; ring

/-- 比较失败时的加权内积和上界（M430）。 -/
theorem fail_bound (hM : M430) {a k : ℕ} (ha : 1 < a) (hak : a ≤ k) {v β : ℝ} (hv0 : 0 ≤ v)
    (T y : Fin 18 → ℝ) (hT : ∀ g, -1 ≤ T g) (hy : ∀ g, 0 ≤ y g)
    (hβ : (∑ e : Fin 28, (y (eg e)) ^ ((a : ℝ) / ((a : ℝ) - 1))) ^ (1 / ((a : ℝ) / ((a : ℝ) - 1))) ≤ β)
    (hfail : ∑ g, wR g * (1 + T g) ^ k < squareEnergy (fun t => (1 + t) ^ k) v) :
    ∑ g, wR g * y g * T g ≤ supportPower a (∑ g, wR g * y g) β v ((a : ℝ) / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hv1 : (0 : ℝ) < 1 + v := by linarith
  set r : ℝ := (a : ℝ) / k with hr
  have hr0 : 0 < r := div_pos haR hk
  have m := (hM 28 a k (fun e => (1 + T (eg e)) / (1 + v)) (fun e => y (eg e)) ha hak
    (fun e => ⟨div_nonneg (by linarith [hT (eg e)]) hv1.le, hy (eg e)⟩)).1
  set Bw := (∑ e : Fin 28, (y (eg e)) ^ ((a : ℝ) / ((a : ℝ) - 1))) ^ (1 / ((a : ℝ) / ((a : ℝ) - 1)))
    with hBw
  rw [sum_edges (fun g => y g * ((1 + T g) / (1 + v) - 1 + (a : ℝ) / k)),
    sum_edges (fun g => ((1 + T g) / (1 + v)) ^ k)] at m
  -- 幂和的比较
  set Rk : ℝ := squareEnergy (fun t => ((1 + t) / (1 + v)) ^ k) v with hRk
  have hsum : ∑ g, wR g * ((1 + T g) / (1 + v)) ^ k = (∑ g, wR g * (1 + T g) ^ k) / (1 + v) ^ k := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun g _ => ?_; rw [div_pow]; ring
  have hR : Rk = squareEnergy (fun t => (1 + t) ^ k) v / (1 + v) ^ k := by
    rw [hRk, div_eq_mul_inv, mul_comm, ← squareEnergy_smul]
    congr 1; funext t; rw [div_pow]; ring
  have hlt : ∑ g, wR g * ((1 + T g) / (1 + v)) ^ k ≤ Rk := by
    rw [hsum, hR]; exact div_le_div_of_nonneg_right hfail.le (by positivity)
  have hnn : 0 ≤ ∑ g, wR g * ((1 + T g) / (1 + v)) ^ k := by
    refine Finset.sum_nonneg fun g _ => mul_nonneg (by simp [wR]) ?_
    exact pow_nonneg (div_nonneg (by linarith [hT g]) hv1.le) _
  have hroot : (∑ g, wR g * ((1 + T g) / (1 + v)) ^ k) ^ ((1 : ℝ) / a) ≤ Rk ^ ((1 : ℝ) / a) :=
    rpow_le_rpow hnn hlt (by positivity)
  have hB0 : 0 ≤ Bw := Real.rpow_nonneg (Finset.sum_nonneg (fun e _ => Real.rpow_nonneg (hy _) _)) _
  have hstep : r * Bw * (∑ g, wR g * ((1 + T g) / (1 + v)) ^ k) ^ ((1 : ℝ) / a) ≤
      r * β * Rk ^ ((1 : ℝ) / a) := by
    have h1 : 0 ≤ (∑ g, wR g * ((1 + T g) / (1 + v)) ^ k) ^ ((1 : ℝ) / a) := by positivity
    calc r * Bw * _ ≤ r * β * (∑ g, wR g * ((1 + T g) / (1 + v)) ^ k) ^ ((1 : ℝ) / a) := by
          gcongr
      _ ≤ r * β * Rk ^ ((1 : ℝ) / a) := by
          have : 0 ≤ r * β := mul_nonneg hr0.le (hB0.trans hβ)
          exact mul_le_mul_of_nonneg_left hroot this
  have hlhs : ∑ g, wR g * (y g * ((1 + T g) / (1 + v) - 1 + r)) =
      (∑ g, wR g * y g * T g - (∑ g, wR g * y g) * v + (∑ g, wR g * y g) * r * (1 + v)) / (1 + v) := by
    rw [eq_div_iff hv1.ne']
    simp only [Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    field_simp; ring
  rw [hlhs] at m
  have m2 := m.trans hstep
  rw [div_le_iff₀ hv1] at m2
  -- `supportPower` 展开
  have hrne : r ≠ 0 := hr0.ne'
  have hp : (a : ℝ) / r = (k : ℝ) := by rw [hr]; field_simp
  unfold supportPower
  simp only [hrne, ↓reduceIte]
  rw [hp]
  have hRk' : squareEnergy (fun t => ((1 + t) / (1 + v)) ^ (k : ℝ)) v = Rk := by
    rw [hRk]; congr 1; funext t; exact rpow_natCast _ _
  rw [hRk']
  nlinarith [m2]

/-! ## 凸插值 -/

/-- 凸函数不超过任一斜率 `σ` 的仿射式加两端截距的较大者。 -/
lemma conv_interp {φ : ℝ → ℝ} {l h : ℝ} (hc : ConvexOn ℝ (Set.Icc l h) φ) (hlh : l ≤ h) {v : ℝ}
    (hv : v ∈ Set.Icc l h) (σ lo hi : ℝ) (h1 : φ l ≤ lo) (h2 : φ h ≤ hi) :
    φ v ≤ σ * v + max (lo - σ * l) (hi - σ * h) := by
  rcases eq_or_lt_of_le hlh with heq | hlt
  · subst heq
    have : v = l := le_antisymm hv.2 hv.1
    subst this
    have := le_max_left (lo - σ * v) (hi - σ * v); linarith
  · set t := (v - l) / (h - l) with ht
    have hhl : 0 < h - l := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith [hv.1]) hhl.le
    have t1 : t ≤ 1 := by rw [div_le_one hhl]; linarith [hv.2]
    have hvt : (1 - t) • l + t • h = v := by
      simp only [smul_eq_mul, ht]; field_simp; ring
    have key := hc.2 (Set.left_mem_Icc.mpr hlh) (Set.right_mem_Icc.mpr hlh) (by linarith : 0 ≤ 1 - t) t0
      (by ring)
    rw [hvt] at key
    simp only [smul_eq_mul] at key
    have hm1 := le_max_left (lo - σ * l) (hi - σ * h)
    have hm2 := le_max_right (lo - σ * l) (hi - σ * h)
    have e : (1 - t) * lo + t * hi = σ * v + (1 - t) * (lo - σ * l) + t * (hi - σ * h) := by
      rw [← hvt]; simp only [smul_eq_mul]; ring
    have : (1 - t) * φ l + t * φ h ≤ (1 - t) * lo + t * hi := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - t)
      have := mul_le_mul_of_nonneg_left h2 t0
      linarith
    nlinarith

/-! ## `supportPower` 的端点 -/

/-- 移位幂和 `squareEnergy ((1+t)^n)`。 -/
def sqE (n : ℕ) (v : ℝ) : ℝ := squareEnergy (fun t => (1 + t) ^ n) v

lemma sqE_nonneg (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ sqE n v := by
  unfold sqE squareEnergy
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 0 ≤ 1 + (-v - (1 - v) / Real.sqrt 2) := by
    have : (1 - v) / Real.sqrt 2 ≤ 1 - v := div_le_self (by linarith) hs.le
    linarith
  have h2 : 0 ≤ 1 + (-v + (1 - v) / Real.sqrt 2) := by
    have : 0 ≤ (1 - v) / Real.sqrt 2 := div_nonneg (by linarith) (by positivity)
    linarith
  have := pow_nonneg h1 n; have := pow_nonneg h2 n
  have := pow_nonneg (show (0 : ℝ) ≤ 1 + v by linarith) n
  have := pow_nonneg (show (0 : ℝ) ≤ 1 + (2 * v - 1) by linarith) n
  positivity

lemma sqE_norm (n : ℕ) {v : ℝ} (hv0 : 0 ≤ v) :
    squareEnergy (fun t => ((1 + t) / (1 + v)) ^ (n : ℝ)) v = sqE n v / (1 + v) ^ n := by
  unfold sqE
  rw [div_eq_mul_inv, mul_comm, ← squareEnergy_smul]
  congr 1; funext t; rw [rpow_natCast, div_pow]; ring

/-- `r = 0`。 -/
lemma sp_zero (a : ℕ) (S β v : ℝ) : supportPower a S β v 0 = S * v := by
  unfold supportPower; simp

/-- `r = 1`：`-S + β · sqE_a(v)^(1/a)`。 -/
lemma sp_one {a : ℕ} (ha : 0 < a) (S β : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    supportPower a S β v 1 = -S + β * sqE a v ^ ((1 : ℝ) / a) := by
  unfold supportPower
  simp only [one_ne_zero, ↓reduceIte, div_one]
  rw [sqE_norm a hv0]
  have hpos : (0 : ℝ) < 1 + v := by linarith
  rw [div_rpow (sqE_nonneg a hv0 hv1) (by positivity), one_div,
    pow_rpow_inv_natCast hpos.le (by omega)]
  field_simp; ring

/-- `r = a/b`。 -/
lemma sp_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (S β : ℝ) {v : ℝ} (hv0 : 0 ≤ v) :
    supportPower a S β v ((a : ℝ) / b) = S * (v - (a : ℝ) / b * (1 + v)) +
      β * ((a : ℝ) / b) * ((1 + v) * (sqE b v / (1 + v) ^ b) ^ ((1 : ℝ) / a)) := by
  unfold supportPower
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hne : (a : ℝ) / b ≠ 0 := by positivity
  simp only [hne, ↓reduceIte]
  have hp : (a : ℝ) / ((a : ℝ) / b) = (b : ℝ) := by field_simp
  rw [hp, sqE_norm b hv0]; ring

/-! ## 共轭和与端点根式表 -/

/-- `((2+√2)^n + (2-√2)^n, (2+√2)^(n+1) + (2-√2)^(n+1))` 的整数递推。 -/
def tpair : ℕ → ℤ × ℤ
  | 0 => (2, 4)
  | n + 1 => ((tpair n).2, 4 * (tpair n).2 - 2 * (tpair n).1)

lemma tpair_real (n : ℕ) :
    ((tpair n).1 : ℝ) = (2 + Real.sqrt 2) ^ n + (2 - Real.sqrt 2) ^ n ∧
    ((tpair n).2 : ℝ) = (2 + Real.sqrt 2) ^ (n + 1) + (2 - Real.sqrt 2) ^ (n + 1) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp [tpair]; norm_num
  | succ n ih =>
    simp only [tpair]
    refine ⟨ih.2, ?_⟩
    push_cast
    rw [ih.1, ih.2]
    have e1 : (2 + Real.sqrt 2) ^ (n + 1 + 1) = (2 + Real.sqrt 2) ^ n * (2 + Real.sqrt 2) ^ 2 := by ring
    have e2 : (2 - Real.sqrt 2) ^ (n + 1 + 1) = (2 - Real.sqrt 2) ^ n * (2 - Real.sqrt 2) ^ 2 := by ring
    rw [e1, e2]
    have q1 : (2 + Real.sqrt 2) ^ 2 = 4 * (2 + Real.sqrt 2) - 2 := by nlinarith
    have q2 : (2 - Real.sqrt 2) ^ 2 = 4 * (2 - Real.sqrt 2) - 2 := by nlinarith
    rw [q1, q2]; ring

/-- 表 `tnL` 与递推一致。 -/
theorem tnL_ok : (List.range 65).all (fun n => decide (((tnL.getD n 0 : ℕ) : ℤ) = (tpair n).1)) = true := by
  decide +kernel

lemma tnL_real (n : ℕ) (hn : n ≤ 64) :
    ((tnL.getD n 0 : ℕ) : ℝ) = (2 + Real.sqrt 2) ^ n + (2 - Real.sqrt 2) ^ n := by
  have h := List.all_eq_true.mp tnL_ok n (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h
  rw [← (tpair_real n).1]
  exact_mod_cast h

end Sphere.Work.M723
