import SphereWork.M723.Code
import SphereTasks.Part4

/-!
# M723：偏移定点数的实数语义与误差传播

自然数 `X` 代表实数 `toR X = (X - B)/2^64`。`Ap e m X x` 表示 `X` 以误差 `e` 近似实数 `x`，
且 `|x| ≤ m`。对 `Code.lean` 中每个基本运算给出误差与界的传播；范围条件保证自然数减法不截断。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723

/-- 偏移自然数代表的实数。 -/
def toR (X : ℕ) : ℝ := ((X : ℝ) - (B : ℝ)) / 2 ^ 64

/-- `X` 以误差 `e` 近似 `x`，且 `|x| ≤ m`。 -/
def Ap (e m : ℝ) (X : ℕ) (x : ℝ) : Prop := |toR X - x| ≤ e ∧ |x| ≤ m

lemma B_eq : (B : ℝ) = 2 ^ 88 := by norm_num [B]
lemma B_nat : B = 2 ^ 88 := by norm_num [B]
lemma CM_nat : CM = B * B + B * 2 ^ 64 := by norm_num [CM, B]
lemma U64_nat : U64 = 2 ^ 64 := by norm_num [U64]

lemma toR_def (X : ℕ) : (X : ℝ) = toR X * 2 ^ 64 + B := by
  unfold toR; field_simp; ring

lemma toR_add_B (v : ℕ) : toR (B + v) = v / 2 ^ 64 := by
  unfold toR; push_cast; ring

lemma toR_B : toR B = 0 := by unfold toR; ring

lemma toR_le {X Y : ℕ} (h : X ≤ Y) : toR X ≤ toR Y := by
  unfold toR
  have : (X : ℝ) ≤ Y := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by positivity); linarith

lemma toR_mono_iff {X Y : ℕ} : toR X ≤ toR Y ↔ X ≤ Y := by
  constructor
  · intro h
    unfold toR at h
    have : (X : ℝ) ≤ Y := by
      have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 64)).1 h
      linarith
    exact_mod_cast this
  · exact toR_le


lemma toR_le_iff (X : ℕ) (r : ℝ) : toR X ≤ r ↔ (X : ℝ) ≤ r * 2 ^ 64 + B := by
  unfold toR; rw [div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

lemma lt_toR_iff (X : ℕ) (r : ℝ) : r < toR X ↔ r * 2 ^ 64 + B < (X : ℝ) := by
  unfold toR; rw [lt_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

/-- 自然数除法的两侧界。 -/
lemma natdiv_bounds (P d : ℕ) (hd : 0 < d) :
    ((P / d : ℕ) : ℝ) * d ≤ P ∧ (P : ℝ) < ((P / d : ℕ) : ℝ) * d + d := by
  exact ⟨by exact_mod_cast Nat.div_mul_le_self P d, by exact_mod_cast Nat.lt_div_mul_add (a := P) hd⟩

/-- 由近似得到代表值的界。 -/
lemma ap_rep_le {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) : |toR X| ≤ m + e := by
  have h1 := h.1; have h2 := h.2
  calc |toR X| = |(toR X - x) + x| := by ring_nf
    _ ≤ |toR X - x| + |x| := abs_add_le _ _
    _ ≤ e + m := add_le_add h1 h2
    _ = m + e := by ring

lemma ap_mono {e m e' m' : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) (he : e ≤ e') (hm : m ≤ m') :
    Ap e' m' X x := ⟨h.1.trans he, h.2.trans hm⟩

lemma ap_e_nonneg {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) : 0 ≤ e := (abs_nonneg _).trans h.1
lemma ap_m_nonneg {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) : 0 ≤ m := (abs_nonneg _).trans h.2

/-! ## 精确的代表值 -/

lemma toR_oadd {X Y : ℕ} (h : -2 ^ 24 ≤ toR X + toR Y) : toR (oadd X Y) = toR X + toR Y := by
  have hX := toR_def X; have hY := toR_def Y
  have hle : B ≤ X + Y := by
    have : (B : ℝ) ≤ (X : ℝ) + Y := by rw [hX, hY, B_eq]; nlinarith
    exact_mod_cast this
  unfold oadd
  show toR (X + Y - B) = _
  unfold toR
  rw [Nat.cast_sub hle]; push_cast; ring

lemma toR_osub {X Y : ℕ} (h : -2 ^ 24 ≤ toR X - toR Y) : toR (osub X Y) = toR X - toR Y := by
  have hX := toR_def X; have hY := toR_def Y
  have hle : Y ≤ X + B := by
    have : (Y : ℝ) ≤ (X : ℝ) + B := by rw [hX, hY, B_eq]; nlinarith
    exact_mod_cast this
  unfold osub
  show toR (X + B - Y) = _
  unfold toR
  rw [Nat.cast_sub hle]; push_cast; ring

lemma toR_oneg {X : ℕ} (h : toR X ≤ 2 ^ 24) : toR (oneg X) = -toR X := by
  have hX := toR_def X
  have hle : X ≤ B2 := by
    have : (X : ℝ) ≤ 2 * (B : ℝ) := by rw [hX, B_eq]; nlinarith
    have hB2 : B2 = 2 * B := by norm_num [B2, B]
    rw [hB2]; exact_mod_cast this
  unfold oneg
  show toR (B2 - X) = _
  unfold toR
  rw [Nat.cast_sub hle]
  have hB2 : (B2 : ℝ) = 2 * B := by norm_num [B2, B]
  rw [hB2]; ring

lemma toR_oabs (X : ℕ) : toR (oabs X) = |toR X| := by
  unfold oabs mag
  show toR (X - B + (B - X) + B) = _
  rcases le_total B X with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.sub_add_cancel h]
    have : 0 ≤ toR X := by rw [← toR_B]; exact toR_le h
    rw [abs_of_nonneg this]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
    have : toR X ≤ 0 := by rw [← toR_B]; exact toR_le h
    rw [abs_of_nonpos this]
    unfold toR
    rw [Nat.cast_add, Nat.cast_sub h]; ring

lemma toR_omax (X Y : ℕ) : toR (omax X Y) = max (toR X) (toR Y) := by
  unfold omax
  rcases le_total X Y with h | h
  · have hb : Nat.ble X Y = true := Nat.ble_eq.mpr h
    simp only [hb, Bool.cond_true]
    rw [max_eq_right (toR_le h)]
  · rcases eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · have hb : Nat.ble X Y = false := by
        rw [Bool.eq_false_iff]; intro hc; exact absurd (Nat.ble_eq.mp hc) (by omega)
      simp only [hb, Bool.cond_false]
      rw [max_eq_left (toR_le h)]

lemma toR_omin (X Y : ℕ) : toR (omin X Y) = min (toR X) (toR Y) := by
  unfold omin
  rcases le_total X Y with h | h
  · have hb : Nat.ble X Y = true := Nat.ble_eq.mpr h
    simp only [hb, Bool.cond_true]
    rw [min_eq_left (toR_le h)]
  · rcases eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · have hb : Nat.ble X Y = false := by
        rw [Bool.eq_false_iff]; intro hc; exact absurd (Nat.ble_eq.mp hc) (by omega)
      simp only [hb, Bool.cond_false]
      rw [min_eq_right (toR_le h)]

lemma toR_oclamp (X : ℕ) : toR (oclamp X) = max 0 (min (toR X) 1) := by
  have h1 : toR (Nat.add B U64) = 1 := by
    show toR (B + U64) = 1
    rw [toR_add_B, U64_nat]; norm_num
  unfold oclamp
  rw [toR_omax, toR_omin, toR_B, h1]

/-- 乘法：代表值在真积之下不超过一个单位。 -/
lemma toR_omul {X Y : ℕ} (h : -2 ^ 24 ≤ toR X * toR Y) :
    toR X * toR Y - 1 / 2 ^ 64 < toR (omul X Y) ∧ toR (omul X Y) ≤ toR X * toR Y := by
  have hX := toR_def X; have hY := toR_def Y
  have hBR := B_eq
  have hle : (X + Y) * B ≤ X * Y + CM := by
    have : ((X + Y : ℕ) : ℝ) * (B : ℝ) ≤ ((X * Y : ℕ) : ℝ) + (CM : ℝ) := by
      have hc : (CM : ℝ) = (B : ℝ) * B + B * 2 ^ 64 := by rw [CM_nat]; push_cast; ring
      push_cast; rw [hc, hX, hY, hBR]; nlinarith
    exact_mod_cast this
  have hval : ((X * Y + CM - (X + Y) * B : ℕ) : ℝ) = toR X * toR Y * 2 ^ 128 + B * 2 ^ 64 := by
    have hc : (CM : ℝ) = (B : ℝ) * B + B * 2 ^ 64 := by rw [CM_nat]; push_cast; ring
    rw [Nat.cast_sub hle]; push_cast; rw [hc, hX, hY]; ring
  have hom : omul X Y = (X * Y + CM - (X + Y) * B) / 2 ^ 64 := by
    unfold omul
    show (X * Y + CM - (X + Y) <<< 88) >>> 64 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← B_nat]
  rw [hom]
  generalize (X * Y + CM - (X + Y) * B) = P at hval
  obtain ⟨d1, d2⟩ := natdiv_bounds P (2 ^ 64) (by positivity)
  push_cast at d1 d2
  rw [hval] at d1 d2
  constructor
  · rw [lt_toR_iff]; nlinarith
  · rw [toR_le_iff]; nlinarith

/-- 除以正整数：代表值在真商之下不超过一个单位。 -/
lemma toR_odiv (X n : ℕ) (hn : 0 < n) :
    toR X / n - 1 / 2 ^ 64 < toR (odiv X n) ∧ toR (odiv X n) ≤ toR X / n := by
  have hX := toR_def X
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hval : ((X + (n - 1) * B : ℕ) : ℝ) = toR X * 2 ^ 64 + n * B := by
    push_cast; rw [hn1, hX]; ring
  have hom : odiv X n = (X + (n - 1) * B) / n := rfl
  rw [hom]
  generalize (X + (n - 1) * B) = P at hval
  obtain ⟨d1, d2⟩ := natdiv_bounds P n hn
  rw [hval] at d1 d2
  set q : ℝ := ((P / n : ℕ) : ℝ)
  have e1 : toR X / n * 2 ^ 64 = toR X * 2 ^ 64 / n := by ring
  constructor
  · rw [lt_toR_iff]
    have : toR X * 2 ^ 64 + n * B < (q + 1) * n := by linarith
    have h2 : toR X * 2 ^ 64 / n + B < q + 1 := by
      rw [div_add' _ _ _ hnR.ne', div_lt_iff₀ hnR]; linarith
    have : (toR X / n - 1 / 2 ^ 64) * 2 ^ 64 = toR X * 2 ^ 64 / n - 1 := by field_simp
    rw [this]; linarith
  · rw [toR_le_iff]
    have h2 : q ≤ toR X * 2 ^ 64 / n + B := by
      rw [div_add' _ _ _ hnR.ne', le_div_iff₀ hnR]; linarith
    rw [e1]; linarith

lemma toR_ohalf (X : ℕ) : toR X / 2 - 1 / 2 ^ 64 < toR (ohalf X) ∧ toR (ohalf X) ≤ toR X / 2 := by
  have h := toR_odiv X 2 (by norm_num)
  have e : ohalf X = odiv X 2 := by
    unfold ohalf odiv
    show (X + B) >>> 1 = (X + (2 - 1) * B) / 2
    rw [Nat.shiftRight_eq_div_pow]; norm_num
  rw [e]; push_cast at h; exact h

lemma toR_osmul {n X : ℕ} (hn : 0 < n) (h : -2 ^ 24 ≤ n * toR X) : toR (osmul n X) = n * toR X := by
  have hX := toR_def X
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hle : (n - 1) * B ≤ n * X := by
    have : ((n - 1 : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) * (X : ℝ) := by
      rw [hn1, hX]; have := B_eq; nlinarith
    exact_mod_cast this
  unfold osmul
  show toR (n * X - (n - 1) * B) = _
  unfold toR
  rw [Nat.cast_sub hle]; push_cast; rw [hn1]; ring

/-! ## 误差传播 -/

lemma ap_add {e1 m1 e2 m2 : ℝ} {X Y : ℕ} {x y : ℝ} (h1 : Ap e1 m1 X x) (h2 : Ap e2 m2 Y y)
    (hr : m1 + e1 + (m2 + e2) ≤ 2 ^ 23) : Ap (e1 + e2) (m1 + m2) (oadd X Y) (x + y) := by
  have a1 := (ap_rep_le h1); have a2 := (ap_rep_le h2)
  have hX := _root_.abs_le.mp a1; have hY := _root_.abs_le.mp a2
  rw [Ap, toR_oadd (by linarith)]
  constructor
  · calc |toR X + toR Y - (x + y)| = |(toR X - x) + (toR Y - y)| := by ring_nf
      _ ≤ |toR X - x| + |toR Y - y| := abs_add_le _ _
      _ ≤ e1 + e2 := add_le_add h1.1 h2.1
  · exact (abs_add_le _ _).trans (add_le_add h1.2 h2.2)

lemma ap_sub {e1 m1 e2 m2 : ℝ} {X Y : ℕ} {x y : ℝ} (h1 : Ap e1 m1 X x) (h2 : Ap e2 m2 Y y)
    (hr : m1 + e1 + (m2 + e2) ≤ 2 ^ 23) : Ap (e1 + e2) (m1 + m2) (osub X Y) (x - y) := by
  have a1 := (ap_rep_le h1); have a2 := (ap_rep_le h2)
  have hX := _root_.abs_le.mp a1; have hY := _root_.abs_le.mp a2
  rw [Ap, toR_osub (by linarith)]
  constructor
  · calc |toR X - toR Y - (x - y)| = |(toR X - x) - (toR Y - y)| := by ring_nf
      _ ≤ |toR X - x| + |toR Y - y| := abs_sub _ _
      _ ≤ e1 + e2 := add_le_add h1.1 h2.1
  · exact (abs_sub _ _).trans (add_le_add h1.2 h2.2)

lemma ap_neg {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) (hr : m + e ≤ 2 ^ 23) :
    Ap e m (oneg X) (-x) := by
  have a := _root_.abs_le.mp (ap_rep_le h)
  rw [Ap, toR_oneg (by linarith)]
  exact ⟨by rw [show -toR X - -x = -(toR X - x) by ring, abs_neg]; exact h.1, by rw [abs_neg]; exact h.2⟩

lemma ap_abs {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) : Ap e m (oabs X) |x| := by
  rw [Ap, toR_oabs]
  exact ⟨(abs_abs_sub_abs_le_abs_sub _ _).trans h.1, by rw [abs_abs]; exact h.2⟩

lemma abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] <;>
    rw [abs_le] <;> constructor <;>
    first
    | (have := le_max_left |a - c| |b - d|; have := le_max_right |a - c| |b - d|;
       have := neg_abs_le (a - c); have := le_abs_self (a - c);
       have := neg_abs_le (b - d); have := le_abs_self (b - d); linarith)

lemma abs_min_sub_min_le (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  have e1 : min a b = -max (-a) (-b) := by rw [max_neg_neg, neg_neg]
  have e2 : min c d = -max (-c) (-d) := by rw [max_neg_neg, neg_neg]
  rw [e1, e2, show -max (-a) (-b) - -max (-c) (-d) = -(max (-a) (-b) - max (-c) (-d)) by ring, abs_neg]
  refine (abs_max_sub_max_le _ _ _ _).trans ?_
  rw [show -a - -c = -(a - c) by ring, show -b - -d = -(b - d) by ring, abs_neg, abs_neg]

lemma ap_max {e1 m1 e2 m2 : ℝ} {X Y : ℕ} {x y : ℝ} (h1 : Ap e1 m1 X x) (h2 : Ap e2 m2 Y y) :
    Ap (max e1 e2) (max m1 m2) (omax X Y) (max x y) := by
  rw [Ap, toR_omax]
  refine ⟨(abs_max_sub_max_le _ _ _ _).trans (max_le_max h1.1 h2.1), ?_⟩
  rw [abs_le]
  have := _root_.abs_le.mp h1.2; have := _root_.abs_le.mp h2.2
  constructor
  · have := le_max_left m1 m2; have := le_max_left x y; linarith
  · exact max_le (by have := le_max_left m1 m2; linarith) (by have := le_max_right m1 m2; linarith)

lemma ap_min {e1 m1 e2 m2 : ℝ} {X Y : ℕ} {x y : ℝ} (h1 : Ap e1 m1 X x) (h2 : Ap e2 m2 Y y) :
    Ap (max e1 e2) (max m1 m2) (omin X Y) (min x y) := by
  rw [Ap, toR_omin]
  refine ⟨(abs_min_sub_min_le _ _ _ _).trans (max_le_max h1.1 h2.1), ?_⟩
  rw [abs_le]
  have := _root_.abs_le.mp h1.2; have := _root_.abs_le.mp h2.2
  constructor
  · exact le_min (by have := le_max_left m1 m2; linarith) (by have := le_max_right m1 m2; linarith)
  · have := min_le_left x y; have := le_max_left m1 m2; linarith

lemma ap_clamp {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) :
    Ap e 1 (oclamp X) (max 0 (min x 1)) := by
  rw [Ap, toR_oclamp]
  constructor
  · refine (abs_max_sub_max_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (ap_e_nonneg h) ?_
    refine (abs_min_sub_min_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero]; exact max_le h.1 (ap_e_nonneg h)
  · rw [abs_le]; constructor
    · have := le_max_left 0 (min x 1); linarith
    · exact max_le (by norm_num) (min_le_right _ _)

lemma ap_mul {e1 m1 e2 m2 : ℝ} {X Y : ℕ} {x y : ℝ} (h1 : Ap e1 m1 X x) (h2 : Ap e2 m2 Y y)
    (hr : (m1 + e1) * (m2 + e2) ≤ 2 ^ 23) :
    Ap (m1 * e2 + m2 * e1 + e1 * e2 + 1 / 2 ^ 64) (m1 * m2) (omul X Y) (x * y) := by
  have a1 := (ap_rep_le h1); have a2 := (ap_rep_le h2)
  have hm := abs_mul (toR X) (toR Y)
  have hprod : |toR X * toR Y| ≤ 2 ^ 23 := by
    rw [hm]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by linarith [(ap_m_nonneg h1), (ap_e_nonneg h1)])).trans hr
  have hlo := (_root_.abs_le.mp hprod).1
  obtain ⟨l1, l2⟩ := toR_omul (X := X) (Y := Y) (by linarith)
  have hround : |toR (omul X Y) - toR X * toR Y| ≤ 1 / 2 ^ 64 := by
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, by rw [abs_mul]; exact mul_le_mul h1.2 h2.2 (abs_nonneg _) (ap_m_nonneg h1)⟩
  have key : |toR X * toR Y - x * y| ≤ m1 * e2 + m2 * e1 + e1 * e2 := by
    have e : toR X * toR Y - x * y = (toR X - x) * (toR Y - y) + x * (toR Y - y) + y * (toR X - x) := by ring
    rw [e]
    calc |(toR X - x) * (toR Y - y) + x * (toR Y - y) + y * (toR X - x)|
        ≤ |(toR X - x) * (toR Y - y)| + |x * (toR Y - y)| + |y * (toR X - x)| := abs_add_three _ _ _
      _ = |toR X - x| * |toR Y - y| + |x| * |toR Y - y| + |y| * |toR X - x| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ e1 * e2 + m1 * e2 + m2 * e1 :=
          add_le_add (add_le_add (mul_le_mul h1.1 h2.1 (abs_nonneg _) (ap_e_nonneg h1))
            (mul_le_mul h1.2 h2.1 (abs_nonneg _) (ap_m_nonneg h1)))
            (mul_le_mul h2.2 h1.1 (abs_nonneg _) (ap_m_nonneg h2))
      _ = m1 * e2 + m2 * e1 + e1 * e2 := by ring
  calc |toR (omul X Y) - x * y| = |(toR (omul X Y) - toR X * toR Y) + (toR X * toR Y - x * y)| := by ring_nf
    _ ≤ |toR (omul X Y) - toR X * toR Y| + |toR X * toR Y - x * y| := abs_add_le _ _
    _ ≤ 1 / 2 ^ 64 + (m1 * e2 + m2 * e1 + e1 * e2) := add_le_add hround key
    _ = _ := by ring

lemma ap_half {e m : ℝ} {X : ℕ} {x : ℝ} (h : Ap e m X x) :
    Ap (e / 2 + 1 / 2 ^ 64) (m / 2) (ohalf X) (x / 2) := by
  obtain ⟨l1, l2⟩ := toR_ohalf X
  refine ⟨?_, by rw [abs_div, abs_two]; linarith [h.2]⟩
  have : |toR X / 2 - x / 2| ≤ e / 2 := by
    rw [← sub_div, abs_div, abs_two]; linarith [h.1]
  rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]

lemma ap_div {e m : ℝ} {X : ℕ} {x : ℝ} (n : ℕ) (hn : 0 < n) (h : Ap e m X x) :
    Ap (e / n + 1 / 2 ^ 64) (m / n) (odiv X n) (x / n) := by
  obtain ⟨l1, l2⟩ := toR_odiv X n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, by rw [abs_div, abs_of_pos hnR]; exact div_le_div_of_nonneg_right h.2 hnR.le⟩
  have : |toR X / n - x / n| ≤ e / n := by
    rw [← sub_div, abs_div, abs_of_pos hnR]; exact div_le_div_of_nonneg_right h.1 hnR.le
  rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]

lemma ap_smul {e m : ℝ} {X : ℕ} {x : ℝ} (n : ℕ) (hn : 0 < n) (h : Ap e m X x)
    (hr : n * (m + e) ≤ 2 ^ 23) : Ap (n * e) (n * m) (osmul n X) (n * x) := by
  have a := _root_.abs_le.mp (ap_rep_le h)
  have hnR : (0 : ℝ) ≤ n := by positivity
  rw [Ap, toR_osmul hn (by nlinarith)]
  refine ⟨?_, by rw [abs_mul, abs_of_nonneg hnR]; exact mul_le_mul_of_nonneg_left h.2 hnR⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hnR]; exact mul_le_mul_of_nonneg_left h.1 hnR

/-- 常数：`B + v` 精确代表 `v/2^64`。 -/
lemma ap_cst (v : ℕ) : Ap 0 (v / 2 ^ 64) (B + v) (v / 2 ^ 64) := by
  refine ⟨by rw [toR_add_B, sub_self, abs_zero], ?_⟩
  rw [abs_of_nonneg (by positivity)]

end Sphere.Work.M723
