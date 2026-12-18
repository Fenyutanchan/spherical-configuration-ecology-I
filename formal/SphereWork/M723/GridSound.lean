import SphereWork.M723.Compare

/-!
# M723：端点根式表的可靠性

`gOK j a n` 核对 `G^a (hd+hn)^(n-a) 2^n hd^a ≥ Z_n 2^(44a)`，其中
`Z_n = 8·2^n (hd+hn)^n + 4·4^n hn^n + 8 (hd-hn)^n T_n`、`T_n = (2+√2)^n + (2-√2)^n`。
它等价于 `(1+h)(sqE_n(h)/(1+h)^n)^(1/a) ≤ G/2^44`，`h = hn/hd`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

/-- 全表通过核对。 -/
theorem grid_ok : gOKall 53 = true := by decide +kernel

lemma gOKall_get (k : ℕ) (h : gOKall k = true) (j : ℕ) (hj : j < k) : gOKj (17 + j) 60 = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [gOKall, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih h.2 hj
    · subst hj; simpa [Nat.add_comm] using h.1

lemma gOKj_get (j k : ℕ) (h : gOKj j k = true) (m : ℕ) (hm : m < k) : gOKn j (5 + m) (m + 1) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [gOKj, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact ih h.2 hm
    · subst hm; simpa [Nat.add_comm] using h.1

lemma gOKn_get (j n k : ℕ) (h : gOKn j n k = true) (m : ℕ) (hm : m < k) : gOK j (5 + m) n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [gOKn, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact ih h.2 hm
    · subst hm; simpa [Nat.add_comm] using h.1

/-- 任一有效表项都通过核对。 -/
theorem gOK_of {j a n : ℕ} (hj1 : 17 ≤ j) (hj2 : j ≤ 69) (ha : 5 ≤ a) (han : a ≤ n) (hn64 : n ≤ 64) :
    gOK j a n = true := by
  have h1 := gOKall_get 53 grid_ok (j - 17) (by omega)
  rw [show 17 + (j - 17) = j by omega] at h1
  have h2 := gOKj_get j 60 h1 (n - 5) (by omega)
  rw [show 5 + (n - 5) = n by omega] at h2
  have h3 := gOKn_get j n (n - 5 + 1) h2 (a - 5) (by omega)
  rwa [show 5 + (a - 5) = a by omega] at h3

lemma hn_le_hd (j : ℕ) (hj : j ≤ 69) : hn j ≤ hd j := by
  unfold hn hd
  cases Nat.beq j 69
  · simp only [Bool.cond_false, Nat.add_eq]; omega
  · simp only [Bool.cond_true]; decide

lemma hd_pos (j : ℕ) : 0 < hd j := by
  unfold hd; cases Nat.beq j 69 <;> decide

/-- `sqE_n(N/D)` 的整数形式。 -/
lemma sqE_frac (n N D : ℕ) (hND : N ≤ D) (hD : 0 < D) :
    sqE n ((N : ℝ) / D) =
      ((8 * 2 ^ n * (D + N) ^ n + 4 * 4 ^ n * N ^ n + 8 * (D - N) ^ n * (tnL.getD n 0) : ℕ) : ℝ) /
        (2 ^ n * (D : ℝ) ^ n) ∨ 64 < n := by
  rcases le_or_gt n 64 with hn64 | hn64
  · left
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    push_cast [Nat.cast_sub hND]
    rw [tnL_real n hn64]
    unfold sqE squareEnergy
    simp only []
    have e1 : 1 + (-((N : ℝ) / D) + (1 - (N : ℝ) / D) / Real.sqrt 2) =
        ((D : ℝ) - N) / (2 * D) * (2 + Real.sqrt 2) := by
      field_simp; linear_combination (-((D : ℝ) - N)) * hs
    have e2 : 1 + (-((N : ℝ) / D) - (1 - (N : ℝ) / D) / Real.sqrt 2) =
        ((D : ℝ) - N) / (2 * D) * (2 - Real.sqrt 2) := by
      field_simp; linear_combination ((D : ℝ) - N) * hs
    have e3 : 1 + (N : ℝ) / D = ((D : ℝ) + N) / D := by field_simp
    have e4 : 1 + (2 * ((N : ℝ) / D) - 1) = 2 * N / D := by ring
    rw [e1, e2, e3, e4]
    rw [mul_pow, mul_pow, div_pow, div_pow, div_pow, mul_pow]
    field_simp
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  · right; exact hn64

/-- 端点根式表的实数上界。 -/
theorem grid_bound {j a n : ℕ} (hj1 : 17 ≤ j) (hj2 : j ≤ 69) (ha : 5 ≤ a) (han : a ≤ n) (hn64 : n ≤ 64) :
    (1 + (hn j : ℝ) / hd j) * (sqE n ((hn j : ℝ) / hd j) / (1 + (hn j : ℝ) / hd j) ^ n) ^ ((1 : ℝ) / a) ≤
      (gridAt j a n : ℝ) / 2 ^ 44 := by
  have hg := gOK_of hj1 hj2 ha han hn64
  set N := hn j with hN
  set D := hd j with hD
  set G := gridAt j a n with hG
  have hND : N ≤ D := hn_le_hd j hj2
  have hD0 : 0 < D := hd_pos j
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  set Z : ℕ := 8 * 2 ^ n * (D + N) ^ n + 4 * 4 ^ n * N ^ n + 8 * (D - N) ^ n * (tnL.getD n 0) with hZ
  have hgok : Z * 2 ^ (44 * a) ≤ G ^ a * (D + N) ^ (n - a) * (2 ^ n * D ^ a) := by
    unfold gOK gZ at hg
    simp only [Nat.ble_eq] at hg
    simpa [hZ, Nat.pow_eq, Nat.add_comm, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hg
  have hsq : sqE n ((N : ℝ) / D) = (Z : ℝ) / (2 ^ n * (D : ℝ) ^ n) := by
    rcases sqE_frac n N D hND hD0 with h | h
    · rw [h]
    · omega
  set H : ℝ := (N : ℝ) / D with hH
  have hH0 : 0 ≤ H := by positivity
  have h1H : (0 : ℝ) < 1 + H := by linarith
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hX0 : 0 ≤ sqE n H / (1 + H) ^ n := by
    rw [hsq]; positivity
  -- 两边取 a 次幂比较
  have lhs_pow : ((1 + H) * (sqE n H / (1 + H) ^ n) ^ ((1 : ℝ) / a)) ^ a =
      (1 + H) ^ a * (sqE n H / (1 + H) ^ n) := by
    rw [mul_pow, ← rpow_natCast ((sqE n H / (1 + H) ^ n) ^ ((1 : ℝ) / a)), ← rpow_mul hX0]
    rw [show (1 : ℝ) / a * a = 1 by field_simp, rpow_one]
  have key : (1 + H) ^ a * (sqE n H / (1 + H) ^ n) ≤ ((G : ℝ) / 2 ^ 44) ^ a := by
    rw [hsq]
    have hgR : (Z : ℝ) * 2 ^ (44 * a) ≤ (G : ℝ) ^ a * ((D : ℝ) + N) ^ (n - a) * (2 ^ n * (D : ℝ) ^ a) := by
      exact_mod_cast hgok
    have e1 : 1 + H = ((D : ℝ) + N) / D := by rw [hH]; field_simp
    rw [e1]
    have hDN : (0 : ℝ) < (D : ℝ) + N := by positivity
    have hsplit : ((D : ℝ) + N) ^ n = ((D : ℝ) + N) ^ (n - a) * ((D : ℝ) + N) ^ a := by
      rw [← pow_add]; congr 1; omega
    have lhs_eq : (((D : ℝ) + N) / D) ^ a * ((Z : ℝ) / (2 ^ n * (D : ℝ) ^ n) / (((D : ℝ) + N) / D) ^ n) =
        (Z : ℝ) / (2 ^ n * (D : ℝ) ^ a * ((D : ℝ) + N) ^ (n - a)) := by
      rw [div_pow, div_pow, hsplit]; field_simp
    rw [lhs_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (2 : ℝ) ^ (44 * a) = (2 ^ 44) ^ a by rw [pow_mul]] at hgR
    linarith [hgR]
  have hL0 : 0 ≤ (1 + H) * (sqE n H / (1 + H) ^ n) ^ ((1 : ℝ) / a) := by positivity
  have hR0 : 0 ≤ (G : ℝ) / 2 ^ 44 := by positivity
  rw [← lhs_pow] at key
  exact (pow_le_pow_iff_left₀ hL0 hR0 (by omega)).mp key

end Sphere.Work.M723
