import SphereWork.M723.EdgeBase

/-!
# M723：半径与根盒中心的三角常数

`C_poly`、`S_poly`、`hasDerivAt_S`、`hasDerivAt_C` 与 `taylor_trig_bounds` 改编自已合并的
`SphereWork/M436/Core.lean`（@qq290637843）：`t ≥ 0` 时余弦、正弦被相邻两阶的泰勒多项式夹住。
把 `t = a/b` 的多项式值化为整数比，由核内判定全部表值的双侧不等式。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real

noncomputable def C_poly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

noncomputable def S_poly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

lemma hasDerivAt_S (n : ℕ) (t : ℝ) : HasDerivAt (S_poly n) (C_poly n t) t := by
  have hd : HasDerivAt (fun x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp := hasDerivAt_pow (2 * k + 1) t
    convert (hp.const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial (2 * k + 1) : ℝ) using 1
    rw [Nat.add_sub_cancel]; push_cast; ring
  change HasDerivAt (fun x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) (C_poly n t) t
  convert hd using 1
  unfold C_poly
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (Nat.factorial (2 * k + 1) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]; field_simp [hne, hk1]

lemma hasDerivAt_C (n : ℕ) (t : ℝ) : HasDerivAt (C_poly (n + 1)) (-S_poly n t) t := by
  have hexp : ∀ x, C_poly (n + 1) x = 1 + ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ) := by
    intro x; simp only [C_poly, Finset.sum_range_succ']
    rw [mul_zero, pow_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ => ?_)
    ring_nf
  have hd : HasDerivAt (fun x => 1 + ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * ((2 * k + 2 : ℕ) : ℝ) * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 2) : ℝ)) t := by
    refine (HasDerivAt.fun_sum fun k _ => ?_).const_add 1
    have hp := hasDerivAt_pow (2 * k + 2) t
    convert (hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (Nat.factorial (2 * k + 2) : ℝ) using 1
    rw [show 2 * k + 2 - 1 = 2 * k + 1 from by omega]; push_cast; ring
  rw [show C_poly (n + 1) = _ from funext hexp]
  convert hd using 1
  unfold S_poly
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (Nat.factorial (2 * k + 2) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]; field_simp [hne, hk2]; ring

lemma taylor_trig_bounds : ∀ m : ℕ,
    (∀ t ≥ 0, Real.cos t ≤ C_poly (2 * m + 1) t) ∧
    (∀ t ≥ 0, Real.sin t ≤ S_poly (2 * m + 1) t) ∧
    (∀ t ≥ 0, C_poly (2 * m + 2) t ≤ Real.cos t) ∧
    (∀ t ≥ 0, S_poly (2 * m + 2) t ≤ Real.sin t) := by
  intro m
  induction m with
  | zero =>
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C_poly 1 t := by
      intro t _
      simp only [C_poly, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
      exact Real.cos_le_one t
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly 1 t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly 1 s - Real.sin s) (f' := fun s => C_poly 1 s - Real.cos s)
      · simp only [S_poly, Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Real.sin_zero, sub_zero, le_refl]
      · intro s _; exact (hasDerivAt_S 1 s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly 2 t ≤ Real.cos t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly 2 s) (f' := fun s => S_poly 1 s - Real.sin s)
      · simp only [C_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C 1 s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly 2 t ≤ Real.sin t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly 2 s) (f' := fun s => Real.cos s - C_poly 2 s)
      · simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S 2 s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    have hC0 : ∀ n ≥ 1, C_poly n 0 = 1 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [C_poly, Finset.sum_range_succ']
      rw [mul_zero, pow_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hz : ∑ i ∈ Finset.range k, (-1 : ℝ) ^ (i + 1) * (0 : ℝ) ^ (2 * (i + 1)) / (Nat.factorial (2 * (i + 1)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
      rw [hz, zero_add]
    have hS0 : ∀ n, S_poly n 0 = 0 := fun n => by
      simp only [S_poly]
      exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero, zero_div]
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C_poly (2 * (m + 1) + 1) t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s) (f' := fun s => Real.sin s - S_poly (2 * m + 2) s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]
        exact (hasDerivAt_C (2 * m + 2) s).sub (Real.hasDerivAt_cos s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (ih.2.2.2 s hs)
      · exact ht
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S_poly (2 * (m + 1) + 1) t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s) (f' := fun s => C_poly (2 * (m + 1) + 1) s - Real.cos s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (hasDerivAt_S _ s).sub (Real.hasDerivAt_sin s)
      · intro s hs; exact sub_nonneg.mpr (h1 s hs)
      · exact ht
    have h3 : ∀ t ≥ 0, C_poly (2 * (m + 1) + 2) t ≤ Real.cos t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s) (f' := fun s => S_poly (2 * (m + 1) + 1) s - Real.sin s)
      · rw [hC0 _ (by omega), Real.cos_zero, sub_self]
      · intro s _
        rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by omega]
        exact (Real.hasDerivAt_cos s).sub (hasDerivAt_C (2 * (m + 1) + 1) s) |>.congr_deriv (by ring)
      · intro s hs; exact sub_nonneg.mpr (h2 s hs)
      · exact ht
    have h4 : ∀ t ≥ 0, S_poly (2 * (m + 1) + 2) t ≤ Real.sin t := by
      intro t ht
      rw [← sub_nonneg]
      apply nonneg_of_deriv_nonneg (f := fun s => Real.sin s - S_poly (2 * (m + 1) + 2) s) (f' := fun s => Real.cos s - C_poly (2 * (m + 1) + 2) s)
      · rw [hS0 _, Real.sin_zero, sub_self]
      · intro s _; exact (Real.hasDerivAt_sin s).sub (hasDerivAt_S _ s)
      · intro s hs; exact sub_nonneg.mpr (h3 s hs)
      · exact ht
    exact ⟨h1, h2, h3, h4⟩


/-! ## 整数形式 -/

/-- `C_poly n (a/b) · b^(2(n-1)) · (2(n-1))!` 的整数值。 -/
def cI (n a b : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k *
    ((a ^ (2 * k) * b ^ (2 * (n - 1 - k)) * (2 * (n - 1)).descFactorial (2 * (n - 1) - 2 * k) : ℕ) : ℤ)

/-- `S_poly n (a/b) · b^(2n-1) · (2n-1)!` 的整数值。 -/
def sI (n a b : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k *
    ((a ^ (2 * k + 1) * b ^ (2 * (n - 1 - k)) * (2 * n - 1).descFactorial (2 * n - 1 - (2 * k + 1)) : ℕ) : ℤ)

lemma cI_eq (n a b : ℕ) (hb : 0 < b) :
    (cI n a b : ℝ) = C_poly n ((a : ℝ) / b) * (b : ℝ) ^ (2 * (n - 1)) * ((2 * (n - 1)).factorial : ℝ) := by
  unfold cI C_poly
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by rw [Finset.mem_range] at hk; omega
  have hf := Nat.factorial_mul_descFactorial (show 2 * (n - 1) - 2 * k ≤ 2 * (n - 1) by omega)
  rw [show 2 * (n - 1) - (2 * (n - 1) - 2 * k) = 2 * k by omega] at hf
  have hfR : ((2 * k).factorial : ℝ) * ((2 * (n - 1)).descFactorial (2 * (n - 1) - 2 * k) : ℝ) =
      ((2 * (n - 1)).factorial : ℝ) := by exact_mod_cast hf
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hp : (b : ℝ) ^ (2 * (n - 1)) = (b : ℝ) ^ (2 * k) * (b : ℝ) ^ (2 * (n - 1 - k)) := by
    rw [← pow_add]; congr 1; omega
  rw [hp, div_pow, ← hfR]
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma sI_eq (n a b : ℕ) (hn : 1 ≤ n) (hb : 0 < b) :
    (sI n a b : ℝ) = S_poly n ((a : ℝ) / b) * (b : ℝ) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) := by
  unfold sI S_poly
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by rw [Finset.mem_range] at hk; omega
  have hf := Nat.factorial_mul_descFactorial (show 2 * n - 1 - (2 * k + 1) ≤ 2 * n - 1 by omega)
  rw [show 2 * n - 1 - (2 * n - 1 - (2 * k + 1)) = 2 * k + 1 by omega] at hf
  have hfR : ((2 * k + 1).factorial : ℝ) * ((2 * n - 1).descFactorial (2 * n - 1 - (2 * k + 1)) : ℝ) =
      ((2 * n - 1).factorial : ℝ) := by exact_mod_cast hf
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hp : (b : ℝ) ^ (2 * n - 1) = (b : ℝ) ^ (2 * k + 1) * (b : ℝ) ^ (2 * (n - 1 - k)) := by
    rw [← pow_add]; congr 1; omega
  rw [hp, div_pow, ← hfR]
  have : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## 表值的核对 -/

/-- 余弦、正弦表值 `X`、`Y`（偏移表示）与 `cos (a/b)`、`sin (a/b)` 相差不超过一个单位：
用第 25、26 阶泰勒多项式的整数形式。 -/
def trigOK (a b X Y : ℕ) : Bool :=
  decide (((X : ℤ) - B - 1) * ((b : ℤ) ^ 50 * ((50).factorial : ℤ)) ≤ cI 26 a b * 2 ^ 64) &&
  decide (cI 25 a b * 2 ^ 64 ≤ ((X : ℤ) - B + 1) * ((b : ℤ) ^ 48 * ((48).factorial : ℤ))) &&
  decide (((Y : ℤ) - B - 1) * ((b : ℤ) ^ 51 * ((51).factorial : ℤ)) ≤ sI 26 a b * 2 ^ 64) &&
  decide (sI 25 a b * 2 ^ 64 ≤ ((Y : ℤ) - B + 1) * ((b : ℤ) ^ 49 * ((49).factorial : ℤ)))

lemma trigOK_sound {a b X Y : ℕ} (hb : 0 < b) (h : trigOK a b X Y = true) :
    |toR X - cos ((a : ℝ) / b)| ≤ 1 / 2 ^ 64 ∧ |toR Y - sin ((a : ℝ) / b)| ≤ 1 / 2 ^ 64 := by
  simp only [trigOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  set t : ℝ := (a : ℝ) / b with ht
  have t0 : 0 ≤ t := by positivity
  have hc1 : C_poly 26 t ≤ cos t := (taylor_trig_bounds 12).2.2.1 _ t0
  have hc2 : cos t ≤ C_poly 25 t := (taylor_trig_bounds 12).1 _ t0
  have hs1 : S_poly 26 t ≤ sin t := (taylor_trig_bounds 12).2.2.2 _ t0
  have hs2 : sin t ≤ S_poly 25 t := (taylor_trig_bounds 12).2.1 _ t0
  have e1 := cI_eq 26 a b hb; have e2 := cI_eq 25 a b hb
  have e3 := sI_eq 26 a b (by norm_num) hb; have e4 := sI_eq 25 a b (by norm_num) hb
  rw [← ht] at e1 e2 e3 e4
  simp only [show 2 * (26 - 1) = 50 from rfl, show 2 * (25 - 1) = 48 from rfl,
    show 2 * 26 - 1 = 51 from rfl, show 2 * 25 - 1 = 49 from rfl] at e1 e2 e3 e4
  set D50 : ℝ := (b : ℝ) ^ 50 * ((50).factorial : ℝ) with hD50
  set D48 : ℝ := (b : ℝ) ^ 48 * ((48).factorial : ℝ) with hD48
  set D51 : ℝ := (b : ℝ) ^ 51 * ((51).factorial : ℝ) with hD51
  set D49 : ℝ := (b : ℝ) ^ 49 * ((49).factorial : ℝ) with hD49
  have p50 : 0 < D50 := by positivity
  have p48 : 0 < D48 := by positivity
  have p51 : 0 < D51 := by positivity
  have p49 : 0 < D49 := by positivity
  have k1 : (cI 26 a b : ℝ) = C_poly 26 t * D50 := by rw [e1, hD50]; ring
  have k2 : (cI 25 a b : ℝ) = C_poly 25 t * D48 := by rw [e2, hD48]; ring
  have k3 : (sI 26 a b : ℝ) = S_poly 26 t * D51 := by rw [e3, hD51]; ring
  have k4 : (sI 25 a b : ℝ) = S_poly 25 t * D49 := by rw [e4, hD49]; ring
  have c1 : (((X : ℤ) - B - 1 : ℤ) : ℝ) * D50 ≤ (cI 26 a b : ℝ) * 2 ^ 64 := by
    rw [hD50]; exact_mod_cast h1
  have c2 : (cI 25 a b : ℝ) * 2 ^ 64 ≤ (((X : ℤ) - B + 1 : ℤ) : ℝ) * D48 := by
    rw [hD48]; exact_mod_cast h2
  have c3 : (((Y : ℤ) - B - 1 : ℤ) : ℝ) * D51 ≤ (sI 26 a b : ℝ) * 2 ^ 64 := by
    rw [hD51]; exact_mod_cast h3
  have c4 : (sI 25 a b : ℝ) * 2 ^ 64 ≤ (((Y : ℤ) - B + 1 : ℤ) : ℝ) * D49 := by
    rw [hD49]; exact_mod_cast h4
  rw [k1] at c1; rw [k2] at c2; rw [k3] at c3; rw [k4] at c4
  push_cast at c1 c2 c3 c4
  have g1 : (X : ℝ) - B - 1 ≤ C_poly 26 t * 2 ^ 64 :=
    le_of_mul_le_mul_right (by linarith) p50
  have g2 : C_poly 25 t * 2 ^ 64 ≤ (X : ℝ) - B + 1 :=
    le_of_mul_le_mul_right (by linarith) p48
  have g3 : (Y : ℝ) - B - 1 ≤ S_poly 26 t * 2 ^ 64 :=
    le_of_mul_le_mul_right (by linarith) p51
  have g4 : S_poly 25 t * 2 ^ 64 ≤ (Y : ℝ) - B + 1 :=
    le_of_mul_le_mul_right (by linarith) p49
  have hX : toR X * 2 ^ 64 = (X : ℝ) - B := by unfold toR; field_simp
  have hY : toR Y * 2 ^ 64 = (Y : ℝ) - B := by unfold toR; field_simp
  have h264 : (0 : ℝ) < 2 ^ 64 := by positivity
  have u1 : -1 ≤ (toR X - cos t) * 2 ^ 64 := by linarith
  have u2 : (toR X - cos t) * 2 ^ 64 ≤ 1 := by linarith
  have u3 : -1 ≤ (toR Y - sin t) * 2 ^ 64 := by linarith
  have u4 : (toR Y - sin t) * 2 ^ 64 ≤ 1 := by linarith
  have w : ∀ z : ℝ, -1 ≤ z * 2 ^ 64 → z * 2 ^ 64 ≤ 1 → |z| ≤ 1 / 2 ^ 64 := by
    intro z hz1 hz2
    rw [abs_le, le_div_iff₀ h264, ← neg_div, div_le_iff₀ h264]
    constructor <;> linarith
  exact ⟨w _ u1 u2, w _ u3 u4⟩

/-- 全部半径表值通过核对。 -/
theorem radTab_ok : (List.range 7).all (fun j => (List.range 16).all (fun k =>
    trigOK (Rr j) (2 ^ (12 + k)) (CHo j k) (SHo j k))) = true := by decide +kernel

end Sphere.Work.M723
