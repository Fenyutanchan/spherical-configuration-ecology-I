import SphereWork.M723.BandSums

/-!
# M723：次数段核对中各标量的实数语义

斜率 `σ = (sp - sn)/2^40`，割的系数 `C_j = Cp_j - Cn_j`（分母 `2^150`），端点值 `lo/hi`、
截距 `sl/sh`、修正 `c` 和最大值 `M` 都由 `bk_*` 的整数给出；这里逐项写出它们的实数界。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open G

/-! ## 取整 -/

lemma shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n
lemma shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
lemma blt_true {x y : ℕ} : Nat.blt x y = true ↔ x < y := by rw [Nat.blt_eq]
lemma ble_true {x y : ℕ} : Nat.ble x y = true ↔ x ≤ y := by rw [Nat.ble_eq]
lemma ble_false {x y : ℕ} : Nat.ble x y = false ↔ y < x := by
  rw [← Bool.not_eq_true, ble_true, not_le]
lemma blt_false {x y : ℕ} : Nat.blt x y = false ↔ y ≤ x := by
  rw [← Bool.not_eq_true, blt_true, not_lt]

lemma natmul_cast (x y : ℕ) : ((Nat.mul x y : ℕ) : ℝ) = (x : ℝ) * y := Nat.cast_mul x y
lemma natadd_cast (x y : ℕ) : ((Nat.add x y : ℕ) : ℝ) = (x : ℝ) + y := Nat.cast_add x y
lemma natshl_cast (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [shl_eq]; push_cast; ring
lemma natsub_cast {x y : ℕ} (h : y ≤ x) : ((Nat.sub x y : ℕ) : ℝ) = (x : ℝ) - y := Nat.cast_sub h

lemma beq_false {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma natsub_ge (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (x : ℝ) ≤ y := by exact_mod_cast h
    push_cast; linarith

lemma ceil_ge (X D : ℕ) (hD : 0 < D) : (X : ℝ) / D ≤ ((Nat.div (Nat.add X (Nat.sub D 1)) D : ℕ) : ℝ) := by
  show (X : ℝ) / D ≤ (((X + (D - 1)) / D : ℕ) : ℝ)
  have h1 := Nat.div_add_mod (X + (D - 1)) D
  have h2 := Nat.mod_lt (X + (D - 1)) hD
  have h3 : X ≤ D * ((X + (D - 1)) / D) := by omega
  have h4 : (X : ℝ) ≤ D * (((X + (D - 1)) / D : ℕ) : ℝ) := by exact_mod_cast h3
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ hD']; linarith

lemma floor_le (X D : ℕ) : ((Nat.div X D : ℕ) : ℝ) ≤ (X : ℝ) / D := by
  show (((X / D : ℕ) : ℕ) : ℝ) ≤ (X : ℝ) / D
  exact Nat.cast_div_le

/-- 成对表示的最大值。 -/
lemma pmax (P1 N1 P2 N2 : ℕ) :
    ((bif Nat.ble (Nat.add P2 N1) (Nat.add P1 N2) then P1 else P2 : ℕ) : ℝ) -
      ((bif Nat.ble (Nat.add P2 N1) (Nat.add P1 N2) then N1 else N2 : ℕ) : ℝ) =
      max ((P1 : ℝ) - N1) ((P2 : ℝ) - N2) := by
  cases hb : Nat.ble (Nat.add P2 N1) (Nat.add P1 N2)
  · have := ble_false.mp hb
    simp only [Nat.add_eq] at this
    have h' : (P1 : ℝ) + N2 < P2 + N1 := by exact_mod_cast this
    simp only [Bool.cond_false]; rw [max_eq_right (by linarith)]
  · have := ble_true.mp hb
    simp only [Nat.add_eq] at this
    have h' : (P2 : ℝ) + N1 ≤ P1 + N2 := by exact_mod_cast this
    simp only [Bool.cond_true]; rw [max_eq_left (by linarith)]

section
variable (s : St) (cx : Cx) (il ih : ℕ) (cube : Bool) (a : ℕ) (d : Bd)

/-! ## 斜率与割 -/

lemma bk_flat_zero (hf : bk_flat s cx il ih cube a d = true) :
    bk_sp s cx il ih cube a d = 0 ∧ bk_sn s cx il ih cube a d = 0 := by
  unfold bk_sp bk_sn; rw [hf]; exact ⟨rfl, rfl⟩

lemma bk_ldd_real : ((bk_ldd s cx il ih cube a d : ℕ) : ℝ) = hd il := rfl
lemma bk_lnn_real : ((bk_lnn s cx il ih cube a d : ℕ) : ℝ) = hn il := rfl
lemma bk_hdd_real : ((bk_hdd s cx il ih cube a d : ℕ) : ℝ) = hd ih := rfl
lemma bk_hnn_real : ((bk_hnn s cx il ih cube a d : ℕ) : ℝ) = hn ih := rfl
lemma bk_XL_real : ((bk_XL s cx il ih cube a d : ℕ) : ℝ) = hn il * 2 ^ 110 := by
  unfold bk_XL bk_lnn; rw [natshl_cast]
lemma bk_XH_real : ((bk_XH s cx il ih cube a d : ℕ) : ℝ) = hn ih * 2 ^ 110 := by
  unfold bk_XH bk_hnn; rw [natshl_cast]
lemma bk_ba_real (h : a ≤ d.b) : ((bk_ba s cx il ih cube a d : ℕ) : ℝ) = d.b - a := by
  unfold bk_ba; rw [natsub_cast h]

lemma bk_C0_real : ((bk_Cp0 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn0 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E0 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p0 : ℝ) - cx.n0) := by
  unfold bk_Cp0 bk_Cn0 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C1_real : ((bk_Cp1 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn1 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E1 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p1 : ℝ) - cx.n1) := by
  unfold bk_Cp1 bk_Cn1 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C2_real : ((bk_Cp2 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn2 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E2 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p2 : ℝ) - cx.n2) := by
  unfold bk_Cp2 bk_Cn2 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C3_real : ((bk_Cp3 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn3 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E3 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p3 : ℝ) - cx.n3) := by
  unfold bk_Cp3 bk_Cn3 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C4_real : ((bk_Cp4 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn4 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E4 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p4 : ℝ) - cx.n4) := by
  unfold bk_Cp4 bk_Cn4 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C5_real : ((bk_Cp5 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn5 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E5 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p5 : ℝ) - cx.n5) := by
  unfold bk_Cp5 bk_Cn5 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C6_real : ((bk_Cp6 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn6 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E6 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p6 : ℝ) - cx.n6) := by
  unfold bk_Cp6 bk_Cn6 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_C7_real : ((bk_Cp7 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn7 s cx il ih cube a d : ℕ) =
    2 ^ 22 * (((bk_E7 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * (bk_S s cx il ih cube a d : ℕ)) -
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.p7 : ℝ) - cx.n7) := by
  unfold bk_Cp7 bk_Cn7 bk_BS; simp only [Nat.add_eq, Nat.mul_eq, shl_eq]; push_cast; ring

lemma bk_neg_real : ((bk_neg s cx il ih cube a d : ℕ) : ℝ) =
    (bk_Cn0 s cx il ih cube a d : ℕ) + (bk_c s cx il ih cube a d : ℕ) +
    ((Nat.sub (bk_Cn1 s cx il ih cube a d) (bk_Cp1 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn2 s cx il ih cube a d) (bk_Cp2 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn3 s cx il ih cube a d) (bk_Cp3 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn4 s cx il ih cube a d) (bk_Cp4 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn5 s cx il ih cube a d) (bk_Cp5 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn6 s cx il ih cube a d) (bk_Cp6 s cx il ih cube a d) : ℕ) : ℝ) +
    ((Nat.sub (bk_Cn7 s cx il ih cube a d) (bk_Cp7 s cx il ih cube a d) : ℕ) : ℝ) := by
  unfold bk_neg; simp only [Nat.add_eq]; push_cast; ring

/-! ## 修正项 `c` -/

lemma bk_c_nonneg : (0 : ℝ) ≤ (bk_c s cx il ih cube a d : ℕ) := Nat.cast_nonneg _

lemma bk_c_ge (hlt : bk_sp s cx il ih cube a d < bk_sn s cx il ih cube a d) :
    (((bk_sn s cx il ih cube a d : ℕ) : ℝ) - (bk_sp s cx il ih cube a d : ℕ)) *
      ((cx.maxP : ℝ) * hd ih - cx.maxN * hd ih - hn ih * 2 ^ 110) / hd ih ≤
      (bk_c s cx il ih cube a d : ℕ) := by
  have hb : Nat.blt (bk_sp s cx il ih cube a d) (bk_sn s cx il ih cube a d) = true := blt_true.mpr hlt
  have hdp : 0 < hd ih := hd_pos ih
  have hdR : (0 : ℝ) < hd ih := by exact_mod_cast hdp
  have hpos : (0 : ℝ) ≤ ((bk_sn s cx il ih cube a d : ℕ) : ℝ) - (bk_sp s cx il ih cube a d : ℕ) := by
    have : ((bk_sp s cx il ih cube a d : ℕ) : ℝ) < (bk_sn s cx il ih cube a d : ℕ) := by exact_mod_cast hlt
    linarith
  have hsn : ((bk_sn s cx il ih cube a d - bk_sp s cx il ih cube a d : ℕ) : ℝ) =
      ((bk_sn s cx il ih cube a d : ℕ) : ℝ) - (bk_sp s cx il ih cube a d : ℕ) := by
    rw [Nat.cast_sub hlt.le]
  have h1 := natsub_ge (cx.maxP * hd ih) (cx.maxN * hd ih + hn ih * 2 ^ 110)
  have hc := ceil_ge (Nat.mul (Nat.sub (bk_sn s cx il ih cube a d) (bk_sp s cx il ih cube a d))
    (Nat.sub (Nat.mul cx.maxP (bk_hdd s cx il ih cube a d)) (Nat.add (Nat.mul cx.maxN (bk_hdd s cx il ih cube a d))
      (Nat.shiftLeft (bk_hnn s cx il ih cube a d) 110)))) (bk_hdd s cx il ih cube a d) (by unfold bk_hdd; exact hdp)
  unfold bk_c
  rw [hb, Bool.cond_true]
  refine le_trans ?_ hc
  unfold bk_hdd bk_hnn
  apply div_le_div_of_nonneg_right _ hdR.le
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, shl_eq]
  rw [Nat.cast_mul, hsn]
  apply mul_le_mul_of_nonneg_left _ hpos
  calc (cx.maxP : ℝ) * hd ih - cx.maxN * hd ih - hn ih * 2 ^ 110
      = ((cx.maxP * hd ih : ℕ) : ℝ) - ((cx.maxN * hd ih + hn ih * 2 ^ 110 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := h1

lemma bk_c_zero (hge : ¬ bk_sp s cx il ih cube a d < bk_sn s cx il ih cube a d) :
    bk_c s cx il ih cube a d = 0 := by
  have hb : Nat.blt (bk_sp s cx il ih cube a d) (bk_sn s cx il ih cube a d) = false := by
    cases h : Nat.blt (bk_sp s cx il ih cube a d) (bk_sn s cx il ih cube a d)
    · rfl
    · exact absurd (blt_true.mp h) hge
  unfold bk_c; rw [hb, Bool.cond_false]

/-! ## 端点值 -/

lemma bk_S86_real : ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 86 * (bk_S s cx il ih cube a d : ℕ) := by
  unfold bk_S86; rw [shl_eq]; push_cast; ring

lemma bk_lo0p_real : ((bk_lo0p s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * (gridAt il a a : ℕ) := by
  unfold bk_lo0p; rw [shl_eq]; simp only [Nat.mul_eq]; push_cast; ring

lemma bk_hi0p_real : ((bk_hi0p s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * (gridAt ih a a : ℕ) := by
  unfold bk_hi0p; rw [shl_eq]; simp only [Nat.mul_eq]; push_cast; ring

/-- 无穷段：`r = 0` 端。 -/
lemma bk_inf_lo1 (hinf : d.b = 0) :
    ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) * hn il / hd il ≤ (bk_lo1p s cx il ih cube a d : ℕ) ∧
    ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) * hn ih / hd ih ≤ (bk_hi1p s cx il ih cube a d : ℕ) := by
  have hi : bk_inf s cx il ih cube a d = true := by unfold bk_inf; rw [hinf]; rfl
  unfold bk_lo1p bk_hi1p
  rw [hi, Bool.cond_true, Bool.cond_true]
  constructor
  · have := ceil_ge (Nat.mul (bk_S86 s cx il ih cube a d) (bk_lnn s cx il ih cube a d))
      (bk_ldd s cx il ih cube a d) (by unfold bk_ldd; exact hd_pos il)
    unfold bk_lnn bk_ldd at this; simp only [Nat.mul_eq] at this; push_cast at this; exact this
  · have := ceil_ge (Nat.mul (bk_S86 s cx il ih cube a d) (bk_hnn s cx il ih cube a d))
      (bk_hdd s cx il ih cube a d) (by unfold bk_hdd; exact hd_pos ih)
    unfold bk_hnn bk_hdd at this; simp only [Nat.mul_eq] at this; push_cast at this; exact this

lemma bk_inf_n1 (hinf : d.b = 0) (ha : 0 < a) : bk_n1 s cx il ih cube a d = 0 := by
  have hi : bk_inf s cx il ih cube a d = true := by unfold bk_inf; rw [hinf]; rfl
  have he : bk_eq s cx il ih cube a d = false := by
    unfold bk_eq; rw [hinf]; cases a with
    | zero => omega
    | succ n => rfl
  unfold bk_n1 bk_x1n; rw [he, hi, Bool.cond_false, Bool.cond_true]

/-- 单点段 `b = a`：`r = 1` 两端相同。 -/
lemma bk_eq_1 (heq : d.b = a) (ha : 0 < a) :
    bk_lo1p s cx il ih cube a d = bk_lo0p s cx il ih cube a d ∧
    bk_hi1p s cx il ih cube a d = bk_hi0p s cx il ih cube a d ∧
    bk_n1 s cx il ih cube a d = bk_S86 s cx il ih cube a d := by
  have he : bk_eq s cx il ih cube a d = true := by unfold bk_eq; rw [heq]; exact Nat.beq_refl a
  have hi : bk_inf s cx il ih cube a d = false := by
    unfold bk_inf; rw [heq]; cases a with
    | zero => omega
    | succ n => rfl
  unfold bk_lo1p bk_hi1p bk_n1
  rw [he, hi, Bool.cond_false, Bool.cond_true, Bool.cond_true]
  exact ⟨rfl, rfl, rfl⟩

/-- 有限段 `a < b`：`r = a/b` 端。 -/
lemma bk_fin_1 (hab : a < d.b) :
    (2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * a * (gridAt il a d.b : ℕ) / d.b +
      ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) * hn il * (d.b - a) / (hd il * d.b) ≤
      (bk_lo1p s cx il ih cube a d : ℕ)) ∧
    (2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * a * (gridAt ih a d.b : ℕ) / d.b +
      ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) * hn ih * (d.b - a) / (hd ih * d.b) ≤
      (bk_hi1p s cx il ih cube a d : ℕ)) ∧
    ((bk_n1 s cx il ih cube a d : ℕ) : ℝ) ≤ ((bk_S86 s cx il ih cube a d : ℕ) : ℝ) * a / d.b := by
  have hb0 : 0 < d.b := by omega
  have he : bk_eq s cx il ih cube a d = false := by
    unfold bk_eq; exact beq_false (by omega)
  have hi : bk_inf s cx il ih cube a d = false := by
    unfold bk_inf; exact beq_false (by omega)
  unfold bk_lo1p bk_hi1p bk_n1 bk_x1n
  simp only [he, hi, Bool.cond_false]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ceil_ge (Nat.shiftLeft (Nat.mul (Nat.mul (bk_beta s cx il ih cube a d) a) (gridAt il a d.b)) 42)
      d.b hb0
    have h2 := ceil_ge (Nat.mul (bk_S86 s cx il ih cube a d) (Nat.mul (bk_lnn s cx il ih cube a d) (bk_ba s cx il ih cube a d)))
      (Nat.mul (bk_ldd s cx il ih cube a d) d.b) (by unfold bk_ldd; exact Nat.mul_pos (hd_pos il) hb0)
    rw [natshl_cast, natmul_cast, natmul_cast] at h1
    rw [natmul_cast, natmul_cast, natmul_cast, bk_lnn_real, bk_ldd_real, bk_ba_real _ _ _ _ _ _ _ hab.le] at h2
    rw [natadd_cast]
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    ring
  · have h1 := ceil_ge (Nat.shiftLeft (Nat.mul (Nat.mul (bk_beta s cx il ih cube a d) a) (gridAt ih a d.b)) 42)
      d.b hb0
    have h2 := ceil_ge (Nat.mul (bk_S86 s cx il ih cube a d) (Nat.mul (bk_hnn s cx il ih cube a d) (bk_ba s cx il ih cube a d)))
      (Nat.mul (bk_hdd s cx il ih cube a d) d.b) (by unfold bk_hdd; exact Nat.mul_pos (hd_pos ih) hb0)
    rw [natshl_cast, natmul_cast, natmul_cast] at h1
    rw [natmul_cast, natmul_cast, natmul_cast, bk_hnn_real, bk_hdd_real, bk_ba_real _ _ _ _ _ _ _ hab.le] at h2
    rw [natadd_cast]
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    ring
  · have := floor_le (Nat.mul (bk_S86 s cx il ih cube a d) a) d.b
    rw [natmul_cast] at this; exact this

/-! ## 截距 -/

lemma bk_sl0_le :
    ((bk_slP0 s cx il ih cube a d : ℕ) : ℝ) - (bk_slN0 s cx il ih cube a d : ℕ) ≤
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * (hn il / hd il) * 2 ^ 110 := by
  have hdR : (0 : ℝ) < hd il := by exact_mod_cast hd_pos il
  have h1 := floor_le (Nat.mul (bk_sp s cx il ih cube a d) (bk_XL s cx il ih cube a d)) (bk_ldd s cx il ih cube a d)
  have h2 := ceil_ge (Nat.mul (bk_sn s cx il ih cube a d) (bk_XL s cx il ih cube a d)) (bk_ldd s cx il ih cube a d)
    (by unfold bk_ldd; exact hd_pos il)
  rw [natmul_cast, bk_XL_real, bk_ldd_real] at h1 h2
  unfold bk_slP0 bk_slN0
  have e : (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * (hn il / hd il) * 2 ^ 110 =
      (bk_sp s cx il ih cube a d : ℕ) * (hn il * 2 ^ 110) / hd il -
        (bk_sn s cx il ih cube a d : ℕ) * (hn il * 2 ^ 110) / hd il := by
    field_simp
  rw [e]; linarith

lemma bk_sl_le :
    ((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ) ≤
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * (hn il / hd il) * 2 ^ 110 := by
  have h0 := bk_sl0_le s cx il ih cube a d
  cases hu : bk_useM s cx il ih cube a d
  · unfold bk_slP bk_slN; rw [hu, Bool.cond_false, Bool.cond_false]; exact h0
  · unfold bk_slP bk_slN; rw [hu, Bool.cond_true, Bool.cond_true]
    unfold bk_useM at hu
    simp only [Bool.and_eq_true, blt_true] at hu
    have h3 : ((Nat.add (bk_smP s cx il ih cube a d) (bk_slN0 s cx il ih cube a d) : ℕ) : ℝ) <
        ((Nat.add (bk_slP0 s cx il ih cube a d) (bk_smN s cx il ih cube a d) : ℕ) : ℝ) := by exact_mod_cast hu.2
    rw [natadd_cast, natadd_cast] at h3
    linarith

/-- `σ > 0` 时截距也不超过 `σ · Lmin`。 -/
lemma bk_sl_le_min (hpos : bk_sn s cx il ih cube a d < bk_sp s cx il ih cube a d) :
    ((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ) ≤
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.minP : ℝ) - cx.minN) := by
  have hsm : ((bk_smP s cx il ih cube a d : ℕ) : ℝ) - (bk_smN s cx il ih cube a d : ℕ) =
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * ((cx.minP : ℝ) - cx.minN) := by
    unfold bk_smP bk_smN; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  cases hu : bk_useM s cx il ih cube a d
  · unfold bk_slP bk_slN; rw [hu, Bool.cond_false, Bool.cond_false]
    unfold bk_useM at hu
    have hb1 : Nat.blt (bk_sn s cx il ih cube a d) (bk_sp s cx il ih cube a d) = true := blt_true.mpr hpos
    rw [hb1, Bool.true_and] at hu
    have h3 := blt_false.mp hu
    have h4 : ((Nat.add (bk_slP0 s cx il ih cube a d) (bk_smN s cx il ih cube a d) : ℕ) : ℝ) ≤
        ((Nat.add (bk_smP s cx il ih cube a d) (bk_slN0 s cx il ih cube a d) : ℕ) : ℝ) := by
      exact_mod_cast h3
    simp only [Nat.add_eq] at h4; push_cast at h4
    linarith
  · unfold bk_slP bk_slN; rw [hu, Bool.cond_true, Bool.cond_true]; rw [hsm]

lemma bk_sh_le :
    ((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ) ≤
      (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * (hn ih / hd ih) * 2 ^ 110 := by
  have hdR : (0 : ℝ) < hd ih := by exact_mod_cast hd_pos ih
  have h1 := floor_le (Nat.mul (bk_sp s cx il ih cube a d) (bk_XH s cx il ih cube a d)) (bk_hdd s cx il ih cube a d)
  have h2 := ceil_ge (Nat.mul (bk_sn s cx il ih cube a d) (bk_XH s cx il ih cube a d)) (bk_hdd s cx il ih cube a d)
    (by unfold bk_hdd; exact hd_pos ih)
  rw [natmul_cast, bk_XH_real, bk_hdd_real] at h1 h2
  unfold bk_shP bk_shN
  have e : (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) * (hn ih / hd ih) * 2 ^ 110 =
      (bk_sp s cx il ih cube a d : ℕ) * (hn ih * 2 ^ 110) / hd ih -
        (bk_sn s cx il ih cube a d : ℕ) * (hn ih * 2 ^ 110) / hd ih := by
    field_simp
  rw [e]; linarith

/-! ## 最大值 -/

lemma bk_M_real : ((bk_mP s cx il ih cube a d : ℕ) : ℝ) - (bk_mN s cx il ih cube a d : ℕ) =
    max (max (((bk_lo0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ) -
          (((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ)))
        (((bk_hi0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ) -
          (((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ))))
      (max (((bk_lo1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ) -
          (((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ)))
        (((bk_hi1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ) -
          (((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ)))) := by
  have hal : ((bk_alP s cx il ih cube a d : ℕ) : ℝ) - (bk_alN s cx il ih cube a d : ℕ) =
      max (((bk_aP1 s cx il ih cube a d : ℕ) : ℝ) - (bk_aN1 s cx il ih cube a d : ℕ))
        (((bk_aP2 s cx il ih cube a d : ℕ) : ℝ) - (bk_aN2 s cx il ih cube a d : ℕ)) := by
    unfold bk_alP bk_alN bk_al1; exact pmax _ _ _ _
  have hah : ((bk_ahP s cx il ih cube a d : ℕ) : ℝ) - (bk_ahN s cx il ih cube a d : ℕ) =
      max (((bk_bP1 s cx il ih cube a d : ℕ) : ℝ) - (bk_bN1 s cx il ih cube a d : ℕ))
        (((bk_bP2 s cx il ih cube a d : ℕ) : ℝ) - (bk_bN2 s cx il ih cube a d : ℕ)) := by
    unfold bk_ahP bk_ahN bk_ah1; exact pmax _ _ _ _
  have hm : ((bk_mP s cx il ih cube a d : ℕ) : ℝ) - (bk_mN s cx il ih cube a d : ℕ) =
      max (((bk_alP s cx il ih cube a d : ℕ) : ℝ) - (bk_alN s cx il ih cube a d : ℕ))
        (((bk_ahP s cx il ih cube a d : ℕ) : ℝ) - (bk_ahN s cx il ih cube a d : ℕ)) := by
    unfold bk_mP bk_mN bk_mm; exact pmax _ _ _ _
  have e1 : ((bk_aP1 s cx il ih cube a d : ℕ) : ℝ) - (bk_aN1 s cx il ih cube a d : ℕ) =
      ((bk_lo0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ) -
        (((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ)) := by
    unfold bk_aP1 bk_aN1; rw [natadd_cast, natadd_cast]; ring
  have e2 : ((bk_aP2 s cx il ih cube a d : ℕ) : ℝ) - (bk_aN2 s cx il ih cube a d : ℕ) =
      ((bk_hi0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ) -
        (((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ)) := by
    unfold bk_aP2 bk_aN2; rw [natadd_cast, natadd_cast]; ring
  have e3 : ((bk_bP1 s cx il ih cube a d : ℕ) : ℝ) - (bk_bN1 s cx il ih cube a d : ℕ) =
      ((bk_lo1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ) -
        (((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ)) := by
    unfold bk_bP1 bk_bN1; rw [natadd_cast, natadd_cast]; ring
  have e4 : ((bk_bP2 s cx il ih cube a d : ℕ) : ℝ) - (bk_bN2 s cx il ih cube a d : ℕ) =
      ((bk_hi1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ) -
        (((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ)) := by
    unfold bk_bP2 bk_bN2; rw [natadd_cast, natadd_cast]; ring
  rw [hm, hal, hah, e1, e2, e3, e4]

end

end Sphere.Work.M723
