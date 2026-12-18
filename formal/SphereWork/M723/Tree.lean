import SphereWork.M723.Trig
import SphereWork.M723.Split
import SphereWork.M723.EdgeRows

/-!
# M723：树状态的实数解释

`ctrOf s` 给出盒的七个实数中心与半径；`Valid s` 说明中心余弦、正弦的“中点＋半径”区间包含真值。
二分保持有效性（区间乘积与角的加法公式），两个子盒覆盖父盒；根盒有效。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real

/-- 盒的实数中心与半径。 -/
def ctrOf (s : St) : Ctr :=
  ⟨fun j => toR (s.get j).c, fun j => (rad j (s.get j).k : ℝ) / 2 ^ 64⟩

/-- 根盒中心的分子（分母 4096）。 -/
def C0r (j : ℕ) : ℕ := [4253, 4253, 4362, 4362, 3326, 0, 0].getD j 0

/-- 中心三角值的区间包含真值，层数不超过十五，盒在根盒之内。 -/
structure Valid (s : St) : Prop where
  lev : ∀ j : Fin 7, (s.get j).k ≤ 15
  nest : ∀ j : Fin 7, |(ctrOf s).a j - (C0r j : ℝ) / 4096| + (ctrOf s).r j ≤ (Rr j : ℝ) / 4096
  tc : ∀ j : Fin 7, |toR (s.get j).cm - cos ((ctrOf s).a j)| ≤ ((s.get j).cr : ℝ) / 2 ^ 64
  ts : ∀ j : Fin 7, |toR (s.get j).sm - sin ((ctrOf s).a j)| ≤ ((s.get j).sr : ℝ) / 2 ^ 64

/-! ## 半径 -/

lemma Rr_le (j : ℕ) : Rr j ≤ 12868 := by
  unfold Rr
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp

lemma rad_nat (j k : ℕ) : rad j k = Rr j * 2 ^ (52 - k) := by
  unfold rad; show Rr j <<< (52 - k) = _; rw [Nat.shiftLeft_eq]

lemma rad_real (j k : ℕ) (hk : k ≤ 52) : (rad j k : ℝ) / 2 ^ 64 = (Rr j : ℝ) / 2 ^ (12 + k) := by
  rw [rad_nat]; push_cast
  have : (2 : ℝ) ^ 64 = 2 ^ (52 - k) * 2 ^ (12 + k) := by rw [← pow_add]; congr 1; omega
  rw [this]; field_simp

lemma rad_le_four (j k : ℕ) (hk : k ≤ 52) : (rad j k : ℝ) / 2 ^ 64 ≤ 4 := by
  rw [rad_real j k hk]
  have h1 : (Rr j : ℝ) ≤ 12868 := by exact_mod_cast Rr_le j
  have h2 : (4096 : ℝ) ≤ 2 ^ (12 + k) := by
    calc (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (12 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma rad_half_nat (j k : ℕ) (hk : k < 52) : rad j k = 2 * rad j (k + 1) := by
  rw [rad_nat, rad_nat, show 52 - k = (52 - (k + 1)) + 1 by omega, pow_succ]; ring

lemma rad_half (j k : ℕ) (hk : k < 52) : (rad j k : ℝ) = 2 * rad j (k + 1) := by
  rw [rad_half_nat j k hk]; push_cast; ring

lemma toR_radO (j k : ℕ) : toR (radO j k) = (rad j k : ℝ) / 2 ^ 64 := by
  unfold radO; show toR (B + rad j k) = _; rw [toR_add_B]

/-! ## 表值 -/

lemma radTab (j k : ℕ) (hj : j < 7) (hk : k < 16) :
    |toR (CHo j k) - cos ((rad j k : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 ∧
    |toR (SHo j k) - sin ((rad j k : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 := by
  have h1 := List.all_eq_true.mp radTab_ok j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  have := trigOK_sound (by positivity) h2
  rw [rad_real j k (by omega)]
  push_cast at this
  exact this

/-! ## 由有效性得到叶的输入近似 -/

lemma rhoOK_get {s : St} (h : rhoOK s = true) (j : Fin 7) :
    (s.get j).cr ≤ 4096 ∧ (s.get j).sr ≤ 4096 := by
  simp only [rhoOK, Bool.and_eq_true, Nat.ble_eq] at h
  fin_cases j <;> simp only [St.get] <;> omega

lemma inAp_of {s : St} (h : Valid s) (hρ : rhoOK s = true) : InAp s (ctrOf s) where
  cos j := by
    refine ⟨(h.tc j).trans ?_, abs_cos_le_one _⟩
    have := (rhoOK_get hρ j).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((s.get j).cr : ℝ) ≤ 4096 := by exact_mod_cast this
    norm_num; linarith
  sin j := by
    refine ⟨(h.ts j).trans ?_, abs_sin_le_one _⟩
    have := (rhoOK_get hρ j).2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((s.get j).sr : ℝ) ≤ 4096 := by exact_mod_cast this
    norm_num; linarith
  rad j := by
    refine ⟨by rw [toR_radO]; simp [ctrOf], ?_⟩
    simp only [ctrOf]
    rw [abs_of_nonneg (by positivity)]
    exact rad_le_four _ _ (by have := h.lev j; omega)
  chr j := ⟨(radTab j (s.get j).k j.isLt (by have := h.lev j; omega)).1, abs_cos_le_one _⟩
  shr j := ⟨(radTab j (s.get j).k j.isLt (by have := h.lev j; omega)).2, abs_sin_le_one _⟩

/-! ## 区间乘积 -/

lemma mag_real (X : ℕ) : (mag X : ℝ) = |toR X| * 2 ^ 64 := by
  unfold mag
  show ((X - B + (B - X) : ℕ) : ℝ) = _
  rcases le_total B X with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
    have : 0 ≤ toR X := by rw [← toR_B]; exact toR_le h
    rw [abs_of_nonneg this]; unfold toR; field_simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]
    have : toR X ≤ 0 := by rw [← toR_B]; exact toR_le h
    rw [abs_of_nonpos this]; unfold toR; field_simp; ring

lemma ceil_nat (N : ℕ) : N ≤ (N + 18446744073709551615) / 18446744073709551616 * 18446744073709551616 := by
  have := Nat.div_add_mod (N + 18446744073709551615) 18446744073709551616
  have := Nat.mod_lt (N + 18446744073709551615) (show 0 < 18446744073709551616 by norm_num)
  omega

lemma irad_real (a ar b : ℕ) :
    ((mag a : ℝ) + mag b * ar + ar) / 2 ^ 64 + 1 ≤ (irad a ar b : ℝ) := by
  unfold irad
  show ((((mag a + mag b * ar + ar + 18446744073709551615) >>> 64) + 1 : ℕ) : ℝ) ≥ _
  rw [Nat.shiftRight_eq_div_pow]
  have h := ceil_nat (mag a + mag b * ar + ar)
  have hR : ((mag a + mag b * ar + ar : ℕ) : ℝ) ≤
      (((mag a + mag b * ar + ar + 18446744073709551615) / 18446744073709551616 : ℕ) : ℝ) * 18446744073709551616 := by
    exact_mod_cast h
  push_cast at hR ⊢
  rw [ge_iff_le, add_le_add_iff_right, div_le_iff₀ (by positivity)]
  norm_num; linarith

/-- 区间乘积：`X ± Xr`、`Y ± 1`（单位 `2^-64`）之积由 `irad` 控制。 -/
lemma iprod {X Y Xr : ℕ} {x y : ℝ} (hX : |toR X - x| ≤ (Xr : ℝ) / 2 ^ 64)
    (hY : |toR Y - y| ≤ 1 / 2 ^ 64) (hxb : |toR X| ≤ 2) (hyb : |toR Y| ≤ 2) :
    |toR (omul X Y) - x * y| ≤ (irad X Xr Y : ℝ) / 2 ^ 64 := by
  have hp : |toR X * toR Y| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg (toR X), abs_nonneg (toR Y)]
  obtain ⟨l1, l2⟩ := toR_omul (X := X) (Y := Y) (by linarith [(abs_le.mp hp).1])
  have hr : |toR (omul X Y) - toR X * toR Y| ≤ 1 / 2 ^ 64 := by rw [abs_le]; constructor <;> linarith
  have hy : |y| ≤ |toR Y| + 1 / 2 ^ 64 := by
    have := abs_sub_abs_le_abs_sub y (toR Y); rw [abs_sub_comm] at this; linarith
  have key : |toR X * toR Y - x * y| ≤ |toR X| * (1 / 2 ^ 64) + |y| * ((Xr : ℝ) / 2 ^ 64) := by
    have e : toR X * toR Y - x * y = toR X * (toR Y - y) + y * (toR X - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have hirad := irad_real X Xr Y
  rw [mag_real, mag_real] at hirad
  have hXr : (0 : ℝ) ≤ Xr := by positivity
  have : |y| * ((Xr : ℝ) / 2 ^ 64) ≤ (|toR Y| + 1 / 2 ^ 64) * ((Xr : ℝ) / 2 ^ 64) :=
    mul_le_mul_of_nonneg_right hy (by positivity)
  have tot : |toR (omul X Y) - x * y| ≤
      1 / 2 ^ 64 + |toR X| * (1 / 2 ^ 64) + (|toR Y| + 1 / 2 ^ 64) * ((Xr : ℝ) / 2 ^ 64) := by
    have e : toR (omul X Y) - x * y = (toR (omul X Y) - toR X * toR Y) + (toR X * toR Y - x * y) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  refine tot.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have e2 : (1 / 2 ^ 64 + |toR X| * (1 / 2 ^ 64) + (|toR Y| + 1 / 2 ^ 64) * ((Xr : ℝ) / 2 ^ 64)) * 2 ^ 64 =
      (|toR X| * 2 ^ 64 + |toR Y| * 2 ^ 64 * Xr + Xr) / 2 ^ 64 + 1 := by field_simp; ring
  rw [e2]; exact hirad

/-! ## 二分 -/

lemma get_split (s : St) (j : ℕ) (hj : j < 7) (up : Bool) (i : Fin 7) :
    (s.split j up).get i = if (i : ℕ) = j then (s.get j).split j up else s.get i := by
  by_cases hi : (i : ℕ) = j
  · simp only [hi, ↓reduceIte]; exact get_split_self0 s up j hj
  · simp only [hi, ↓reduceIte]; exact get_split_ne0 s up j i hj i.isLt hi

lemma split_c (o : Co) (j : ℕ) (up : Bool) :
    (o.split j up).c = if up then o.c + rad j (Nat.add o.k 1) else o.c - rad j (Nat.add o.k 1) := by
  cases up
  · exact split_c_false o j
  · exact split_c_true o j

/-- 中心余弦、正弦的区间更新。 -/
lemma trig_step {cm cr sm sr ch sh : ℕ} {c hR : ℝ} (up : Bool)
    (h1 : |toR cm - cos c| ≤ (cr : ℝ) / 2 ^ 64) (h2 : |toR sm - sin c| ≤ (sr : ℝ) / 2 ^ 64)
    (h3 : |toR ch - cos hR| ≤ 1 / 2 ^ 64) (h4 : |toR sh - sin hR| ≤ 1 / 2 ^ 64)
    (hcr : cr ≤ 1048576) (hsr : sr ≤ 1048576) :
    |toR (if up then osub (omul cm ch) (omul sm sh) else oadd (omul cm ch) (omul sm sh)) -
        cos (if up then c + hR else c - hR)| ≤ ((irad cm cr ch + irad sm sr sh : ℕ) : ℝ) / 2 ^ 64 ∧
    |toR (if up then oadd (omul sm ch) (omul cm sh) else osub (omul sm ch) (omul cm sh)) -
        sin (if up then c + hR else c - hR)| ≤ ((irad sm sr ch + irad cm cr sh : ℕ) : ℝ) / 2 ^ 64 := by
  have b1 : ((cr : ℝ)) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (cr : ℝ) ≤ 1048576 := by exact_mod_cast hcr
    linarith
  have b2 : ((sr : ℝ)) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (sr : ℝ) ≤ 1048576 := by exact_mod_cast hsr
    linarith
  have m1 : |toR cm| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (toR cm) (cos c); have := abs_cos_le_one c; linarith
  have m2 : |toR sm| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (toR sm) (sin c); have := abs_sin_le_one c; linarith
  have u : (1 : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_one (by positivity)]; norm_num
  have m3 : |toR ch| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (toR ch) (cos hR); have := abs_cos_le_one hR; linarith
  have m4 : |toR sh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (toR sh) (sin hR); have := abs_sin_le_one hR; linarith
  have p1 := iprod h1 h3 m1 m3
  have p2 := iprod h2 h4 m2 m4
  have p3 := iprod h2 h3 m2 m3
  have p4 := iprod h1 h4 m1 m4
  have r : ∀ X Y : ℕ, |toR X| ≤ 2 → |toR Y| ≤ 2 → |toR (omul X Y)| ≤ 5 := by
    intro X Y hX hY
    have hp : |toR X * toR Y| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg (toR X), abs_nonneg (toR Y)]
    obtain ⟨l1, l2⟩ := toR_omul (X := X) (Y := Y) (by linarith [(abs_le.mp hp).1])
    rw [abs_le] at hp ⊢; constructor <;> norm_num at l1 <;> linarith
  have q1 := abs_le.mp (r cm ch m1 m3); have q2 := abs_le.mp (r sm sh m2 m4)
  have q3 := abs_le.mp (r sm ch m2 m3); have q4 := abs_le.mp (r cm sh m1 m4)
  push_cast
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [toR_oadd (by linarith), toR_osub (by linarith), cos_sub, sin_sub]
    constructor
    · have e : toR (omul cm ch) + toR (omul sm sh) - (cos c * cos hR + sin c * sin hR) =
          (toR (omul cm ch) - cos c * cos hR) + (toR (omul sm sh) - sin c * sin hR) := by ring
      rw [e, add_div]; exact (abs_add_le _ _).trans (add_le_add p1 p2)
    · have e : toR (omul sm ch) - toR (omul cm sh) - (sin c * cos hR - cos c * sin hR) =
          (toR (omul sm ch) - sin c * cos hR) - (toR (omul cm sh) - cos c * sin hR) := by ring
      rw [e, add_div]; exact (abs_sub _ _).trans (add_le_add p3 p4)
  · simp only [↓reduceIte]
    rw [toR_osub (by linarith), toR_oadd (by linarith), cos_add, sin_add]
    constructor
    · have e : toR (omul cm ch) - toR (omul sm sh) - (cos c * cos hR - sin c * sin hR) =
          (toR (omul cm ch) - cos c * cos hR) - (toR (omul sm sh) - sin c * sin hR) := by ring
      rw [e, add_div]; exact (abs_sub _ _).trans (add_le_add p1 p2)
    · have e : toR (omul sm ch) + toR (omul cm sh) - (sin c * cos hR + cos c * sin hR) =
          (toR (omul sm ch) - sin c * cos hR) + (toR (omul cm sh) - cos c * sin hR) := by ring
      rw [e, add_div]; exact (abs_add_le _ _).trans (add_le_add p3 p4)

lemma toR_add_nat (X h : ℕ) : toR (X + h) = toR X + (h : ℝ) / 2 ^ 64 := by
  unfold toR; push_cast; ring

lemma toR_sub_nat {X h : ℕ} (hh : h ≤ X) : toR (X - h) = toR X - (h : ℝ) / 2 ^ 64 := by
  unfold toR; rw [Nat.cast_sub hh]; ring

/-- 子盒的中心。 -/
lemma ctr_split_a (s : St) {j : ℕ} (hj : j < 7) (up : Bool) (hc : rad j (Nat.add (s.get j).k 1) ≤ (s.get j).c)
    (i : Fin 7) :
    (ctrOf (s.split j up)).a i = if (i : ℕ) = j then
      (if up then (ctrOf s).a i + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64
       else (ctrOf s).a i - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) else (ctrOf s).a i := by
  simp only [ctrOf]
  rw [get_split s j hj up i]
  by_cases hi : (i : ℕ) = j
  · simp only [hi, ↓reduceIte]
    rw [split_c]
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [toR_sub_nat hc]
    · simp only [↓reduceIte]; rw [toR_add_nat]
  · simp only [hi, ↓reduceIte]

lemma ctr_split_r (s : St) {j : ℕ} (hj : j < 7) (up : Bool) (i : Fin 7) :
    (ctrOf (s.split j up)).r i = if (i : ℕ) = j then (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64
      else (ctrOf s).r i := by
  simp only [ctrOf]
  rw [get_split s j hj up i]
  by_cases hi : (i : ℕ) = j
  · simp only [hi, ↓reduceIte, split_k0]
  · simp only [hi, ↓reduceIte]

/-- 二分保持有效性。 -/
theorem valid_split {s : St} (hv : Valid s) {j : ℕ} (hj : j < 7) (hk : (s.get j).k < 15)
    (hcr : (s.get j).cr ≤ 1048576) (hsr : (s.get j).sr ≤ 1048576)
    (hc : rad j (Nat.add (s.get j).k 1) ≤ (s.get j).c) (up : Bool) : Valid (s.split j up) := by
  constructor
  · intro i
    rw [get_split s j hj up i]
    by_cases hi : (i : ℕ) = j
    · simp only [hi, ↓reduceIte, split_k0]; simp only [Nat.add_eq]; omega
    · simp only [hi, ↓reduceIte]; exact hv.lev i
  · intro i
    rw [ctr_split_a s hj up hc i, ctr_split_r s hj up i]
    by_cases hi : (i : ℕ) = j
    · have hij : i = ⟨j, hj⟩ := Fin.ext hi
      subst hij
      simp only [↓reduceIte]
      have hn := hv.nest ⟨j, hj⟩
      have hr : (ctrOf s).r ⟨j, hj⟩ = 2 * ((rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) := by
        simp only [ctrOf]; rw [rad_half j _ (by have := hk; omega)]; simp only [Nat.add_eq]; ring
      rw [hr] at hn
      cases up
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := abs_sub_le ((ctrOf s).a ⟨j, hj⟩ - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64)
          ((ctrOf s).a ⟨j, hj⟩) ((C0r j : ℝ) / 4096)
        have h2 : |(ctrOf s).a ⟨j, hj⟩ - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 - (ctrOf s).a ⟨j, hj⟩| =
            (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 := by
          rw [show (ctrOf s).a ⟨j, hj⟩ - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 - (ctrOf s).a ⟨j, hj⟩ =
            -((rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) by ring, abs_neg, abs_of_nonneg (by positivity)]
        linarith
      · simp only [↓reduceIte]
        have := abs_sub_le ((ctrOf s).a ⟨j, hj⟩ + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64)
          ((ctrOf s).a ⟨j, hj⟩) ((C0r j : ℝ) / 4096)
        have h2 : |(ctrOf s).a ⟨j, hj⟩ + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 - (ctrOf s).a ⟨j, hj⟩| =
            (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 := by
          rw [show (ctrOf s).a ⟨j, hj⟩ + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 - (ctrOf s).a ⟨j, hj⟩ =
            (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 by ring, abs_of_nonneg (by positivity)]
        linarith
    · simp only [hi, ↓reduceIte]; exact hv.nest i
  all_goals
    intro i
    rw [ctr_split_a s hj up hc i]
    by_cases hi : (i : ℕ) = j
    · have hij : i = ⟨j, hj⟩ := Fin.ext hi
      subst hij
      simp only [↓reduceIte]
      rw [get_split s j hj up ⟨j, hj⟩]
      simp only [↓reduceIte]
      have t := radTab j (Nat.add (s.get j).k 1) hj (by simp only [Nat.add_eq]; omega)
      have st := trig_step (c := (ctrOf s).a ⟨j, hj⟩) (hR := (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) up
        (hv.tc ⟨j, hj⟩) (hv.ts ⟨j, hj⟩) t.1 t.2 hcr hsr
      have hif : (if up = true then (ctrOf s).a ⟨j, hj⟩ + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64
          else (ctrOf s).a ⟨j, hj⟩ - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) =
          (if up then (ctrOf s).a ⟨j, hj⟩ + (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64
          else (ctrOf s).a ⟨j, hj⟩ - (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64) := rfl
      cases up
      · first
        | (rw [split_cm_false, split_cr]; simpa [Nat.add_eq] using st.1)
        | (rw [split_sm_false, split_sr]; simpa [Nat.add_eq] using st.2)
      · first
        | (rw [split_cm_true, split_cr]; simpa [Nat.add_eq] using st.1)
        | (rw [split_sm_true, split_sr]; simpa [Nat.add_eq] using st.2)
    · simp only [hi, ↓reduceIte]
      rw [get_split s j hj up i]
      simp only [hi, ↓reduceIte]
      first | exact hv.tc i | exact hv.ts i

/-- 两个子盒覆盖父盒。 -/
theorem box_split {s : St} {j : ℕ} (hj : j < 7) (hk : (s.get j).k < 15)
    (hc : rad j (Nat.add (s.get j).k 1) ≤ (s.get j).c) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) :
    InBox (ctrOf (s.split j false)) ω ∨ InBox (ctrOf (s.split j true)) ω := by
  set h : ℝ := (rad j (Nat.add (s.get j).k 1) : ℝ) / 2 ^ 64 with hh
  have hr : (ctrOf s).r ⟨j, hj⟩ = 2 * h := by
    simp only [ctrOf, h]; rw [rad_half j _ (by have := hk; omega)]; simp only [Nat.add_eq]; ring
  have key := hb ⟨j, hj⟩
  rw [hr] at key
  rcases le_total (ω ⟨j, hj⟩) ((ctrOf s).a ⟨j, hj⟩) with hle | hle
  · left
    intro i
    rw [ctr_split_a s hj false hc i, ctr_split_r s hj false i]
    by_cases hi : (i : ℕ) = j
    · have hij : i = ⟨j, hj⟩ := Fin.ext hi
      subst hij
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [abs_le] at key ⊢; constructor <;> linarith [hh]
    · simp only [hi, ↓reduceIte]; exact hb i
  · right
    intro i
    rw [ctr_split_a s hj true hc i, ctr_split_r s hj true i]
    by_cases hi : (i : ℕ) = j
    · have hij : i = ⟨j, hj⟩ := Fin.ext hi
      subst hij
      simp only [↓reduceIte]
      rw [abs_le] at key ⊢; constructor <;> linarith [hh]
    · simp only [hi, ↓reduceIte]; exact hb i

/-! ## 根盒 -/

lemma root_get_c (j : Fin 7) : toR (root.get j).c = (C0r j : ℝ) / 4096 := by
  fin_cases j <;> simp [St.get, root, C0r] <;> norm_num [toR, B_eq]

lemma root_get_k (j : Fin 7) : (root.get j).k = 0 := by fin_cases j <;> rfl

/-- 根盒中心的三角表值通过核对。 -/
theorem rootTab_ok : (List.range 7).all (fun j => trigOK (C0r j) 4096 (root.get j).cm (root.get j).sm) = true := by
  decide +kernel

lemma root_get_cr (j : Fin 7) : (root.get j).cr = 1 ∧ (root.get j).sr = 1 := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

theorem root_valid : Valid root := by
  have hc : ∀ j : Fin 7, (ctrOf root).a j = (C0r j : ℝ) / 4096 := fun j => root_get_c j
  have hr : ∀ j : Fin 7, (ctrOf root).r j = (Rr j : ℝ) / 4096 := by
    intro j; simp only [ctrOf]; rw [root_get_k, rad_real j 0 (by norm_num)]; norm_num
  have ht : ∀ j : Fin 7, |toR (root.get j).cm - cos ((C0r j : ℝ) / 4096)| ≤ 1 / 2 ^ 64 ∧
      |toR (root.get j).sm - sin ((C0r j : ℝ) / 4096)| ≤ 1 / 2 ^ 64 := by
    intro j
    have h1 := List.all_eq_true.mp rootTab_ok j (List.mem_range.mpr j.isLt)
    have := trigOK_sound (by norm_num) h1
    push_cast at this; exact this
  refine ⟨fun j => by rw [root_get_k]; norm_num, fun j => by rw [hc, hr]; simp, fun j => ?_, fun j => ?_⟩
  · rw [hc, (root_get_cr j).1]; push_cast; exact (ht j).1
  · rw [hc, (root_get_cr j).2]; push_cast; exact (ht j).2

end Sphere.Work.M723
