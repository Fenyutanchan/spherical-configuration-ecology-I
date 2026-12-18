import SphereWork.M723.Corner

/-!
# M723：第 3 类叶（驻点区域）

`k3ok` 的整数条件在比例 `W = 2^64` 下是齐次的。先在实数上证明大区域（`large_real`）和小、中区域
（`sm_real`）的判据，再把 `k3ok` 的各项转成实数。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G

lemma one_sub_cos_le (t : ℝ) : 1 - cos t ≤ t ^ 2 / 2 := by
  have := one_sub_sq_div_two_le_cos (x := t); linarith

lemma sin_le_of {t T : ℝ} {W : ℝ} (hW : 0 < W) (h : |t| * W ≤ T) {c : ℝ} (hc : T ≤ c * W) :
    |sin t| ≤ c := by
  have h1 := abs_sin_le_abs (x := t)
  have : |t| ≤ c := by
    have := h.trans hc
    exact le_of_mul_le_mul_right (by linarith) hW
  linarith

lemma sq_lo {a b A0 B0 W m c : ℝ} (hW : 0 < W) (pA : 0 < A0) (pB : 0 < B0) (hA : A0 ≤ a * W)
    (hB : B0 ≤ b * W) (hm : m ≤ A0 * A0 + B0 * B0) (hc : c * (W * W) ≤ m) : c ≤ a ^ 2 + b ^ 2 := by
  have qa := mul_le_mul hA hA pA.le (by linarith)
  have qb := mul_le_mul hB hB pB.le (by linarith)
  have : c * (W * W) ≤ (a ^ 2 + b ^ 2) * (W * W) := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

lemma sq_hi {a b A1 B1 W m c : ℝ} (hW : 0 < W) (pa : 0 ≤ a * W) (pb : 0 ≤ b * W) (hA : a * W ≤ A1)
    (hB : b * W ≤ B1) (hm : A1 * A1 + B1 * B1 ≤ m) (hc : m ≤ c * (W * W)) : a ^ 2 + b ^ 2 ≤ c := by
  have qa := mul_le_mul hA hA pa (by linarith)
  have qb := mul_le_mul hB hB pb (by linarith)
  have : (a ^ 2 + b ^ 2) * (W * W) ≤ c * (W * W) := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- 大区域。 -/
lemma large_real {a b u v x y z A0 A1 B0 B1 U0 U1 V0 V1 X1 D1 Y1 F1 Z1 W : ℝ} (hW : 0 < W)
    (hA : A0 ≤ a * W ∧ a * W ≤ A1) (hB : B0 ≤ b * W ∧ b * W ≤ B1)
    (hU : U0 ≤ u * W ∧ u * W ≤ U1) (hV : V0 ≤ v * W ∧ v * W ≤ V1)
    (pA : 0 < A0) (pB : 0 < B0) (pU : 0 < U0) (pV : 0 < V0)
    (hx : |x| * W ≤ X1) (hd : |y - x| * W ≤ D1) (hy : |y| * W ≤ Y1) (hf : |z - y| * W ≤ F1)
    (hz : |z| * W ≤ Z1) (ha1 : a < 1) (hu1 : u < 1) (hv1 : v < 1)
    (c1 : 746 * W ≤ 1000 * min A0 V0) (c2 : 1000 * max A1 V1 ≤ 817 * W)
    (c3 : 312 * W ≤ 1000 * min B0 U0) (c4 : 1000 * max B1 U1 ≤ 425 * W)
    (c5 : 70 * (W * W) ≤ 100 * min (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0))
    (c6 : 100 * max (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1) ≤ 79 * (W * W))
    (c7 : 1000 * max (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|) ≤ 35 * W)
    (c8 : 1000 * max |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)| ≤ 45 * W)
    (c9 : 1000 * X1 ≤ 35 * W) (c10 : 1000 * D1 ≤ 25 * W) (c11 : 1000 * Y1 ≤ 55 * W)
    (c12 : 1000 * F1 ≤ 110 * W) (c13 : 1000 * Z1 ≤ 130 * W) :
    fourCriticalRegion a b u v x y z := by
  have m1 := min_le_left A0 V0; have m2 := min_le_right A0 V0
  have m3 := le_max_left A1 V1; have m4 := le_max_right A1 V1
  have m5 := min_le_left B0 U0; have m6 := min_le_right B0 U0
  have m7 := le_max_left B1 U1; have m8 := le_max_right B1 U1
  have m9 := min_le_left (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0)
  have m10 := min_le_right (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0)
  have m11 := le_max_left (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1)
  have m12 := le_max_right (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1)
  have r1 := le_max_left (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|)
  have r2 := le_max_right (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|)
  have r3 := le_max_left |A1 - V0| |A0 - V1|; have r4 := le_max_right |A1 - V0| |A0 - V1|
  have r5 := le_max_left |B1 - U0| |B0 - U1|; have r6 := le_max_right |B1 - U0| |B0 - U1|
  have r7 := le_max_left |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)|
  have r8 := le_max_right |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)|
  have s1 := le_abs_self (A1 - V0); have s2 := neg_abs_le (A0 - V1)
  have s3 := le_abs_self (B1 - U0); have s4 := neg_abs_le (B0 - U1)
  have s5 := le_abs_self (A1 + U1 - (B0 + V0)); have s6 := le_abs_self (V1 + B1 - (U0 + A0))
  have pa : 0 ≤ a * W := by linarith
  have pb : 0 ≤ b * W := by linarith
  have pu : 0 ≤ u * W := by linarith
  have pv : 0 ≤ v * W := by linarith
  have hW2 : 0 < W * W := by positivity
  have hpi := Real.pi_gt_three
  have ax : |x| ≤ 0.035 := le_of_mul_le_mul_right (by linarith) hW
  have ay : |y| ≤ 0.055 := le_of_mul_le_mul_right (by linarith) hW
  have az : |z| ≤ 0.130 := le_of_mul_le_mul_right (by linarith) hW
  have adx : |y - x| ≤ 0.025 := le_of_mul_le_mul_right (by linarith) hW
  have afy : |z - y| ≤ 0.110 := le_of_mul_le_mul_right (by linarith) hW
  have bx : |sin x| ≤ 0.035 := (abs_sin_le_abs).trans ax
  have by' : |sin y| ≤ 0.055 := (abs_sin_le_abs).trans ay
  have bz : |sin z| ≤ 0.130 := (abs_sin_le_abs).trans az
  have bd : |sin (x - y)| ≤ 0.025 := (abs_sin_le_abs).trans (by rw [abs_sub_comm]; exact adx)
  have bf : |sin (y - z)| ≤ 0.110 := (abs_sin_le_abs).trans (by rw [abs_sub_comm]; exact afy)
  have la0 : 0.746 ≤ a := le_of_mul_le_mul_right (by linarith) hW
  have la1 : a ≤ 0.817 := le_of_mul_le_mul_right (by linarith) hW
  have lv0 : 0.746 ≤ v := le_of_mul_le_mul_right (by linarith) hW
  have lv1 : v ≤ 0.817 := le_of_mul_le_mul_right (by linarith) hW
  have lb0 : 0.312 ≤ b := le_of_mul_le_mul_right (by linarith) hW
  have lb1 : b ≤ 0.425 := le_of_mul_le_mul_right (by linarith) hW
  have lu0 : 0.312 ≤ u := le_of_mul_le_mul_right (by linarith) hW
  have lu1 : u ≤ 0.425 := le_of_mul_le_mul_right (by linarith) hW
  have sq1 : 0.70 ≤ a ^ 2 + b ^ 2 := sq_lo hW pA pB hA.1 hB.1 m9 (by linarith)
  have sq2 : a ^ 2 + b ^ 2 ≤ 0.79 := sq_hi hW pa pb hA.2 hB.2 m11 (by linarith)
  have sq3 : 0.70 ≤ u ^ 2 + v ^ 2 := sq_lo hW pU pV hU.1 hV.1 m10 (by linarith)
  have sq4 : u ^ 2 + v ^ 2 ≤ 0.79 := sq_hi hW pu pv hU.2 hV.2 m12 (by linarith)
  have k1 : u - b ≤ 0.035 := le_of_mul_le_mul_right (by linarith) hW
  have k2 : b - u ≤ 0.035 := le_of_mul_le_mul_right (by linarith) hW
  have k3 : v - a ≤ 0.035 := le_of_mul_le_mul_right (by linarith) hW
  have k4 : a - v ≤ 0.035 := le_of_mul_le_mul_right (by linarith) hW
  have k5 : a - v + u - b ≤ 0.045 := le_of_mul_le_mul_right (by linarith) hW
  have k6 : -(a - v + u - b) ≤ 0.045 := le_of_mul_le_mul_right (by linarith) hW
  refine ⟨by linarith, by linarith, ha1, by linarith, hu1, by linarith, hv1, by linarith, by linarith,
    by linarith, Or.inr (Or.inr ?_)⟩
  refine ⟨⟨la0, la1⟩, ⟨lv0, lv1⟩, ⟨lb0, lb1⟩, ⟨lu0, lu1⟩, ⟨sq1, sq2⟩, ⟨sq3, sq4⟩, ?_, ?_, ?_,
    bx, by', bz, bd, bf⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

lemma scale_bd {t M W R c k : ℝ} (hW : 0 < W) (hk : 0 ≤ k) (h : t * W ≤ M) (hM : k * M * W ≤ R)
    (hR : R ≤ c * (W * W)) : k * t ≤ c := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hW.le) hk
  have : k * t * (W * W) ≤ c * (W * W) := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

lemma sq_mono {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : p * p ≤ q * q := mul_le_mul h h hp (hp.trans h)

lemma sqW {t T W : ℝ} (hW : 0 < W) (h : |t| * W ≤ T) : t ^ 2 * (W * W) ≤ T * T := by
  have h0 : 0 ≤ |t| * W := by positivity
  have := sq_mono h0 h
  have e : t ^ 2 * (W * W) = (|t| * W) * (|t| * W) := by rw [← sq_abs t]; ring
  rw [e]; exact this

/-- `|H|` 的界。 -/
lemma H_bd {a b u v x y z W HL X1 Y1 Z1 : ℝ} (hW : 0 < W)
    (hb : 0 ≤ b ∧ b ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (h1 : (a - v + u - b) * W ≤ HL) (h2 : -(a - v + u - b) * W ≤ HL)
    (hx : |x| * W ≤ X1) (hy : |y| * W ≤ Y1) (hz : |z| * W ≤ Z1) :
    |u * cos x - v * cos y + a - b * cos z| * (W * W) ≤ HL * W + (X1 * X1 + Y1 * Y1 + Z1 * Z1) / 2 := by
  have cx := one_sub_cos_le x; have cy := one_sub_cos_le y; have cz := one_sub_cos_le z
  have kx := cos_le_one x; have ky := cos_le_one y; have kz := cos_le_one z
  have qx := sqW hW hx; have qy := sqW hW hy; have qz := sqW hW hz
  have hWW : 0 < W * W := by positivity
  have ex : u * (1 - cos x) ≤ x ^ 2 / 2 := by nlinarith
  have ey : v * (1 - cos y) ≤ y ^ 2 / 2 := by nlinarith
  have ez : b * (1 - cos z) ≤ z ^ 2 / 2 := by nlinarith
  have fx : 0 ≤ u * (1 - cos x) := mul_nonneg hu.1 (by linarith)
  have fy : 0 ≤ v * (1 - cos y) := mul_nonneg hv.1 (by linarith)
  have fz : 0 ≤ b * (1 - cos z) := mul_nonneg hb.1 (by linarith)
  have e : u * cos x - v * cos y + a - b * cos z =
      (a - v + u - b) - u * (1 - cos x) + v * (1 - cos y) + b * (1 - cos z) := by ring
  have g1 : |a - v + u - b| * W ≤ HL := by
    rcases abs_cases (a - v + u - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have k : |u * cos x - v * cos y + a - b * cos z| ≤
      |a - v + u - b| + (x ^ 2 / 2 + y ^ 2 / 2 + z ^ 2 / 2) := by
    rw [e, abs_le]; constructor
    · have := neg_abs_le (a - v + u - b); linarith
    · have := le_abs_self (a - v + u - b); linarith
  have k2 := mul_le_mul_of_nonneg_right k hWW.le
  have g2 : |a - v + u - b| * (W * W) ≤ HL * W := by
    have := mul_le_mul_of_nonneg_right g1 hW.le; linarith [this]
  nlinarith

lemma sm_sq {a b A0 B0 A1 B1 W δ L0 L1 RR RH : ℝ} (hW : 0 < W) (pA : 0 < A0) (pB : 0 < B0)
    (hA0 : A0 ≤ a * W) (hB0 : B0 ≤ b * W) (hA1 : a * W ≤ A1) (hB1 : b * W ≤ B1)
    (pa : 0 ≤ a * W) (pb : 0 ≤ b * W) (hL0 : L0 ≤ A0 * A0 + B0 * B0) (hL1 : A1 * A1 + B1 * B1 ≤ L1)
    (c3 : 8 * (W * W) + 3 * (RH * RH) ≤ 12 * L0) (c4 : 12 * L1 ≤ 8 * (W * W) + 9 * (RR * RR))
    (hR2 : RR * RR ≤ δ ^ 2 * (W * W)) (hH2 : δ ^ 2 * (W * W) ≤ RH * RH) :
    2 / 3 + δ ^ 2 / 4 ≤ a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 ≤ 2 / 3 + 3 * δ ^ 2 / 4 :=
  ⟨sq_lo hW pA pB hA0 hB0 hL0 (by linarith), sq_hi hW pa pb hA1 hB1 hL1 (by linarith)⟩

/-- 小、中区域。 -/
lemma sm_real {a b u v x y z A0 A1 B0 B1 U0 U1 V0 V1 X1 D1 Y1 F1 Z1 W : ℝ} (hW : 0 < W)
    (hA : A0 ≤ a * W ∧ a * W ≤ A1) (hB : B0 ≤ b * W ∧ b * W ≤ B1)
    (hU : U0 ≤ u * W ∧ u * W ≤ U1) (hV : V0 ≤ v * W ∧ v * W ≤ V1)
    (pA : 0 < A0) (pB : 0 < B0) (pU : 0 < U0) (pV : 0 < V0)
    (hx : |x| * W ≤ X1) (hd : |y - x| * W ≤ D1) (hy : |y| * W ≤ Y1) (hf : |z - y| * W ≤ F1)
    (hz : |z| * W ≤ Z1) (ha1 : a < 1) (hu1 : u < 1) (hv1 : v < 1)
    (c1 : B1 < A0) (c2 : 10 * (A1 - B0) ≤ 4 * W)
    (c3 : 8 * (W * W) + 3 * ((A1 - B0) * (A1 - B0)) ≤ 12 * min (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0))
    (c4 : 12 * max (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1) ≤ 8 * (W * W) + 9 * ((A0 - B1) * (A0 - B1)))
    (c5 : 5 * max (max (max (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|)) X1) D1 * W ≤
      (A0 - B1) * (A0 - B1))
    (c6 : 4 * max |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)| * W + 2 * (X1 * X1 + Y1 * Y1 + Z1 * Z1) ≤
      (A0 - B1) * (A0 - B1))
    (c7 : 4 * Y1 * W ≤ (A0 - B1) * (A0 - B1))
    (c8 : 100 * max Z1 F1 * W ≤ 44 * ((A0 - B1) * (A0 - B1))) :
    fourCriticalRegion a b u v x y z := by
  set δ := a - b with hδ
  set RA := max (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|) with hRA
  set M := max (max RA X1) D1 with hM
  set HL := max |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)| with hHL
  have hWW : 0 < W * W := by positivity
  have hRR : 0 < A0 - B1 := by linarith only [c1]
  have hRRd : A0 - B1 ≤ δ * W := by rw [hδ, sub_mul]; linarith only [hA.1, hB.2]
  have hRHd : δ * W ≤ A1 - B0 := by rw [hδ, sub_mul]; linarith only [hA.2, hB.1]
  have hδ0 : 0 < δ := (mul_pos_iff_of_pos_right hW).mp (by linarith only [hRR, hRRd])
  have hR2 : (A0 - B1) * (A0 - B1) ≤ δ ^ 2 * (W * W) :=
    (sq_mono hRR.le hRRd).trans (le_of_eq (by ring))
  have hH2 : δ ^ 2 * (W * W) ≤ (A1 - B0) * (A1 - B0) :=
    (le_of_eq (by ring)).trans (sq_mono (by positivity) hRHd)
  have hδ4 : δ ≤ 0.4 := le_of_mul_le_mul_right (by linarith only [hRHd, c2]) hW
  have hδ2 : δ ^ 2 ≤ 0.16 := by
    have := mul_le_mul hδ4 hδ4 hδ0.le (by norm_num); nlinarith only [this]
  have hδs := sq_nonneg δ
  have pa : 0 ≤ a * W := by linarith only [pA, hA.1]
  have pb : 0 ≤ b * W := by linarith only [pB, hB.1]
  have pu : 0 ≤ u * W := by linarith only [pU, hU.1]
  have pv : 0 ≤ v * W := by linarith only [pV, hV.1]
  obtain ⟨sq1, sq2⟩ := sm_sq hW pA pB hA.1 hB.1 hA.2 hB.2 pa pb
    (min_le_left (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0))
    (le_max_left (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1)) c3 c4 hR2 hH2
  obtain ⟨sq3, sq4⟩ := sm_sq hW pU pV hU.1 hV.1 hU.2 hV.2 pu pv
    (min_le_right (A0 * A0 + B0 * B0) (U0 * U0 + V0 * V0))
    (le_max_right (A1 * A1 + B1 * B1) (U1 * U1 + V1 * V1)) c3 c4 hR2 hH2
  have r1 := le_max_left (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|)
  have r2 := le_max_right (max |A1 - V0| |A0 - V1|) (max |B1 - U0| |B0 - U1|)
  have r3 := le_max_left |A1 - V0| |A0 - V1|; have r4 := le_max_right |A1 - V0| |A0 - V1|
  have r5 := le_max_left |B1 - U0| |B0 - U1|; have r6 := le_max_right |B1 - U0| |B0 - U1|
  have r7 := le_max_left |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)|
  have r8 := le_max_right |A1 + U1 - (B0 + V0)| |V1 + B1 - (U0 + A0)|
  have r9 := le_max_left (max RA X1) D1; have r10 := le_max_right (max RA X1) D1
  have r11 := le_max_left RA X1; have r12 := le_max_right RA X1
  have r13 := le_max_left Z1 F1; have r14 := le_max_right Z1 F1
  have s1 := le_abs_self (A1 - V0); have s2 := neg_abs_le (A0 - V1)
  have s3 := le_abs_self (B1 - U0); have s4 := neg_abs_le (B0 - U1)
  have s5 := le_abs_self (A1 + U1 - (B0 + V0)); have s6 := le_abs_self (V1 + B1 - (U0 + A0))
  have hc5 : 5 * M * W ≤ (A0 - B1) * (A0 - B1) := c5
  have k1 : 5 * (u - b) ≤ δ ^ 2 := scale_bd hW (by norm_num)
    (by rw [sub_mul]; linarith only [hU.2, hB.1, s4, r6, r2, r11, r9]) hc5 hR2
  have k2 : 5 * (b - u) ≤ δ ^ 2 := scale_bd hW (by norm_num)
    (by rw [sub_mul]; linarith only [hB.2, hU.1, s3, r5, r2, r11, r9]) hc5 hR2
  have k3 : 5 * (v - a) ≤ δ ^ 2 := scale_bd hW (by norm_num)
    (by rw [sub_mul]; linarith only [hV.2, hA.1, s2, r4, r1, r11, r9]) hc5 hR2
  have k4 : 5 * (a - v) ≤ δ ^ 2 := scale_bd hW (by norm_num)
    (by rw [sub_mul]; linarith only [hA.2, hV.1, s1, r3, r1, r11, r9]) hc5 hR2
  have kx : 5 * |x| ≤ δ ^ 2 := scale_bd hW (by norm_num) (by linarith only [hx, r12, r9]) hc5 hR2
  have kd : 5 * |y - x| ≤ δ ^ 2 := scale_bd hW (by norm_num) (by linarith only [hd, r10]) hc5 hR2
  have ky : 4 * |y| ≤ δ ^ 2 := scale_bd hW (by norm_num) hy c7 hR2
  have kz : 100 * |z| ≤ 44 * δ ^ 2 :=
    scale_bd hW (by norm_num) (by linarith only [hz, r13]) c8 (by linarith only [hR2])
  have kf : 100 * |z - y| ≤ 44 * δ ^ 2 :=
    scale_bd hW (by norm_num) (by linarith only [hf, r14]) c8 (by linarith only [hR2])
  have hb0 : 0 < b := (mul_pos_iff_of_pos_right hW).mp (by linarith only [pB, hB.1])
  have hu0 : 0 < u := (mul_pos_iff_of_pos_right hW).mp (by linarith only [pU, hU.1])
  have hv0 : 0 < v := (mul_pos_iff_of_pos_right hW).mp (by linarith only [pV, hV.1])
  have hb1 : b ≤ 1 := by linarith only [hδ0, ha1, hδ]
  have hHb := H_bd (a := a) (b := b) (u := u) (v := v) hW ⟨hb0.le, hb1⟩ ⟨hu0.le, hu1.le⟩
    ⟨hv0.le, hv1.le⟩ (HL := HL)
    (by rw [sub_mul, add_mul, sub_mul]; linarith only [hA.2, hU.2, hB.1, hV.1, s5, r7])
    (by rw [neg_mul, sub_mul, add_mul, sub_mul]; linarith only [hA.1, hU.1, hB.2, hV.2, s6, r8]) hx hy hz
  have kH : |u * cos x - v * cos y + a - b * cos z| ≤ δ ^ 2 / 4 := by
    have : |u * cos x - v * cos y + a - b * cos z| * (W * W) ≤ δ ^ 2 / 4 * (W * W) := by
      linarith only [hHb, c6, hR2]
    exact le_of_mul_le_mul_right this hWW
  have bx : |sin x| ≤ |x| := abs_sin_le_abs
  have by' : |sin y| ≤ |y| := abs_sin_le_abs
  have bz : |sin z| ≤ |z| := abs_sin_le_abs
  have bd : |sin (x - y)| ≤ |y - x| := by rw [← abs_sub_comm]; exact abs_sin_le_abs
  have bf : |sin (y - z)| ≤ |z - y| := by rw [← abs_sub_comm]; exact abs_sin_le_abs
  have hpi := Real.pi_gt_three
  have ax := abs_nonneg x; have ay := abs_nonneg y; have az := abs_nonneg z
  refine ⟨hb0, by linarith only [hδ0, hδ], ha1, hu0, hu1, hv0, hv1, by linarith only [kx, hδ2, hpi],
    by linarith only [ky, hδ2, hpi], by linarith only [kz, hδ2, hpi], ?_⟩
  rcases lt_or_ge δ 0.10 with hs | hm
  · left
    dsimp only [fourSmall]
    rw [← hδ]
    refine ⟨hδ0, hs.le, ?_, by linarith only [sq1, sq3, hδs], ?_⟩
    · rw [abs_le]; constructor <;> linarith only [sq1, sq2, hδs]
    · intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [abs_le]; constructor <;> linarith only [k1, k2, hδs]
      · rw [abs_le]; constructor <;> linarith only [k3, k4, hδs]
      · linarith only [kH, hδs]
      · linarith only [bx, kx, hδs]
      · linarith only [by', ky, hδs]
      · linarith only [bz, kz, hδs]
  · right; left
    dsimp only [fourMiddle]
    rw [← hδ]
    refine ⟨hm, by linarith only [hδ4], ⟨by linarith only [sq1], by linarith only [sq2]⟩,
      ⟨by linarith only [sq3], by linarith only [sq4]⟩, ?_, ?_, by linarith only [bx, kx],
      by linarith only [bd, kd], by linarith only [kH], by linarith only [by', ky],
      by linarith only [bz, kz], by linarith only [bf, kf]⟩
    · rw [abs_le]; constructor <;> linarith only [k1, k2]
    · rw [abs_le]; constructor <;> linarith only [k3, k4]

end Sphere.Work.M723
