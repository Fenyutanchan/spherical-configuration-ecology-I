import SphereWork.M723.MomLin

/-! # M723：矩分量的定点仿射近似

对 M429 中的五个归一化矩分量 `z_i`，证明 `|z_i - 行值(ξ)| ≤ toR (Er_i)`：解析线性化（`MomLin`）、
归一化常数的二进近似与定点误差合在一起，全部误差由 `eps + dm` 吸收。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped BigOperators

/-- 通用合成：`z = n_T F`，`F` 与其线性化相差至多 `erS`，行的规格值等于 `n·F_lin`。 -/
lemma mom_comb {z F Flin erS sl nT n eps dm dn nmin ec eE REr : ℝ} {e0 e1 e2 e3 e4 e5 e6 e7 Er : ℕ}
    {ξ : Fin 7 → ℝ} {R0 R1 R2 R3 R4 R5 R6 R7 ej1 ej2 ej3 ej4 ej5 ej6 ej7 m0 m1 m2 m3 m4 m5 m6 m7 : ℝ}
    (hz : z = nT * F) (hlin : |F - Flin| ≤ erS + sl)
    (hspec : R0 + R1 * ξ 0 + R2 * ξ 1 + R3 * ξ 2 + R4 * ξ 3 + R5 * ξ 4 + R6 * ξ 5 + R7 * ξ 6 = n * Flin)
    (h0 : Ap ec m0 e0 R0) (h1 : Ap ej1 m1 e1 R1) (h2 : Ap ej2 m2 e2 R2)
    (h3 : Ap ej3 m3 e3 R3) (h4 : Ap ej4 m4 e4 R4) (h5 : Ap ej5 m5 e5 R5)
    (h6 : Ap ej6 m6 e6 R6) (h7 : Ap ej7 m7 e7 R7)
    (hE : |toR Er - REr| ≤ eE) (hREr : REr = erS * n + eps + dm)
    (hξ : ∀ j, 0 ≤ ξ j ∧ ξ j ≤ 1) (hn : |nT - n| ≤ dn) (hnT : 0 ≤ nT) (herS : 0 ≤ erS)
    (hnm : nmin ≤ n) (hnm0 : 0 < nmin) (hdn : 0 ≤ dn)
    (hbud : dn * erS + nT * sl + dn * ((m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7) / nmin) +
      ec + ej1 + ej2 + ej3 + ej4 + ej5 + ej6 + ej7 + eE ≤ eps + dm) :
    |z - rowVal e0 e1 e2 e3 e4 e5 e6 e7 ξ| ≤ toR Er := by
  have k : ∀ {x y e : ℝ} {t : ℝ}, |x - y| ≤ e → 0 ≤ t ∧ t ≤ 1 → |x * t - y * t| ≤ e := by
    intro x y e t hxy ht
    rw [← sub_mul, abs_mul, abs_of_nonneg ht.1]
    nlinarith [abs_nonneg (x - y)]
  have km : ∀ {y m : ℝ} {t : ℝ}, |y| ≤ m → 0 ≤ t ∧ t ≤ 1 → |y * t| ≤ m := by
    intro y m t hy ht
    rw [abs_mul, abs_of_nonneg ht.1]
    nlinarith [abs_nonneg y]
  have k1 := k h1.1 (hξ 0); have k2 := k h2.1 (hξ 1); have k3 := k h3.1 (hξ 2); have k4 := k h4.1 (hξ 3)
  have k5 := k h5.1 (hξ 4); have k6 := k h6.1 (hξ 5); have k7 := k h7.1 (hξ 6)
  have hrow : |rowVal e0 e1 e2 e3 e4 e5 e6 e7 ξ - n * Flin| ≤ ec + ej1 + ej2 + ej3 + ej4 + ej5 + ej6 + ej7 := by
    rw [← hspec]; unfold rowVal
    have a0 := h0.1
    rw [abs_le] at a0 k1 k2 k3 k4 k5 k6 k7 ⊢
    constructor <;> linarith [a0.1, a0.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2,
      k6.1, k6.2, k7.1, k7.2]
  have hnF : |n * Flin| ≤ m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 := by
    rw [← hspec]
    have q1 := km h1.2 (hξ 0); have q2 := km h2.2 (hξ 1); have q3 := km h3.2 (hξ 2)
    have q4 := km h4.2 (hξ 3); have q5 := km h5.2 (hξ 4); have q6 := km h6.2 (hξ 5); have q7 := km h7.2 (hξ 6)
    have q0 := h0.2
    rw [abs_le] at q0 q1 q2 q3 q4 q5 q6 q7 ⊢
    constructor <;> linarith [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2,
      q6.1, q6.2, q7.1, q7.2]
  have hnpos : 0 < n := lt_of_lt_of_le hnm0 hnm
  have hMF : |Flin| ≤ (m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7) / nmin := by
    rw [abs_mul, abs_of_pos hnpos] at hnF
    rw [le_div_iff₀ hnm0]
    have := mul_le_mul_of_nonneg_left hnm (abs_nonneg Flin)
    nlinarith [abs_nonneg Flin]
  have hzF : |z - n * Flin| ≤ nT * (erS + sl) + dn * ((m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7) / nmin) := by
    rw [hz]
    have e : nT * F - n * Flin = nT * (F - Flin) + (nT - n) * Flin := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hnT]; exact mul_le_mul_of_nonneg_left hlin hnT
    · rw [abs_mul]; exact mul_le_mul hn hMF (abs_nonneg _) hdn
  have hnT' : nT ≤ n + dn := by have := (abs_le.mp hn).2; linarith
  have hEr := (abs_le.mp hE).1
  have : nT * erS ≤ (n + dn) * erS := mul_le_mul_of_nonneg_right hnT' herS
  have tot := (abs_sub_le z (n * Flin) (rowVal e0 e1 e2 e3 e4 e5 e6 e7 ξ))
  rw [abs_sub_comm (n * Flin)] at tot
  linarith

lemma n24_close : |1 / Real.sqrt 24 - (((3765425866358160376 : ℕ) : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 := by
  have hs : (0 : ℝ) < Real.sqrt 24 := by positivity
  have hs2 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have lo : ((3765425866358160376 : ℝ) - 1) * Real.sqrt 24 ≤ 2 ^ 64 := by
    nlinarith [hs2, sq_nonneg (((3765425866358160376 : ℝ) - 1) * Real.sqrt 24 - 2 ^ 64)]
  have hi : 2 ^ 64 ≤ ((3765425866358160376 : ℝ) + 1) * Real.sqrt 24 := by
    nlinarith [hs2, sq_nonneg (((3765425866358160376 : ℝ) + 1) * Real.sqrt 24 - 2 ^ 64)]
  push_cast
  rw [abs_le]; constructor
  · have h1 : (((3765425866358160376 : ℝ)) - 1) / 2 ^ 64 ≤ 1 / Real.sqrt 24 := by
      rw [div_le_div_iff₀ (by positivity) hs]; linarith
    have e : (3765425866358160376 : ℝ) / 2 ^ 64 - 1 / 2 ^ 64 = ((3765425866358160376 : ℝ) - 1) / 2 ^ 64 := by ring
    linarith
  · have h1 : 1 / Real.sqrt 24 ≤ ((3765425866358160376 : ℝ) + 1) / 2 ^ 64 := by
      rw [div_le_div_iff₀ hs (by positivity)]; linarith
    have e : ((3765425866358160376 : ℝ) + 1) / 2 ^ 64 = (3765425866358160376 : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 := by ring
    linarith

lemma n48_close : |1 / Real.sqrt 48 - (((2662558164157085850 : ℕ) : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 := by
  have hs : (0 : ℝ) < Real.sqrt 48 := by positivity
  have hs2 : Real.sqrt 48 ^ 2 = 48 := Real.sq_sqrt (by norm_num)
  have lo : ((2662558164157085850 : ℝ) - 1) * Real.sqrt 48 ≤ 2 ^ 64 := by
    nlinarith [hs2, sq_nonneg (((2662558164157085850 : ℝ) - 1) * Real.sqrt 48 - 2 ^ 64)]
  have hi : 2 ^ 64 ≤ ((2662558164157085850 : ℝ) + 1) * Real.sqrt 48 := by
    nlinarith [hs2, sq_nonneg (((2662558164157085850 : ℝ) + 1) * Real.sqrt 48 - 2 ^ 64)]
  push_cast
  rw [abs_le]; constructor
  · have h1 : (((2662558164157085850 : ℝ)) - 1) / 2 ^ 64 ≤ 1 / Real.sqrt 48 := by
      rw [div_le_div_iff₀ (by positivity) hs]; linarith
    have e : (2662558164157085850 : ℝ) / 2 ^ 64 - 1 / 2 ^ 64 = ((2662558164157085850 : ℝ) - 1) / 2 ^ 64 := by ring
    linarith
  · have h1 : 1 / Real.sqrt 48 ≤ ((2662558164157085850 : ℝ) + 1) / 2 ^ 64 := by
      rw [div_le_div_iff₀ hs (by positivity)]; linarith
    have e : ((2662558164157085850 : ℝ) + 1) / 2 ^ 64 = (2662558164157085850 : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 := by ring
    linarith


/-! ## 倍角结点 -/

variable (c : Ctr)

lemma ccz_v : R.ccz c = cos (2 * (c.a 4 + c.a 5 + c.a 6)) := by
  rw [R.ccz_eq, cz_v, sz_v, two_mul, cos_add (c.a 4 + c.a 5 + c.a 6) (c.a 4 + c.a 5 + c.a 6)]
lemma ssz_v : R.ssz c = sin (2 * (c.a 4 + c.a 5 + c.a 6)) := by
  rw [R.ssz_eq, cz_v, sz_v, sin_two_mul]; push_cast; ring
lemma ccx_v : R.ccx c = cos (2 * c.a 4) := by
  rw [R.ccx_eq, two_mul, cos_add (c.a 4) (c.a 4)]; rfl
lemma ssx_v : R.ssx c = sin (2 * c.a 4) := by
  rw [R.ssx_eq, sin_two_mul]; push_cast; simp only [R.cx, R.sx]; ring
lemma ccy_v : R.ccy c = cos (2 * (c.a 4 + c.a 5)) := by
  rw [R.ccy_eq, cy_v, sy_v, two_mul, cos_add (c.a 4 + c.a 5) (c.a 4 + c.a 5)]
lemma ssy_v : R.ssy c = sin (2 * (c.a 4 + c.a 5)) := by
  rw [R.ssy_eq, cy_v, sy_v, sin_two_mul]; push_cast; ring

lemma ap_B0 {e m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m) : Ap e m B 0 := ⟨by rw [toR_B]; simpa using he, by simpa using hm⟩

lemma rZ_v : R.rZ c = c.r 4 + c.r 5 + c.r 6 := rfl
lemma rXP_v : R.rXP c = c.r 4 + c.r 2 := rfl
lemma rFQ_v : R.rFQ c = c.r 6 + c.r 3 := rfl
lemma rXDQ_v : R.rXDQ c = c.r 4 + c.r 5 + c.r 3 := rfl
lemma rDFP_v : R.rDFP c = c.r 5 + c.r 6 + c.r 2 := rfl
lemma rDPQ_v : R.rDPQ c = c.r 5 + c.r 2 + c.r 3 := rfl

omit c in
lemma radii_le {s : St} {c : Ctr} (h : InAp s c) (j : Fin 7) : 0 ≤ c.r j ∧ c.r j ≤ 4 := by
  have h1 := (h.rad j).1; have h2 := (h.rad j).2
  have e : c.r j = toR (radO j (s.get j).k) := by
    have h0 : |toR (radO j (s.get j).k) - c.r j| = 0 := le_antisymm h1 (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h0; exact h0.symm
  refine ⟨by rw [e, toR_radO]; positivity, (abs_le.mp h2).2⟩

theorem mom0_le (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) :
    |(∑ i, (angOf ω).pts i 0) / (2 * Real.sqrt 24) - rowVal (G.M0_c s) (G.M0_0 s) (G.M0_1 s) (G.M0_2 s) (G.M0_3 s) (G.M0_4 s) (G.M0_5 s) (G.M0_6 s) (xiOf c ω)| ≤ toR (G.Er0 s) := by
  have hl := H_lin hM (x0 := c.a 0) (x1 := c.a 1) (x2 := c.a 2) (x3 := c.a 3) (x4 := c.a 4)
    (x5 := c.a 5) (x6 := c.a 6) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  simp only [add_sub_cancel] at hl
  have hrad : ∀ j, 0 ≤ c.r j ∧ c.r j ≤ 4 := fun j => radii_le h j
  have r0 := hrad 0; have r1 := hrad 1; have r2 := hrad 2; have r3 := hrad 3
  have r4 := hrad 4; have r5 := hrad 5; have r6 := hrad 6
  have herB : R.er01 c ≤ 240 := (abs_le.mp (A.er01 h).2).2
  have hb2 : (c.r 0 ^ 2 + (c.r 1 + (c.r 4 + c.r 5 + c.r 6)) ^ 2 + (c.r 2 + c.r 4) ^ 2 + (c.r 3 + (c.r 4 + c.r 5)) ^ 2) / 2 ≤ R.er01 c + 0 := by
    rw [R.er01_eq]; simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast
    nlinarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2]
  have hl2 := hl.trans hb2
  have herS : 0 ≤ R.er01 c := by have := (abs_nonneg _).trans hl2; linarith
  have hsum := (coord_sums (angOf ω)).1
  rw [← pts_eq hh] at hsum
  refine mom_comb (sl := 0) (nT := 1 / Real.sqrt 24) (n := R.n24 c) (erS := R.er01 c) (dn := 1 / 2 ^ 64)
    (nmin := 1 / 8) (eps := R.eps c) (dm := R.dm c) (ec := (20440614188 / 2 ^ 80 : ℝ)) (eE := (105669 / 2 ^ 80 : ℝ))
    (R0 := R.M0_c c) (R1 := R.M0_0 c) (R2 := R.M0_1 c) (R3 := R.M0_2 c) (R4 := R.M0_3 c) (R5 := R.M0_4 c)
    (R6 := R.M0_5 c) (R7 := R.M0_6 c) (ej1 := (438445556 / 2 ^ 80 : ℝ)) (ej2 := (7014493667 / 2 ^ 80 : ℝ)) (ej3 := (876905841 / 2 ^ 80 : ℝ)) (ej4 := (2630532940 / 2 ^ 80 : ℝ))
    (ej5 := (10521747865 / 2 ^ 80 : ℝ)) (ej6 := (9644934315 / 2 ^ 80 : ℝ)) (ej7 := (7014493667 / 2 ^ 80 : ℝ))
    ?_ hl2 ?_ (A.M0_c h) (A.M0_0 h) (A.M0_1 h) (A.M0_2 h) (A.M0_3 h) (A.M0_4 h) (A.M0_5 h) (A.M0_6 h)
    (A.Er0 h).1 (R.Er0_eq c) (xi_mem hb hr) n24_close (by positivity) herS
    (by simp only [R.n24]; norm_num) (by norm_num) (by norm_num) ?_
  · rw [hsum]; simp only [angOf, Ang.z, Ang.y]; field_simp
  · simp only [R.M0_c_eq, R.M0_0_eq, R.M0_1_eq, R.M0_2_eq, R.M0_3_eq, R.M0_4_eq, R.M0_5_eq, R.M0_6_eq, R.mg0_0_eq, R.mg0_1_eq, R.mg0_2_eq, R.mg0_3_eq, R.mg0_4_eq, R.mg0_5_eq, R.mg0_6_eq, R.Hm_eq, R.Km_eq, R.bsz_eq, cz_v c, sz_v c, cy_v c, sy_v c]
    simp only [xi_delta hr 0, xi_delta hr 1, xi_delta hr 2, xi_delta hr 3, xi_delta hr 4, xi_delta hr 5, xi_delta hr 6]
    simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast; ring
  · simp only [R.eps, R.dm]; push_cast; nlinarith [herB, herS]

theorem mom1_le (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) :
    |(∑ i, (angOf ω).pts i 1) / (2 * Real.sqrt 24) - rowVal (G.M1_c s) B (G.M1_1 s) (G.M1_2 s) (G.M1_3 s) (G.M1_4 s) (G.M1_5 s) (G.M1_6 s) (xiOf c ω)| ≤ toR (G.Er1 s) := by
  have hl := K_lin hM (x1 := c.a 1) (x2 := c.a 2) (x3 := c.a 3) (x4 := c.a 4)
    (x5 := c.a 5) (x6 := c.a 6) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  simp only [add_sub_cancel] at hl
  have hrad : ∀ j, 0 ≤ c.r j ∧ c.r j ≤ 4 := fun j => radii_le h j
  have r0 := hrad 0; have r1 := hrad 1; have r2 := hrad 2; have r3 := hrad 3
  have r4 := hrad 4; have r5 := hrad 5; have r6 := hrad 6
  have herB : R.er01 c ≤ 240 := (abs_le.mp (A.er01 h).2).2
  have hb2 : ((c.r 1 + (c.r 4 + c.r 5 + c.r 6)) ^ 2 + (c.r 2 + c.r 4) ^ 2 + (c.r 3 + (c.r 4 + c.r 5)) ^ 2) / 2 ≤ R.er01 c + 0 := by
    rw [R.er01_eq]; simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast
    nlinarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2]
  have hl2 := hl.trans hb2
  have herS : 0 ≤ R.er01 c := by have := (abs_nonneg _).trans hl2; linarith
  have hsum := (coord_sums (angOf ω)).2.1
  rw [← pts_eq hh] at hsum
  refine mom_comb (sl := 0) (nT := 1 / Real.sqrt 24) (n := R.n24 c) (erS := R.er01 c) (dn := 1 / 2 ^ 64)
    (nmin := 1 / 8) (eps := R.eps c) (dm := R.dm c) (ec := (20604983285 / 2 ^ 80 : ℝ)) (eE := (105669 / 2 ^ 80 : ℝ))
    (R0 := R.M1_c c) (R1 := 0) (R2 := R.M1_1 c) (R3 := R.M1_2 c) (R4 := R.M1_3 c) (R5 := R.M1_4 c)
    (R6 := R.M1_5 c) (R7 := R.M1_6 c) (ej1 := 0) (ej2 := (7014493667 / 2 ^ 80 : ℝ)) (ej3 := (876905841 / 2 ^ 80 : ℝ)) (ej4 := (2630532940 / 2 ^ 80 : ℝ))
    (ej5 := (11398454393 / 2 ^ 80 : ℝ)) (ej6 := (9644934315 / 2 ^ 80 : ℝ)) (ej7 := (7014493667 / 2 ^ 80 : ℝ))
    ?_ hl2 ?_ (A.M1_c h) (ap_B0 (le_refl 0) (le_refl 0)) (A.M1_1 h) (A.M1_2 h) (A.M1_3 h) (A.M1_4 h) (A.M1_5 h) (A.M1_6 h)
    (A.Er1 h).1 (R.Er1_eq c) (xi_mem hb hr) n24_close (by positivity) herS
    (by simp only [R.n24]; norm_num) (by norm_num) (by norm_num) ?_
  · rw [hsum]; simp only [angOf, Ang.z, Ang.y]; field_simp
  · simp only [R.M1_c_eq, R.M1_1_eq, R.M1_2_eq, R.M1_3_eq, R.M1_4_eq, R.M1_5_eq, R.M1_6_eq, R.mg1_1_eq, R.mg1_2_eq, R.mg1_3_eq, R.mg1_4_eq, R.mg1_5_eq, R.mg1_6_eq, R.Km_eq, R.Hm_eq, R.bcz_eq, cz_v c, sz_v c, cy_v c, sy_v c]
    simp only [xi_delta hr 0, xi_delta hr 1, xi_delta hr 2, xi_delta hr 3, xi_delta hr 4, xi_delta hr 5, xi_delta hr 6]
    simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast; ring
  · simp only [R.eps, R.dm]; push_cast; nlinarith [herB, herS]

theorem mom3_le (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) :
    |(∑ i, ((angOf ω).pts i 0 ^ 2 - (angOf ω).pts i 1 ^ 2)) / (2 * Real.sqrt 48) - rowVal (G.M3_c s) (G.M3_0 s) (G.M3_1 s) (G.M3_2 s) (G.M3_3 s) (G.M3_4 s) (G.M3_5 s) (G.M3_6 s) (xiOf c ω)| ≤ toR (G.Er3 s) := by
  have hl := S_lin hM (x0 := c.a 0) (x1 := c.a 1) (x2 := c.a 2) (x3 := c.a 3) (x4 := c.a 4)
    (x5 := c.a 5) (x6 := c.a 6) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  simp only [add_sub_cancel] at hl
  have hrad : ∀ j, 0 ≤ c.r j ∧ c.r j ≤ 4 := fun j => radii_le h j
  have r0 := hrad 0; have r1 := hrad 1; have r2 := hrad 2; have r3 := hrad 3
  have r4 := hrad 4; have r5 := hrad 5; have r6 := hrad 6
  have herB : R.er34 c ≤ 832 := (abs_le.mp (A.er34 h).2).2
  have hb2 : c.r 0 ^ 2 + (c.r 4 + c.r 5 + c.r 6) ^ 2 + (c.r 1 + (c.r 4 + c.r 5 + c.r 6)) ^ 2 + 2 * (c.r 2 + c.r 4) ^ 2 + 2 * (c.r 3 + (c.r 4 + c.r 5)) ^ 2 ≤ R.er34 c + 0 := by
    rw [R.er34_eq]; simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast
    nlinarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2]
  have hl2 := hl.trans hb2
  have herS : 0 ≤ R.er34 c := by have := (abs_nonneg _).trans hl2; linarith
  have hsum := (coord_sums (angOf ω)).2.2.2.1
  rw [← pts_eq hh] at hsum
  refine mom_comb (sl := 0) (nT := 1 / Real.sqrt 48) (n := R.n48 c) (erS := R.er34 c) (dn := 1 / 2 ^ 64)
    (nmin := 1 / 8) (eps := R.eps c) (dm := R.dm c) (ec := (441520599489 / 2 ^ 80 : ℝ)) (eE := (160130 / 2 ^ 80 : ℝ))
    (R0 := R.M3_c c) (R1 := R.M3_0 c) (R2 := R.M3_1 c) (R3 := R.M3_2 c) (R4 := R.M3_3 c) (R5 := R.M3_4 c)
    (R6 := R.M3_5 c) (R7 := R.M3_6 c) (ej1 := (1240086069 / 2 ^ 80 : ℝ)) (ej2 := (158720669358 / 2 ^ 80 : ℝ)) (ej3 := (9920248714 / 2 ^ 80 : ℝ)) (ej4 := (59520918658 / 2 ^ 80 : ℝ))
    (ej5 := (228161743495 / 2 ^ 80 : ℝ)) (ej6 := (238081907754 / 2 ^ 80 : ℝ)) (ej7 := (158720745033 / 2 ^ 80 : ℝ))
    ?_ hl2 ?_ (A.M3_c h) (A.M3_0 h) (A.M3_1 h) (A.M3_2 h) (A.M3_3 h) (A.M3_4 h) (A.M3_5 h) (A.M3_6 h)
    (A.Er3 h).1 (R.Er3_eq c) (xi_mem hb hr) n48_close (by positivity) herS
    (by simp only [R.n48]; norm_num) (by norm_num) (by norm_num) ?_
  · rw [hsum]; simp only [angOf, Ang.z, Ang.y]; field_simp
  · simp only [R.M3_c_eq, R.M3_0_eq, R.M3_1_eq, R.M3_2_eq, R.M3_3_eq, R.M3_4_eq, R.M3_5_eq, R.M3_6_eq, R.mg3_0_eq, R.mg3_1_eq, R.mg3_2_eq, R.mg3_3_eq, R.mg3_4_eq, R.mg3_5_eq, R.mg3_6_eq, R.Sm_eq, R.Cm_eq, R.aa_eq, R.bb_eq, ccz_v c, ssz_v c, ccx_v c, ssx_v c, ccy_v c, ssy_v c, c2p_v c, s2p_v c, c2q_v c, s2q_v c, s2l_v c, s2m_v c]
    simp only [xi_delta hr 0, xi_delta hr 1, xi_delta hr 2, xi_delta hr 3, xi_delta hr 4, xi_delta hr 5, xi_delta hr 6]
    simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast; ring
  · simp only [R.eps, R.dm]; push_cast; nlinarith [herB, herS]

theorem mom4_le (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) :
    |(∑ i, (angOf ω).pts i 0 * (angOf ω).pts i 1) / Real.sqrt 48 - rowVal (G.M4_c s) B (G.M4_1 s) (G.M4_2 s) (G.M4_3 s) (G.M4_4 s) (G.M4_5 s) (G.M4_6 s) (xiOf c ω)| ≤ toR (G.Er4 s) := by
  have hl := C_lin hM (x1 := c.a 1) (x2 := c.a 2) (x3 := c.a 3) (x4 := c.a 4)
    (x5 := c.a 5) (x6 := c.a 6) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  simp only [add_sub_cancel] at hl
  have hrad : ∀ j, 0 ≤ c.r j ∧ c.r j ≤ 4 := fun j => radii_le h j
  have r0 := hrad 0; have r1 := hrad 1; have r2 := hrad 2; have r3 := hrad 3
  have r4 := hrad 4; have r5 := hrad 5; have r6 := hrad 6
  have herB : R.er34 c ≤ 832 := (abs_le.mp (A.er34 h).2).2
  have hb2 : (c.r 4 + c.r 5 + c.r 6) ^ 2 + (c.r 1 + (c.r 4 + c.r 5 + c.r 6)) ^ 2 + 2 * (c.r 2 + c.r 4) ^ 2 + 2 * (c.r 3 + (c.r 4 + c.r 5)) ^ 2 ≤ R.er34 c + 0 := by
    rw [R.er34_eq]; simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast
    nlinarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2]
  have hl2 := hl.trans hb2
  have herS : 0 ≤ R.er34 c := by have := (abs_nonneg _).trans hl2; linarith
  have hsum := (coord_sums (angOf ω)).2.2.2.2
  rw [← pts_eq hh] at hsum
  refine mom_comb (sl := 0) (nT := 1 / Real.sqrt 48) (n := R.n48 c) (erS := R.er34 c) (dn := 1 / 2 ^ 64)
    (nmin := 1 / 8) (eps := R.eps c) (dm := R.dm c) (ec := (443303092350 / 2 ^ 80 : ℝ)) (eE := (160130 / 2 ^ 80 : ℝ))
    (R0 := R.M4_c c) (R1 := 0) (R2 := R.M4_1 c) (R3 := R.M4_2 c) (R4 := R.M4_3 c) (R5 := R.M4_4 c)
    (R6 := R.M4_5 c) (R7 := R.M4_6 c) (ej1 := 0) (ej2 := (158720669358 / 2 ^ 80 : ℝ)) (ej3 := (9920248714 / 2 ^ 80 : ℝ)) (ej4 := (59520918658 / 2 ^ 80 : ℝ))
    (ej5 := (230641746722 / 2 ^ 80 : ℝ)) (ej6 := (240561910981 / 2 ^ 80 : ℝ)) (ej7 := (158720745033 / 2 ^ 80 : ℝ))
    ?_ hl2 ?_ (A.M4_c h) (ap_B0 (le_refl 0) (le_refl 0)) (A.M4_1 h) (A.M4_2 h) (A.M4_3 h) (A.M4_4 h) (A.M4_5 h) (A.M4_6 h)
    (A.Er4 h).1 (R.Er4_eq c) (xi_mem hb hr) n48_close (by positivity) herS
    (by simp only [R.n48]; norm_num) (by norm_num) (by norm_num) ?_
  · rw [hsum]; simp only [angOf, Ang.z, Ang.y]; field_simp
  · simp only [R.M4_c_eq, R.M4_1_eq, R.M4_2_eq, R.M4_3_eq, R.M4_4_eq, R.M4_5_eq, R.M4_6_eq, R.mg4_1_eq, R.mg4_2_eq, R.mg4_3_eq, R.mg4_4_eq, R.mg4_5_eq, R.mg4_6_eq, R.Cm_eq, R.Sm_eq, R.aa_eq, R.bb_eq, ccz_v c, ssz_v c, ccx_v c, ssx_v c, ccy_v c, ssy_v c, c2p_v c, s2p_v c, c2q_v c, s2q_v c, s2l_v c, s2m_v c]
    simp only [xi_delta hr 0, xi_delta hr 1, xi_delta hr 2, xi_delta hr 3, xi_delta hr 4, xi_delta hr 5, xi_delta hr 6]
    simp only [R.cl, R.cm, R.cp, R.cq, R.cx, R.sl, R.sm, R.sp, R.sq, R.sx, R.rl, R.rm, R.rp, R.rq, R.rx, R.rd, R.rf, rZ_v]; push_cast; ring
  · simp only [R.eps, R.dm]; push_cast; nlinarith [herB, herS]

theorem mom2_le (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) :
    |(8 / 3 - ∑ i, (angOf ω).pts i 2 ^ 2) / 8 -
      rowVal (G.M2_c s) (G.M2_0 s) (G.M2_1 s) B B B B B (xiOf c ω)| ≤ toR (G.Er2 s) := by
  have hl := R_lin hM (x0 := c.a 0) (x1 := c.a 1) (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  simp only [add_sub_cancel] at hl
  have hrad : ∀ j, 0 ≤ c.r j ∧ c.r j ≤ 4 := fun j => radii_le h j
  have herB : R.er2 c ≤ 32 := (abs_le.mp (A.er2 h).2).2
  have htt : |(2 / 3 : ℝ) - R.twothirds c| ≤ 1 / 2 ^ 64 := by
    simp only [R.twothirds]; push_cast; rw [abs_le]; constructor <;> norm_num
  have her2 : R.er2 c = c.r 0 ^ 2 + c.r 1 ^ 2 := by rw [R.er2_eq]; simp only [R.rl, R.rm]; ring
  have herS : 0 ≤ R.er2 c := by rw [her2]; positivity
  have hl2 : |(cos (ω 0) ^ 2 + cos (ω 1) ^ 2 - 2 / 3) - ((cos (c.a 0) ^ 2 + cos (c.a 1) ^ 2 - R.twothirds c) +
      (-sin (2 * c.a 0)) * (ω 0 - c.a 0) + (-sin (2 * c.a 1)) * (ω 1 - c.a 1))| ≤ R.er2 c + 1 / 2 ^ 64 := by
    rw [her2]
    have e : (cos (ω 0) ^ 2 + cos (ω 1) ^ 2 - 2 / 3) - ((cos (c.a 0) ^ 2 + cos (c.a 1) ^ 2 - R.twothirds c) +
        (-sin (2 * c.a 0)) * (ω 0 - c.a 0) + (-sin (2 * c.a 1)) * (ω 1 - c.a 1)) =
        ((cos (ω 0) ^ 2 + cos (ω 1) ^ 2) - ((cos (c.a 0) ^ 2 + cos (c.a 1) ^ 2) +
          (-sin (2 * c.a 0)) * (ω 0 - c.a 0) + (-sin (2 * c.a 1)) * (ω 1 - c.a 1))) -
        ((2 / 3 : ℝ) - R.twothirds c) := by ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add hl htt)
  have hsum := (coord_sums (angOf ω)).2.2.1
  rw [← pts_eq hh] at hsum
  refine mom_comb (sl := 1 / 2 ^ 64) (nT := 1 / 4) (n := R.n16 c) (erS := R.er2 c) (dn := 0)
    (nmin := 1 / 8) (eps := R.eps c) (dm := R.dm c) (ec := (2416312325 / 2 ^ 80 : ℝ))
    (eE := (98304 / 2 ^ 80 : ℝ))
    (R0 := R.M2_c c) (R1 := R.M2_0 c) (R2 := R.M2_1 c) (R3 := 0) (R4 := 0) (R5 := 0) (R6 := 0) (R7 := 0)
    (ej1 := (2147844100 / 2 ^ 80 : ℝ)) (ej2 := (2147844100 / 2 ^ 80 : ℝ))
    (ej3 := 0) (ej4 := 0) (ej5 := 0) (ej6 := 0) (ej7 := 0)
    ?_ hl2 ?_ (A.M2_c h) (A.M2_0 h) (A.M2_1 h) (ap_B0 (le_refl 0) (le_refl 0)) (ap_B0 (le_refl 0) (le_refl 0))
    (ap_B0 (le_refl 0) (le_refl 0)) (ap_B0 (le_refl 0) (le_refl 0)) (ap_B0 (le_refl 0) (le_refl 0))
    (A.Er2 h).1 (R.Er2_eq c) (xi_mem hb hr) (by simp only [R.n16]; norm_num) (by norm_num) herS
    (by simp only [R.n16]; norm_num) (by norm_num) (le_refl 0) ?_
  · rw [hsum]; simp only [angOf]; ring
  · simp only [R.M2_c_eq, R.M2_0_eq, R.M2_1_eq, R.mg2_0_eq, R.mg2_1_eq, R.Rm_eq, R.aa_eq, R.bb_eq, s2l_v c, s2m_v c]
    simp only [xi_delta hr 0, xi_delta hr 1]
    simp only [R.cl, R.cm, R.rl, R.rm, R.n16]; push_cast; ring
  · simp only [R.eps, R.dm]; push_cast; nlinarith [herB, herS]

end Sphere.Work.M723

