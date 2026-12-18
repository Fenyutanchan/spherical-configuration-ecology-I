import SphereWork.M723.EdgeGroups

/-! # M723：边的定点仿射行是内积的下界

第 `g` 组的行是八个定点数（常数项与七个盒坐标的系数，缺省为 `B`，即零）。
结合 `EdgeGroups` 的解析下界与 `GeoSpec` 的误差界，证明行在盒参数处的值不超过该组内积。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

/-- 八个定点数构成的行在盒参数 `ξ` 处的值。 -/
def rowVal (e0 e1 e2 e3 e4 e5 e6 e7 : ℕ) (ξ : Fin 7 → ℝ) : ℝ :=
  toR e0 + toR e1 * ξ 0 + toR e2 * ξ 1 + toR e3 * ξ 2 + toR e4 * ξ 3 + toR e5 * ξ 4 + toR e6 * ξ 5 +
    toR e7 * ξ 6

/-- 盒参数 `ξ_j = (ω_j - a_j + r_j)/(2 r_j)`。 -/
def xiOf (c : Ctr) (ω : Fin 7 → ℝ) (j : Fin 7) : ℝ := (ω j - c.a j + c.r j) / (2 * c.r j)

lemma xi_mem {c : Ctr} {ω : Fin 7 → ℝ} (hb : InBox c ω) (hr : ∀ j, 0 < c.r j) (j : Fin 7) :
    0 ≤ xiOf c ω j ∧ xiOf c ω j ≤ 1 := by
  have h := abs_le.mp (hb j); have hr' := hr j
  unfold xiOf; constructor
  · apply div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

lemma xi_delta {c : Ctr} {ω : Fin 7 → ℝ} (hr : ∀ j, 0 < c.r j) (j : Fin 7) :
    ω j - c.a j = c.r j * (2 * xiOf c ω j - 1) := by
  unfold xiOf; have := hr j; field_simp; ring

lemma mul_xi_le {x y e ξ : ℝ} (h : |x - y| ≤ e) (hξ : 0 ≤ ξ ∧ ξ ≤ 1) : x * ξ ≤ y * ξ + e := by
  have a := abs_le.mp h
  have : (x - y) * ξ ≤ e * ξ := mul_le_mul_of_nonneg_right a.2 hξ.1
  have : e * ξ ≤ e := by nlinarith [abs_nonneg (x - y)]
  nlinarith

/-- 第 0 组。 -/
theorem erow_le_0 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E0_c s) (G.E0_0 s) B B B B B B (xiOf c ω) ≤ (angOf ω).tg 0 := by
  have hm := edge0 (c := c) hb
  have hcE := (A.E0_c h).1
  have ec : R.E0_c c = R.c2l c - R.loss0 c - R.eps c - R.de c - (R.g0_0 c * c.r 0) := by
    rw [R.E0_c_eq, R.gr0_0_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E0_0 c = 2 * (R.g0_0 c * c.r 0) := by
    rw [R.E0_0_eq, R.gr0_0_eq]; push_cast; rfl
  have h0 := (A.E0_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.g0_0 c * (ω 0 - c.a 0) = 2 * (R.g0_0 c * c.r 0) * xiOf c ω 0 - R.g0_0 c * c.r 0 := by
    rw [d0]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (44031115347 / 2 ^ 80 : ℝ) + (17182097440) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 1 组。 -/
theorem erow_le_1 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E1_c s) B (G.E1_1 s) B B B B B (xiOf c ω) ≤ (angOf ω).tg 1 := by
  have hm := edge1 (c := c) hb
  have hcE := (A.E1_c h).1
  have ec : R.E1_c c = R.c2m c - R.loss1 c - R.eps c - R.de c - (R.g1_1 c * c.r 1) := by
    rw [R.E1_c_eq, R.gr1_1_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e1 : R.E1_1 c = 2 * (R.g1_1 c * c.r 1) := by
    rw [R.E1_1_eq, R.gr1_1_eq]; push_cast; rfl
  have h1 := (A.E1_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.g1_1 c * (ω 1 - c.a 1) = 2 * (R.g1_1 c * c.r 1) * xiOf c ω 1 - R.g1_1 c * c.r 1 := by
    rw [d1]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (44031115347 / 2 ^ 80 : ℝ) + (17182097440) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 2 组。 -/
theorem erow_le_2 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E2_c s) B B (G.E2_2 s) B B B B (xiOf c ω) ≤ (angOf ω).tg 2 := by
  have hm := edge2 (c := c) hb
  have hcE := (A.E2_c h).1
  have ec : R.E2_c c = R.c2p c - R.loss2 c - R.eps c - R.de c - (R.g2_2 c * c.r 2) := by
    rw [R.E2_c_eq, R.gr2_2_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e2 : R.E2_2 c = 2 * (R.g2_2 c * c.r 2) := by
    rw [R.E2_2_eq, R.gr2_2_eq]; push_cast; rfl
  have h2 := (A.E2_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.g2_2 c * (ω 2 - c.a 2) = 2 * (R.g2_2 c * c.r 2) * xiOf c ω 2 - R.g2_2 c * c.r 2 := by
    rw [d2]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (44031115347 / 2 ^ 80 : ℝ) + (17182097440) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 3 组。 -/
theorem erow_le_3 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E3_c s) B B B (G.E3_3 s) B B B (xiOf c ω) ≤ (angOf ω).tg 3 := by
  have hm := edge3 (c := c) hb
  have hcE := (A.E3_c h).1
  have ec : R.E3_c c = R.c2q c - R.loss3 c - R.eps c - R.de c - (R.g3_3 c * c.r 3) := by
    rw [R.E3_c_eq, R.gr3_3_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e3 : R.E3_3 c = 2 * (R.g3_3 c * c.r 3) := by
    rw [R.E3_3_eq, R.gr3_3_eq]; push_cast; rfl
  have h3 := (A.E3_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.g3_3 c * (ω 3 - c.a 3) = 2 * (R.g3_3 c * c.r 3) * xiOf c ω 3 - R.g3_3 c * c.r 3 := by
    rw [d3]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (44031115347 / 2 ^ 80 : ℝ) + (17182097440) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 4 组。 -/
theorem erow_le_4 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E4_c s) (G.E4_0 s) (G.E4_1 s) B B (G.E4_4 s) (G.E4_5 s) (G.E4_6 s) (xiOf c ω) ≤ (angOf ω).tg 4 := by
  have hm := edge4 (c := c) hM hb
  have hcE := (A.E4_c h).1
  have ec : R.E4_c c = R.t4 c - R.loss4 c - R.eps c - R.de c - (R.g4_0 c * c.r 0 + R.g4_1 c * c.r 1 + R.Gz c * c.r 4 + R.Gz c * c.r 5 + R.Gz c * c.r 6) := by
    rw [R.E4_c_eq, R.gr4_0_eq, R.gr4_1_eq, R.gr4_4_eq, R.gr4_5_eq, R.gr4_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E4_0 c = 2 * (R.g4_0 c * c.r 0) := by
    rw [R.E4_0_eq, R.gr4_0_eq]; push_cast; rfl
  have h0 := (A.E4_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.g4_0 c * (ω 0 - c.a 0) = 2 * (R.g4_0 c * c.r 0) * xiOf c ω 0 - R.g4_0 c * c.r 0 := by
    rw [d0]; ring
  have e1 : R.E4_1 c = 2 * (R.g4_1 c * c.r 1) := by
    rw [R.E4_1_eq, R.gr4_1_eq]; push_cast; rfl
  have h1 := (A.E4_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.g4_1 c * (ω 1 - c.a 1) = 2 * (R.g4_1 c * c.r 1) * xiOf c ω 1 - R.g4_1 c * c.r 1 := by
    rw [d1]; ring
  have e4 : R.E4_4 c = 2 * (R.Gz c * c.r 4) := by
    rw [R.E4_4_eq, R.gr4_4_eq]; push_cast; rfl
  have h4 := (A.E4_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.Gz c * (ω 4 - c.a 4) = 2 * (R.Gz c * c.r 4) * xiOf c ω 4 - R.Gz c * c.r 4 := by
    rw [d4]; ring
  have e5 : R.E4_5 c = 2 * (R.Gz c * c.r 5) := by
    rw [R.E4_5_eq, R.gr4_5_eq]; push_cast; rfl
  have h5 := (A.E4_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.Gz c * (ω 5 - c.a 5) = 2 * (R.Gz c * c.r 5) * xiOf c ω 5 - R.Gz c * c.r 5 := by
    rw [d5]; ring
  have e6 : R.E4_6 c = 2 * (R.Gz c * c.r 6) := by
    rw [R.E4_6_eq, R.gr4_6_eq]; push_cast; rfl
  have h6 := (A.E4_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.Gz c * (ω 6 - c.a 6) = 2 * (R.Gz c * c.r 6) * xiOf c ω 6 - R.Gz c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (1208661739946 / 2 ^ 80 : ℝ) + (47251062880 + 47251062880 + 42955571288 + 42955571288 + 42955571288) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 5 组。 -/
theorem erow_le_5 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E5_c s) (G.E5_0 s) (G.E5_1 s) B B (G.E5_4 s) (G.E5_5 s) (G.E5_6 s) (xiOf c ω) ≤ (angOf ω).tg 5 := by
  have hm := edge5 (c := c) hM hb
  have hcE := (A.E5_c h).1
  have ec : R.E5_c c = R.t5 c - R.loss5 c - R.eps c - R.de c - (R.g5_0 c * c.r 0 + R.g5_1 c * c.r 1 + R.Gz c * c.r 4 + R.Gz c * c.r 5 + R.Gz c * c.r 6) := by
    rw [R.E5_c_eq, R.gr5_0_eq, R.gr5_1_eq, R.gr5_4_eq, R.gr5_5_eq, R.gr5_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E5_0 c = 2 * (R.g5_0 c * c.r 0) := by
    rw [R.E5_0_eq, R.gr5_0_eq]; push_cast; rfl
  have h0 := (A.E5_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.g5_0 c * (ω 0 - c.a 0) = 2 * (R.g5_0 c * c.r 0) * xiOf c ω 0 - R.g5_0 c * c.r 0 := by
    rw [d0]; ring
  have e1 : R.E5_1 c = 2 * (R.g5_1 c * c.r 1) := by
    rw [R.E5_1_eq, R.gr5_1_eq]; push_cast; rfl
  have h1 := (A.E5_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.g5_1 c * (ω 1 - c.a 1) = 2 * (R.g5_1 c * c.r 1) * xiOf c ω 1 - R.g5_1 c * c.r 1 := by
    rw [d1]; ring
  have e4 : R.E5_4 c = 2 * (R.Gz c * c.r 4) := by
    rw [R.E5_4_eq, R.gr5_4_eq]; push_cast; rfl
  have h4 := (A.E5_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.Gz c * (ω 4 - c.a 4) = 2 * (R.Gz c * c.r 4) * xiOf c ω 4 - R.Gz c * c.r 4 := by
    rw [d4]; ring
  have e5 : R.E5_5 c = 2 * (R.Gz c * c.r 5) := by
    rw [R.E5_5_eq, R.gr5_5_eq]; push_cast; rfl
  have h5 := (A.E5_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.Gz c * (ω 5 - c.a 5) = 2 * (R.Gz c * c.r 5) * xiOf c ω 5 - R.Gz c * c.r 5 := by
    rw [d5]; ring
  have e6 : R.E5_6 c = 2 * (R.Gz c * c.r 6) := by
    rw [R.E5_6_eq, R.gr5_6_eq]; push_cast; rfl
  have h6 := (A.E5_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.Gz c * (ω 6 - c.a 6) = 2 * (R.Gz c * c.r 6) * xiOf c ω 6 - R.Gz c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (1208661739946 / 2 ^ 80 : ℝ) + (47251062880 + 47251062880 + 42955571288 + 42955571288 + 42955571288) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 6 组。 -/
theorem erow_le_6 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E6_c s) (G.E6_0 s) B (G.E6_2 s) B (G.E6_4 s) B B (xiOf c ω) ≤ (angOf ω).tg 6 := by
  have hm := edge6 (c := c) hM hb
  have hcE := (A.E6_c h).1
  have ec : R.E6_c c = R.h6 c - R.loss6 c - R.eps c - R.de c - (R.gk6 c * c.r 0 + R.gt6 c * c.r 2 + R.n6 c * c.r 4) := by
    rw [R.E6_c_eq, R.gr6_0_eq, R.gr6_2_eq, R.gr6_4_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E6_0 c = 2 * (R.gk6 c * c.r 0) := by
    rw [R.E6_0_eq, R.gr6_0_eq]; push_cast; rfl
  have h0 := (A.E6_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.gk6 c * (ω 0 - c.a 0) = 2 * (R.gk6 c * c.r 0) * xiOf c ω 0 - R.gk6 c * c.r 0 := by
    rw [d0]; ring
  have e2 : R.E6_2 c = 2 * (R.gt6 c * c.r 2) := by
    rw [R.E6_2_eq, R.gr6_2_eq]; push_cast; rfl
  have h2 := (A.E6_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.gt6 c * (ω 2 - c.a 2) = 2 * (R.gt6 c * c.r 2) * xiOf c ω 2 - R.gt6 c * c.r 2 := by
    rw [d2]; ring
  have e4 : R.E6_4 c = 2 * (R.n6 c * c.r 4) := by
    rw [R.E6_4_eq, R.gr6_4_eq]; push_cast; rfl
  have h4 := (A.E6_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.n6 c * (ω 4 - c.a 4) = 2 * (R.n6 c * c.r 4) * xiOf c ω 4 - R.n6 c * c.r 4 := by
    rw [d4]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (136919624620 / 2 ^ 80 : ℝ) + (12886605848 + 12886605848 + 12886605848) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 7 组。 -/
theorem erow_le_7 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E7_c s) (G.E7_0 s) B (G.E7_2 s) B (G.E7_4 s) B B (xiOf c ω) ≤ (angOf ω).tg 7 := by
  have hm := edge7 (c := c) hM hb
  have hcE := (A.E7_c h).1
  have ec : R.E7_c c = R.h7 c - R.loss7 c - R.eps c - R.de c - (R.gk7 c * c.r 0 + R.n7 c * c.r 2 + R.n7 c * c.r 4) := by
    rw [R.E7_c_eq, R.gr7_0_eq, R.gr7_2_eq, R.gr7_4_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E7_0 c = 2 * (R.gk7 c * c.r 0) := by
    rw [R.E7_0_eq, R.gr7_0_eq]; push_cast; rfl
  have h0 := (A.E7_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.gk7 c * (ω 0 - c.a 0) = 2 * (R.gk7 c * c.r 0) * xiOf c ω 0 - R.gk7 c * c.r 0 := by
    rw [d0]; ring
  have e2 : R.E7_2 c = 2 * (R.n7 c * c.r 2) := by
    rw [R.E7_2_eq, R.gr7_2_eq]; push_cast; rfl
  have h2 := (A.E7_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.n7 c * (ω 2 - c.a 2) = 2 * (R.n7 c * c.r 2) * xiOf c ω 2 - R.n7 c * c.r 2 := by
    rw [d2]; ring
  have e4 : R.E7_4 c = 2 * (R.n7 c * c.r 4) := by
    rw [R.E7_4_eq, R.gr7_4_eq]; push_cast; rfl
  have h4 := (A.E7_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.n7 c * (ω 4 - c.a 4) = 2 * (R.n7 c * c.r 4) * xiOf c ω 4 - R.n7 c * c.r 4 := by
    rw [d4]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (136919624620 / 2 ^ 80 : ℝ) + (12886605848 + 12886605848 + 12886605848) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 8 组。 -/
theorem erow_le_8 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E8_c s) B (G.E8_1 s) B (G.E8_3 s) B B (G.E8_6 s) (xiOf c ω) ≤ (angOf ω).tg 8 := by
  have hm := edge8 (c := c) hM hb
  have hcE := (A.E8_c h).1
  have ec : R.E8_c c = R.h8 c - R.loss8 c - R.eps c - R.de c - (R.gk8 c * c.r 1 + R.gt8 c * c.r 3 + R.n8 c * c.r 6) := by
    rw [R.E8_c_eq, R.gr8_1_eq, R.gr8_3_eq, R.gr8_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e1 : R.E8_1 c = 2 * (R.gk8 c * c.r 1) := by
    rw [R.E8_1_eq, R.gr8_1_eq]; push_cast; rfl
  have h1 := (A.E8_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.gk8 c * (ω 1 - c.a 1) = 2 * (R.gk8 c * c.r 1) * xiOf c ω 1 - R.gk8 c * c.r 1 := by
    rw [d1]; ring
  have e3 : R.E8_3 c = 2 * (R.gt8 c * c.r 3) := by
    rw [R.E8_3_eq, R.gr8_3_eq]; push_cast; rfl
  have h3 := (A.E8_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.gt8 c * (ω 3 - c.a 3) = 2 * (R.gt8 c * c.r 3) * xiOf c ω 3 - R.gt8 c * c.r 3 := by
    rw [d3]; ring
  have e6 : R.E8_6 c = 2 * (R.n8 c * c.r 6) := by
    rw [R.E8_6_eq, R.gr8_6_eq]; push_cast; rfl
  have h6 := (A.E8_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.n8 c * (ω 6 - c.a 6) = 2 * (R.n8 c * c.r 6) * xiOf c ω 6 - R.n8 c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (136919624620 / 2 ^ 80 : ℝ) + (12886605848 + 12886605848 + 12886605848) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 9 组。 -/
theorem erow_le_9 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E9_c s) B (G.E9_1 s) B (G.E9_3 s) B B (G.E9_6 s) (xiOf c ω) ≤ (angOf ω).tg 9 := by
  have hm := edge9 (c := c) hM hb
  have hcE := (A.E9_c h).1
  have ec : R.E9_c c = R.h9 c - R.loss9 c - R.eps c - R.de c - (R.gk9 c * c.r 1 + R.n9 c * c.r 3 + R.n9 c * c.r 6) := by
    rw [R.E9_c_eq, R.gr9_1_eq, R.gr9_3_eq, R.gr9_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e1 : R.E9_1 c = 2 * (R.gk9 c * c.r 1) := by
    rw [R.E9_1_eq, R.gr9_1_eq]; push_cast; rfl
  have h1 := (A.E9_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.gk9 c * (ω 1 - c.a 1) = 2 * (R.gk9 c * c.r 1) * xiOf c ω 1 - R.gk9 c * c.r 1 := by
    rw [d1]; ring
  have e3 : R.E9_3 c = 2 * (R.n9 c * c.r 3) := by
    rw [R.E9_3_eq, R.gr9_3_eq]; push_cast; rfl
  have h3 := (A.E9_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.n9 c * (ω 3 - c.a 3) = 2 * (R.n9 c * c.r 3) * xiOf c ω 3 - R.n9 c * c.r 3 := by
    rw [d3]; ring
  have e6 : R.E9_6 c = 2 * (R.n9 c * c.r 6) := by
    rw [R.E9_6_eq, R.gr9_6_eq]; push_cast; rfl
  have h6 := (A.E9_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.n9 c * (ω 6 - c.a 6) = 2 * (R.n9 c * c.r 6) * xiOf c ω 6 - R.n9 c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (136919624620 / 2 ^ 80 : ℝ) + (12886605848 + 12886605848 + 12886605848) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 10 组。 -/
theorem erow_le_10 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E10_c s) (G.E10_0 s) B B (G.E10_3 s) (G.E10_4 s) (G.E10_5 s) B (xiOf c ω) ≤ (angOf ω).tg 10 := by
  have hm := edge10 (c := c) hM hb
  have hcE := (A.E10_c h).1
  have ec : R.E10_c c = R.t10 c - R.loss10 c - R.eps c - R.de c - (R.v10 c * c.r 0 + R.gt10 c * c.r 3 + R.u10 c * c.r 4 + R.u10 c * c.r 5) := by
    rw [R.E10_c_eq, R.gr10_0_eq, R.gr10_3_eq, R.gr10_4_eq, R.gr10_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E10_0 c = 2 * (R.v10 c * c.r 0) := by
    rw [R.E10_0_eq, R.gr10_0_eq]; push_cast; rfl
  have h0 := (A.E10_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.v10 c * (ω 0 - c.a 0) = 2 * (R.v10 c * c.r 0) * xiOf c ω 0 - R.v10 c * c.r 0 := by
    rw [d0]; ring
  have e3 : R.E10_3 c = 2 * (R.gt10 c * c.r 3) := by
    rw [R.E10_3_eq, R.gr10_3_eq]; push_cast; rfl
  have h3 := (A.E10_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.gt10 c * (ω 3 - c.a 3) = 2 * (R.gt10 c * c.r 3) * xiOf c ω 3 - R.gt10 c * c.r 3 := by
    rw [d3]; ring
  have e4 : R.E10_4 c = 2 * (R.u10 c * c.r 4) := by
    rw [R.E10_4_eq, R.gr10_4_eq]; push_cast; rfl
  have h4 := (A.E10_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.u10 c * (ω 4 - c.a 4) = 2 * (R.u10 c * c.r 4) * xiOf c ω 4 - R.u10 c * c.r 4 := by
    rw [d4]; ring
  have e5 : R.E10_5 c = 2 * (R.u10 c * c.r 5) := by
    rw [R.E10_5_eq, R.gr10_5_eq]; push_cast; rfl
  have h5 := (A.E10_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.u10 c * (ω 5 - c.a 5) = 2 * (R.u10 c * c.r 5) * xiOf c ω 5 - R.u10 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (622837979471 / 2 ^ 80 : ℝ) + (34363539512 + 34363539512 + 34363539512 + 34363539512) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 11 组。 -/
theorem erow_le_11 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E11_c s) (G.E11_0 s) B B (G.E11_3 s) (G.E11_4 s) (G.E11_5 s) B (xiOf c ω) ≤ (angOf ω).tg 11 := by
  have hm := edge11 (c := c) hM hb
  have hcE := (A.E11_c h).1
  have ec : R.E11_c c = R.t11 c - R.loss11 c - R.eps c - R.de c - (R.v11 c * c.r 0 + R.u11 c * c.r 3 + R.u11 c * c.r 4 + R.u11 c * c.r 5) := by
    rw [R.E11_c_eq, R.gr11_0_eq, R.gr11_3_eq, R.gr11_4_eq, R.gr11_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e0 : R.E11_0 c = 2 * (R.v11 c * c.r 0) := by
    rw [R.E11_0_eq, R.gr11_0_eq]; push_cast; rfl
  have h0 := (A.E11_0 h).1; rw [e0] at h0
  have m0 := mul_xi_le h0 (xi_mem hb hr 0)
  have d0 := xi_delta (ω := ω) hr 0
  have q0 : R.v11 c * (ω 0 - c.a 0) = 2 * (R.v11 c * c.r 0) * xiOf c ω 0 - R.v11 c * c.r 0 := by
    rw [d0]; ring
  have e3 : R.E11_3 c = 2 * (R.u11 c * c.r 3) := by
    rw [R.E11_3_eq, R.gr11_3_eq]; push_cast; rfl
  have h3 := (A.E11_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.u11 c * (ω 3 - c.a 3) = 2 * (R.u11 c * c.r 3) * xiOf c ω 3 - R.u11 c * c.r 3 := by
    rw [d3]; ring
  have e4 : R.E11_4 c = 2 * (R.u11 c * c.r 4) := by
    rw [R.E11_4_eq, R.gr11_4_eq]; push_cast; rfl
  have h4 := (A.E11_4 h).1; rw [e4] at h4
  have m4 := mul_xi_le h4 (xi_mem hb hr 4)
  have d4 := xi_delta (ω := ω) hr 4
  have q4 : R.u11 c * (ω 4 - c.a 4) = 2 * (R.u11 c * c.r 4) * xiOf c ω 4 - R.u11 c * c.r 4 := by
    rw [d4]; ring
  have e5 : R.E11_5 c = 2 * (R.u11 c * c.r 5) := by
    rw [R.E11_5_eq, R.gr11_5_eq]; push_cast; rfl
  have h5 := (A.E11_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.u11 c * (ω 5 - c.a 5) = 2 * (R.u11 c * c.r 5) * xiOf c ω 5 - R.u11 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (622837979471 / 2 ^ 80 : ℝ) + (34363539512 + 34363539512 + 34363539512 + 34363539512) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 12 组。 -/
theorem erow_le_12 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E12_c s) B (G.E12_1 s) (G.E12_2 s) B B (G.E12_5 s) (G.E12_6 s) (xiOf c ω) ≤ (angOf ω).tg 12 := by
  have hm := edge12 (c := c) hM hb
  have hcE := (A.E12_c h).1
  have ec : R.E12_c c = R.t12 c - R.loss12 c - R.eps c - R.de c - (R.v12 c * c.r 1 + R.gt12 c * c.r 2 + R.u12 c * c.r 5 + R.u12 c * c.r 6) := by
    rw [R.E12_c_eq, R.gr12_1_eq, R.gr12_2_eq, R.gr12_5_eq, R.gr12_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e1 : R.E12_1 c = 2 * (R.v12 c * c.r 1) := by
    rw [R.E12_1_eq, R.gr12_1_eq]; push_cast; rfl
  have h1 := (A.E12_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.v12 c * (ω 1 - c.a 1) = 2 * (R.v12 c * c.r 1) * xiOf c ω 1 - R.v12 c * c.r 1 := by
    rw [d1]; ring
  have e2 : R.E12_2 c = 2 * (R.gt12 c * c.r 2) := by
    rw [R.E12_2_eq, R.gr12_2_eq]; push_cast; rfl
  have h2 := (A.E12_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.gt12 c * (ω 2 - c.a 2) = 2 * (R.gt12 c * c.r 2) * xiOf c ω 2 - R.gt12 c * c.r 2 := by
    rw [d2]; ring
  have e5 : R.E12_5 c = 2 * (R.u12 c * c.r 5) := by
    rw [R.E12_5_eq, R.gr12_5_eq]; push_cast; rfl
  have h5 := (A.E12_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.u12 c * (ω 5 - c.a 5) = 2 * (R.u12 c * c.r 5) * xiOf c ω 5 - R.u12 c * c.r 5 := by
    rw [d5]; ring
  have e6 : R.E12_6 c = 2 * (R.u12 c * c.r 6) := by
    rw [R.E12_6_eq, R.gr12_6_eq]; push_cast; rfl
  have h6 := (A.E12_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.u12 c * (ω 6 - c.a 6) = 2 * (R.u12 c * c.r 6) * xiOf c ω 6 - R.u12 c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (622837979471 / 2 ^ 80 : ℝ) + (34363539512 + 34363539512 + 34363539512 + 34363539512) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 13 组。 -/
theorem erow_le_13 (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E13_c s) B (G.E13_1 s) (G.E13_2 s) B B (G.E13_5 s) (G.E13_6 s) (xiOf c ω) ≤ (angOf ω).tg 13 := by
  have hm := edge13 (c := c) hM hb
  have hcE := (A.E13_c h).1
  have ec : R.E13_c c = R.t13 c - R.loss13 c - R.eps c - R.de c - (R.v13 c * c.r 1 + R.u13 c * c.r 2 + R.u13 c * c.r 5 + R.u13 c * c.r 6) := by
    rw [R.E13_c_eq, R.gr13_1_eq, R.gr13_2_eq, R.gr13_5_eq, R.gr13_6_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e1 : R.E13_1 c = 2 * (R.v13 c * c.r 1) := by
    rw [R.E13_1_eq, R.gr13_1_eq]; push_cast; rfl
  have h1 := (A.E13_1 h).1; rw [e1] at h1
  have m1 := mul_xi_le h1 (xi_mem hb hr 1)
  have d1 := xi_delta (ω := ω) hr 1
  have q1 : R.v13 c * (ω 1 - c.a 1) = 2 * (R.v13 c * c.r 1) * xiOf c ω 1 - R.v13 c * c.r 1 := by
    rw [d1]; ring
  have e2 : R.E13_2 c = 2 * (R.u13 c * c.r 2) := by
    rw [R.E13_2_eq, R.gr13_2_eq]; push_cast; rfl
  have h2 := (A.E13_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.u13 c * (ω 2 - c.a 2) = 2 * (R.u13 c * c.r 2) * xiOf c ω 2 - R.u13 c * c.r 2 := by
    rw [d2]; ring
  have e5 : R.E13_5 c = 2 * (R.u13 c * c.r 5) := by
    rw [R.E13_5_eq, R.gr13_5_eq]; push_cast; rfl
  have h5 := (A.E13_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.u13 c * (ω 5 - c.a 5) = 2 * (R.u13 c * c.r 5) * xiOf c ω 5 - R.u13 c * c.r 5 := by
    rw [d5]; ring
  have e6 : R.E13_6 c = 2 * (R.u13 c * c.r 6) := by
    rw [R.E13_6_eq, R.gr13_6_eq]; push_cast; rfl
  have h6 := (A.E13_6 h).1; rw [e6] at h6
  have m6 := mul_xi_le h6 (xi_mem hb hr 6)
  have d6 := xi_delta (ω := ω) hr 6
  have q6 : R.u13 c * (ω 6 - c.a 6) = 2 * (R.u13 c * c.r 6) * xiOf c ω 6 - R.u13 c * c.r 6 := by
    rw [d6]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (622837979471 / 2 ^ 80 : ℝ) + (34363539512 + 34363539512 + 34363539512 + 34363539512) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 14 组。 -/
theorem erow_le_14 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E14_c s) B B (G.E14_2 s) (G.E14_3 s) B (G.E14_5 s) B (xiOf c ω) ≤ (angOf ω).tg 14 := by
  have hm := edge14 (c := c) hb
  have hcE := (A.E14_c h).1
  have ec : R.E14_c c = R.t14 c - R.loss14 c - R.eps c - R.de c - (R.ns14 c * c.r 2 + R.ns14 c * c.r 3 + R.sa14 c * c.r 5) := by
    rw [R.E14_c_eq, R.gr14_2_eq, R.gr14_3_eq, R.gr14_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e2 : R.E14_2 c = 2 * (R.ns14 c * c.r 2) := by
    rw [R.E14_2_eq, R.gr14_2_eq]; push_cast; rfl
  have h2 := (A.E14_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.ns14 c * (ω 2 - c.a 2) = 2 * (R.ns14 c * c.r 2) * xiOf c ω 2 - R.ns14 c * c.r 2 := by
    rw [d2]; ring
  have e3 : R.E14_3 c = 2 * (R.ns14 c * c.r 3) := by
    rw [R.E14_3_eq, R.gr14_3_eq]; push_cast; rfl
  have h3 := (A.E14_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.ns14 c * (ω 3 - c.a 3) = 2 * (R.ns14 c * c.r 3) * xiOf c ω 3 - R.ns14 c * c.r 3 := by
    rw [d3]; ring
  have e5 : R.E14_5 c = 2 * (R.sa14 c * c.r 5) := by
    rw [R.E14_5_eq, R.gr14_5_eq]; push_cast; rfl
  have h5 := (A.E14_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.sa14 c * (ω 5 - c.a 5) = 2 * (R.sa14 c * c.r 5) * xiOf c ω 5 - R.sa14 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (273842668031 / 2 ^ 80 : ℝ) + (25773080624 + 25773080624 + 25773080624) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 15 组。 -/
theorem erow_le_15 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E15_c s) B B (G.E15_2 s) (G.E15_3 s) B (G.E15_5 s) B (xiOf c ω) ≤ (angOf ω).tg 15 := by
  have hm := edge15 (c := c) hb
  have hcE := (A.E15_c h).1
  have ec : R.E15_c c = R.t15 c - R.loss15 c - R.eps c - R.de c - (R.sa15 c * c.r 2 + R.sa15 c * c.r 3 + R.sa15 c * c.r 5) := by
    rw [R.E15_c_eq, R.gr15_2_eq, R.gr15_3_eq, R.gr15_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e2 : R.E15_2 c = 2 * (R.sa15 c * c.r 2) := by
    rw [R.E15_2_eq, R.gr15_2_eq]; push_cast; rfl
  have h2 := (A.E15_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.sa15 c * (ω 2 - c.a 2) = 2 * (R.sa15 c * c.r 2) * xiOf c ω 2 - R.sa15 c * c.r 2 := by
    rw [d2]; ring
  have e3 : R.E15_3 c = 2 * (R.sa15 c * c.r 3) := by
    rw [R.E15_3_eq, R.gr15_3_eq]; push_cast; rfl
  have h3 := (A.E15_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.sa15 c * (ω 3 - c.a 3) = 2 * (R.sa15 c * c.r 3) * xiOf c ω 3 - R.sa15 c * c.r 3 := by
    rw [d3]; ring
  have e5 : R.E15_5 c = 2 * (R.sa15 c * c.r 5) := by
    rw [R.E15_5_eq, R.gr15_5_eq]; push_cast; rfl
  have h5 := (A.E15_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.sa15 c * (ω 5 - c.a 5) = 2 * (R.sa15 c * c.r 5) * xiOf c ω 5 - R.sa15 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (273842668031 / 2 ^ 80 : ℝ) + (25773080624 + 25773080624 + 25773080624) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 16 组。 -/
theorem erow_le_16 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E16_c s) B B (G.E16_2 s) (G.E16_3 s) B (G.E16_5 s) B (xiOf c ω) ≤ (angOf ω).tg 16 := by
  have hm := edge16 (c := c) hb
  have hcE := (A.E16_c h).1
  have ec : R.E16_c c = R.t16 c - R.loss16 c - R.eps c - R.de c - (R.ns16 c * c.r 2 + R.sa16 c * c.r 3 + R.sa16 c * c.r 5) := by
    rw [R.E16_c_eq, R.gr16_2_eq, R.gr16_3_eq, R.gr16_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e2 : R.E16_2 c = 2 * (R.ns16 c * c.r 2) := by
    rw [R.E16_2_eq, R.gr16_2_eq]; push_cast; rfl
  have h2 := (A.E16_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.ns16 c * (ω 2 - c.a 2) = 2 * (R.ns16 c * c.r 2) * xiOf c ω 2 - R.ns16 c * c.r 2 := by
    rw [d2]; ring
  have e3 : R.E16_3 c = 2 * (R.sa16 c * c.r 3) := by
    rw [R.E16_3_eq, R.gr16_3_eq]; push_cast; rfl
  have h3 := (A.E16_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.sa16 c * (ω 3 - c.a 3) = 2 * (R.sa16 c * c.r 3) * xiOf c ω 3 - R.sa16 c * c.r 3 := by
    rw [d3]; ring
  have e5 : R.E16_5 c = 2 * (R.sa16 c * c.r 5) := by
    rw [R.E16_5_eq, R.gr16_5_eq]; push_cast; rfl
  have h5 := (A.E16_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.sa16 c * (ω 5 - c.a 5) = 2 * (R.sa16 c * c.r 5) * xiOf c ω 5 - R.sa16 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (273842668031 / 2 ^ 80 : ℝ) + (25773080624 + 25773080624 + 25773080624) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

/-- 第 17 组。 -/
theorem erow_le_17 (_hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω)
    (hr : ∀ j, 0 < c.r j) :
    rowVal (G.E17_c s) B B (G.E17_2 s) (G.E17_3 s) B (G.E17_5 s) B (xiOf c ω) ≤ (angOf ω).tg 17 := by
  have hm := edge17 (c := c) hb
  have hcE := (A.E17_c h).1
  have ec : R.E17_c c = R.t17 c - R.loss17 c - R.eps c - R.de c - (R.sa17 c * c.r 2 + R.ns17 c * c.r 3 + R.sa17 c * c.r 5) := by
    rw [R.E17_c_eq, R.gr17_2_eq, R.gr17_3_eq, R.gr17_5_eq]; rfl
  rw [ec] at hcE
  have hc := (abs_le.mp hcE).2
  have e2 : R.E17_2 c = 2 * (R.sa17 c * c.r 2) := by
    rw [R.E17_2_eq, R.gr17_2_eq]; push_cast; rfl
  have h2 := (A.E17_2 h).1; rw [e2] at h2
  have m2 := mul_xi_le h2 (xi_mem hb hr 2)
  have d2 := xi_delta (ω := ω) hr 2
  have q2 : R.sa17 c * (ω 2 - c.a 2) = 2 * (R.sa17 c * c.r 2) * xiOf c ω 2 - R.sa17 c * c.r 2 := by
    rw [d2]; ring
  have e3 : R.E17_3 c = 2 * (R.ns17 c * c.r 3) := by
    rw [R.E17_3_eq, R.gr17_3_eq]; push_cast; rfl
  have h3 := (A.E17_3 h).1; rw [e3] at h3
  have m3 := mul_xi_le h3 (xi_mem hb hr 3)
  have d3 := xi_delta (ω := ω) hr 3
  have q3 : R.ns17 c * (ω 3 - c.a 3) = 2 * (R.ns17 c * c.r 3) * xiOf c ω 3 - R.ns17 c * c.r 3 := by
    rw [d3]; ring
  have e5 : R.E17_5 c = 2 * (R.sa17 c * c.r 5) := by
    rw [R.E17_5_eq, R.gr17_5_eq]; push_cast; rfl
  have h5 := (A.E17_5 h).1; rw [e5] at h5
  have m5 := mul_xi_le h5 (xi_mem hb hr 5)
  have d5 := xi_delta (ω := ω) hr 5
  have q5 : R.sa17 c * (ω 5 - c.a 5) = 2 * (R.sa17 c * c.r 5) * xiOf c ω 5 - R.sa17 c * c.r 5 := by
    rw [d5]; ring
  have hB : toR B = 0 := toR_B
  unfold rowVal
  simp only [hB, zero_mul, add_zero]
  have hbud : (273842668031 / 2 ^ 80 : ℝ) + (25773080624 + 25773080624 + 25773080624) / 2 ^ 80 ≤ R.eps c + R.de c := by
    simp only [R.eps, R.de]; norm_num
  linarith

end Sphere.Work.M723

