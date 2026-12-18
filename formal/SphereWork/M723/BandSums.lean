import SphereWork.M723.BandSpec
import SphereWork.M723.Height

/-! # M723：次数段中十八组求和的实数语义（生成）

`ŷ_g = ⌊q_g^(a-1) 2^64 / 2^(p(a-1))⌋ / 2^64`；`S`、`E_j`、范数 `nrm` 都是带重数的组和。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open G

/-- 十八个支撑分量。 -/
def qOf (d : Bd) : Fin 18 → ℕ := ![d.q0, d.q1, d.q2, d.q3, d.q4, d.q5, d.q6, d.q7, d.q8, d.q9, d.q10, d.q11, d.q12, d.q13, d.q14, d.q15, d.q16, d.q17]

/-- 组 `g` 的权重分子。 -/
def yN (d : Bd) (a : ℕ) (g : Fin 18) : ℕ :=
  Nat.shiftRight (Nat.shiftLeft (Nat.pow (qOf d g) (Nat.sub a 1)) 64) (Nat.mul d.p (Nat.sub a 1))

/-- 组 `g` 的权重 `ŷ_g`（未乘重数）。 -/
def yR (d : Bd) (a : ℕ) (g : Fin 18) : ℝ := (yN d a g : ℝ) / 2 ^ 64

lemma yR_nonneg (d : Bd) (a : ℕ) (g : Fin 18) : 0 ≤ yR d a g := by unfold yR; positivity

/-- 十八项求和展开。 -/
lemma sum18 (F : Fin 18 → ℝ) : ∑ g, F g = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 + F 16 + F 17 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring

lemma wR_vals : wR 0 = 1 ∧ wR 1 = 1 ∧ wR 2 = 1 ∧ wR 3 = 1 ∧ wR 4 = 2 ∧ wR 5 = 2 ∧ wR 6 = 2 ∧ wR 7 = 2 ∧ wR 8 = 2 ∧ wR 9 = 2 ∧ wR 10 = 2 ∧ wR 11 = 2 ∧ wR 12 = 2 ∧ wR 13 = 2 ∧ wR 14 = 1 ∧ wR 15 = 1 ∧ wR 16 = 1 ∧ wR 17 = 1 := by
  simp [wR, Ang.wt]

section
variable (s : St) (cx : Cx) (il ih : ℕ) (cube : Bool) (a : ℕ) (d : Bd)

lemma bk_Y0_eq : bk_Y0 s cx il ih cube a d = yN d a 0 := rfl
lemma bk_Y1_eq : bk_Y1 s cx il ih cube a d = yN d a 1 := rfl
lemma bk_Y2_eq : bk_Y2 s cx il ih cube a d = yN d a 2 := rfl
lemma bk_Y3_eq : bk_Y3 s cx il ih cube a d = yN d a 3 := rfl
lemma bk_Y4_eq : bk_Y4 s cx il ih cube a d = 2 * yN d a 4 := rfl
lemma bk_Y5_eq : bk_Y5 s cx il ih cube a d = 2 * yN d a 5 := rfl
lemma bk_Y6_eq : bk_Y6 s cx il ih cube a d = 2 * yN d a 6 := rfl
lemma bk_Y7_eq : bk_Y7 s cx il ih cube a d = 2 * yN d a 7 := rfl
lemma bk_Y8_eq : bk_Y8 s cx il ih cube a d = 2 * yN d a 8 := rfl
lemma bk_Y9_eq : bk_Y9 s cx il ih cube a d = 2 * yN d a 9 := rfl
lemma bk_Y10_eq : bk_Y10 s cx il ih cube a d = 2 * yN d a 10 := rfl
lemma bk_Y11_eq : bk_Y11 s cx il ih cube a d = 2 * yN d a 11 := rfl
lemma bk_Y12_eq : bk_Y12 s cx il ih cube a d = 2 * yN d a 12 := rfl
lemma bk_Y13_eq : bk_Y13 s cx il ih cube a d = 2 * yN d a 13 := rfl
lemma bk_Y14_eq : bk_Y14 s cx il ih cube a d = yN d a 14 := rfl
lemma bk_Y15_eq : bk_Y15 s cx il ih cube a d = yN d a 15 := rfl
lemma bk_Y16_eq : bk_Y16 s cx il ih cube a d = yN d a 16 := rfl
lemma bk_Y17_eq : bk_Y17 s cx il ih cube a d = yN d a 17 := rfl

lemma bk_Y0_real : ((bk_Y0 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 0 := by
  rw [bk_Y0_eq, yR]; field_simp
lemma bk_Y1_real : ((bk_Y1 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 1 := by
  rw [bk_Y1_eq, yR]; field_simp
lemma bk_Y2_real : ((bk_Y2 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 2 := by
  rw [bk_Y2_eq, yR]; field_simp
lemma bk_Y3_real : ((bk_Y3 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 3 := by
  rw [bk_Y3_eq, yR]; field_simp
lemma bk_Y4_real : ((bk_Y4 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 4 := by
  rw [bk_Y4_eq, yR]; push_cast; field_simp
lemma bk_Y5_real : ((bk_Y5 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 5 := by
  rw [bk_Y5_eq, yR]; push_cast; field_simp
lemma bk_Y6_real : ((bk_Y6 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 6 := by
  rw [bk_Y6_eq, yR]; push_cast; field_simp
lemma bk_Y7_real : ((bk_Y7 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 7 := by
  rw [bk_Y7_eq, yR]; push_cast; field_simp
lemma bk_Y8_real : ((bk_Y8 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 8 := by
  rw [bk_Y8_eq, yR]; push_cast; field_simp
lemma bk_Y9_real : ((bk_Y9 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 9 := by
  rw [bk_Y9_eq, yR]; push_cast; field_simp
lemma bk_Y10_real : ((bk_Y10 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 10 := by
  rw [bk_Y10_eq, yR]; push_cast; field_simp
lemma bk_Y11_real : ((bk_Y11 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 11 := by
  rw [bk_Y11_eq, yR]; push_cast; field_simp
lemma bk_Y12_real : ((bk_Y12 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 12 := by
  rw [bk_Y12_eq, yR]; push_cast; field_simp
lemma bk_Y13_real : ((bk_Y13 s cx il ih cube a d : ℕ) : ℝ) = 2 * 2 ^ 64 * yR d a 13 := by
  rw [bk_Y13_eq, yR]; push_cast; field_simp
lemma bk_Y14_real : ((bk_Y14 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 14 := by
  rw [bk_Y14_eq, yR]; field_simp
lemma bk_Y15_real : ((bk_Y15 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 15 := by
  rw [bk_Y15_eq, yR]; field_simp
lemma bk_Y16_real : ((bk_Y16 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 16 := by
  rw [bk_Y16_eq, yR]; field_simp
lemma bk_Y17_real : ((bk_Y17 s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * yR d a 17 := by
  rw [bk_Y17_eq, yR]; field_simp

lemma bk_S_real : ((bk_S s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * ∑ g, wR g * yR d a g := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  rw [sum18, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17]
  unfold bk_S; simp only [Nat.add_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; ring

lemma bk_E0_real : ((bk_E0 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 0 * yR d a 0 * toR (E0_c s) + wR 1 * yR d a 1 * toR (E1_c s) + wR 2 * yR d a 2 * toR (E2_c s) + wR 3 * yR d a 3 * toR (E3_c s) + wR 4 * yR d a 4 * toR (E4_c s) + wR 5 * yR d a 5 * toR (E5_c s) + wR 6 * yR d a 6 * toR (E6_c s) + wR 7 * yR d a 7 * toR (E7_c s) + wR 8 * yR d a 8 * toR (E8_c s) + wR 9 * yR d a 9 * toR (E9_c s) + wR 10 * yR d a 10 * toR (E10_c s) + wR 11 * yR d a 11 * toR (E11_c s) + wR 12 * yR d a 12 * toR (E12_c s) + wR 13 * yR d a 13 * toR (E13_c s) + wR 14 * yR d a 14 * toR (E14_c s) + wR 15 * yR d a 15 * toR (E15_c s) + wR 16 * yR d a 16 * toR (E16_c s) + wR 17 * yR d a 17 * toR (E17_c s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17]
  unfold bk_E0 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E1_real : ((bk_E1 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 0 * yR d a 0 * toR (E0_0 s) + wR 4 * yR d a 4 * toR (E4_0 s) + wR 5 * yR d a 5 * toR (E5_0 s) + wR 6 * yR d a 6 * toR (E6_0 s) + wR 7 * yR d a 7 * toR (E7_0 s) + wR 10 * yR d a 10 * toR (E10_0 s) + wR 11 * yR d a 11 * toR (E11_0 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w0, w4, w5, w6, w7, w10, w11]
  unfold bk_E1 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E2_real : ((bk_E2 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 1 * yR d a 1 * toR (E1_1 s) + wR 4 * yR d a 4 * toR (E4_1 s) + wR 5 * yR d a 5 * toR (E5_1 s) + wR 8 * yR d a 8 * toR (E8_1 s) + wR 9 * yR d a 9 * toR (E9_1 s) + wR 12 * yR d a 12 * toR (E12_1 s) + wR 13 * yR d a 13 * toR (E13_1 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w1, w4, w5, w8, w9, w12, w13]
  unfold bk_E2 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E3_real : ((bk_E3 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 2 * yR d a 2 * toR (E2_2 s) + wR 6 * yR d a 6 * toR (E6_2 s) + wR 7 * yR d a 7 * toR (E7_2 s) + wR 12 * yR d a 12 * toR (E12_2 s) + wR 13 * yR d a 13 * toR (E13_2 s) + wR 14 * yR d a 14 * toR (E14_2 s) + wR 15 * yR d a 15 * toR (E15_2 s) + wR 16 * yR d a 16 * toR (E16_2 s) + wR 17 * yR d a 17 * toR (E17_2 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w2, w6, w7, w12, w13, w14, w15, w16, w17]
  unfold bk_E3 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E4_real : ((bk_E4 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 3 * yR d a 3 * toR (E3_3 s) + wR 8 * yR d a 8 * toR (E8_3 s) + wR 9 * yR d a 9 * toR (E9_3 s) + wR 10 * yR d a 10 * toR (E10_3 s) + wR 11 * yR d a 11 * toR (E11_3 s) + wR 14 * yR d a 14 * toR (E14_3 s) + wR 15 * yR d a 15 * toR (E15_3 s) + wR 16 * yR d a 16 * toR (E16_3 s) + wR 17 * yR d a 17 * toR (E17_3 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w3, w8, w9, w10, w11, w14, w15, w16, w17]
  unfold bk_E4 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E5_real : ((bk_E5 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 4 * yR d a 4 * toR (E4_4 s) + wR 5 * yR d a 5 * toR (E5_4 s) + wR 6 * yR d a 6 * toR (E6_4 s) + wR 7 * yR d a 7 * toR (E7_4 s) + wR 10 * yR d a 10 * toR (E10_4 s) + wR 11 * yR d a 11 * toR (E11_4 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w4, w5, w6, w7, w10, w11]
  unfold bk_E5 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E6_real : ((bk_E6 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 4 * yR d a 4 * toR (E4_5 s) + wR 5 * yR d a 5 * toR (E5_5 s) + wR 10 * yR d a 10 * toR (E10_5 s) + wR 11 * yR d a 11 * toR (E11_5 s) + wR 12 * yR d a 12 * toR (E12_5 s) + wR 13 * yR d a 13 * toR (E13_5 s) + wR 14 * yR d a 14 * toR (E14_5 s) + wR 15 * yR d a 15 * toR (E15_5 s) + wR 16 * yR d a 16 * toR (E16_5 s) + wR 17 * yR d a 17 * toR (E17_5 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w4, w5, w10, w11, w12, w13, w14, w15, w16, w17]
  unfold bk_E6 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_E7_real : ((bk_E7 s cx il ih cube a d : ℕ) : ℝ) - (B : ℝ) * ((bk_S s cx il ih cube a d : ℕ) : ℝ) =
    2 ^ 128 * (wR 4 * yR d a 4 * toR (E4_6 s) + wR 5 * yR d a 5 * toR (E5_6 s) + wR 8 * yR d a 8 * toR (E8_6 s) + wR 9 * yR d a 9 * toR (E9_6 s) + wR 12 * yR d a 12 * toR (E12_6 s) + wR 13 * yR d a 13 * toR (E13_6 s)) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  simp only [w4, w5, w8, w9, w12, w13]
  unfold bk_E7 bk_S; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [bk_Y0_real, bk_Y1_real, bk_Y2_real, bk_Y3_real, bk_Y4_real, bk_Y5_real, bk_Y6_real, bk_Y7_real, bk_Y8_real, bk_Y9_real, bk_Y10_real, bk_Y11_real, bk_Y12_real, bk_Y13_real, bk_Y14_real, bk_Y15_real, bk_Y16_real, bk_Y17_real]; simp only [toR]; ring

lemma bk_nrm_real : ((bk_nrm s cx il ih cube a d : ℕ) : ℝ) = ∑ g, wR g * ((qOf d g : ℝ) ^ (a - 1) * qOf d g) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := wR_vals
  rw [sum18, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17]
  unfold bk_nrm bk_Q0 bk_Q1 bk_Q2 bk_Q3 bk_Q4 bk_Q5 bk_Q6 bk_Q7 bk_Q8 bk_Q9 bk_Q10 bk_Q11 bk_Q12 bk_Q13 bk_Q14 bk_Q15 bk_Q16 bk_Q17 bk_a1
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, qOf]; push_cast; simp

end

end Sphere.Work.M723
