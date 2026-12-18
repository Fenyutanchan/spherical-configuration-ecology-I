import SphereTasks.Part5
import SphereWork.M529.Numeric.M523.Jet3

namespace Sphere.Work.M523

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks Filter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private lemma m_pow_3 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 3 = (3 : ℝ) * m ^ 2 + (1 : ℝ) * m + (-1 / 3 : ℝ) := by linarith only [hm_eq]
private lemma m_pow_4 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 4 = (10 : ℝ) * m ^ 2 + (8 / 3 : ℝ) * m + (-1 : ℝ) := by
  calc m ^ 4 = m * m ^ 3 := by ring
    _ = m * ((3 : ℝ) * m ^ 2 + (1 : ℝ) * m + (-1 / 3 : ℝ)) := by rw [m_pow_3 hm_eq]
    _ = (10 : ℝ) * m ^ 2 + (8 / 3 : ℝ) * m + (-1 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_5 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 5 = (98 / 3 : ℝ) * m ^ 2 + (9 : ℝ) * m + (-10 / 3 : ℝ) := by
  calc m ^ 5 = m * m ^ 4 := by ring
    _ = m * ((10 : ℝ) * m ^ 2 + (8 / 3 : ℝ) * m + (-1 : ℝ)) := by rw [m_pow_4 hm_eq]
    _ = (98 / 3 : ℝ) * m ^ 2 + (9 : ℝ) * m + (-10 / 3 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_6 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 6 = (107 : ℝ) * m ^ 2 + (88 / 3 : ℝ) * m + (-98 / 9 : ℝ) := by
  calc m ^ 6 = m * m ^ 5 := by ring
    _ = m * ((98 / 3 : ℝ) * m ^ 2 + (9 : ℝ) * m + (-10 / 3 : ℝ)) := by rw [m_pow_5 hm_eq]
    _ = (107 : ℝ) * m ^ 2 + (88 / 3 : ℝ) * m + (-98 / 9 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_7 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 7 = (1051 / 3 : ℝ) * m ^ 2 + (865 / 9 : ℝ) * m + (-107 / 3 : ℝ) := by
  calc m ^ 7 = m * m ^ 6 := by ring
    _ = m * ((107 : ℝ) * m ^ 2 + (88 / 3 : ℝ) * m + (-98 / 9 : ℝ)) := by rw [m_pow_6 hm_eq]
    _ = (1051 / 3 : ℝ) * m ^ 2 + (865 / 9 : ℝ) * m + (-107 / 3 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_8 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 8 = (10324 / 9 : ℝ) * m ^ 2 + (944 / 3 : ℝ) * m + (-1051 / 9 : ℝ) := by
  calc m ^ 8 = m * m ^ 7 := by ring
    _ = m * ((1051 / 3 : ℝ) * m ^ 2 + (865 / 9 : ℝ) * m + (-107 / 3 : ℝ)) := by rw [m_pow_7 hm_eq]
    _ = (10324 / 9 : ℝ) * m ^ 2 + (944 / 3 : ℝ) * m + (-1051 / 9 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_9 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 9 = (3756 : ℝ) * m ^ 2 + (3091 / 3 : ℝ) * m + (-10324 / 27 : ℝ) := by
  calc m ^ 9 = m * m ^ 8 := by ring
    _ = m * ((10324 / 9 : ℝ) * m ^ 2 + (944 / 3 : ℝ) * m + (-1051 / 9 : ℝ)) := by rw [m_pow_8 hm_eq]
    _ = (3756 : ℝ) * m ^ 2 + (3091 / 3 : ℝ) * m + (-10324 / 27 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_10 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 10 = (36895 / 3 : ℝ) * m ^ 2 + (91088 / 27 : ℝ) * m + (-1252 : ℝ) := by
  calc m ^ 10 = m * m ^ 9 := by ring
    _ = m * ((3756 : ℝ) * m ^ 2 + (3091 / 3 : ℝ) * m + (-10324 / 27 : ℝ)) := by rw [m_pow_9 hm_eq]
    _ = (36895 / 3 : ℝ) * m ^ 2 + (91088 / 27 : ℝ) * m + (-1252 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_11 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 11 = (1087253 / 27 : ℝ) * m ^ 2 + (33139 / 3 : ℝ) * m + (-36895 / 9 : ℝ) := by
  calc m ^ 11 = m * m ^ 10 := by ring
    _ = m * ((36895 / 3 : ℝ) * m ^ 2 + (91088 / 27 : ℝ) * m + (-1252 : ℝ)) := by rw [m_pow_10 hm_eq]
    _ = (1087253 / 27 : ℝ) * m ^ 2 + (33139 / 3 : ℝ) * m + (-36895 / 9 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_12 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 12 = (1186670 / 9 : ℝ) * m ^ 2 + (976568 / 27 : ℝ) * m + (-1087253 / 81 : ℝ) := by
  calc m ^ 12 = m * m ^ 11 := by ring
    _ = m * ((1087253 / 27 : ℝ) * m ^ 2 + (33139 / 3 : ℝ) * m + (-36895 / 9 : ℝ)) := by rw [m_pow_11 hm_eq]
    _ = (1186670 / 9 : ℝ) * m ^ 2 + (976568 / 27 : ℝ) * m + (-1087253 / 81 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_13 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 13 = (11656598 / 27 : ℝ) * m ^ 2 + (9592777 / 81 : ℝ) * m + (-1186670 / 27 : ℝ) := by
  calc m ^ 13 = m * m ^ 12 := by ring
    _ = m * ((1186670 / 9 : ℝ) * m ^ 2 + (976568 / 27 : ℝ) * m + (-1087253 / 81 : ℝ)) := by rw [m_pow_12 hm_eq]
    _ = (11656598 / 27 : ℝ) * m ^ 2 + (9592777 / 81 : ℝ) * m + (-1186670 / 27 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_14 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 14 = (114502159 / 81 : ℝ) * m ^ 2 + (3489976 / 9 : ℝ) * m + (-11656598 / 81 : ℝ) := by
  calc m ^ 14 = m * m ^ 13 := by ring
    _ = m * ((11656598 / 27 : ℝ) * m ^ 2 + (9592777 / 81 : ℝ) * m + (-1186670 / 27 : ℝ)) := by rw [m_pow_13 hm_eq]
    _ = (114502159 / 81 : ℝ) * m ^ 2 + (3489976 / 9 : ℝ) * m + (-11656598 / 81 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_15 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 15 = (124972087 / 27 : ℝ) * m ^ 2 + (102845561 / 81 : ℝ) * m + (-114502159 / 243 : ℝ) := by
  calc m ^ 15 = m * m ^ 14 := by ring
    _ = m * ((114502159 / 81 : ℝ) * m ^ 2 + (3489976 / 9 : ℝ) * m + (-11656598 / 81 : ℝ)) := by rw [m_pow_14 hm_eq]
    _ = (124972087 / 27 : ℝ) * m ^ 2 + (102845561 / 81 : ℝ) * m + (-114502159 / 243 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_16 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 16 = (1227594344 / 81 : ℝ) * m ^ 2 + (1010246624 / 243 : ℝ) * m + (-124972087 / 81 : ℝ) := by
  calc m ^ 16 = m * m ^ 15 := by ring
    _ = m * ((124972087 / 27 : ℝ) * m ^ 2 + (102845561 / 81 : ℝ) * m + (-114502159 / 243 : ℝ)) := by rw [m_pow_15 hm_eq]
    _ = (1227594344 / 81 : ℝ) * m ^ 2 + (1010246624 / 243 : ℝ) * m + (-124972087 / 81 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_17 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 17 = (12058595720 / 243 : ℝ) * m ^ 2 + (1102622257 / 81 : ℝ) * m + (-1227594344 / 243 : ℝ) := by
  calc m ^ 17 = m * m ^ 16 := by ring
    _ = m * ((1227594344 / 81 : ℝ) * m ^ 2 + (1010246624 / 243 : ℝ) * m + (-124972087 / 81 : ℝ)) := by rw [m_pow_16 hm_eq]
    _ = (12058595720 / 243 : ℝ) * m ^ 2 + (1102622257 / 81 : ℝ) * m + (-1227594344 / 243 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_18 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 18 = (1462357553 / 9 : ℝ) * m ^ 2 + (3610333792 / 81 : ℝ) * m + (-12058595720 / 729 : ℝ) := by
  calc m ^ 18 = m * m ^ 17 := by ring
    _ = m * ((12058595720 / 243 : ℝ) * m ^ 2 + (1102622257 / 81 : ℝ) * m + (-1227594344 / 243 : ℝ)) := by rw [m_pow_17 hm_eq]
    _ = (1462357553 / 9 : ℝ) * m ^ 2 + (3610333792 / 81 : ℝ) * m + (-12058595720 / 729 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_19 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 19 = (43093987723 / 81 : ℝ) * m ^ 2 + (106392366073 / 729 : ℝ) * m + (-1462357553 / 27 : ℝ) := by
  calc m ^ 19 = m * m ^ 18 := by ring
    _ = m * ((1462357553 / 9 : ℝ) * m ^ 2 + (3610333792 / 81 : ℝ) * m + (-12058595720 / 729 : ℝ)) := by rw [m_pow_18 hm_eq]
    _ = (43093987723 / 81 : ℝ) * m ^ 2 + (106392366073 / 729 : ℝ) * m + (-1462357553 / 27 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring
private lemma m_pow_20 {m : ℝ} (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    m ^ 20 = (1269930034594 / 729 : ℝ) * m ^ 2 + (38706915064 / 81 : ℝ) * m + (-43093987723 / 243 : ℝ) := by
  calc m ^ 20 = m * m ^ 19 := by ring
    _ = m * ((43093987723 / 81 : ℝ) * m ^ 2 + (106392366073 / 729 : ℝ) * m + (-1462357553 / 27 : ℝ)) := by rw [m_pow_19 hm_eq]
    _ = (1269930034594 / 729 : ℝ) * m ^ 2 + (38706915064 / 81 : ℝ) * m + (-43093987723 / 243 : ℝ) := by ring_nf; simp only [m_pow_3 hm_eq]; try ring

lemma isCodeRoot_facts (hM517 : M517) :
    (21013831273060308 / 100000000000000000 : ℝ) < codeM ∧
      codeM < (21013831273060309 / 100000000000000000 : ℝ) ∧
      3 * codeM ^ 3 - 9 * codeM ^ 2 - 3 * codeM + 1 = 0 := by
  have h := hM517.1
  unfold isCodeRoot at h
  refine ⟨?_, ?_, h.2.2⟩
  · linarith only [h.1]
  · linarith only [h.2.1]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]; ring

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    ⟪xyz x1 y1 z1, xyz x2 y2 z2⟫ = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [xyz, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x2 * x1 + y2 * y1 + z2 * z1 = x1 * x2 + y1 * y2 + z1 * z2
  ring

private lemma sum_pairs_7 (f : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 +
      f 3 4 + f 3 5 + f 3 6 +
      f 4 5 + f 4 6 + f 5 6 := by
  simp only [Fin.sum_univ_seven, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]
  norm_num; ring

private lemma polar_congr {z1 z2 a1 a2 : ℝ} (hz : z1 = z2) (ha : a1 = a2) :
    polar z1 a1 = polar z2 a2 := by rw [hz, ha]

private lemma vec3_eval (a b c : ℝ) :
    ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩

private lemma vec7_eval (a0 a1 a2 a3 a4 a5 a6 : E) :
    ![a0, a1, a2, a3, a4, a5, a6] 0 = a0 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 1 = a1 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 2 = a2 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 3 = a3 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 4 = a4 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 5 = a5 ∧
    ![a0, a1, a2, a3, a4, a5, a6] 6 = a6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def gapDepthLinFn (m ω v : ℝ) : ℝ := gapDepth m (2 * Real.pi / 3 + ω * v)

private lemma gapDepthLinFn_eq (m ω v : ℝ) :
    gapDepthLinFn m ω v =
      ((1 - m ^ 2) * (Real.cos (Real.pi / 3 + (ω / 2) * v) * Real.cos (Real.pi / 3 + (ω / 2) * v)) - m ^ 2) *
      (((1 - m ^ 2) * (Real.cos (Real.pi / 3 + (ω / 2) * v) * Real.cos (Real.pi / 3 + (ω / 2) * v)) + m ^ 2))⁻¹ := by
  unfold gapDepthLinFn gapDepth
  have harg : (2 * Real.pi / 3 + ω * v) / 2 = Real.pi / 3 + (ω / 2) * v := by ring
  rw [harg, div_eq_mul_inv]; simp only [sq]

lemma bDen0Ne (m : ℝ) (hm_pos : 0 < m) :
    ((1 - m ^ 2) * (Real.cos (Real.pi / 3) * Real.cos (Real.pi / 3)) + m ^ 2) ≠ 0 := by
  rw [Real.cos_pi_div_three]; nlinarith only [sq_nonneg m, hm_pos]

def bJetRaw (m : ℝ) (hm_pos : 0 < m) (ω : ℝ) :
    Jet3 (fun v =>
      ((1 - m ^ 2) * (Real.cos (Real.pi / 3 + (ω / 2) * v) * Real.cos (Real.pi / 3 + (ω / 2) * v)) - m ^ 2) *
      (((1 - m ^ 2) * (Real.cos (Real.pi / 3 + (ω / 2) * v) * Real.cos (Real.pi / 3 + (ω / 2) * v)) + m ^ 2))⁻¹) :=
  let hc := Jet3.cosLin (Real.pi / 3) (ω / 2)
  let ht := Jet3.smul (1 - m ^ 2) (hc.mul hc)
  (ht.sub (Jet3.const (m ^ 2))).mul ((ht.add (Jet3.const (m ^ 2))).inv (bDen0Ne m hm_pos))

def bJet (m : ℝ) (hm_pos : 0 < m) (ω : ℝ) : Jet3 (gapDepthLinFn m ω) :=
  Jet3.congr (fun v => (gapDepthLinFn_eq m ω v).symm) (bJetRaw m hm_pos ω)

lemma bJet_eq (m : ℝ) (hm_pos : 0 < m) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (ω : ℝ) :
    (bJet m hm_pos ω).c0 = -m ^ 2 / 2 + m + 1 / 2 ∧
    (bJet m hm_pos ω).c1 = (m / 3 - 1 / 3) * Real.sqrt 3 * ω ∧
    (bJet m hm_pos ω).c2 = (-m / 3 - 1) * ω ^ 2 ∧
    (bJet m hm_pos ω).c3 = (m ^ 2 - 7 * m / 3 - 4 / 3) * Real.sqrt 3 * ω ^ 3 := by
  set s3 := Real.sqrt 3
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]

  have hc0 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs0 : Real.sin (Real.pi / 3) = s3 / 2 := Real.sin_pi_div_three
  have hden_pos : (1 - m ^ 2) * (1 / 2 * (1 / 2)) + m ^ 2 = (1 + 3 * m ^ 2) / 4 := by ring
  dsimp only [bJet, Jet3.congr, bJetRaw, Jet3.mul, Jet3.inv, Jet3.add, Jet3.sub, Jet3.smul, Jet3.const, Jet3.cosLin]
  rw [hc0, hs0, hden_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; ring_nf; simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring
  · field_simp; ring_nf; simp only [hs3, m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring
  · field_simp; ring_nf; simp only [hs3, m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring
  · field_simp; ring_nf; simp only [hs3, hs3_3, m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring

def negbJet (m : ℝ) (hm_pos : 0 < m) (ω : ℝ) : Jet3 (fun v => -gapDepthLinFn m ω v) :=
  (bJet m hm_pos ω).neg

lemma sq_negb_pos (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (ω : ℝ) :
    0 < ((Jet3.const 1).sub ((negbJet m hm_pos ω).mul (negbJet m hm_pos ω))).c0 := by
  have hb := (bJet_eq m hm_pos hm_eq ω).1
  change 0 < 1 - (-(bJet m hm_pos ω).c0 * -(bJet m hm_pos ω).c0)
  rw [hb]

  have hid : 1 - (-(-m ^ 2 / 2 + m + 1 / 2) * -(-m ^ 2 / 2 + m + 1 / 2)) =
      (16 * m ^ 2 * (1 - m ^ 2)) / (1 + 3 * m ^ 2) ^ 2 := by
    field_simp; ring_nf; simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring
  rw [hid]
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith only [hm_pos, hm_lt]
  positivity

def sbJet (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (ω : ℝ) :
    Jet3 (fun v => Real.sqrt (1 - (-gapDepthLinFn m ω v) ^ 2)) :=
  let nb := negbJet m hm_pos ω
  let jom := (Jet3.const 1).sub (nb.mul nb)
  Jet3.congr (fun v => by simp only [sq]) (jom.sqrt (sq_negb_pos m hm_pos hm_lt hm_eq ω))

lemma sbJet_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (ω : ℝ) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    (sbJet m hm_pos hm_lt hm_eq ω).c0 = (-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r ∧
    (sbJet m hm_pos hm_lt hm_eq ω).c1 = (-m ^ 2 / 8 + m / 4 + 5 / 24) * r * s3 * ω ∧
    (sbJet m hm_pos hm_lt hm_eq ω).c2 = (3 * m ^ 2 / 16 - 5 * m / 8 + 29 / 48) * r * ω ^ 2 ∧
    (sbJet m hm_pos hm_lt hm_eq ω).c3 = (17 * m ^ 2 / 32 - 33 * m / 16 + 43 / 96) * r * s3 * ω ^ 3 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]

  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith only [hm_pos, hm_lt])

  have hb := bJet_eq m hm_pos hm_eq ω
  have h1 : 1 - (-(bJet m hm_pos ω).c0 * -(bJet m hm_pos ω).c0) =
      ((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ^ 2 := by
    rw [hb.1, mul_pow, hr2]; ring_nf; simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; try ring
  have hc0_pos : 0 < (-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r := by
    have : 0 < -3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4 := by nlinarith only [hm_pos, hm_lt]
    exact mul_pos this hr_pos
  have hsq_eq : Real.sqrt (1 - (-(bJet m hm_pos ω).c0 * -(bJet m hm_pos ω).c0)) =
      (-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r := by
    rw [h1, Real.sqrt_sq hc0_pos.le]
  dsimp only [sbJet, Jet3.congr, Jet3.sqrt, Jet3.sub, Jet3.mul, Jet3.const, negbJet, Jet3.neg]
  have hden1 : 2 * ((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ≠ 0 := (mul_pos (by norm_num) hc0_pos).ne'
  have hden2 : 4 * ((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ^ 2 * ((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) (pow_pos hc0_pos 2)) hc0_pos).ne'
  have hden3 : 8 * (((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ^ 2) ^ 2 * ((-3 * m ^ 2 / 4 + 5 * m / 2 + 1 / 4) * r) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) (pow_pos (pow_pos hc0_pos 2) 2)) hc0_pos).ne'
  refine ⟨hsq_eq, ?_, ?_, ?_⟩
  · rw [hsq_eq, div_eq_iff hden1, hb.1, hb.2.1]
    simp only [show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
    ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring
  · rw [hsq_eq, h1, div_eq_iff hden2, hb.1, hb.2.1, hb.2.2.1]
    simp only [show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
    ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring
  · rw [hsq_eq, h1, div_eq_iff hden3, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    simp only [show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
    ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring

structure PtJet (f : ℝ → E) where
  jx : Jet3 (fun v => f v 0)
  jy : Jet3 (fun v => f v 1)
  jz : Jet3 (fun v => f v 2)

def dotJet {f g : ℝ → E} (P : PtJet f) (Q : PtJet g) : Jet3 (fun v => ⟪f v, g v⟫) :=
  Jet3.congr (fun v => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring) (((P.jx.mul Q.jx).add (P.jy.mul Q.jy)).add (P.jz.mul Q.jz))

def polarConstPt (m θ ω v : ℝ) : E := polar m (θ + ω * v)

def polarConstPtJet (m θ ω : ℝ) : PtJet (polarConstPt m θ ω) :=
  let r := Real.sqrt (1 - m ^ 2)
  ⟨Jet3.congr (fun v => rfl) ((Jet3.cosLin θ ω).smul r),
   Jet3.congr (fun v => rfl) ((Jet3.sinLin θ ω).smul r),
   Jet3.congr (fun v => rfl) (Jet3.const m)⟩

def polarNegbPt (m w_b θ ω v : ℝ) : E := polar (-gapDepthLinFn m w_b v) (θ + ω * v)

def polarNegbPtJet (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2)
    (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (w_b θ ω : ℝ) :
    PtJet (polarNegbPt m w_b θ ω) :=
  let jsq := sbJet m hm_pos hm_lt hm_eq w_b
  ⟨Jet3.congr (fun v => rfl) (jsq.mul (Jet3.cosLin θ ω)),
   Jet3.congr (fun v => rfl) (jsq.mul (Jet3.sinLin θ ω)),
   Jet3.congr (fun v => rfl) (negbJet m hm_pos w_b)⟩

def p0Fn (_ : ℝ) : E := xyz 0 0 1
def p1Fn (m v : ℝ) : E := polarConstPt m 0 0 v
def p2Fn (m v : ℝ) : E := polarNegbPt m 2 (Real.pi / 3) 1 v
def p3Fn (m v : ℝ) : E := polarConstPt m (2 * Real.pi / 3) 2 v
def p4Fn (m v : ℝ) : E := polarNegbPt m (-1) Real.pi (3 / 2) v
def p5Fn (m v : ℝ) : E := polarConstPt m (4 * Real.pi / 3) 1 v
def p6Fn (m v : ℝ) : E := polarNegbPt m (-1) (5 * Real.pi / 3) (1 / 2) v

private lemma gapLine_pts_eq (m v : ℝ) :
    gapLine m v 0 = p0Fn v ∧
    gapLine m v 1 = p1Fn m v ∧
    gapLine m v 2 = p2Fn m v ∧
    gapLine m v 3 = p3Fn m v ∧
    gapLine m v 4 = p4Fn m v ∧
    gapLine m v 5 = p5Fn m v ∧
    gapLine m v 6 = p6Fn m v := by
  unfold gapLine gapPoints p0Fn p1Fn p2Fn p3Fn p4Fn p5Fn p6Fn polarConstPt polarNegbPt gapDepthLinFn
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · apply polar_congr <;> ring
  · apply polar_congr
    · congr 2 <;> ring
    · ring
  · trivial
  · apply polar_congr
    · congr 2 <;> ring
    · ring
  · apply polar_congr <;> ring
  · apply polar_congr
    · congr 2 <;> ring
    · ring

def pt0Jet : PtJet p0Fn :=
  ⟨Jet3.congr (fun _ => rfl) (Jet3.const 0),
   Jet3.congr (fun _ => rfl) (Jet3.const 0),
   Jet3.congr (fun _ => rfl) (Jet3.const 1)⟩
def pt1Jet (m : ℝ) : PtJet (p1Fn m) := polarConstPtJet m 0 0
def pt2Jet (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) : PtJet (p2Fn m) :=
  polarNegbPtJet m hm_pos hm_lt hm_eq 2 (Real.pi / 3) 1
def pt3Jet (m : ℝ) : PtJet (p3Fn m) := polarConstPtJet m (2 * Real.pi / 3) 2
def pt4Jet (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) : PtJet (p4Fn m) :=
  polarNegbPtJet m hm_pos hm_lt hm_eq (-1) Real.pi (3 / 2)
def pt5Jet (m : ℝ) : PtJet (p5Fn m) := polarConstPtJet m (4 * Real.pi / 3) 1
def pt6Jet (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) : PtJet (p6Fn m) :=
  polarNegbPtJet m hm_pos hm_lt hm_eq (-1) (5 * Real.pi / 3) (1 / 2)


lemma pt0_eq :
    let s3 := Real.sqrt 3
    
    let J := pt0Jet
    J.jx.c0 = 0 ∧
    J.jx.c1 = 0 ∧
    J.jx.c2 = 0 ∧
    J.jx.c3 = 0 ∧
    J.jy.c0 = 0 ∧
    J.jy.c1 = 0 ∧
    J.jy.c2 = 0 ∧
    J.jy.c3 = 0 ∧
    J.jz.c0 = (1 : ℝ) ∧
    J.jz.c1 = 0 ∧
    J.jz.c2 = 0 ∧
    J.jz.c3 = 0 := by
  set s3 := Real.sqrt 3
  
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  
  
  
  
  

  
  
  dsimp only [pt0Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4]; try ring_nf;  ring)


lemma pt1_eq (m : ℝ) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt1Jet m
    J.jx.c0 = (1 : ℝ) * r ∧
    J.jx.c1 = 0 ∧
    J.jx.c2 = 0 ∧
    J.jx.c3 = 0 ∧
    J.jy.c0 = 0 ∧
    J.jy.c1 = 0 ∧
    J.jy.c2 = 0 ∧
    J.jy.c3 = 0 ∧
    J.jz.c0 = (1 : ℝ) * m ∧
    J.jz.c1 = 0 ∧
    J.jz.c2 = 0 ∧
    J.jz.c3 = 0 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  
  
  
  
  

  
  
  dsimp only [pt1Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4]; try ring_nf;  ring)


lemma pt2_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt2Jet m hm_pos hm_lt hm_eq
    J.jx.c0 = (1 / 8 : ℝ) * r + (5 / 4 : ℝ) * m * r + (-3 / 8 : ℝ) * m ^ 2 * r ∧
    J.jx.c1 = (1 / 12 : ℝ) * s3 * r + (-1 : ℝ) * m * s3 * r + (1 / 4 : ℝ) * m ^ 2 * s3 * r ∧
    J.jx.c2 = (-1 / 6 : ℝ) * r + (-4 : ℝ) * m * r + (3 / 2 : ℝ) * m ^ 2 * r ∧
    J.jx.c3 = (-7 / 3 : ℝ) * s3 * r + (-4 : ℝ) * m * s3 * r + (1 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c0 = (1 / 8 : ℝ) * s3 * r + (5 / 4 : ℝ) * m * s3 * r + (-3 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c1 = (3 / 4 : ℝ) * r + (2 : ℝ) * m * r + (-3 / 4 : ℝ) * m ^ 2 * r ∧
    J.jy.c2 = (3 / 2 : ℝ) * s3 * r + (-2 : ℝ) * m * s3 * r + (1 / 2 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c3 = (7 : ℝ) * r + (-32 : ℝ) * m * r + (9 : ℝ) * m ^ 2 * r ∧
    J.jz.c0 = (-1 / 2 : ℝ) + (-1 : ℝ) * m + (1 / 2 : ℝ) * m ^ 2 ∧
    J.jz.c1 = (2 / 3 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 ∧
    J.jz.c2 = (4 : ℝ) + (4 / 3 : ℝ) * m ∧
    J.jz.c3 = (32 / 3 : ℝ) * s3 + (56 / 3 : ℝ) * m * s3 + (-8 : ℝ) * m ^ 2 * s3 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]

  have hb := bJet_eq m hm_pos hm_eq 2
  have hsb := sbJet_eq m hm_pos hm_lt hm_eq 2
  dsimp only [pt2Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pt3_eq (m : ℝ) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt3Jet m
    J.jx.c0 = (-1 / 2 : ℝ) * r ∧
    J.jx.c1 = (-1 : ℝ) * s3 * r ∧
    J.jx.c2 = (2 : ℝ) * r ∧
    J.jx.c3 = (4 : ℝ) * s3 * r ∧
    J.jy.c0 = (1 / 2 : ℝ) * s3 * r ∧
    J.jy.c1 = (-1 : ℝ) * r ∧
    J.jy.c2 = (-2 : ℝ) * s3 * r ∧
    J.jy.c3 = (4 : ℝ) * r ∧
    J.jz.c0 = (1 : ℝ) * m ∧
    J.jz.c1 = 0 ∧
    J.jz.c2 = 0 ∧
    J.jz.c3 = 0 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  
  
  
  
  

  
  
  dsimp only [pt3Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4]; try ring_nf;  ring)


lemma pt4_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt4Jet m hm_pos hm_lt hm_eq
    J.jx.c0 = (-1 / 4 : ℝ) * r + (-5 / 2 : ℝ) * m * r + (3 / 4 : ℝ) * m ^ 2 * r ∧
    J.jx.c1 = (5 / 24 : ℝ) * s3 * r + (1 / 4 : ℝ) * m * s3 * r + (-1 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jx.c2 = (-1 / 24 : ℝ) * r + (25 / 4 : ℝ) * m * r + (-15 / 8 : ℝ) * m ^ 2 * r ∧
    J.jx.c3 = (-23 / 24 : ℝ) * s3 * r + (-15 / 4 : ℝ) * m * s3 * r + (11 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c0 = 0 ∧
    J.jy.c1 = (-3 / 8 : ℝ) * r + (-15 / 4 : ℝ) * m * r + (9 / 8 : ℝ) * m ^ 2 * r ∧
    J.jy.c2 = (5 / 8 : ℝ) * s3 * r + (3 / 4 : ℝ) * m * s3 * r + (-3 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c3 = (-15 / 8 : ℝ) * r + (45 / 4 : ℝ) * m * r + (-27 / 8 : ℝ) * m ^ 2 * r ∧
    J.jz.c0 = (-1 / 2 : ℝ) + (-1 : ℝ) * m + (1 / 2 : ℝ) * m ^ 2 ∧
    J.jz.c1 = (-1 / 3 : ℝ) * s3 + (1 / 3 : ℝ) * m * s3 ∧
    J.jz.c2 = (1 : ℝ) + (1 / 3 : ℝ) * m ∧
    J.jz.c3 = (-4 / 3 : ℝ) * s3 + (-7 / 3 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]

  have hb := bJet_eq m hm_pos hm_eq (-1)
  have hsb := sbJet_eq m hm_pos hm_lt hm_eq (-1)
  dsimp only [pt4Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pt5_eq (m : ℝ) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt5Jet m
    J.jx.c0 = (-1 / 2 : ℝ) * r ∧
    J.jx.c1 = (1 / 2 : ℝ) * s3 * r ∧
    J.jx.c2 = (1 / 2 : ℝ) * r ∧
    J.jx.c3 = (-1 / 2 : ℝ) * s3 * r ∧
    J.jy.c0 = (-1 / 2 : ℝ) * s3 * r ∧
    J.jy.c1 = (-1 / 2 : ℝ) * r ∧
    J.jy.c2 = (1 / 2 : ℝ) * s3 * r ∧
    J.jy.c3 = (1 / 2 : ℝ) * r ∧
    J.jz.c0 = (1 : ℝ) * m ∧
    J.jz.c1 = 0 ∧
    J.jz.c2 = 0 ∧
    J.jz.c3 = 0 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  
  
  
  
  

  
  
  dsimp only [pt5Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4]; try ring_nf;  ring)


lemma pt6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) :
    let s3 := Real.sqrt 3
    let r := Real.sqrt (1 - m ^ 2)
    let J := pt6Jet m hm_pos hm_lt hm_eq
    J.jx.c0 = (1 / 8 : ℝ) * r + (5 / 4 : ℝ) * m * r + (-3 / 8 : ℝ) * m ^ 2 * r ∧
    J.jx.c1 = (-1 / 24 : ℝ) * s3 * r + (1 / 2 : ℝ) * m * s3 * r + (-1 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jx.c2 = (-1 / 24 : ℝ) * r + (-1 : ℝ) * m * r + (3 / 8 : ℝ) * m ^ 2 * r ∧
    J.jx.c3 = (7 / 24 : ℝ) * s3 * r + (1 / 2 : ℝ) * m * s3 * r + (-1 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c0 = (-1 / 8 : ℝ) * s3 * r + (-5 / 4 : ℝ) * m * s3 * r + (3 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c1 = (3 / 8 : ℝ) * r + (1 : ℝ) * m * r + (-3 / 8 : ℝ) * m ^ 2 * r ∧
    J.jy.c2 = (-3 / 8 : ℝ) * s3 * r + (1 / 2 : ℝ) * m * s3 * r + (-1 / 8 : ℝ) * m ^ 2 * s3 * r ∧
    J.jy.c3 = (7 / 8 : ℝ) * r + (-4 : ℝ) * m * r + (9 / 8 : ℝ) * m ^ 2 * r ∧
    J.jz.c0 = (-1 / 2 : ℝ) + (-1 : ℝ) * m + (1 / 2 : ℝ) * m ^ 2 ∧
    J.jz.c1 = (-1 / 3 : ℝ) * s3 + (1 / 3 : ℝ) * m * s3 ∧
    J.jz.c2 = (1 : ℝ) + (1 / 3 : ℝ) * m ∧
    J.jz.c3 = (-4 / 3 : ℝ) * s3 + (-7 / 3 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3 := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]

  have hb := bJet_eq m hm_pos hm_eq (-1)
  have hsb := sbJet_eq m hm_pos hm_lt hm_eq (-1)
  dsimp only [pt6Jet, polarConstPtJet, polarNegbPtJet, Jet3.congr, Jet3.mul, Jet3.smul, Jet3.const, Jet3.neg, negbJet, Jet3.cosLin, Jet3.sinLin]
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi, Real.sin_pi, cos_four_pi_div_three, sin_four_pi_div_three, cos_five_pi_div_three, sin_five_pi_div_three, show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


def g0_0 (m : ℝ) : ℝ := (1 : ℝ) * m
def A1_0 (m : ℝ) : ℝ := (1 : ℝ) + (2 : ℝ) * m + (1 : ℝ) * m ^ 2
def A0_0 (m : ℝ) : ℝ := (-9 / 2 : ℝ) + (-10 : ℝ) * m + (9 / 2 : ℝ) * m ^ 2
def B2_0 (m s3 : ℝ) : ℝ := (2 / 27 : ℝ) * s3 + (4 / 9 : ℝ) * m * s3 + (2 / 3 : ℝ) * m ^ 2 * s3
def B1_0 (m s3 : ℝ) : ℝ := (1 : ℝ) * s3 + (2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3
def B0_0 (m s3 : ℝ) : ℝ := (-13 / 6 : ℝ) * s3 + (-16 / 3 : ℝ) * m * s3 + (3 / 2 : ℝ) * m ^ 2 * s3


def g0_1 (m : ℝ) : ℝ := (-1 / 2 : ℝ) + (3 / 2 : ℝ) * m ^ 2
def A1_1 (m : ℝ) : ℝ := (6 : ℝ) * m + (18 : ℝ) * m ^ 2
def A0_1 (m : ℝ) : ℝ := (3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2
def B2_1 (m s3 : ℝ) : ℝ := (-10 / 3 : ℝ) * s3 + (8 : ℝ) * m * s3 + (30 : ℝ) * m ^ 2 * s3
def B1_1 (m s3 : ℝ) : ℝ := (-2 : ℝ) * m * s3 + (-6 : ℝ) * m ^ 2 * s3
def B0_1 (m s3 : ℝ) : ℝ := (1 / 2 : ℝ) * s3 + (-1 / 2 : ℝ) * m ^ 2 * s3


def g0_2 (m : ℝ) : ℝ := (-1 / 2 : ℝ) + (-1 : ℝ) * m + (1 / 2 : ℝ) * m ^ 2
def A1_2 (m : ℝ) : ℝ := (1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2
def A0_2 (m : ℝ) : ℝ := (3 : ℝ) + (1 : ℝ) * m
def B2_2 (m s3 : ℝ) : ℝ := (4 / 27 : ℝ) * s3 + (-4 / 9 : ℝ) * m * s3
def B1_2 (m s3 : ℝ) : ℝ := (1 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3
def B0_2 (m s3 : ℝ) : ℝ := (4 / 3 : ℝ) * s3 + (7 / 3 : ℝ) * m * s3 + (-1 : ℝ) * m ^ 2 * s3


def g0_3 (m : ℝ) : ℝ := (-1 / 2 : ℝ) + (-2 : ℝ) * m + (3 / 2 : ℝ) * m ^ 2
def A1_3 (m : ℝ) : ℝ := (-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2
def A0_3 (m : ℝ) : ℝ := (-1 : ℝ) + (9 : ℝ) * m
def B2_3 (m s3 : ℝ) : ℝ := (40 / 9 : ℝ) * s3 + (-12 : ℝ) * m * s3 + (-44 : ℝ) * m ^ 2 * s3
def B1_3 (m s3 : ℝ) : ℝ := (8 / 3 : ℝ) * s3 + (-6 : ℝ) * m * s3 + (-22 : ℝ) * m ^ 2 * s3
def B0_3 (m s3 : ℝ) : ℝ := (-1 / 3 : ℝ) * s3 + (1 : ℝ) * m * s3 + (-2 : ℝ) * m ^ 2 * s3


lemma pair_0_1_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt1Jet m)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt1_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_0_2_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt2Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_2 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((2 / 3 : ℝ) + (-4 / 3 : ℝ) * m + (2 / 3 : ℝ) * m ^ 2) * s + ((2 : ℝ) + (2 / 3 : ℝ) * m) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((16 / 81 : ℝ) * s3 + (-16 / 27 : ℝ) * m * s3) * s ^ 2 + ((4 / 3 : ℝ) * s3 + (-8 / 9 : ℝ) * m * s3 + (-4 / 9 : ℝ) * m ^ 2 * s3) * s + ((16 / 9 : ℝ) * s3 + (28 / 9 : ℝ) * m * s3 + (-4 / 3 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt2_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_2]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_0_3_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt3Jet m)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt3_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_0_4_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt4Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_2 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 / 6 : ℝ) + (-1 / 3 : ℝ) * m + (1 / 6 : ℝ) * m ^ 2) * s + ((1 / 2 : ℝ) + (1 / 6 : ℝ) * m) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-2 / 81 : ℝ) * s3 + (2 / 27 : ℝ) * m * s3) * s ^ 2 + ((-1 / 6 : ℝ) * s3 + (1 / 9 : ℝ) * m * s3 + (1 / 18 : ℝ) * m ^ 2 * s3) * s + ((-2 / 9 : ℝ) * s3 + (-7 / 18 : ℝ) * m * s3 + (1 / 6 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt4_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_2]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_0_5_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt5Jet m)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt5_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_0_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt0Jet) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_2 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 / 6 : ℝ) + (-1 / 3 : ℝ) * m + (1 / 6 : ℝ) * m ^ 2) * s + ((1 / 2 : ℝ) + (1 / 6 : ℝ) * m) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-2 / 81 : ℝ) * s3 + (2 / 27 : ℝ) * m * s3) * s ^ 2 + ((-1 / 6 : ℝ) * s3 + (1 / 9 : ℝ) * m * s3 + (1 / 18 : ℝ) * m ^ 2 * s3) * s + ((-2 / 9 : ℝ) * s3 + (-7 / 18 : ℝ) * m * s3 + (1 / 6 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt0_eq
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_2]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_1_2_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt1Jet m) (pt2Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt1_eq m
  have hj := pt2_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_1_3_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt1Jet m) (pt3Jet m)
    J.c0 = g0_1 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((4 : ℝ) * m + (12 : ℝ) * m ^ 2) * s + ((1 : ℝ) + (-1 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-40 / 9 : ℝ) * s3 + (32 / 3 : ℝ) * m * s3 + (40 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((-8 / 3 : ℝ) * m * s3 + (-8 : ℝ) * m ^ 2 * s3) * s + ((2 / 3 : ℝ) * s3 + (-2 / 3 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt1_eq m
  have hj := pt3_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_1]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_1_4_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt1Jet m) (pt4Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_3 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((-1 / 3 : ℝ) + (1 : ℝ) * m + (4 : ℝ) * m ^ 2) * s + ((1 / 12 : ℝ) + (3 : ℝ) * m + (-3 / 4 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-20 / 27 : ℝ) * s3 + (2 : ℝ) * m * s3 + (22 / 3 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((-1 / 9 : ℝ) * s3 + (1 : ℝ) * m * s3 + (2 / 3 : ℝ) * m ^ 2 * s3) * s + ((-7 / 36 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (1 / 12 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt1_eq m
  have hj := pt4_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_3]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_1_5_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt1Jet m) (pt5Jet m)
    J.c0 = g0_1 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 : ℝ) * m + (3 : ℝ) * m ^ 2) * s + ((1 / 4 : ℝ) + (-1 / 4 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((5 / 9 : ℝ) * s3 + (-4 / 3 : ℝ) * m * s3 + (-5 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((1 / 3 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3) * s + ((-1 / 12 : ℝ) * s3 + (1 / 12 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt1_eq m
  have hj := pt5_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_1]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_1_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt1Jet m) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt1_eq m
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_2_3_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt3Jet m)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt2_eq m hm_pos hm_lt hm_eq
  have hj := pt3_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_2_4_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt4Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 / 6 : ℝ) + (1 / 3 : ℝ) * m + (1 / 6 : ℝ) * m ^ 2) * s + ((-2 : ℝ) + (-19 / 6 : ℝ) * m + (3 / 2 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-1 / 81 : ℝ) * s3 + (-2 / 27 : ℝ) * m * s3 + (-1 / 9 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((5 / 6 : ℝ) * s3 + (11 / 9 : ℝ) * m * s3 + (-17 / 18 : ℝ) * m ^ 2 * s3) * s + ((-19 / 18 : ℝ) * s3 + (-65 / 18 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt2_eq m hm_pos hm_lt hm_eq
  have hj := pt4_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_2_5_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt5Jet m)
    J.c0 = g0_3 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((-4 / 3 : ℝ) + (4 : ℝ) * m + (16 : ℝ) * m ^ 2) * s + ((-7 / 6 : ℝ) + (3 : ℝ) * m + (3 / 2 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((160 / 27 : ℝ) * s3 + (-16 : ℝ) * m * s3 + (-176 / 3 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((26 / 9 : ℝ) * s3 + (-8 : ℝ) * m * s3 + (-70 / 3 : ℝ) * m ^ 2 * s3) * s + ((1 / 18 : ℝ) * s3 + (7 / 3 : ℝ) * m * s3 + (-13 / 6 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt2_eq m hm_pos hm_lt hm_eq
  have hj := pt5_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_3]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_2_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 / 6 : ℝ) + (1 / 3 : ℝ) * m + (1 / 6 : ℝ) * m ^ 2) * s + ((-2 : ℝ) + (-19 / 6 : ℝ) * m + (3 / 2 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-1 / 81 : ℝ) * s3 + (-2 / 27 : ℝ) * m * s3 + (-1 / 9 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((5 / 6 : ℝ) * s3 + (11 / 9 : ℝ) * m * s3 + (-17 / 18 : ℝ) * m ^ 2 * s3) * s + ((-19 / 18 : ℝ) * s3 + (-65 / 18 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt2_eq m hm_pos hm_lt hm_eq
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_3_4_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt3Jet m) (pt4Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt3_eq m
  have hj := pt4_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_3_5_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt3Jet m) (pt5Jet m)
    J.c0 = g0_1 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((1 : ℝ) * m + (3 : ℝ) * m ^ 2) * s + ((1 / 4 : ℝ) + (-1 / 4 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((5 / 9 : ℝ) * s3 + (-4 / 3 : ℝ) * m * s3 + (-5 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((1 / 3 : ℝ) * m * s3 + (1 : ℝ) * m ^ 2 * s3) * s + ((-1 / 12 : ℝ) * s3 + (1 / 12 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt3_eq m
  have hj := pt5_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_1]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_3_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt3Jet m) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_3 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((-1 / 3 : ℝ) + (1 : ℝ) * m + (4 : ℝ) * m ^ 2) * s + ((1 / 12 : ℝ) + (3 : ℝ) * m + (-3 / 4 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((-20 / 27 : ℝ) * s3 + (2 : ℝ) * m * s3 + (22 / 3 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((-1 / 9 : ℝ) * s3 + (1 : ℝ) * m * s3 + (2 / 3 : ℝ) * m ^ 2 * s3) * s + ((-7 / 36 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (1 / 12 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt3_eq m
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_3]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_4_5_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt4Jet m hm_pos hm_lt hm_eq) (pt5Jet m)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt4_eq m hm_pos hm_lt hm_eq
  have hj := pt5_eq m
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_4_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt4Jet m hm_pos hm_lt hm_eq) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((2 / 3 : ℝ) + (4 / 3 : ℝ) * m + (2 / 3 : ℝ) * m ^ 2) * s + ((-1 / 2 : ℝ) + (-11 / 3 : ℝ) * m + (3 / 2 : ℝ) * m ^ 2) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = ((8 / 81 : ℝ) * s3 + (16 / 27 : ℝ) * m * s3 + (8 / 9 : ℝ) * m ^ 2 * s3) * s ^ 2 + ((-2 / 3 : ℝ) * s3 + (-16 / 9 : ℝ) * m * s3 + (14 / 9 : ℝ) * m ^ 2 * s3) * s + ((-1 / 18 : ℝ) * s3 + (17 / 9 : ℝ) * m * s3 + (-1 / 2 : ℝ) * m ^ 2 * s3) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt4_eq m hm_pos hm_lt hm_eq
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


lemma pair_5_6_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2) (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0) (s : ℝ) :
    let s3 := Real.sqrt 3
    let J := dotJet (pt5Jet m) (pt6Jet m hm_pos hm_lt hm_eq)
    J.c0 = g0_0 m ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) ∧
    (J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6 = (0) * s ^ 2 + (0) * s + (0) := by
  set s3 := Real.sqrt 3
  set r := Real.sqrt (1 - m ^ 2)
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs3]
  have hs3_4 : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have hr2 : r ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith only [hm_pos, hm_lt])
  have hr3 : r ^ 3 = (1 - m ^ 2) * r := by rw [pow_succ, hr2]
  have hr4 : r ^ 4 = (1 - m ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr5 : r ^ 5 = (1 - m ^ 2) ^ 2 * r := by rw [pow_succ, hr4]
  have hr6 : r ^ 6 = (1 - m ^ 2) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]


  have hi := pt5_eq m
  have hj := pt6_eq m hm_pos hm_lt hm_eq
  dsimp only [dotJet, Jet3.congr, Jet3.add, Jet3.mul, g0_0]
  simp only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2,
      hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2,
      show Real.sqrt 3 = s3 from rfl, show Real.sqrt (1 - m ^ 2) = r from rfl]
  repeat' constructor
  all_goals (ring_nf; try simp only [hs3, hs3_3, hs3_4, hr2, hr3, hr4, hr5, hr6]; try ring_nf; try simp only [m_pow_20 hm_eq, m_pow_19 hm_eq, m_pow_18 hm_eq, m_pow_17 hm_eq, m_pow_16 hm_eq, m_pow_15 hm_eq, m_pow_14 hm_eq, m_pow_13 hm_eq, m_pow_12 hm_eq, m_pow_11 hm_eq, m_pow_10 hm_eq, m_pow_9 hm_eq, m_pow_8 hm_eq, m_pow_7 hm_eq, m_pow_6 hm_eq, m_pow_5 hm_eq, m_pow_4 hm_eq, m_pow_3 hm_eq]; ring)


private lemma expScaled_c2_div (s : ℝ) (hs : s ≠ 0) {g : ℝ → ℝ} (J : Jet3 g) :
    (Jet3.expScaled s hs J).c2 / 2 = ((J.c2 + s * J.c1 ^ 2) / 2) * Real.exp (s * J.c0) := by
  dsimp only [Jet3.expScaled]; ring

private lemma expScaled_c3_div (s : ℝ) (hs : s ≠ 0) {g : ℝ → ℝ} (J : Jet3 g) :
    (Jet3.expScaled s hs J).c3 / 6 = ((J.c3 + 3 * s * J.c1 * J.c2 + s ^ 2 * J.c1 ^ 3) / 6) * Real.exp (s * J.c0) := by
  dsimp only [Jet3.expScaled]; ring

def C2formula (m s : ℝ) : ℝ := (A1_0 m * s + A0_0 m) * Real.exp (g0_0 m * s) + (A1_1 m * s + A0_1 m) * Real.exp (g0_1 m * s) + (A1_2 m * s + A0_2 m) * Real.exp (g0_2 m * s) + (A1_3 m * s + A0_3 m) * Real.exp (g0_3 m * s)
def C3formula (m s : ℝ) : ℝ := (B2_0 m (Real.sqrt 3) * s ^ 2 + B1_0 m (Real.sqrt 3) * s + B0_0 m (Real.sqrt 3)) * Real.exp (g0_0 m * s) + (B2_1 m (Real.sqrt 3) * s ^ 2 + B1_1 m (Real.sqrt 3) * s + B0_1 m (Real.sqrt 3)) * Real.exp (g0_1 m * s) + (B2_2 m (Real.sqrt 3) * s ^ 2 + B1_2 m (Real.sqrt 3) * s + B0_2 m (Real.sqrt 3)) * Real.exp (g0_2 m * s) + (B2_3 m (Real.sqrt 3) * s ^ 2 + B1_3 m (Real.sqrt 3) * s + B0_3 m (Real.sqrt 3)) * Real.exp (g0_3 m * s)

lemma sevenCoef_eq (m : ℝ) (hm_pos : 0 < m) (hm_lt : m < 1 / 2)
    (hm_eq : 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1 = 0)
    (s : ℝ) (hs : s ≠ 0) :
    sevenCoef 2 s m = C2formula m s ∧ sevenCoef 3 s m = C3formula m s := by
  let J : Jet3 (fun v => Energy (dot (softExp s)) (gapLine m v)) :=
    Jet3.congr (fun v => by
      have hg := gapLine_pts_eq m v
      unfold Energy dot softExp
      rw [sum_pairs_7, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2]) ((((((((((((((((((((((Jet3.expScaled s hs (dotJet (pt0Jet) (pt1Jet m))).add (Jet3.expScaled s hs (dotJet (pt0Jet) (pt2Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt0Jet) (pt3Jet m)))).add (Jet3.expScaled s hs (dotJet (pt0Jet) (pt4Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt0Jet) (pt5Jet m)))).add (Jet3.expScaled s hs (dotJet (pt0Jet) (pt6Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt1Jet m) (pt2Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt1Jet m) (pt3Jet m)))).add (Jet3.expScaled s hs (dotJet (pt1Jet m) (pt4Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt1Jet m) (pt5Jet m)))).add (Jet3.expScaled s hs (dotJet (pt1Jet m) (pt6Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt3Jet m)))).add (Jet3.expScaled s hs (dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt4Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt5Jet m)))).add (Jet3.expScaled s hs (dotJet (pt2Jet m hm_pos hm_lt hm_eq) (pt6Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt3Jet m) (pt4Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt3Jet m) (pt5Jet m)))).add (Jet3.expScaled s hs (dotJet (pt3Jet m) (pt6Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt4Jet m hm_pos hm_lt hm_eq) (pt5Jet m)))).add (Jet3.expScaled s hs (dotJet (pt4Jet m hm_pos hm_lt hm_eq) (pt6Jet m hm_pos hm_lt hm_eq)))).add (Jet3.expScaled s hs (dotJet (pt5Jet m) (pt6Jet m hm_pos hm_lt hm_eq)))))
  have h2 := J.eq_iteratedDeriv_two
  have h3 := J.eq_iteratedDeriv_three
  unfold sevenCoef
  rw [h2, h3]
  norm_num [Nat.factorial]
  have hp_0_1 := pair_0_1_eq m hm_pos hm_lt hm_eq s
  have hp_0_2 := pair_0_2_eq m hm_pos hm_lt hm_eq s
  have hp_0_3 := pair_0_3_eq m hm_pos hm_lt hm_eq s
  have hp_0_4 := pair_0_4_eq m hm_pos hm_lt hm_eq s
  have hp_0_5 := pair_0_5_eq m hm_pos hm_lt hm_eq s
  have hp_0_6 := pair_0_6_eq m hm_pos hm_lt hm_eq s
  have hp_1_2 := pair_1_2_eq m hm_pos hm_lt hm_eq s
  have hp_1_3 := pair_1_3_eq m hm_pos hm_lt hm_eq s
  have hp_1_4 := pair_1_4_eq m hm_pos hm_lt hm_eq s
  have hp_1_5 := pair_1_5_eq m hm_pos hm_lt hm_eq s
  have hp_1_6 := pair_1_6_eq m hm_pos hm_lt hm_eq s
  have hp_2_3 := pair_2_3_eq m hm_pos hm_lt hm_eq s
  have hp_2_4 := pair_2_4_eq m hm_pos hm_lt hm_eq s
  have hp_2_5 := pair_2_5_eq m hm_pos hm_lt hm_eq s
  have hp_2_6 := pair_2_6_eq m hm_pos hm_lt hm_eq s
  have hp_3_4 := pair_3_4_eq m hm_pos hm_lt hm_eq s
  have hp_3_5 := pair_3_5_eq m hm_pos hm_lt hm_eq s
  have hp_3_6 := pair_3_6_eq m hm_pos hm_lt hm_eq s
  have hp_4_5 := pair_4_5_eq m hm_pos hm_lt hm_eq s
  have hp_4_6 := pair_4_6_eq m hm_pos hm_lt hm_eq s
  have hp_5_6 := pair_5_6_eq m hm_pos hm_lt hm_eq s
  dsimp only [J, Jet3.congr, Jet3.add]
  constructor
  · simp only [add_div, expScaled_c2_div, hp_0_1.1, hp_0_1.2.1, hp_0_1.2.2, hp_0_2.1, hp_0_2.2.1, hp_0_2.2.2, hp_0_3.1, hp_0_3.2.1, hp_0_3.2.2, hp_0_4.1, hp_0_4.2.1, hp_0_4.2.2, hp_0_5.1, hp_0_5.2.1, hp_0_5.2.2, hp_0_6.1, hp_0_6.2.1, hp_0_6.2.2, hp_1_2.1, hp_1_2.2.1, hp_1_2.2.2, hp_1_3.1, hp_1_3.2.1, hp_1_3.2.2, hp_1_4.1, hp_1_4.2.1, hp_1_4.2.2, hp_1_5.1, hp_1_5.2.1, hp_1_5.2.2, hp_1_6.1, hp_1_6.2.1, hp_1_6.2.2, hp_2_3.1, hp_2_3.2.1, hp_2_3.2.2, hp_2_4.1, hp_2_4.2.1, hp_2_4.2.2, hp_2_5.1, hp_2_5.2.1, hp_2_5.2.2, hp_2_6.1, hp_2_6.2.1, hp_2_6.2.2, hp_3_4.1, hp_3_4.2.1, hp_3_4.2.2, hp_3_5.1, hp_3_5.2.1, hp_3_5.2.2, hp_3_6.1, hp_3_6.2.1, hp_3_6.2.2, hp_4_5.1, hp_4_5.2.1, hp_4_5.2.2, hp_4_6.1, hp_4_6.2.1, hp_4_6.2.2, hp_5_6.1, hp_5_6.2.1, hp_5_6.2.2]
    simp only [mul_comm s (g0_0 m), mul_comm s (g0_1 m), mul_comm s (g0_2 m), mul_comm s (g0_3 m)]
    unfold C2formula A1_0 A0_0 A1_1 A0_1 A1_2 A0_2 A1_3 A0_3
    ring
  · simp only [add_div, expScaled_c3_div, hp_0_1.1, hp_0_1.2.1, hp_0_1.2.2, hp_0_2.1, hp_0_2.2.1, hp_0_2.2.2, hp_0_3.1, hp_0_3.2.1, hp_0_3.2.2, hp_0_4.1, hp_0_4.2.1, hp_0_4.2.2, hp_0_5.1, hp_0_5.2.1, hp_0_5.2.2, hp_0_6.1, hp_0_6.2.1, hp_0_6.2.2, hp_1_2.1, hp_1_2.2.1, hp_1_2.2.2, hp_1_3.1, hp_1_3.2.1, hp_1_3.2.2, hp_1_4.1, hp_1_4.2.1, hp_1_4.2.2, hp_1_5.1, hp_1_5.2.1, hp_1_5.2.2, hp_1_6.1, hp_1_6.2.1, hp_1_6.2.2, hp_2_3.1, hp_2_3.2.1, hp_2_3.2.2, hp_2_4.1, hp_2_4.2.1, hp_2_4.2.2, hp_2_5.1, hp_2_5.2.1, hp_2_5.2.2, hp_2_6.1, hp_2_6.2.1, hp_2_6.2.2, hp_3_4.1, hp_3_4.2.1, hp_3_4.2.2, hp_3_5.1, hp_3_5.2.1, hp_3_5.2.2, hp_3_6.1, hp_3_6.2.1, hp_3_6.2.2, hp_4_5.1, hp_4_5.2.1, hp_4_5.2.2, hp_4_6.1, hp_4_6.2.1, hp_4_6.2.2, hp_5_6.1, hp_5_6.2.1, hp_5_6.2.2]
    simp only [mul_comm s (g0_0 m), mul_comm s (g0_1 m), mul_comm s (g0_2 m), mul_comm s (g0_3 m)]
    unfold C3formula B2_0 B1_0 B0_0 B2_1 B1_1 B0_1 B2_2 B1_2 B0_2 B2_3 B1_3 B0_3
    ring


def d_1 (m : ℝ) : ℝ := g0_0 m - g0_1 m
def d_2 (m : ℝ) : ℝ := g0_0 m - g0_2 m
def d_3 (m : ℝ) : ℝ := g0_0 m - g0_3 m

def C2norm (m s : ℝ) : ℝ :=
  (A1_0 m * s + A0_0 m) +
  (A1_1 m * s + A0_1 m) * Real.exp (-(d_1 m * s)) +
  (A1_2 m * s + A0_2 m) * Real.exp (-(d_2 m * s)) +
  (A1_3 m * s + A0_3 m) * Real.exp (-(d_3 m * s))

def C2normDeriv (m s : ℝ) : ℝ :=
  A1_0 m +
  (A1_1 m - d_1 m * (A1_1 m * s + A0_1 m)) * Real.exp (-(d_1 m * s)) +
  (A1_2 m - d_2 m * (A1_2 m * s + A0_2 m)) * Real.exp (-(d_2 m * s)) +
  (A1_3 m - d_3 m * (A1_3 m * s + A0_3 m)) * Real.exp (-(d_3 m * s))

def D32norm (m s : ℝ) : ℝ :=
  (B2_0 m (Real.sqrt 3) * s ^ 2 + (B1_0 m (Real.sqrt 3) - 3 * A1_0 m) * s + (B0_0 m (Real.sqrt 3) - 3 * A0_0 m)) +
  (B2_1 m (Real.sqrt 3) * s ^ 2 + (B1_1 m (Real.sqrt 3) - 3 * A1_1 m) * s + (B0_1 m (Real.sqrt 3) - 3 * A0_1 m)) * Real.exp (-(d_1 m * s)) +
  (B2_2 m (Real.sqrt 3) * s ^ 2 + (B1_2 m (Real.sqrt 3) - 3 * A1_2 m) * s + (B0_2 m (Real.sqrt 3) - 3 * A0_2 m)) * Real.exp (-(d_2 m * s)) +
  (B2_3 m (Real.sqrt 3) * s ^ 2 + (B1_3 m (Real.sqrt 3) - 3 * A1_3 m) * s + (B0_3 m (Real.sqrt 3) - 3 * A0_3 m)) * Real.exp (-(d_3 m * s))

lemma C2formula_eq_mul_C2norm (m s : ℝ) :
    C2formula m s = Real.exp (g0_0 m * s) * C2norm m s := by
  unfold C2formula C2norm d_1 d_2 d_3
  have h1 : Real.exp (g0_1 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_1 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (g0_2 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_2 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (g0_3 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_3 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]; ring

lemma D32formula_eq_mul_D32norm (m s : ℝ) :
    C3formula m s - 3 * C2formula m s = Real.exp (g0_0 m * s) * D32norm m s := by
  unfold C3formula C2formula D32norm d_1 d_2 d_3
  have h1 : Real.exp (g0_1 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_1 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (g0_2 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_2 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (g0_3 m * s) = Real.exp (g0_0 m * s) * Real.exp (-((g0_0 m - g0_3 m) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]; ring

lemma hasDerivAt_C2norm (m s : ℝ) :
    HasDerivAt (C2norm m) (C2normDeriv m s) s := by
  have hd1 : HasDerivAt (fun t => Real.exp (-(d_1 m * t))) ((-d_1 m) * Real.exp (-(d_1 m * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-d_1 m)).exp
  have hd2 : HasDerivAt (fun t => Real.exp (-(d_2 m * t))) ((-d_2 m) * Real.exp (-(d_2 m * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-d_2 m)).exp
  have hd3 : HasDerivAt (fun t => Real.exp (-(d_3 m * t))) ((-d_3 m) * Real.exp (-(d_3 m * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-d_3 m)).exp
  have hl0 : HasDerivAt (fun t => A1_0 m * t + A0_0 m) (A1_0 m) s := by
    simpa using ((hasDerivAt_id s).const_mul (A1_0 m)).add_const (A0_0 m)
  have hl1 : HasDerivAt (fun t => A1_1 m * t + A0_1 m) (A1_1 m) s := by
    simpa using ((hasDerivAt_id s).const_mul (A1_1 m)).add_const (A0_1 m)
  have hl2 : HasDerivAt (fun t => A1_2 m * t + A0_2 m) (A1_2 m) s := by
    simpa using ((hasDerivAt_id s).const_mul (A1_2 m)).add_const (A0_2 m)
  have hl3 : HasDerivAt (fun t => A1_3 m * t + A0_3 m) (A1_3 m) s := by
    simpa using ((hasDerivAt_id s).const_mul (A1_3 m)).add_const (A0_3 m)
  have ht1 := hl1.fun_mul hd1
  have ht2 := hl2.fun_mul hd2
  have ht3 := hl3.fun_mul hd3
  have hall := ((hl0.fun_add ht1).fun_add ht2).fun_add ht3
  refine hall.congr_deriv ?_
  unfold C2normDeriv
  ring

lemma c2norm_tail_pos (hM517 : M517) {s : ℝ} (hs : 8 ≤ s) :
    0 < C2norm codeM s := by
  have hf := isCodeRoot_facts hM517
  set m := codeM
  have hm_lo : (21013831273060308 / 100000000000000000 : ℝ) < m := hf.1
  have hm_hi : m < (21013831273060309 / 100000000000000000 : ℝ) := hf.2.1
  unfold C2norm A1_0 A0_0 A1_1 A0_1 A1_2 A0_2 A1_3 A0_3
  have h0_c1 : (1 : ℝ) ≤ (1 : ℝ) + (2 : ℝ) * m + (1 : ℝ) * m ^ 2 := by nlinarith only [hm_lo]
  have h0_c0 : (-7 : ℝ) ≤ (-9 / 2 : ℝ) + (-10 : ℝ) * m + (9 / 2 : ℝ) * m ^ 2 := by nlinarith only [hm_lo, hm_hi]
  have h0_pos : 0 < ((1 : ℝ) + (2 : ℝ) * m + (1 : ℝ) * m ^ 2) * s +
      ((-9 / 2 : ℝ) + (-10 : ℝ) * m + (9 / 2 : ℝ) * m ^ 2) := by
    nlinarith only [h0_c1, h0_c0, hs]
  have h1_c1 : (2 : ℝ) ≤ (6 : ℝ) * m + (18 : ℝ) * m ^ 2 := by nlinarith only [hm_lo, hm_hi]
  have h1_c0 : (1 : ℝ) ≤ (3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2 := by nlinarith only [hm_lo, hm_hi]
  have h1_pos : 0 < ((6 : ℝ) * m + (18 : ℝ) * m ^ 2) * s + ((3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2) := by
    nlinarith only [h1_c1, h1_c0, hs]
  have h2_c1 : (1 / 2 : ℝ) ≤ (1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2 := by nlinarith only [hm_lo, hm_hi]
  have h2_c0 : (3 : ℝ) ≤ (3 : ℝ) + (1 : ℝ) * m := by linarith only [hm_lo]
  have h2_pos : 0 < ((1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2) * s + ((3 : ℝ) + (1 : ℝ) * m) := by
    nlinarith only [h2_c1, h2_c0, hs]
  have h3_c1 : (3 / 10 : ℝ) ≤ (-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2 := by nlinarith only [hm_lo, hm_hi]
  have h3_c0 : (4 / 5 : ℝ) ≤ (-1 : ℝ) + (9 : ℝ) * m := by linarith only [hm_lo]
  have h3_pos : 0 < ((-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2) * s + ((-1 : ℝ) + (9 : ℝ) * m) := by
    nlinarith only [h3_c1, h3_c0, hs]
  have he1 : 0 < Real.exp (-(d_1 m * s)) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(d_2 m * s)) := Real.exp_pos _
  have he3 : 0 < Real.exp (-(d_3 m * s)) := Real.exp_pos _
  nlinarith only [h0_pos, h1_pos, h2_pos, h3_pos, he1, he2, he3]

private lemma exp_neg_le_inv_poly {d s : ℝ} (hd : (16 / 25 : ℝ) ≤ d) (hs : 16 ≤ s) :
    Real.exp (-(d * s)) ≤ (1 / 150 : ℝ) := by
  have hu : (10 : ℝ) ≤ d * s := by nlinarith only [hd, hs]
  have he : 1 + d * s + (d * s) ^ 2 / 2 + (d * s) ^ 3 / 6 ≤ Real.exp (d * s) := by
    have h4 := Real.sum_le_exp_of_nonneg (by nlinarith only [hu] : 0 ≤ d * s) 4
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] using h4
  have h150 : (150 : ℝ) ≤ Real.exp (d * s) := by nlinarith only [he, hu]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h150)

lemma d32norm_tail_pos (hM517 : M517) {s : ℝ} (hs : 16 ≤ s) :
    0 < D32norm codeM s := by
  have hf := isCodeRoot_facts hM517
  set m := codeM
  have hm_lo : (21013831273060308 / 100000000000000000 : ℝ) < m := hf.1
  have hm_hi : m < (21013831273060309 / 100000000000000000 : ℝ) := hf.2.1
  set s3 := Real.sqrt 3
  have hs3_lo : (17320508 / 10000000 : ℝ) < s3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10000000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hs3_hi : s3 < (17320509 / 10000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320509 / 10000000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hd1 : (16 / 25 : ℝ) ≤ d_1 m := by unfold d_1 g0_0 g0_1; nlinarith only [hm_lo, hm_hi]
  have hd2 : (16 / 25 : ℝ) ≤ d_2 m := by unfold d_2 g0_0 g0_2; nlinarith only [hm_lo, hm_hi]
  have hd3 : (16 / 25 : ℝ) ≤ d_3 m := by unfold d_3 g0_0 g0_3; nlinarith only [hm_lo, hm_hi]
  have he1_ub : Real.exp (-(d_1 m * s)) ≤ 1 / 150 := exp_neg_le_inv_poly hd1 hs
  have he3_ub : Real.exp (-(d_3 m * s)) ≤ 1 / 150 := exp_neg_le_inv_poly hd3 hs
  have he1_pos : 0 < Real.exp (-(d_1 m * s)) := Real.exp_pos _
  have he2_pos : 0 < Real.exp (-(d_2 m * s)) := Real.exp_pos _
  have he3_pos : 0 < Real.exp (-(d_3 m * s)) := Real.exp_pos _
  unfold D32norm B2_0 B1_0 B0_0 A1_0 A0_0 B2_1 B1_1 B0_1 A1_1 A0_1 B2_2 B1_2 B0_2 A1_2 A0_2 B2_3 B1_3 B0_3 A1_3 A0_3
  have ha0 : (1 / 3 : ℝ) ≤ (2 / 27 : ℝ) * s3 + (4 / 9 : ℝ) * m * s3 + (2 / 3 : ℝ) * m ^ 2 * s3 := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hb0 : (-5 / 2 : ℝ) ≤ ((1 : ℝ) * s3 + (2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3) -
      3 * ((1 : ℝ) + (2 : ℝ) * m + (1 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hc0 : (13 : ℝ) ≤ ((-13 / 6 : ℝ) * s3 + (-16 / 3 : ℝ) * m * s3 + (3 / 2 : ℝ) * m ^ 2 * s3) -
      3 * ((-9 / 2 : ℝ) + (-10 : ℝ) * m + (9 / 2 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have h0_lb : (1 / 8 : ℝ) * s ^ 2 ≤
      (((2 / 27 : ℝ) * s3 + (4 / 9 : ℝ) * m * s3 + (2 / 3 : ℝ) * m ^ 2 * s3) * s ^ 2 +
       (((1 : ℝ) * s3 + (2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3) - 3 * ((1 : ℝ) + (2 : ℝ) * m + (1 : ℝ) * m ^ 2)) * s +
       (((-13 / 6 : ℝ) * s3 + (-16 / 3 : ℝ) * m * s3 + (3 / 2 : ℝ) * m ^ 2 * s3) - 3 * ((-9 / 2 : ℝ) + (-10 : ℝ) * m + (9 / 2 : ℝ) * m ^ 2))) := by
    nlinarith only [ha0, hb0, hc0, hs]
  have ha2 : (9 / 100 : ℝ) ≤ (4 / 27 : ℝ) * s3 + (-4 / 9 : ℝ) * m * s3 := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hb2 : (-1 / 2 : ℝ) ≤ ((1 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3) -
      3 * ((1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hc2 : (-7 : ℝ) ≤ ((4 / 3 : ℝ) * s3 + (7 / 3 : ℝ) * m * s3 + (-1 : ℝ) * m ^ 2 * s3) -
      3 * ((3 : ℝ) + (1 : ℝ) * m) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have h2_pos : 0 ≤
      (((4 / 27 : ℝ) * s3 + (-4 / 9 : ℝ) * m * s3) * s ^ 2 +
       (((1 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3) - 3 * ((1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2)) * s +
       (((4 / 3 : ℝ) * s3 + (7 / 3 : ℝ) * m * s3 + (-1 : ℝ) * m ^ 2 * s3) - 3 * ((3 : ℝ) + (1 : ℝ) * m))) := by
    nlinarith only [ha2, hb2, hc2, hs]
  have ha1 : (-3 / 5 : ℝ) ≤ (-10 / 3 : ℝ) * s3 + (8 : ℝ) * m * s3 + (30 : ℝ) * m ^ 2 * s3 := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hb1 : (-8 : ℝ) ≤ (-2 : ℝ) * m * s3 + (-6 : ℝ) * m ^ 2 * s3 - 3 * ((6 : ℝ) * m + (18 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hc1 : (-4 : ℝ) ≤ (1 / 2 : ℝ) * s3 + (-1 / 2 : ℝ) * m ^ 2 * s3 - 3 * ((3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have h1_neg_bd : -(12 / 10 : ℝ) * s ^ 2 ≤
      ((( (-10 / 3 : ℝ) * s3 + (8 : ℝ) * m * s3 + (30 : ℝ) * m ^ 2 * s3) * s ^ 2 +
       ((-2 : ℝ) * m * s3 + (-6 : ℝ) * m ^ 2 * s3 - 3 * ((6 : ℝ) * m + (18 : ℝ) * m ^ 2)) * s +
       ((1 / 2 : ℝ) * s3 + (-1 / 2 : ℝ) * m ^ 2 * s3 - 3 * ((3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2)))) := by
    nlinarith only [ha1, hb1, hc1, hs]
  have ha3 : (-1 / 10 : ℝ) ≤ (40 / 9 : ℝ) * s3 + (-12 : ℝ) * m * s3 + (-44 : ℝ) * m ^ 2 * s3 := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hb3 : (-1 / 2 : ℝ) ≤ ((8 / 3 : ℝ) * s3 + (-6 : ℝ) * m * s3 + (-22 : ℝ) * m ^ 2 * s3) -
      3 * ((-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have hc3 : (-4 : ℝ) ≤ ((-1 / 3 : ℝ) * s3 + (1 : ℝ) * m * s3 + (-2 : ℝ) * m ^ 2 * s3) -
      3 * ((-1 : ℝ) + (9 : ℝ) * m) := by
    nlinarith only [hm_lo, hm_hi, hs3_lo, hs3_hi]
  have h3_neg_bd : -(1 / 5 : ℝ) * s ^ 2 ≤
      ((( (40 / 9 : ℝ) * s3 + (-12 : ℝ) * m * s3 + (-44 : ℝ) * m ^ 2 * s3) * s ^ 2 +
       (((8 / 3 : ℝ) * s3 + (-6 : ℝ) * m * s3 + (-22 : ℝ) * m ^ 2 * s3) - 3 * ((-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2)) * s +
       (((-1 / 3 : ℝ) * s3 + (1 : ℝ) * m * s3 + (-2 : ℝ) * m ^ 2 * s3) - 3 * ((-1 : ℝ) + (9 : ℝ) * m)))) := by
    nlinarith only [ha3, hb3, hc3, hs]
  have ht1 : -(12 / 10 : ℝ) * s ^ 2 * (1 / 150) ≤
      ((( (-10 / 3 : ℝ) * s3 + (8 : ℝ) * m * s3 + (30 : ℝ) * m ^ 2 * s3) * s ^ 2 +
       ((-2 : ℝ) * m * s3 + (-6 : ℝ) * m ^ 2 * s3 - 3 * ((6 : ℝ) * m + (18 : ℝ) * m ^ 2)) * s +
       ((1 / 2 : ℝ) * s3 + (-1 / 2 : ℝ) * m ^ 2 * s3 - 3 * ((3 / 2 : ℝ) + (-3 / 2 : ℝ) * m ^ 2)))) * Real.exp (-(d_1 m * s)) := by
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith only [h1_neg_bd, he1_ub, he1_pos, hs2]
  have ht3 : -(1 / 5 : ℝ) * s ^ 2 * (1 / 150) ≤
      ((( (40 / 9 : ℝ) * s3 + (-12 : ℝ) * m * s3 + (-44 : ℝ) * m ^ 2 * s3) * s ^ 2 +
       (((8 / 3 : ℝ) * s3 + (-6 : ℝ) * m * s3 + (-22 : ℝ) * m ^ 2 * s3) - 3 * ((-2 : ℝ) + (6 : ℝ) * m + (24 : ℝ) * m ^ 2)) * s +
       (((-1 / 3 : ℝ) * s3 + (1 : ℝ) * m * s3 + (-2 : ℝ) * m ^ 2 * s3) - 3 * ((-1 : ℝ) + (9 : ℝ) * m)))) * Real.exp (-(d_3 m * s)) := by
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith only [h3_neg_bd, he3_ub, he3_pos, hs2]
  have ht2 : 0 ≤
      (((4 / 27 : ℝ) * s3 + (-4 / 9 : ℝ) * m * s3) * s ^ 2 +
       (((1 : ℝ) * s3 + (-2 / 3 : ℝ) * m * s3 + (-1 / 3 : ℝ) * m ^ 2 * s3) - 3 * ((1 : ℝ) + (-2 : ℝ) * m + (1 : ℝ) * m ^ 2)) * s +
       (((4 / 3 : ℝ) * s3 + (7 / 3 : ℝ) * m * s3 + (-1 : ℝ) * m ^ 2 * s3) - 3 * ((3 : ℝ) + (1 : ℝ) * m))) * Real.exp (-(d_2 m * s)) :=
    mul_nonneg h2_pos he2_pos.le
  nlinarith only [h0_lb, ht1, ht2, ht3, hs]

end
end Sphere.Work.M523
