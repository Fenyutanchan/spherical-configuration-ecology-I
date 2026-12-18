import SphereWork.M542.Contact

/-!
# M542：编码处步距二乘子公式的值

由 M535，编码处每个原子都满足 `firstVar + β_s ∑ edgeD (k, k+2) = 0`，故两原子势在步距二边上
取 `β = β_{s₁} + w β_{s₂}`、其余为零时，所有合力都没有切向分量。把点 0、1 的合力代入
`wA₀, wA₁, wB₀, wB₁` 的定义（近端乘子取零），四个值都等于 `β`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem firstVar_pot {s1 s2 w : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (Z v : Points 8) :
    firstVar (pot s1 s2 w) Z v = firstVar (softExp s1) Z v + w * firstVar (softExp s2) Z v := by
  have d0 : ∀ t, deriv (pot s1 s2 w) t = deriv (softExp s1) t + w * deriv (softExp s2) t := by
    intro t
    rw [(pot_hasDerivAt w hs1 hs2 t).deriv, deriv_softExp hs1, deriv_softExp hs2]; rfl
  unfold firstVar
  simp only [d0, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem sumA_edge (Y v : Points 8) :
    ∑ k, edgeD Y v k (k + 2) = edgeD Y v 0 2 + edgeD Y v 4 6 + (edgeD Y v 0 6 + edgeD Y v 2 4) +
      (edgeD Y v 1 3 + edgeD Y v 5 7) + (edgeD Y v 1 7 + edgeD Y v 3 5) := by
  rw [Fin.sum_univ_eight]
  simp only [show (0 : Fin 8) + 2 = 2 from rfl, show (1 : Fin 8) + 2 = 3 from rfl,
    show (2 : Fin 8) + 2 = 4 from rfl, show (3 : Fin 8) + 2 = 5 from rfl,
    show (4 : Fin 8) + 2 = 6 from rfl, show (5 : Fin 8) + 2 = 7 from rfl,
    show (6 : Fin 8) + 2 = 0 from rfl, show (7 : Fin 8) + 2 = 1 from rfl]
  rw [edgeD_symm Y v 6 0, edgeD_symm Y v 7 1]
  ring

section code
variable {s1 s2 w : ℝ} (hM535 : M535) (hs1 : 0 < s1) (hs2 : 0 < s2)
include hM535 hs1 hs2

/-- 编码处两原子势在步距二乘子 `β` 下的一阶式为零。 -/
theorem lagr1_code (v : Points 8) (hv : Tangent optEight v) :
    lagr1 (pot s1 s2 w) optEight
      (wmat (eightBeta s1 + w * eightBeta s2) (eightBeta s1 + w * eightBeta s2)
        (eightBeta s1 + w * eightBeta s2) (eightBeta s1 + w * eightBeta s2) 0 0 0) v = 0 := by
  have e1 := (hM535 s1 hs1).2.2.1 v hv
  have e2 := (hM535 s2 hs2).2.2.1 v hv
  unfold lagr1
  rw [wmat_sum, firstVar_pot hs1.ne' hs2.ne']
  rw [sumA_edge] at e1 e2
  linear_combination e1 + w * e2

/-- 编码处合力的切向分量为零。 -/
theorem force_code (i : Fin 8) (t : E) (ht : ⟪optEight i, t⟫ = 0) :
    ⟪t, force optEight (cc (pot s1 s2 w) optEight
      (wmat (eightBeta s1 + w * eightBeta s2) (eightBeta s1 + w * eightBeta s2)
        (eightBeta s1 + w * eightBeta s2) (eightBeta s1 + w * eightBeta s2) 0 0 0)) i⟫ = 0 := by
  set v : Points 8 := fun j => if j = i then t else 0 with hv
  have hvt : Tangent optEight v := by
    intro j; simp only [hv]; split_ifs with h
    · rw [h]; exact ht
    · simp
  have h := lagr1_code hM535 hs1 hs2 (w := w) v hvt
  rw [lagr1_force _ _ _ (wmat_symm _ _ _ _ _ _ _)] at h
  rw [Fintype.sum_eq_single i (fun j hj => by simp [hv, hj])] at h
  simpa [hv] using h

end code

/-! ## 四个步距二乘子在编码处的值 -/

section values
variable {s1 s2 w : ℝ} (hM535 : M535) (hs1 : 0 < s1) (hs2 : 0 < s2)
include hM535 hs1 hs2

omit hM535 hs1 hs2 in
theorem code_ip02 : ⟪optEight 0, optEight 2⟫ = codeQ ∧ ⟪optEight 0, optEight 6⟫ = codeQ ∧
    ⟪optEight 1, optEight 3⟫ = codeQ ∧ ⟪optEight 1, optEight 7⟫ = codeQ := by
  obtain ⟨hzz, -, hz, hc⟩ := code_facts
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc, ip_ring8 hz hz hz hz hc, ip_ring8 hz hz hz hz hc,
    ip_ring8 hz hz hz hz hc]
  simp [tab, hzz]

omit hM535 hs1 hs2 in
theorem code_frames : ⟪zv (optEight 0), optEight 6⟫ = ⟪zv (optEight 0), optEight 2⟫ ∧
    ⟪fv (optEight 0), optEight 6⟫ = -⟪fv (optEight 0), optEight 2⟫ ∧
    ⟪zv (optEight 0), optEight 2⟫ ≠ 0 ∧ ⟪fv (optEight 0), optEight 2⟫ ≠ 0 ∧
    ⟪zv (optEight 1), optEight 7⟫ = ⟪zv (optEight 1), optEight 3⟫ ∧
    ⟪fv (optEight 1), optEight 7⟫ = -⟪fv (optEight 1), optEight 3⟫ ∧
    ⟪zv (optEight 1), optEight 3⟫ ≠ 0 ∧ ⟪fv (optEight 1), optEight 3⟫ ≠ 0 := by
  obtain ⟨-, -, -, hc⟩ := code_facts
  have hcs : cq ^ 2 + cq ^ 2 = 1 := hc
  have hz := zq_pos
  have hR := Rzq_pos
  have hq := one_sub_zq_pos
  rw [optEight_ring8, ip_zv02, ip_zv06, ip_fv02, ip_fv06, ip_zv13, ip_zv17, ip_fv13 hcs,
    ip_fv17 hcs]
  refine ⟨rfl, rfl, by positivity, by positivity, rfl, rfl, ?_, by positivity⟩
  have : 0 < zq * (1 - zq ^ 2) := by positivity
  linarith

/-- 编码处 `wA₀ = β`。 -/
theorem wA_code :
    wA0 (pot s1 s2 w) optEight codeQ 0 = eightBeta s1 + w * eightBeta s2 ∧
      wA1 (pot s1 s2 w) optEight codeQ 0 = eightBeta s1 + w * eightBeta s2 := by
  set β := eightBeta s1 + w * eightBeta s2
  set W := wmat β β β β 0 0 0 with hW
  obtain ⟨i02, i06, -, -⟩ := code_ip02
  obtain ⟨fz6, ff6, fz, ff, -⟩ := code_frames
  have hn := optEight_norm
  have tz := force_code hM535 hs1 hs2 (w := w) 0 (zv (optEight 0)) (zv_tangent (hn 0))
  have tf := force_code hM535 hs1 hs2 (w := w) 0 (fv (optEight 0)) (fv_tangent _)
  rw [← hW, force0_split] at tz tf
  have hr : cc (pot s1 s2 w) optEight W 0 1 • optEight 1 + cc (pot s1 s2 w) optEight W 0 3 •
      optEight 3 + cc (pot s1 s2 w) optEight W 0 4 • optEight 4 +
      cc (pot s1 s2 w) optEight W 0 5 • optEight 5 + cc (pot s1 s2 w) optEight W 0 7 •
      optEight 7 = rest0 (pot s1 s2 w) optEight 0 := by
    simp [cc, hW, wmat, rest0]
  have c2 : cc (pot s1 s2 w) optEight W 0 2 = deriv (pot s1 s2 w) codeQ + β := by
    simp [cc, hW, wmat, i02]
  have c6 : cc (pot s1 s2 w) optEight W 0 6 = deriv (pot s1 s2 w) codeQ + β := by
    simp [cc, hW, wmat, i06]
  rw [hr, c2, c6] at tz tf
  simp only [inner_add_right, real_inner_smul_right, fz6, ff6] at tz tf
  have hS : S0 (pot s1 s2 w) optEight 0 = 2 * (deriv (pot s1 s2 w) codeQ + β) := by
    unfold S0; field_simp; linarith
  have hD : D0 (pot s1 s2 w) optEight 0 = 0 := by
    unfold D0
    have : ⟪fv (optEight 0), rest0 (pot s1 s2 w) optEight 0⟫ = 0 := by linarith
    rw [this]; simp
  unfold wA0 wA1
  rw [hS, hD]
  constructor <;> ring

/-- 编码处 `wB₀ = β`。 -/
theorem wB_code :
    wB0 (pot s1 s2 w) optEight codeQ 0 = eightBeta s1 + w * eightBeta s2 ∧
      wB1 (pot s1 s2 w) optEight codeQ 0 = eightBeta s1 + w * eightBeta s2 := by
  set β := eightBeta s1 + w * eightBeta s2
  set W := wmat β β β β 0 0 0 with hW
  obtain ⟨-, -, i13, i17⟩ := code_ip02
  obtain ⟨-, -, -, -, fz7, ff7, fz, ff⟩ := code_frames
  have hn := optEight_norm
  have tz := force_code hM535 hs1 hs2 (w := w) 1 (zv (optEight 1)) (zv_tangent (hn 1))
  have tf := force_code hM535 hs1 hs2 (w := w) 1 (fv (optEight 1)) (fv_tangent _)
  rw [← hW, force1_split] at tz tf
  have hr : cc (pot s1 s2 w) optEight W 1 0 • optEight 0 + cc (pot s1 s2 w) optEight W 1 2 •
      optEight 2 + cc (pot s1 s2 w) optEight W 1 4 • optEight 4 +
      cc (pot s1 s2 w) optEight W 1 5 • optEight 5 + cc (pot s1 s2 w) optEight W 1 6 •
      optEight 6 = rest1 (pot s1 s2 w) optEight 0 := by
    simp [cc, hW, wmat, rest1]
  have c3 : cc (pot s1 s2 w) optEight W 1 3 = deriv (pot s1 s2 w) codeQ + β := by
    simp [cc, hW, wmat, i13]
  have c7 : cc (pot s1 s2 w) optEight W 1 7 = deriv (pot s1 s2 w) codeQ + β := by
    simp [cc, hW, wmat, i17]
  rw [hr, c3, c7] at tz tf
  simp only [inner_add_right, real_inner_smul_right, fz7, ff7] at tz tf
  have hS : S1 (pot s1 s2 w) optEight 0 = 2 * (deriv (pot s1 s2 w) codeQ + β) := by
    unfold S1; field_simp; linarith
  have hD : D1 (pot s1 s2 w) optEight 0 = 0 := by
    unfold D1
    have : ⟪fv (optEight 1), rest1 (pot s1 s2 w) optEight 0⟫ = 0 := by linarith
    rw [this]; simp
  unfold wB0 wB1
  rw [hS, hD]
  constructor <;> ring

end values

end Sphere.Work.M542
