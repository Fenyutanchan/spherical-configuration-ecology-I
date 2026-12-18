import SphereWork.M723.Leaf12

/-!
# M723：移位幂和按组展开

`shiftSum` 对四固定点构型按十八组（重数四个 1、十个 2、四个 1）展开；对正方反棱柱等于
`squareEnergy`。反棱柱的显式坐标与四类内积改编自已合并的 `SphereWork/M722/Antiprism.lean`
（@qq290637843，其中又改编自 rofmulc18k 的 M405，CC BY-NC 4.0）。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The four inner products in the order used by `squareEnergy`. -/
noncomputable def c₁ (h : ℝ) : ℝ := h
noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring




/-- 反棱柱的移位幂和。 -/
theorem shiftSum_antiprism {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) :
    shiftSum (antiprism h) n = squareEnergy (fun t => (1 + t) ^ n) h := by
  unfold shiftSum
  rw [antiprism_pairs hh0 hh1]
  unfold squareEnergy c₁ c₂ c₃ c₄
  have : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [this]; ring_nf

/-- 组的重数（实数）。 -/
def wR (g : Fin 18) : ℝ := (Ang.wt g : ℝ)

/-- 四固定点构型的移位幂和按组展开。 -/
theorem shiftSum_groups {ω : Fin 7 → ℝ} (h : Hyp ω) (n : ℕ) :
    shiftSum (angOf ω).pts n = ∑ g : Fin 18, wR g * (1 + (angOf ω).tg g) ^ n := by
  unfold shiftSum Energy dot
  simp only [Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  rw [ip_at h 0 1 (by decide)]
  rw [ip_at h 0 2 (by decide)]
  rw [ip_at h 0 3 (by decide)]
  rw [ip_at h 0 4 (by decide)]
  rw [ip_at h 0 5 (by decide)]
  rw [ip_at h 0 6 (by decide)]
  rw [ip_at h 0 7 (by decide)]
  rw [ip_at h 1 2 (by decide)]
  rw [ip_at h 1 3 (by decide)]
  rw [ip_at h 1 4 (by decide)]
  rw [ip_at h 1 5 (by decide)]
  rw [ip_at h 1 6 (by decide)]
  rw [ip_at h 1 7 (by decide)]
  rw [ip_at h 2 3 (by decide)]
  rw [ip_at h 2 4 (by decide)]
  rw [ip_at h 2 5 (by decide)]
  rw [ip_at h 2 6 (by decide)]
  rw [ip_at h 2 7 (by decide)]
  rw [ip_at h 3 4 (by decide)]
  rw [ip_at h 3 5 (by decide)]
  rw [ip_at h 3 6 (by decide)]
  rw [ip_at h 3 7 (by decide)]
  rw [ip_at h 4 5 (by decide)]
  rw [ip_at h 4 6 (by decide)]
  rw [ip_at h 4 7 (by decide)]
  rw [ip_at h 5 6 (by decide)]
  rw [ip_at h 5 7 (by decide)]
  rw [ip_at h 6 7 (by decide)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wR, Ang.wt]
  simp only [grp]
  norm_num
  ring

end Sphere.Work.M723
