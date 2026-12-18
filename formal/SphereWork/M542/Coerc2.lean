import SphereWork.M542.Coerc

/-!
# M542：强制性定理

见本目录 `Coerc.lean` 的说明。
本文件复制自本人已合并的 `SphereWork/M545/Coerc2.lean`（PR #846）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 编码的对称性 -/

theorem O8_sym (i : Fin 8) : optEight (i + 4) = tau (optEight i) := by
  rw [optEight_ring8]
  fin_cases i <;> simp [ring8, tau, xyz]

theorem O8_A (k : Fin 8) : ⟪optEight k, optEight (k + 2)⟫ = codeQ := by
  obtain ⟨hzz, -, hz, hc⟩ := code_facts
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc]
  fin_cases k <;> simp [tab] <;> linarith

/-! ## 系数参数化的性质 -/

theorem wc_tangent {m : Points 8} (hm : ∀ i, ‖m i‖ = 1) (hsym : ∀ i, m (i + 4) = tau (m i))
    (c : Fin 6 → ℝ) : Tangent m (wc m c) := by
  have t1 : ∀ j, ⟪m j, c 0 • Zv m j + c 3 • Fv m j⟫ = 0 := fun j => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, Zv_tangent hm,
      Fv_tangent]; ring
  have t2 : ∀ j, ⟪m j, c 1 • Zv m j + c 4 • Fv m j⟫ = 0 := fun j => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, Zv_tangent hm,
      Fv_tangent]; ring
  have t3 : ∀ j, ⟪m j, c 2 • Zv m j + c 5 • Fv m j⟫ = 0 := fun j => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, Zv_tangent hm,
      Fv_tangent]; ring
  have h5 : m 5 = tau (m 1) := hsym 1
  have h6 : m 6 = tau (m 2) := hsym 2
  have h7 : m 7 = tau (m 3) := hsym 3
  intro i
  fin_cases i
  · simp [wc]
  · exact t1 1
  · exact t2 2
  · exact t3 3
  · simp [wc]
  · show ⟪m 5, -tau (V1 m c)⟫ = 0
    rw [h5, inner_neg_right, inner_tau]; unfold V1; rw [t1 1, neg_zero]
  · show ⟪m 6, -tau (V2 m c)⟫ = 0
    rw [h6, inner_neg_right, inner_tau]; unfold V2; rw [t2 2, neg_zero]
  · show ⟪m 7, -tau (V3 m c)⟫ = 0
    rw [h7, inner_neg_right, inner_tau]; unfold V3; rw [t3 3, neg_zero]

theorem rot_edgeD {X v : Points 8} (h : Rotational X v) (i j : Fin 8) : edgeD X v i j = 0 := by
  obtain ⟨A, hA, hv⟩ := h
  unfold edgeD
  rw [hv i, hv j]
  exact hA _ _

/-- 编码处 `w₀ = w₄ = 0` 且与 `X₀, X₄` 正交的系数场为零。 -/
theorem wc_O_zero {c : Fin 6 → ℝ} (h0 : ∀ j, ⟪optEight 0, wc optEight c j⟫ = 0)
    (h4 : ∀ j, ⟪optEight 4, wc optEight c j⟫ = 0) : c = 0 := by
  have hz := zq_pos
  have hR := Rzq_pos
  have hc : 0 < cq := by unfold cq; positivity
  have hz1 : 0 < 1 - zq ^ 2 := by rw [zq_sq]; linarith [q_bounds.2]
  have a1 := h0 1; have b1 := h4 1
  have a2 := h0 2; have b2 := h4 2
  have a3 := h0 3; have b3 := h4 3
  simp only [wc, V1, V2, V3, Zv, Fv, optEight_ring8, ring8, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue, inner_add_right, real_inner_smul_right,
    inner_xyz, xyz_apply0, xyz_apply1, xyz_apply2] at a1 b1 a2 b2 a3 b3
  have e0 : c 0 = 0 := by
    have : 2 * zq * (1 - zq ^ 2) * c 0 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have e1 : c 1 = 0 := by
    have : 2 * zq * (1 - zq ^ 2) * c 1 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have e2 : c 2 = 0 := by
    have : 2 * zq * (1 - zq ^ 2) * c 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  rw [e0] at a1; rw [e1] at a2; rw [e2] at a3
  have e3 : c 3 = 0 := by
    have : R zq * R zq * cq * c 3 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have e4 : c 4 = 0 := by
    have : R zq * R zq * c 4 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have e5 : c 5 = 0 := by
    have : R zq * R zq * cq * c 5 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  funext i
  fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]

end Sphere.Work.M542
