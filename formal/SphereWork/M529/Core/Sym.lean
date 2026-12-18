import SphereWork.M529.Core.Smooth
import SphereTasks.Part5
import SphereAudit

/-!
# M529：稳定子保持唯一的球内最低点

基点 `Z` 的对称 `(Q, σ)` 把法截面向量 `v` 变为 `j ↦ Q (v (σ⁻¹ j))`，
仍在法截面中、范数不变，且对应的截面点与原截面点全等。
若截面坐标的函数在全等构型上取同值，且在球内有唯一最低点，则该点的截面向量被所有对称固定。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- 对称作用下的截面向量。 -/
def symV (Q : O) (σ : Equiv.Perm (Fin 7)) (v : Points 7) : Points 7 := fun j => Q (v (σ.symm j))

theorem point_map (Q : O) (x v : E) : point (Q x) (Q v) = Q (point x v) := by
  unfold point
  rw [Q.norm_map, map_add, map_smul, map_smul]

theorem sym_base {Z : Points 7} {Q : O} {σ : Equiv.Perm (Fin 7)}
    (hsym : ∀ i, Z (σ i) = Q (Z i)) (j : Fin 7) : Z j = Q (Z (σ.symm j)) := by
  rw [← hsym, Equiv.apply_symm_apply]

theorem symV_onSlice {Z : Points 7} {Q : O} {σ : Equiv.Perm (Fin 7)}
    (hsym : ∀ i, Z (σ i) = Q (Z i)) (v : Points 7) :
    onSlice Z (symV Q σ v) = fun j => Q (onSlice Z v (σ.symm j)) := by
  funext j
  rw [onSlice_eq, onSlice_eq, sym_base hsym j, symV, point_map]

theorem symV_normal {Z : Points 7} {Q : O} {σ : Equiv.Perm (Fin 7)}
    (hsym : ∀ i, Z (σ i) = Q (Z i)) {v : Points 7} (hv : normalSlice Z v) :
    normalSlice Z (symV Q σ v) := by
  constructor
  · intro j
    rw [sym_base hsym j, symV, LinearIsometryEquiv.inner_map_map]
    exact hv.1 _
  · rintro w ⟨A, hA, hw⟩
    let A' : E →ₗ[ℝ] E :=
      Q.symm.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ Q.toLinearEquiv.toLinearMap
    have hA'x (x : E) : A' x = Q.symm (A (Q x)) := rfl
    have hA' : ∀ x y : E, ⟪A' x, y⟫ + ⟪x, A' y⟫ = 0 := by
      intro x y
      have e1 : ⟪Q.symm (A (Q x)), y⟫ = ⟪A (Q x), Q y⟫ := by
        rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
      have e2 : ⟪x, Q.symm (A (Q y))⟫ = ⟪Q x, A (Q y)⟫ := by
        rw [← LinearIsometryEquiv.inner_map_map Q, LinearIsometryEquiv.apply_symm_apply]
      rw [hA'x, hA'x, e1, e2]
      exact hA (Q x) (Q y)
    have h0 := hv.2 (fun i => A' (Z i)) ⟨A', hA', fun i => rfl⟩
    rw [← Equiv.sum_comp σ (fun j => ⟪symV Q σ v j, w j⟫)]
    rw [← h0]
    refine sum_congr rfl fun i _ => ?_
    simp only [symV, Equiv.symm_apply_apply, hw, hsym, hA'x]
    rw [LinearIsometryEquiv.inner_map_eq_flip]

theorem symV_norm (Q : O) (σ : Equiv.Perm (Fin 7)) (v : Points 7) : ‖symV Q σ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_
  rw [symV, Q.norm_map]
  exact norm_le_pi_norm v _

theorem shape_symV {Z : Points 7} {Q : O} {σ : Equiv.Perm (Fin 7)}
    (hsym : ∀ i, Z (σ i) = Q (Z i)) (v : Points 7) :
    shape (onSlice Z (symV Q σ v)) = shape (onSlice Z v) := by
  rw [symV_onSlice hsym]
  exact (shape_eq_iff _ _).mpr ⟨Q, σ.symm, fun j => rfl⟩

/-- 唯一的球内最低点的截面向量被所有对称固定。 -/
theorem fixed_of_unique {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7}
    (hrange : Set.range L = {v | normalSlice Z v})
    {F : Vec 11 → ℝ}
    (hF : ∀ x x', shape (chartMap Z L x) = shape (chartMap Z L x') → F x = F x')
    {r C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) {x0 : Vec 11} (hx0 : C * ‖L x0‖ ≤ r)
    (hmin : minimizesBall F r x0) (huniq : ∀ z, minimizesBall F r z → z = x0) :
    fixedSlice Z (L x0) := by
  have hn : normalSlice Z (L x0) := by
    have h : L x0 ∈ Set.range L := ⟨x0, rfl⟩
    rw [hrange] at h
    exact h
  refine ⟨hn, fun Q σ hsym i => ?_⟩
  have hv' : symV Q σ (L x0) ∈ Set.range L := by rw [hrange]; exact symV_normal hsym hn
  obtain ⟨x', hx'⟩ := hv'
  have hCpos : 0 ≤ C := by
    by_contra hneg
    rw [not_le] at hneg
    have h1 := hC (Pi.single 0 1)
    have h2 : 0 < ‖(Pi.single 0 1 : Vec 11)‖ := by simp
    nlinarith [norm_nonneg (L (Pi.single 0 1))]
  have hnorm : ‖x'‖ ≤ r := by
    calc ‖x'‖ ≤ C * ‖L x'‖ := hC x'
      _ ≤ C * ‖L x0‖ := by rw [hx']; exact mul_le_mul_of_nonneg_left (symV_norm _ _ _) hCpos
      _ ≤ r := hx0
  have hFeq : F x' = F x0 := by
    apply hF
    simp only [chartMap]
    rw [hx']
    exact shape_symV hsym _
  have hmin' : minimizesBall F r x' := ⟨hnorm, fun z hz => hFeq ▸ hmin.2 z hz⟩
  have he := huniq x' hmin'
  have hv : symV Q σ (L x0) = L x0 := by rw [← hx', he]
  have := congrFun hv (σ i)
  rw [symV, Equiv.symm_apply_apply] at this
  exact this.symm

end Sphere.Work.M529
