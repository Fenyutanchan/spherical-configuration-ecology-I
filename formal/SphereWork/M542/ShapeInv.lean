import SphereWork.M542.CurveQ

/-!
# M542：正接触在全等下不变

若 `X i = Q (Y (σ i))`，把 `Y` 的乘子按 `σ` 搬到 `X` 上（无序边上的对称化）。切向量 `v` 对应
`u_k = Q⁻¹ v_{σ⁻¹ k}`，二者的边微分、内积、长度与旋转性质一一对应；对称函数的无序边和在下标
双射下不变，故一阶式与二阶式不变。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 无序边上的对称化。 -/
def wsym (w : Fin 8 → Fin 8 → ℝ) (a b : Fin 8) : ℝ := if a < b then w a b else w b a

theorem wsym_of_lt {w : Fin 8 → Fin 8 → ℝ} {a b : Fin 8} (h : a < b) : wsym w a b = w a b := by
  simp [wsym, h]

theorem wsym_symm (w : Fin 8 → Fin 8 → ℝ) (a b : Fin 8) : wsym w a b = wsym w b a := by
  unfold wsym
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; rfl
  · simp [h, not_lt.mpr h.le]

/-- 全等下的点组：`X i = Q (Y (σ i))`。 -/
theorem positiveContact_transfer {X Y : Points 8} {M : ℝ} {f : ℝ → ℝ} (Q : O)
    (σ : Equiv.Perm (Fin 8)) (hXY : ∀ i, X i = Q (Y (σ i))) (hY : positiveContact Y M f) :
    positiveContact X M f := by
  obtain ⟨w, hw, hw1, hw2⟩ := hY
  -- 切向量的对应
  set U : Points 8 → Points 8 := fun v k => Q.symm (v (σ.symm k)) with hU
  have hUv : ∀ v i, v i = Q (U v (σ i)) := fun v i => by
    simp only [hU, Equiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hG : ∀ i j, ⟪X i, X j⟫ = ⟪Y (σ i), Y (σ j)⟫ := fun i j => by
    rw [hXY, hXY, LinearIsometryEquiv.inner_map_map]
  have hE : ∀ v i j, edgeD X v i j = edgeD Y (U v) (σ i) (σ j) := fun v i j => by
    unfold edgeD
    rw [hUv v i, hUv v j, hXY, hXY, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map]
  have hI : ∀ v i j, ⟪v i, v j⟫ = ⟪U v (σ i), U v (σ j)⟫ := fun v i j => by
    rw [hUv v i, hUv v j, LinearIsometryEquiv.inner_map_map]
  have hN : ∀ v i, ‖v i‖ = ‖U v (σ i)‖ := fun v i => by
    rw [hUv v i, LinearIsometryEquiv.norm_map]
  have hT : ∀ v, Tangent X v → Tangent Y (U v) := by
    intro v hv k
    have h := hv (σ.symm k)
    rw [hXY, hUv v (σ.symm k), LinearIsometryEquiv.inner_map_map,
      Equiv.apply_symm_apply] at h
    exact h
  -- 乘子
  refine ⟨fun i j => wsym w (σ i) (σ j), ?_, ?_, ?_⟩
  · intro i j hij
    have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    rw [hG]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [wsym_of_lt h]
      exact hw _ _ h
    · simp only [wsym_symm w (σ i), wsym_of_lt h]
      rw [real_inner_comm]
      exact hw _ _ h
  · intro v hv
    set u := U v
    have hu := hT v hv
    have h0 := hw1 u hu
    set T : Fin 8 → Fin 8 → ℝ := fun a b =>
      (deriv f ⟪Y a, Y b⟫ + wsym w a b) * edgeD Y u a b with hTdef
    have hTs : ∀ a b, T a b = T b a := fun a b => by
      simp only [hTdef]; rw [real_inner_comm, wsym_symm, edgeD_symm]
    have e1 : firstVar f X v + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        wsym w (σ i) (σ j) * edgeD X v i j =
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j), T (σ i) (σ j) := by
      unfold firstVar
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [hTdef]
      rw [hG i j, hE v i j]
      ring
    have e2 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), T i j =
        firstVar f Y u + ∑ i, ∑ j ∈ univ.filter (fun j => i < j), w i j * edgeD Y u i j := by
      unfold firstVar
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [hTdef]
      rw [wsym_of_lt (mem_filter.mp hj).2]
      ring
    rw [e1, sum_lt_perm T hTs σ, e2, h0]
  · intro v hv hrot hact
    set u := U v
    have hu := hT v hv
    have hrot' : ¬ Rotational Y u := by
      rintro ⟨A, hA, hAu⟩
      apply hrot
      refine ⟨(Q.toLinearEquiv.toLinearMap.comp A).comp Q.symm.toLinearEquiv.toLinearMap,
        fun x y => ?_, fun i => ?_⟩
      · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv]
        have e1 : ⟪Q (A (Q.symm x)), y⟫ = ⟪A (Q.symm x), Q.symm y⟫ := by
          rw [← LinearIsometryEquiv.inner_map_map Q (A (Q.symm x)) (Q.symm y),
            LinearIsometryEquiv.apply_symm_apply]
        have e2 : ⟪x, Q (A (Q.symm y))⟫ = ⟪Q.symm x, A (Q.symm y)⟫ := by
          rw [← LinearIsometryEquiv.inner_map_map Q (Q.symm x) (A (Q.symm y)),
            LinearIsometryEquiv.apply_symm_apply]
        rw [e1, e2]
        exact hA _ _
      · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv]
        rw [hUv v i]
        show Q (u (σ i)) = Q (A (Q.symm (X i)))
        rw [hAu (σ i), hXY i, LinearIsometryEquiv.symm_apply_apply]
    have hact' : ∀ a b, a < b → ⟪Y a, Y b⟫ = M → edgeD Y u a b = 0 := by
      intro a b hab hM
      have hne : σ.symm a ≠ σ.symm b := fun h => hab.ne (σ.symm.injective h)
      have hGa : ⟪X (σ.symm a), X (σ.symm b)⟫ = M := by
        rw [hG, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hM]
      have hEa := hE v (σ.symm a) (σ.symm b)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hEa
      rw [← hEa]
      rcases lt_or_gt_of_ne hne with h | h
      · exact hact _ _ h hGa
      · rw [edgeD_symm]
        rw [real_inner_comm] at hGa
        exact hact _ _ h hGa
    have h0 := hw2 u hu hrot' hact'
    set T : Fin 8 → Fin 8 → ℝ := fun a b =>
      iteratedDeriv 2 f ⟪Y a, Y b⟫ * edgeD Y u a b ^ 2 +
        deriv f ⟪Y a, Y b⟫ * (2 * ⟪u a, u b⟫ - ⟪Y a, Y b⟫ * (‖u a‖ ^ 2 + ‖u b‖ ^ 2)) +
        wsym w a b * (2 * ⟪u a, u b⟫ - M * (‖u a‖ ^ 2 + ‖u b‖ ^ 2)) with hTdef
    have hTs : ∀ a b, T a b = T b a := fun a b => by
      simp only [hTdef]
      rw [real_inner_comm (Y a), edgeD_symm, wsym_symm, real_inner_comm (u a)]
      ring
    have e1 : secondVar f X v + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        wsym w (σ i) (σ j) * (2 * ⟪v i, v j⟫ - M * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j), T (σ i) (σ j) := by
      unfold secondVar
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [hTdef]
      rw [hG i j, hE v i j, hI v i j, hN v i, hN v j]
    have e2 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), T i j =
        secondVar f Y u + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
          w i j * (2 * ⟪u i, u j⟫ - M * (‖u i‖ ^ 2 + ‖u j‖ ^ 2)) := by
      unfold secondVar
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      simp only [hTdef]
      rw [wsym_of_lt (mem_filter.mp hj).2]
    rw [e1, sum_lt_perm T hTs σ, e2]
    exact h0

/-- 正接触只依赖全等类。 -/
theorem positiveContact_of_shape {X Y : Points 8} {M : ℝ} {f : ℝ → ℝ}
    (h : shape X = shape Y) (hY : positiveContact Y M f) : positiveContact X M f := by
  have hX : X ∈ Copies Y := by
    have h1 : X ∈ (shape X : Set (Points 8)) := self_mem_copies X
    rw [h] at h1
    exact h1
  obtain ⟨Q, σ, hQ⟩ := hX
  exact positiveContact_transfer Q σ hQ hY

end Sphere.Work.M542
