import SphereWork.M529.Core.Nondeg
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# M543：边微分行在附近构型上的满秩性

一族边微分行（作为切向量上的函数）线性无关时，切空间到行值的映射是满射。
取一组对偶切向量，把它们投影到附近构型的切空间，行值矩阵连续依赖于构型、
在原构型处为单位矩阵，故附近可逆，满射性保持。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- 切向量组成的子模。 -/
def tanSub (X : Points 7) : Submodule ℝ (Points 7) where
  carrier := {u | Tangent X u}
  add_mem' {u v} hu hv i := by
    change ⟪X i, u i + v i⟫ = 0
    rw [inner_add_right, hu i, hv i, add_zero]
  zero_mem' i := by
    change ⟪X i, (0 : E)⟫ = 0
    exact inner_zero_right _
  smul_mem' r u hu i := by
    change ⟪X i, r • u i⟫ = 0
    rw [real_inner_smul_right, hu i, mul_zero]

theorem edgeD_sum {ι : Type} (s : Finset ι) (X : Points 7) (w : ι → Points 7) (c : ι → ℝ)
    (i j : Fin 7) : edgeD X (∑ b ∈ s, c b • w b) i j = ∑ b ∈ s, c b * edgeD X (w b) i j := by
  simp only [edgeD, Finset.sum_apply, Pi.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← sum_add_distrib, mul_add]

theorem tangent_sum {ι : Type} (s : Finset ι) {X : Points 7} {w : ι → Points 7}
    (hw : ∀ b, Tangent X (w b)) (c : ι → ℝ) : Tangent X (∑ b ∈ s, c b • w b) := by
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right, hw _ i,
    mul_zero, sum_const_zero]

section rows
variable {ι : Type} [Fintype ι] (e : ι → Fin 7 × Fin 7)

/-- 线性无关的边微分行给出满射。 -/
theorem rows_surj {X : Points 7}
    (hind : LinearIndependent ℝ
      (fun p : ι => fun v : {u // Tangent X u} => edgeD X v.1 (e p).1 (e p).2)) :
    ∀ t : ι → ℝ, ∃ u, Tangent X u ∧ ∀ p, edgeD X u (e p).1 (e p).2 = t p := by
  classical
  let Φ : tanSub X →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u p => edgeD X u.1 (e p).1 (e p).2
      map_add' := fun u v => by
        funext p
        simp only [Submodule.coe_add, Pi.add_apply]
        exact edgeD_add X u.1 v.1 _ _
      map_smul' := fun r u => by
        funext p
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact edgeD_smul X u.1 r _ _ }
  have htop : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfr⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (Ne.lt_top hne)
      inferInstance
    let lam : ι → ℝ := fun i => f (fun j => if i = j then 1 else 0)
    have hzero : ∑ i, lam i • (fun v : {u // Tangent X u} => edgeD X v.1 (e i).1 (e i).2) = 0 := by
      funext v
      have hv : Φ ⟨v.1, v.2⟩ ∈ LinearMap.range Φ := ⟨⟨v.1, v.2⟩, rfl⟩
      have h0 : f (Φ ⟨v.1, v.2⟩) = 0 := by
        have hm : f (Φ ⟨v.1, v.2⟩) ∈ Submodule.map f (LinearMap.range Φ) :=
          ⟨_, hv, rfl⟩
        rw [hfr] at hm
        exact (Submodule.mem_bot ℝ).mp hm
      rw [LinearMap.pi_apply_eq_sum_univ f] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h0]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      rfl
    have hl := Fintype.linearIndependent_iff.mp hind lam hzero
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp only [LinearMap.zero_apply]
    exact sum_eq_zero fun i _ => by
      have : f (fun j => if i = j then 1 else 0) = 0 := hl i
      rw [this, smul_zero]
  intro t
  have ht : t ∈ LinearMap.range Φ := by rw [htop]; trivial
  obtain ⟨u, hu⟩ := ht
  exact ⟨u.1, u.2, fun p => congrFun hu p⟩

variable [DecidableEq ι]

/-- 附近构型上仍为满射。 -/
theorem rows_near {X0 : Points 7}
    (hsurj : ∀ t : ι → ℝ, ∃ u, Tangent X0 u ∧ ∀ p, edgeD X0 u (e p).1 (e p).2 = t p) :
    ∀ᶠ X in 𝓝 X0, UnitPoints X →
      ∀ t : ι → ℝ, ∃ v, Tangent X v ∧ ∀ p, edgeD X v (e p).1 (e p).2 = t p := by
  choose u hut hu using fun b : ι => hsurj (fun p => if p = b then 1 else 0)
  let A : Points 7 → Matrix ι ι ℝ := fun X p b => edgeD X (projT X (u b)) (e p).1 (e p).2
  have hA0 : A X0 = 1 := by
    funext p b
    have hp : projT X0 (u b) = u b := by
      funext i
      simp only [projT, hut b i, zero_smul, sub_zero]
    simp only [A, hp, hu b p, Matrix.one_apply]
  have hcont : Continuous fun X => (A X).det := by
    apply Continuous.matrix_det
    refine continuous_pi fun p => continuous_pi fun b => ?_
    simp only [A, edgeD, projT]
    have hX (k : Fin 7) : Continuous fun X : Points 7 => X k :=
      continuous_apply (A := fun _ : Fin 7 => E) k
    fun_prop
  have hev : ∀ᶠ X in 𝓝 X0, (A X).det ≠ 0 := by
    have h0 : (A X0).det ≠ 0 := by rw [hA0, Matrix.det_one]; exact one_ne_zero
    exact (hcont.continuousAt (x := X0)).eventually_ne h0
  filter_upwards [hev] with X hdet hX t
  have hunit : IsUnit (A X) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit t
  refine ⟨∑ b, c b • projT X (u b), tangent_sum _ (fun b => projT_tangent hX _) c, fun p => ?_⟩
  rw [edgeD_sum, ← hc]
  simp only [Matrix.mulVec, dotProduct, A]
  refine sum_congr rfl fun b _ => ?_
  ring

end rows

end Sphere.Work.M529
