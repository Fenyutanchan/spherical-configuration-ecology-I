import SphereWork.M529.Branch.Farkas
import SphereWork.M529.Branch.RankPersist
import SphereWork.M529.First.First
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Work.M529

/-- First variation as a linear functional on ambient velocities. -/
def firstVarLinear (f : ℝ → ℝ) (X : Points 7) : Points 7 →ₗ[ℝ] ℝ where
  toFun v := firstVar f X v
  map_add' v w := by
    unfold firstVar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right]
    ring
  map_smul' c v := by
    unfold firstVar
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [edgeD, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
    ring

lemma softExp_differentiableAt {s : ℝ} (hs : 0 < s) (t : ℝ) :
    DifferentiableAt ℝ (softExp s) t := by
  have h : HasDerivAt (softExp s) (Real.exp (s * t)) t := by
    have h0 := (((hasDerivAt_id t).const_mul s).exp.sub_const 1).div_const s
    refine h0.congr_deriv ?_
    simp only [id, mul_one]
    field_simp [hs.ne']
  exact h.differentiableAt

/-- Lagrange multipliers of nonnegative sign for a constrained minimum with full row rank. -/
lemma exists_stationary_weights_nonneg {s M : ℝ} {X : Points 7}
    (hs : 0 < s) (hM : M < 1) (hcap : capMin (softExp s) M X)
    (hrank : RowFull X M) :
    ∃ W : Act X M → ℝ, (∀ p, 0 ≤ W p) ∧
      ∀ v : Points 7, Tangent X v →
        firstVar (softExp s) X v +
          ∑ p : Act X M, W p * edgeD X v p.1.1 p.1.2 = 0 := by
  classical
  let J : tanSub X →ₗ[ℝ] (Act X M → ℝ) :=
    { toFun := fun v p => edgeD X v.1 p.1.1 p.1.2
      map_add' := by
        intro v w
        funext p
        change edgeD X (v.1 + w.1) p.1.1 p.1.2 =
          edgeD X v.1 p.1.1 p.1.2 + edgeD X w.1 p.1.1 p.1.2
        exact edgeD_add X v.1 w.1 p.1.1 p.1.2
      map_smul' := by
        intro c v
        funext p
        change edgeD X (c • v.1) p.1.1 p.1.2 = c * edgeD X v.1 p.1.1 p.1.2
        rw [edgeD_smul] }
  have hJ : Function.Surjective J := by
    intro t
    obtain ⟨v, hv, hvt⟩ := hrank t
    refine ⟨⟨v, ?_⟩, ?_⟩
    · exact hv
    · funext p
      exact hvt p
  let g : tanSub X →ₗ[ℝ] ℝ := (firstVarLinear (softExp s) X).comp (Submodule.subtype (tanSub X))
  have hsign : ∀ v : tanSub X, (∀ p, J v p < 0) → 0 ≤ g v := by
    intro v hv
    have hact : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ = M → edgeD X v.1 i j < 0 := by
      intro i j hij heq
      exact hv ⟨(i, j), hij, heq⟩
    exact Sphere.Work.M529.First.first_order hcap hM
      (fun t _ => softExp_differentiableAt hs t) v.1 v.2 hact
  obtain ⟨W, hW, hEq⟩ := exists_nonneg_weights J hJ g hsign
  refine ⟨W, hW, fun v hv => ?_⟩
  have h := hEq ⟨v, hv⟩
  change g ⟨v, hv⟩ = - ∑ p : Act X M, W p * J ⟨v, hv⟩ p at h
  simp only [g, LinearMap.comp_apply, Submodule.coe_subtype, firstVarLinear,
    LinearMap.coe_mk, AddHom.coe_mk, J] at h
  rw [h]
  ring

end Sphere.Work.M529
