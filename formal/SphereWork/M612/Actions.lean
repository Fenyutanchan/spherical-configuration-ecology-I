import SphereWork.M612.Local
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Sphere.Work.M612

open Sphere Sphere.Tasks Filter Real
open scoped Real RealInnerProductSpace BigOperators Topology

noncomputable section

/-- The coordinate realization of a planar rotation or reflection. -/
def turnLinear (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring

def turnIsometry (a s h : ℝ) (hs : Sign s) (hh : Sign h) : O := by
  have hn (x : E) : ‖turnLinear a s h x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [turnLinear,turn,xyz,Fin.sum_univ_three]
    rcases hs with rfl|rfl <;> rcases hh with rfl|rfl <;>
      linear_combination (x 0^2+x 1^2)*cos_sq_add_sin_sq a
  exact (show E →ₗᵢ[ℝ] E from ⟨turnLinear a s h,hn⟩).toLinearIsometryEquiv rfl

@[simp] theorem turnIsometry_apply (a s h : ℝ) (hs : Sign s) (hh : Sign h) (x : E) :
    turnIsometry a s h hs hh x = turn a s h x := rfl

def diagonalAction (Q : O) (σ : Equiv.Perm (Fin 7)) : Points 7 ≃ Points 7 where
  toFun X i := Q (X (σ i))
  invFun X i := Q.symm (X (σ.symm i))
  left_inv X := by funext i; simp
  right_inv X := by funext i; simp

@[simp] theorem diagonalAction_apply (Q : O) (σ : Equiv.Perm (Fin 7)) (X : Points 7)
    (i : Fin 7) : diagonalAction Q σ X i = Q (X (σ i)) := rfl

@[simp] theorem diagonalAction_symm (Q : O) (σ : Equiv.Perm (Fin 7)) :
    (diagonalAction Q σ).symm = diagonalAction Q.symm σ.symm := by rfl

theorem diagonalAction_norm (Q : O) (σ : Equiv.Perm (Fin 7)) (X : Points 7) :
    ‖diagonalAction Q σ X‖ = ‖X‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa using norm_le_pi_norm X (σ i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have h := norm_le_pi_norm (diagonalAction Q σ X) (σ.symm i)
    simpa using h

theorem diagonalAction_inner_sum (Q : O) (σ : Equiv.Perm (Fin 7)) (X Y : Points 7) :
    (∑ i, ⟪diagonalAction Q σ X i,diagonalAction Q σ Y i⟫) = ∑ i, ⟪X i,Y i⟫ := by
  simp_rw [diagonalAction_apply, LinearIsometryEquiv.inner_map_map]
  exact Equiv.sum_comp σ (fun i => ⟪X i,Y i⟫)

theorem diagonalAction_tangent {Q : O} {σ : Equiv.Perm (Fin 7)}
    {X v : Points 7} (h : Tangent X v) :
    Tangent (diagonalAction Q σ X) (diagonalAction Q σ v) := by
  intro i
  simpa only [diagonalAction_apply,LinearIsometryEquiv.inner_map_map] using h (σ i)

theorem diagonalAction_rotational {Q : O} {σ : Equiv.Perm (Fin 7)}
    {X v : Points 7} (h : Rotational X v) :
    Rotational (diagonalAction Q σ X) (diagonalAction Q σ v) := by
  obtain ⟨A,hA,hv⟩ := h
  let B := Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
  have b (x : E) : B x = Q (A (Q.symm x)) := rfl
  refine ⟨B, fun x y => ?_, fun i => ?_⟩
  · calc
      ⟪B x,y⟫ + ⟪x,B y⟫ =
          ⟪Q (A (Q.symm x)),Q (Q.symm y)⟫ +
            ⟪Q (Q.symm x),Q (A (Q.symm y))⟫ := by simp only [b,Q.apply_symm_apply]
      _ = 0 := by
        simpa only [LinearIsometryEquiv.inner_map_map] using hA (Q.symm x) (Q.symm y)
  · simp [b, hv]

theorem actionStable
    {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (fixX : diagonalAction Q σ bipyramid = bipyramid)
    (crit : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ w, inStableBlock (diagonalAction Q σ w) ↔ inStableBlock w := by
  let S := diagonalAction Q σ
  have forward {Q' : O} {σ' : Equiv.Perm (Fin 7)} (T' : (ℝ × ℝ) ≃ (ℝ × ℝ))
      (fp : diagonalAction Q' σ' bipyramid = bipyramid)
      (cm : ∀ z, diagonalAction Q' σ' (criticalMode z) = criticalMode (T' z))
      (w : Points 7) (hw : inStableBlock w) : inStableBlock (diagonalAction Q' σ' w) := by
    let R := diagonalAction Q' σ'
    obtain ⟨⟨ht,hr⟩,hc⟩ := hw
    refine ⟨⟨?_,fun v hv => ?_⟩,fun z => ?_⟩
    · simpa only [fp] using (diagonalAction_tangent (Q := Q') (σ := σ') ht)
    · have bp : R.symm bipyramid = bipyramid := by
        calc
          R.symm bipyramid = R.symm (R bipyramid) := congrArg R.symm fp.symm
          _ = bipyramid := R.symm_apply_apply bipyramid
      have hwv : Rotational bipyramid (R.symm v) := by
        rw [diagonalAction_symm] at bp ⊢
        simpa only [bp] using (diagonalAction_rotational (Q := Q'.symm) (σ := σ'.symm) hv)
      have hh := diagonalAction_inner_sum Q' σ' w (R.symm v)
      have inv : diagonalAction Q' σ' (R.symm v) = v := R.apply_symm_apply v
      rw [inv,hr _ hwv] at hh
      exact hh
    · have hh := diagonalAction_inner_sum Q' σ' w (criticalMode (T'.symm z))
      rw [cm, T'.apply_symm_apply, hc] at hh
      exact hh
  intro w
  constructor
  · intro hw
    have b : S.symm bipyramid = bipyramid := by
      calc
        S.symm bipyramid = S.symm (S bipyramid) := congrArg S.symm fixX.symm
        _ = bipyramid := S.symm_apply_apply bipyramid
    have e (z : ℝ × ℝ) : S.symm (criticalMode z) = criticalMode (T.symm z) := by
      have z0 := crit (T.symm z)
      change S (criticalMode (T.symm z)) = criticalMode (T (T.symm z)) at z0
      rw [T.apply_symm_apply] at z0
      rw [← z0, S.symm_apply_apply]
    change inStableBlock (S w) at hw
    have hm := forward T.symm (Q' := Q.symm) (σ' := σ.symm) b e (S w) hw
    change inStableBlock (S.symm (S w)) at hm
    simpa using hm
  · exact forward T fixX crit w

end

end Sphere.Work.M612
