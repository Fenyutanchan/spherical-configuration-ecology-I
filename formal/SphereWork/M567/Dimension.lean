/- 本文件改编自已合并的 `SphereWork/M564/Dimension.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入，并把截面维数改为七点的 11；
   以下保留原文件的来源说明。 -/
/- Dimension of the orthogonal slice. Adapted from SphereWork/M544/Slice.lean
   by @Fenyutanchan (PR #832, e46e10314f2a2b52be4ba393c80cc3078483b428),
   also PR #831 and SphereProofs/M130.lean by Runcheng Zhang, CC BY-NC 4.0. -/
import SphereWork.M567.Linear
import SphereTasks.Part1B
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter Module

namespace Sphere.Work.M567.Dim
open Sphere Sphere.Tasks

variable {n : ℕ}

lemma map_rank {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ U]
    (T : Submodule ℝ U) (f : U →ₗ[ℝ] V) :
    finrank ℝ (T.map f) + finrank ℝ (T ⊓ f.ker : Submodule ℝ U) = finrank ℝ T := by
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective T.subtype T.subtype_injective
      (f.ker.comap T.subtype)).finrank_eq,Submodule.map_comap_subtype] at h
  exact h

def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

lemma radial_ker (X v : Points n) :
    v ∈ (radial X).ker ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

lemma tangent_dim {X : Points n} (hx : UnitPoints X) :
    finrank ℝ (radial X).ker = 2*n := by
  have surj : Function.Surjective (radial X) := by
    intro r
    refine ⟨fun i => r i • X i,?_⟩
    funext i
    simp [radial,real_inner_smul_right,hx i]
  have h := (radial X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at h
  simp [Points,E,finrank_pi_fintype] at h
  exact Nat.add_left_cancel (h.trans (by ring))

def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

lemma skew_spin (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def extract (A : E →ₗ[ℝ] E) : E :=
  xyz (A (xyz 0 1 0) 2) (A (xyz 0 0 1) 0) (A (xyz 1 0 0) 1)

lemma extract_spin (w : E) : extract (spin w) = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [extract,spin,xyz]

lemma spin_extract {A : E →ₗ[ℝ] E} (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) :
    spin (extract A) = A := by
  let e₀ := xyz 1 0 0
  let e₁ := xyz 0 1 0
  let e₂ := xyz 0 0 1
  have diag0 := ha e₀ e₀
  have diag1 := ha e₁ e₁
  have diag2 := ha e₂ e₂
  have h01 := ha e₀ e₁
  have h12 := ha e₁ e₂
  have h20 := ha e₂ e₀
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at diag0 diag1 diag2 h01 h12 h20
  apply LinearMap.ext
  intro x
  have h0 := ha e₀ x
  have h1 := ha e₁ x
  have h2 := ha e₂ x
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at h0 h1 h2
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin,extract,xyz]
  · linear_combination -h0 + x 0*diag0 + x 2*h20
  · linear_combination -h1 + x 1*diag1 + x 0*h01
  · linear_combination -h2 + x 2*diag2 + x 1*h12

def rot (X : Points n) : E →ₗ[ℝ] Points n where
  toFun w i := spin w (X i)
  map_add' x y := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a v := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

lemma rot_mem {X v : Points n} :
    v ∈ (rot X).range ↔ Rotational X v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨spin w,skew_spin w,fun _ => rfl⟩
  · rintro ⟨A,ha,hv⟩
    refine ⟨extract A,?_⟩
    ext i : 1
    change spin (extract A) (X i) = v i
    rw [spin_extract ha,hv]

lemma rot_inj {X : Points n} (hX : FullRank X) : Function.Injective (rot X) := by
  intro w z h
  have hs : spin w = spin z := LinearMap.ext_on_range hX (fun i => congrFun h i)
  exact (extract_spin w).symm.trans ((congrArg extract hs).trans (extract_spin z))

lemma rot_sub (X : Points n) : (rot X).range ≤ (radial X).ker := by
  intro v hv
  obtain ⟨A,ha,hv⟩ := rot_mem.mp hv
  apply (radial_ker X v).mpr
  intro i
  rw [hv]
  have ht := ha (X i) (X i)
  rw [real_inner_comm (X i)] at ht
  linarith

variable {X v : Points n}

def moment (X : Points n) : Points n →ₗ[ℝ] (E →ₗ[ℝ] ℝ) where
  toFun v :=
    { toFun := fun w => ∑ i,⟪v i,rot X w i⟫
      map_add' := by
        intro x y
        simp [inner_add_right,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [real_inner_smul_right,Finset.mul_sum] }
  map_add' v w := by
    ext x
    simp [inner_add_left,Finset.sum_add_distrib]
  map_smul' a v := by
    ext x
    simp [real_inner_smul_left,Finset.mul_sum]

def normal (X : Points n) := (radial X).ker ⊓ (moment X).ker

lemma normal_iff : v ∈ normal X ↔ normalSlice X v := by
  refine and_congr (radial_ker X v) ⟨?_,?_⟩
  · intro h w hw
    obtain ⟨u,rfl⟩ := rot_mem.mpr hw
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) u
  · intro h
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun w => h _
      (rot_mem.mp ⟨w,rfl⟩))

lemma self_zero (h : ∑ i,⟪v i,v i⟫ = 0) : v = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => real_inner_self_nonneg (x := v i))).mp h
  funext i
  exact inner_self_eq_zero.mp (hz i (Finset.mem_univ i))

lemma normal_dim (hc : Configuration X) (hx : FullRank X) :
    finrank ℝ (normal X) + 3 = 2*n := by
  let D := (moment X).comp (rot X)
  have hinj : Function.Injective D := by
    intro w z h
    have he : D (w-z) = 0 := by rw [map_sub,h,sub_self]
    have hs : rot X (w-z) = 0 := self_zero (LinearMap.congr_fun he (w-z))
    rw [map_sub] at hs
    exact rot_inj hx (sub_eq_zero.mp hs)
  have hlo : 3 ≤ finrank ℝ ((radial X).ker.map (moment X)) := by
    have he : D.range ≤ (radial X).ker.map (moment X) := by
      unfold D
      rw [LinearMap.range_comp]
      exact Submodule.map_mono (rot_sub X)
    have h := Submodule.finrank_mono he
    rw [LinearMap.finrank_range_of_inj hinj] at h
    simpa [E] using h
  have hhi := Submodule.finrank_le ((radial X).ker.map (moment X))
  rw [finrank_linearMap,finrank_self,mul_one] at hhi
  have hm : finrank ℝ ((radial X).ker.map (moment X)) = 3 :=
    le_antisymm (by simpa [E] using hhi) hlo
  have h := map_rank (radial X).ker (moment X)
  rw [hm,tangent_dim hc.2,add_comm] at h
  exact h


lemma section_dim {Y : Points 7} (cy : Configuration Y) (ry : FullRank Y) :
    finrank ℝ (sectionSpace Y) = 11 := by
  have e : sectionSpace Y = normal Y := by
    ext z
    exact normal_iff.symm
  rw [e]
  have h := normal_dim cy ry
  omega

end Sphere.Work.M567.Dim
