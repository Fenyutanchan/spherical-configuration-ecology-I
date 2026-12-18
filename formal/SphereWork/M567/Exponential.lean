/- 本文件改编自已合并的 `SphereWork/M564/Exponential.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Exponential.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Exponential.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Exponential.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- The skew exponential, normal projection and Gram submersion.
   Adapted from SphereProofs/M501.lean by @ChouYuanjue (PR #726),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
open Filter Topology


variable {n : ℕ} {X : Points n}

noncomputable def skew : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro A B hA hB x y
    simp only [add_apply,inner_add_left,inner_add_right]
    linarith [hA x y,hB x y]
  smul_mem' := by
    intro k A hA x y
    simp only [smul_apply,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_add,hA,mul_zero]


open NormedSpace

lemma exp_inner (A : skew) (x y : E) :
    ⟪exp A.val x,exp A.val y⟫ = ⟪x,y⟫ := by
  let R := fun t : ℝ => exp (t • A.val)
  have dv (w : E) (t : ℝ) :
      HasDerivAt (fun s => R s w) (A.val (R t w)) t := by
    have d := (hasDerivAt_exp_smul_const' A.val t).clm_apply (hasDerivAt_const t w)
    rw [map_zero,add_zero] at d
    exact d
  let f := fun t => ⟪R t x,R t y⟫
  have df (t) : HasDerivAt f 0 t := by
    have H := (dv x t).inner ℝ (dv y t)
    convert H using 1
    linarith [A.property (R t x) (R t y)]
  have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) 1 0
  unfold f R at e
  rw [zero_smul ℝ A.val,one_smul ℝ A.val,exp_zero] at e
  exact e

private lemma line {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a b : P) : HasDerivAt (fun s : ℝ => a+s • b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

private lemma along {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {a : P}
    (h : DifferentiableAt ℝ F a) (p : P) :
    HasDerivAt (fun t : ℝ => F (a+t • p)) (fderiv ℝ F a p) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line a p) (by simp)


/-- The spherical exponential can be expressed without dividing by the
    speed: use the rank-two skew generator formed by the point and velocity. -/
noncomputable def gen (x : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap <|
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => ⟪x,w⟫ • v - ⟪v,w⟫ • x
          map_add' := by
            intro y z
            rw [inner_add_right,inner_add_right,add_smul,add_smul];abel
          map_smul' := by
            intro c y
            rw [real_inner_smul_right,real_inner_smul_right,RingHom.id_apply,
              mul_smul,mul_smul,smul_sub] }
      map_add' := by
        intro v w
        ext y : 1
        change ⟪x,y⟫ • (v+w) - ⟪v+w,y⟫ • x =
          (⟪x,y⟫ • v - ⟪v,y⟫ • x) + (⟪x,y⟫ • w - ⟪w,y⟫ • x)
        rw [inner_add_left,smul_add,add_smul];abel
      map_smul' := by
        intro c v
        ext y : 1
        change ⟪x,y⟫ • c • v - ⟪c • v,y⟫ • x = c • (⟪x,y⟫ • v - ⟪v,y⟫ • x)
        rw [real_inner_smul_left,smul_sub,mul_smul,smul_comm ⟪x,y⟫ c] }

lemma gen_apply (x v w : E) : gen x v w = ⟪x,w⟫ • v - ⟪v,w⟫ • x := rfl

lemma orbit_eq {x v : E} (unit : ‖x‖ = 1) (orth : ⟪x,v⟫ = 0) :
    exp (gen x v) x = Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  by_cases h : v = 0
  · simp [h]
  let A := gen x v
  have nz := norm_ne_zero_iff.mpr h
  have xx : A x = v := by
    rw [show A = gen x v from rfl,gen_apply,real_inner_self_eq_norm_sq,unit,real_inner_comm,
      orth,one_pow,one_smul,zero_smul,sub_zero]
  have vv : A v = -(‖v‖^2) • x := by
    rw [show A = gen x v from rfl,gen_apply,real_inner_self_eq_norm_sq,orth,zero_smul,zero_sub,
      neg_smul]
  let P := fun t : ℝ => Real.cos (t*‖v‖) • x + (Real.sin (t*‖v‖)/‖v‖) • v
  let R := fun t : ℝ => exp (t • A) x
  have dp (t : ℝ) : HasDerivAt P (A (P t)) t := by
    have d := (hasDerivAt_id' t).mul_const ‖v‖
    have g := (d.cos.smul_const x).add ((d.sin.div_const ‖v‖).smul_const v)
    unfold P
    rw [map_add,map_smul,map_smul,xx,vv,smul_smul,add_comm]
    convert g using 1
    rw [one_mul,mul_div_cancel_right₀ _ nz]
    congr 2
    field_simp
  have dr (t : ℝ) : HasDerivAt R (A (R t)) t := by
    have d := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    rw [map_zero,add_zero] at d
    exact d
  let f := fun t => ⟪R t-P t,R t-P t⟫
  have df (t) : HasDerivAt f 0 t := by
    have d := (dr t).sub (dp t)
    rw [← map_sub] at d
    convert d.inner ℝ d using 1
    suffices ∀ z : E, 0 = ⟪z,A z⟫ + ⟪A z,z⟫ from this _
    intro z
    unfold A
    rw [gen_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm v z,real_inner_comm x z]
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) 1 0
  have r : R 0 = x := by unfold R;rw [zero_smul ℝ A,exp_zero];rfl
  have p : P 0 = x := by simp [P]
  unfold f at e
  rw [p,r,sub_self,inner_zero_left] at e
  have sol := sub_eq_zero.mp (inner_self_eq_zero.mp e)
  simpa only [R,P,A,one_smul,one_mul] using sol


set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 520000 in
lemma project (X v : Points n) :
    ∃ A : skew, ∀ B : skew, (∑ i, ⟪v i - A.val (X i),B.val (X i)⟫) = 0 := by
  let T : skew →ₗ[ℝ] PiLp 2 (fun _ : Fin n => E) :=
    { toFun := fun A => WithLp.toLp 2 fun i => A.val (X i)
      map_add' := by intro A B;rfl
      map_smul' := by intro c A;rfl }
  obtain ⟨_,⟨A,rfl⟩,z,hz,e⟩ :=
    T.range.exists_add_mem_mem_orthogonal (WithLp.toLp 2 v)
  have ez : WithLp.toLp 2 v - T A = z := sub_eq_of_eq_add' e
  refine ⟨A,fun B => ?_⟩
  have h : ⟪T B,z⟫ = 0 := hz _ ⟨B,rfl⟩
  rw [real_inner_comm,← ez,PiLp.inner_apply] at h
  exact h

lemma splitAmbient (c : Configuration X)
    (v : Points n) : ∃ w : Points n, ∃ t : Vec n, ∃ A : skew,
      normalSlice X w ∧ ∀ i, v i = (w i + t i • X i) + A.val (X i) := by
  let t : Vec n := fun i => ⟪X i,v i⟫
  let u := fun i => v i - t i • X i
  obtain ⟨A,hA⟩ := project X u
  let w := fun i => u i - A.val (X i)
  refine ⟨w,t,A,⟨?_,?_⟩,?_⟩
  · intro i
    have h := A.property (X i) (X i)
    rw [real_inner_comm (X i)] at h
    unfold w u t
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,c.2]
    linarith
  · rintro z ⟨B,b,e⟩
    simp only [e]
    exact hA ⟨B.toContinuousLinearMap,b⟩
  · intro i
    unfold w u
    abel


set_option maxHeartbeats 640000 in
/-- A local openness criterion allowing the ambient infinitesimal rotations.
    Retain the rotation so that shape equality follows directly. -/
lemma cover {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {φ : P → Points n} {a : P} {D : P →L[ℝ] Points n}
    (h : HasStrictFDerivAt φ D a)
    (decomp : ∀ v : Points n, ∃ p : P, ∃ A : skew, ∀ i, v i = D p i + A.val (φ a i))
    {U : Set P} (hU : U ∈ 𝓝 a) :
    ∀ᶠ Z in 𝓝 (φ a), ∃ p ∈ U, ∃ Q : O, ∀ i, Z i = Q (φ p i) := by
  let F := fun z : P × skew => fun i => exp z.2.val (φ z.1 i)
  let l := ContinuousLinearMap.fst ℝ P skew
  let r := skew.subtypeL.comp (ContinuousLinearMap.snd ℝ P skew)
  let c := (a,(0 : skew))
  have lr : HasStrictFDerivAt r r c := by apply ContinuousLinearMap.hasStrictFDerivAt
  have er : HasStrictFDerivAt exp (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (r c) :=
    hasStrictFDerivAt_exp_zero
  have dR := er.comp c lr
  have ll : HasStrictFDerivAt l l c := by apply ContinuousLinearMap.hasStrictFDerivAt
  have h₀ : HasStrictFDerivAt φ D (l c) := h
  have dφ := h₀.comp (f := l) (f' := l) c ll
  let K (i : Fin n) : Points n →L[ℝ] E := ContinuousLinearMap.proj i
  have dk (i) : HasStrictFDerivAt (K i) (K i) (φ (l c)) := by apply ContinuousLinearMap.hasStrictFDerivAt
  have d (i) := dR.clm_apply ((dk i).comp c dφ)
  have dF := hasStrictFDerivAt_pi.mpr d
  have eq : F c = φ a := by
    funext i
    simp [F,c]
  have hd : HasStrictFDerivAt F _ c := dF
  rw [← eq,← hd.map_nhds_eq_of_surj]
  · have hu : ∀ᶠ z : P × skew in 𝓝 c, z.1 ∈ U :=
      (continuousAt_fst (p := c)).eventually hU
    change ∀ᶠ z in 𝓝 c, ∃ p ∈ U, ∃ Q : O, ∀ i, F z i = Q (φ p i)
    apply hu.mono
    intro z hz
    let R := exp z.2.val
    have hR (v : E) : ‖R v‖ = ‖v‖ := by
      have e := exp_inner z.2 v v
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
    let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hR⟩).toLinearIsometryEquiv rfl
    exact ⟨z.1,hz,Q,fun _ => rfl⟩
  · apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨p,A,e⟩ := decomp v
    refine ⟨(p,A),?_⟩
    funext i
    simp [l,r,c,K,e i]


lemma unit_slice (c : Configuration X) {v : Points n} (t : Tangent X v) :
    UnitPoints (onSlice X v) := by
  intro i
  have skewed : gen (X i) (v i) ∈ skew := by
    intro x y
    rw [gen_apply,gen_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (X i) x,real_inner_comm (v i) x]
    ring
  have e : ⟪onSlice X v i,onSlice X v i⟫ = ⟪X i,X i⟫ := by
    have a : onSlice X v i = exp (gen (X i) (v i)) (X i) := by
      simpa only [onSlice,sphericalPath,one_mul] using (orbit_eq (c.2 i) (t i)).symm
    rw [a]
    exact exp_inner ⟨_,skewed⟩ _ _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,c.2] at e
  nlinarith [norm_nonneg (onSlice X v i)]

end Sphere.Work.M567
