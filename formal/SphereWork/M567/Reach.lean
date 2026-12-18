/- 本文件改编自已合并的 `SphereWork/M564/Reach.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Reach.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Reach.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Reach.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- Use the submersion directly on the normal space, retaining the orthogonal transformation.
   Adapted from SphereProofs/M501.lean by @ChouYuanjue (PR #726),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M567.Slice

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace

variable {n : ℕ} {X : Points n}

lemma slice_config (c : Configuration X) :
    ∀ᶠ v : sectionSpace X in 𝓝 0, Configuration (sliceMap X v) := by
  have h : ∀ᶠ v : sectionSpace X in 𝓝 0,
      ∀ i j, i ≠ j → sliceMap X v i ≠ sliceMap X v j := by
    simp only [eventually_all]
    intro i j hij
    have a : Continuous (fun v => sliceMap X v i - sliceMap X v j) :=
      ((continuous_apply i).comp (slice_smooth c).continuous).sub
        ((continuous_apply j).comp (slice_smooth c).continuous)
    have b : sliceMap X 0 i - sliceMap X 0 j ≠ 0 := by
      rw [slice_zero]; exact sub_ne_zero.mpr (c.1.ne hij)
    filter_upwards [a.continuousAt.eventually_ne b] with v hv using sub_ne_zero.mp hv
  filter_upwards [h] with v hv
  have hn : normalSlice X v.val := v.property
  exact ⟨fun i j e => by_contra fun h' => hv i j h' e, unit_slice c hn.1⟩

lemma slice_line (X : Points n) (v : sectionSpace X) (t : ℝ) :
    sliceMap X (t • v) = sphericalPath X v.val t := by
  funext i
  change Real.cos (1 * ‖t • v.val i‖) • X i +
      (Real.sin (1 * ‖t • v.val i‖) / ‖t • v.val i‖) • (t • v.val i) = _
  rw [norm_smul,Real.norm_eq_abs,one_mul,smul_smul]
  unfold sphericalPath
  by_cases ht : t = 0
  · simp [ht]
  by_cases hv : v.val i = 0
  · simp [hv]
  have h := norm_ne_zero_iff.mpr hv
  rcases le_total 0 t with ht'|ht'
  · rw [abs_of_nonneg ht']
    congr 2
    field_simp
  · rw [abs_of_nonpos ht',neg_mul,Real.cos_neg,Real.sin_neg]
    congr 2
    field_simp

set_option maxHeartbeats 720000 in
lemma reach_map (c : Configuration X) (r : ℝ) (pos : 0 < r) :
    ∀ᶠ Z in 𝓝 X, Configuration Z →
      ∃ v : sectionSpace X, ‖v‖ < r ∧
        ∃ Q : O, ∀ i, Z i = Q (sliceMap X v i) := by
  let P := sectionSpace X × Vec n
  let L := (sectionSpace X).subtype
  let φ : P → Points n := fun p i => (1+p.2 i) • onSlice X (L p.1) i
  let l : P →L[ℝ] Points n := L.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  let a (i : Fin n) : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let b (i : Fin n) : P →L[ℝ] (E →L[ℝ] E) :=
    (gen (X i)).comp ((ContinuousLinearMap.proj i).comp l)
  have hn (p : sectionSpace X) : normalSlice X (L p) := p.property
  have form (i : Fin _) : (fun p => φ p i) = fun p => (1+a i p) • exp (b i p) (X i) := by
    funext p
    change (1+a i p) • onSlice X (L p.1) i = (1+a i p) • exp (gen (X i) (L p.1 i)) (X i)
    rw [orbit_eq (c.2 i) ((hn p.1).1 i)]
    simp only [onSlice,sphericalPath,one_mul]
  have eq : φ 0 = X := by funext i;simp [φ,onSlice,sphericalPath]
  have reg : ContDiffAt ℝ 1 φ 0 := by
    apply contDiffAt_pi.mpr
    intro i
    rw [form]
    exact (contDiffAt_const.add (a i).contDiff.contDiffAt).smul
      (((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
        (b i).contDiff.contDiffAt).clm_apply contDiffAt_const)
  have dif := reg.differentiableAt one_ne_zero
  let D := fderiv ℝ φ 0
  have action (p : P) (i) : D p i = L p.1 i + p.2 i • X i := by
    have d := hasDerivAt_pi.mp (dif.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (show HasDerivAt (fun t : ℝ => (0:P) + t • p) p 0 by
        simpa using (hasDerivAt_id' (0:ℝ)).smul_const p) (by simp)) i
    have b0 : b i p (X i) = L p.1 i := by
      change gen (X i) (L p.1 i) _ = _
      rw [gen_apply,real_inner_self_eq_norm_sq,c.2,real_inner_comm, (hn p.1).1,
        one_pow,one_smul,zero_smul,sub_zero]
    have e : HasDerivAt (fun t : ℝ => exp (t • b i p) (X i)) (L p.1 i) 0 := by
      have d' := (hasDerivAt_exp_smul_const (b i p) (0:ℝ)).clm_apply (hasDerivAt_const 0 (X i))
      rw [zero_smul ℝ (b i p),exp_zero,one_mul,b0,map_zero,add_zero] at d'
      exact d'
    have z := (((hasDerivAt_id' (0:ℝ)).mul_const (a i p)).const_add 1).smul e
    rw [zero_smul ℝ (b i p),exp_zero,one_mul,zero_mul,add_zero,one_smul] at z
    apply d.unique
    simp only [Function.comp_apply,zero_add,show ∀ x, φ x i = _ from congrFun (form i),map_smul,smul_eq_mul]
    exact z
  have onto (v : Points _) : ∃ p, ∃ A : skew, ∀ i, v i = D p i + A.val (φ 0 i) := by
    obtain ⟨w,t,A,hw,e⟩ := splitAmbient c v
    exact ⟨(⟨w,hw⟩,t),A,fun i => by rw [action,eq];exact e i⟩
  let V : Set P := {p | ‖L p.1‖ < r ∧ ∀ i, 0 < 1+p.2 i}
  have mem : V ∈ 𝓝 (0:P) := by
    have small : ∀ᶠ p : P in 𝓝 0, ‖l p‖ < r :=
      (l.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simpa using pos)))
    have plus : ∀ᶠ p : P in 𝓝 0, ∀ i, 0 < 1+a i p := by
      rw [Filter.eventually_all]
      exact fun i => (continuousAt_const.add (a i).continuous.continuousAt).eventually
        (lt_mem_nhds (by simp))
    exact small.and plus
  let : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have ev := cover (reg.hasStrictFDerivAt dif.hasFDerivAt one_ne_zero) onto mem
  rw [eq] at ev
  filter_upwards [ev] with Z hz
  intro conf
  obtain ⟨p,⟨small,hp⟩,Q,h⟩ := hz
  have u := unit_slice c (hn p.1).1
  have e (i) : φ p i = onSlice X (L p.1) i := by
    have he := congrArg norm (h i)
    rw [conf.2,Q.norm_map] at he
    unfold φ at he ⊢
    rw [norm_smul,u,Real.norm_eq_abs,abs_of_pos (hp i)] at he
    rw [show 1+p.2 i = 1 by nlinarith [hp i],one_smul]
  refine ⟨p.1,small,Q,fun i => ?_⟩
  rw [h,e]; rfl

lemma reach (c : Configuration X) (r : ℝ) (pos : 0 < r) :
    ∀ᶠ Z in 𝓝 X, Configuration Z →
      ∃ v : sectionSpace X, ‖v‖ < r ∧
        shape Z = shape (sliceMap X v) := by
  filter_upwards [reach_map c r pos] with Z h
  intro cz
  obtain ⟨v,s,Q,e⟩ := h cz
  exact ⟨v,s,(shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,e⟩⟩

end Sphere.Work.M567
