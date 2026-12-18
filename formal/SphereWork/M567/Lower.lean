import SphereWork.M567.Rigid

/-!
# M567：商距离的线性下界

截面参数 `v` 处构型的格拉姆矩阵关于 `v` 的微分是 `v ↦ (edgeD B v i j)`，由完整边微分的核
只含旋转（`rigid`）及截面与旋转正交，它在截面上是单射，故格拉姆矩阵的变化不小于 `c‖v‖`。
若两个单位点组按某个正交变换与置换逐点相差不超过 `d`，则格拉姆矩阵逐项相差不超过 `2d`。
对每个置换 `σ`：若它保持参照的格拉姆矩阵，用上面的下界；否则两个格拉姆矩阵相差一个正数，
由连续性在小参数处仍分开。于是 `dist (shape (sliceMap B v)) (shape B) ≥ (c/4)‖v‖`。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module

def gram (Y : Points 7) : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i,Y j⟫

lemma gram_reg : ContDiff ℝ 2 gram := by
  have a (i : Fin 7) : ContDiff ℝ 2 (fun Y : Points 7 => Y i) := by fun_prop
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (a i).inner ℝ (a j)

lemma gram_line (X w : Points 7) :
    HasDerivAt (fun t : ℝ => gram (X + t • w)) (fun i j => edgeD X w i j) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have e : (fun t : ℝ => gram (X + t • w) i j) =
      fun t => ⟪X i,X j⟫ + t * edgeD X w i j + t^2 * ⟪w i,w j⟫ := by
    funext t
    simp only [gram,Pi.add_apply,Pi.smul_apply,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,edgeD]
    ring
  change HasDerivAt (fun t : ℝ => gram (X + t • w) i j) _ 0
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => ⟪X i,X j⟫ + t * edgeD X w i j) (edgeD X w i j) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (edgeD X w i j)).const_add ⟪X i,X j⟫
  have h2 : HasDerivAt (fun t : ℝ => t^2 * ⟪w i,w j⟫) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const ⟪w i,w j⟫
  simpa using h1.fun_add h2

lemma gram_fderiv (X w : Points 7) : fderiv ℝ gram X w = fun i j => edgeD X w i j := by
  have d := (gram_reg.differentiable (by decide) X).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (show HasDerivAt (fun t : ℝ => X + t • w) w 0 by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add X) (by simp)
  exact d.unique (gram_line X w)

lemma gram_close {Y Z : Points 7} (uy : UnitPoints Y) (uz : UnitPoints Z) (Q : O)
    (σ : Equiv.Perm (Fin 7)) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, ‖Y i - Q (Z (σ i))‖ ≤ d) :
    ‖gram Y - gram (fun i => Z (σ i))‖ ≤ 2 * d := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have e : ⟪Y i,Y j⟫ - ⟪Z (σ i),Z (σ j)⟫ =
      ⟪Y i - Q (Z (σ i)),Y j⟫ + ⟪Q (Z (σ i)),Y j - Q (Z (σ j))⟫ := by
    rw [inner_sub_left,inner_sub_right,Q.inner_map_map]; ring
  change ‖⟪Y i,Y j⟫ - ⟪Z (σ i),Z (σ j)⟫‖ ≤ 2 * d
  rw [Real.norm_eq_abs,e]
  have a1 := abs_real_inner_le_norm (Y i - Q (Z (σ i))) (Y j)
  have a2 := abs_real_inner_le_norm (Q (Z (σ i))) (Y j - Q (Z (σ j)))
  rw [uy j] at a1
  rw [Q.norm_map,uz (σ i)] at a2
  calc |⟪Y i - Q (Z (σ i)),Y j⟫ + ⟪Q (Z (σ i)),Y j - Q (Z (σ j))⟫|
      ≤ |⟪Y i - Q (Z (σ i)),Y j⟫| + |⟪Q (Z (σ i)),Y j - Q (Z (σ j))⟫| := abs_add_le _ _
    _ ≤ ‖Y i - Q (Z (σ i))‖ * 1 + 1 * ‖Y j - Q (Z (σ j))‖ := add_le_add a1 a2
    _ ≤ d * 1 + 1 * d := by gcongr <;> exact h _
    _ = 2 * d := by ring

section lower
variable (h320 : M320)
include h320

lemma gram_lin_inj : Function.Injective (lin gram) := by
  intro v w h
  have h0 : lin gram (v - w) = 0 := by rw [map_sub,h,sub_self]
  change (fderiv ℝ gram B) (v - w).val = 0 at h0
  rw [gram_fderiv] at h0
  have nv : normalSlice B (v - w).val := (v - w).property
  have rot : Rotational B (v - w).val :=
    (rigid 7 B _ (configured h320) (full h320) nv.1).mp fun i j _ =>
      congrFun (congrFun h0 i) j
  exact sub_eq_zero.mp (Subtype.ext (eq_zero_of_normal_rotational nv rot))

/-- 格拉姆矩阵沿截面的线性下界。 -/
lemma gram_lower : ∃ c > 0, ∀ᶠ v in 𝓝 (0:V),
    c * ‖v‖ ≤ ‖gram (sliceMap B v) - gram B‖ := by
  let D := lin gram
  have inj := gram_lin_inj h320
  let e := (LinearEquiv.ofInjective D.toLinearMap inj).toContinuousLinearEquiv
  set K := ‖(e.symm : LinearMap.range D.toLinearMap →L[ℝ] V)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have anti (v : V) : ‖v‖ ≤ K * ‖D v‖ := by
    have h1 : ‖v‖ = ‖e.symm (e v)‖ := by rw [e.symm_apply_apply]
    have h2 : ‖e v‖ = ‖D v‖ := rfl
    rw [h1]
    calc ‖e.symm (e v)‖ ≤ ‖(e.symm : LinearMap.range D.toLinearMap →L[ℝ] V)‖ * ‖e v‖ :=
          (e.symm : LinearMap.range D.toLinearMap →L[ℝ] V).le_opNorm _
      _ ≤ K * ‖D v‖ := by rw [h2]; gcongr; linarith
  have hd : HasFDerivAt (fun v : V => gram (sliceMap B v)) D 0 := lin_has h320 gram_reg
  have lo := hd.isLittleO
  rw [Asymptotics.isLittleO_iff] at lo
  have ev := lo (c := 1/(2*K)) (by positivity)
  refine ⟨1/(2*K),by positivity,?_⟩
  filter_upwards [ev] with v hv
  simp only [sub_zero,slice_zero] at hv
  have a := anti v
  have t : ‖D v‖ ≤ ‖gram (sliceMap B v) - gram B‖ + 1/(2*K) * ‖v‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (D v) (gram (sliceMap B v) - gram B) 0
    calc ‖D v‖ = ‖(gram (sliceMap B v) - gram B) - (gram (sliceMap B v) - gram B - D v)‖ := by
          congr 1; abel
      _ ≤ ‖gram (sliceMap B v) - gram B‖ + ‖gram (sliceMap B v) - gram B - D v‖ :=
          norm_sub_le _ _
      _ ≤ _ := by gcongr
  have kpos : 0 < 1/(2*K) := by positivity
  have h3 : ‖v‖ ≤ K * (‖gram (sliceMap B v) - gram B‖ + 1/(2*K) * ‖v‖) :=
    a.trans (mul_le_mul_of_nonneg_left t hK0.le)
  have h4 : K * (1/(2*K) * ‖v‖) = ‖v‖/2 := by field_simp
  rw [mul_add,h4] at h3
  have h5 : ‖v‖/2 ≤ K * ‖gram (sliceMap B v) - gram B‖ := by linarith
  calc 1/(2*K) * ‖v‖ = (‖v‖/2) / K := by field_simp
    _ ≤ (K * ‖gram (sliceMap B v) - gram B‖) / K := by gcongr
    _ = ‖gram (sliceMap B v) - gram B‖ := by field_simp

/-- 商距离沿截面的线性下界。 -/
theorem shape_lower : ∃ κ > 0, ∀ᶠ v in 𝓝 (0:V),
    κ * ‖v‖ ≤ dist (shape (sliceMap B v)) (shape B) := by
  obtain ⟨c,hc,lo⟩ := gram_lower h320
  have cont : Continuous (fun v : V => gram (sliceMap B v)) :=
    gram_reg.continuous.comp (slice_smooth (configured h320)).continuous
  have each (σ : Equiv.Perm (Fin 7)) : ∀ᶠ v in 𝓝 (0:V),
      c/2 * ‖v‖ ≤ ‖gram (sliceMap B v) - gram (fun i => B (σ i))‖ := by
    by_cases hs : gram (fun i => B (σ i)) = gram B
    · filter_upwards [lo] with v hv
      rw [hs]
      have := mul_nonneg hc.le (norm_nonneg v)
      linarith
    · have δpos : 0 < ‖gram B - gram (fun i => B (σ i))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hs))
      obtain ⟨δ,hδ,δp⟩ : ∃ δ, ‖gram B - gram (fun i => B (σ i))‖ = δ ∧ 0 < δ :=
        ⟨_,rfl,δpos⟩
      have t := cont.tendsto 0
      rw [slice_zero] at t
      have near : ∀ᶠ v in 𝓝 (0:V), ‖gram (sliceMap B v) - gram B‖ < δ/2 := by
        have := t.eventually (Metric.ball_mem_nhds (gram B) (by positivity : 0 < δ/2))
        filter_upwards [this] with v hv
        rwa [dist_eq_norm] at hv
      have small : ∀ᶠ v in 𝓝 (0:V), ‖v‖ < δ/c := by
        have h := continuous_norm.tendsto (0:V)
        rw [norm_zero] at h
        exact h.eventually (gt_mem_nhds (by positivity))
      filter_upwards [near,small] with v h1 h2
      have tri : δ ≤ ‖gram (sliceMap B v) - gram (fun i => B (σ i))‖ +
          ‖gram (sliceMap B v) - gram B‖ := by
        rw [← hδ,← sub_sub_sub_cancel_left (gram (fun i => B (σ i))) (gram B)
          (gram (sliceMap B v))]
        exact norm_sub_le _ _
      have m : c/2 * ‖v‖ < δ/2 := by
        have := mul_lt_mul_of_pos_left h2 (by positivity : 0 < c/2)
        calc c/2 * ‖v‖ < c/2 * (δ/c) := this
          _ = δ/2 := by field_simp
      linarith
  have all := Filter.eventually_all.mpr each
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [all] with v hv
  set d := dist (shape (sliceMap B v)) (shape B)
  have hd : 0 ≤ d := dist_nonneg
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff (sliceMap B v) B hd).mp le_rfl
  have g := gram_close (unit_slice (configured h320)
    (show normalSlice B v.val from v.property).1) (configured h320).2 Q σ hd h
  have g' : ‖gram (sliceMap B v) - gram (fun i => B (σ i))‖ ≤ 2 * d := g
  have := hv σ
  linarith

end lower

end Sphere.Work.M567
