import SphereWork.M529.Core.Trans
import SphereWork.M529.Core.Multiplier
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# M529：坐标海森矩阵的正定性给出非退化

坐标点 `x0` 是 `G = E ∘ φ` 的局部极小点且海森矩阵正定。由横截性，切向量都是
`φ` 的导数像加旋转速度。局部极小推出驻点；驻点处二阶变分对旋转速度不变；
沿直线 `x0 + s w` 的二阶导数等于导数像的二阶变分加切向加速度的一阶变分，后者为零。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

variable {f f1 f2 : ℝ → ℝ}

theorem firstVar_add (X u v : Points 7) :
    firstVar f X (u + v) = firstVar f X u + firstVar f X v := by
  unfold firstVar
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [edgeD_add]; ring

theorem firstVar_rot (X : Points 7) (ω : E) : firstVar f X (rot X ω) = 0 := by
  unfold firstVar
  simp [edgeD_rot]

theorem firstTerm_eq0 (hf : ∀ t, HasDerivAt f (f1 t) t) (X V : Points 7) :
    firstTerm (fun (_ _ : Fin 7) t => f1 t) X V = firstVar f X V := by
  unfold firstTerm firstVar edgeD
  rw [deriv_of hf]

theorem secondTerm_gen (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (X V A : Points 7) :
    secondTerm (fun (_ _ : Fin 7) t => f1 t) (fun (_ _ : Fin 7) t => f2 t) X V A =
      secondVar f X V + firstVar f X (fun i => A i + ‖V i‖ ^ 2 • X i) := by
  unfold secondTerm secondVar firstVar edgeD
  rw [deriv_of hf, deriv2_of hf hf1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (X j) (X i)]
  ring

/-- 切向投影。 -/
def projT (X a : Points 7) : Points 7 := fun i => a i - ⟪X i, a i⟫ • X i

theorem projT_tangent {X : Points 7} (hX : UnitPoints X) (a : Points 7) :
    Tangent X (projT X a) := by
  intro i
  simp only [projT, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hX i]
  ring

/-- 单个边项在加上旋转速度后的恒等式。 -/
theorem rot_term (a b : ℝ) (ω ui uj xi xj : E) :
    a * (⟪ui + spin ω xi, xj⟫ + ⟪xi, uj + spin ω xj⟫) ^ 2 +
      b * (2 * ⟪ui + spin ω xi, uj + spin ω xj⟫ -
        ⟪xi, xj⟫ * (‖ui + spin ω xi‖ ^ 2 + ‖uj + spin ω xj‖ ^ 2)) =
    a * (⟪ui, xj⟫ + ⟪xi, uj⟫) ^ 2 + b * (2 * ⟪ui, uj⟫ - ⟪xi, xj⟫ * (‖ui‖ ^ 2 + ‖uj‖ ^ 2)) -
      2 * (b * (⟪spin ω ui - ⟪xi, spin ω ui⟫ • xi, xj⟫ +
        ⟪xi, spin ω uj - ⟪xj, spin ω uj⟫ • xj⟫)) -
      b * (⟪spin ω (spin ω xi) - ⟪xi, spin ω (spin ω xi)⟫ • xi, xj⟫ +
        ⟪xi, spin ω (spin ω xj) - ⟪xj, spin ω (spin ω xj)⟫ • xj⟫) := by
  have s1 := skew_spin ω xi xj
  have s2 := skew_spin ω ui xj
  have s3 := skew_spin ω xi uj
  have s4 := skew_spin ω xi ui
  have s5 := skew_spin ω xj uj
  have s6 := skew_spin ω (spin ω xi) xj
  have s7 := skew_spin ω xi (spin ω xj)
  have s8 := skew_spin ω xi (spin ω xi)
  have s9 := skew_spin ω xj (spin ω xj)
  have c1 := real_inner_comm ui (spin ω xi)
  have c2 := real_inner_comm uj (spin ω xj)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, norm_add_sq_real] at *
  rw [real_inner_self_eq_norm_sq] at s8 s9
  linear_combination (a * (2 * (⟪ui, xj⟫ + ⟪xi, uj⟫) + (⟪spin ω xi, xj⟫ + ⟪xi, spin ω xj⟫))) * s1
    + (2 * b) * s2 + (2 * b) * s3 - (2 * b * ⟪xi, xj⟫) * s4 - (2 * b * ⟪xi, xj⟫) * s5
    + b * s6 + b * s7 - (b * ⟪xi, xj⟫) * s8 - (b * ⟪xi, xj⟫) * s9
    + (2 * b * ⟪xi, xj⟫) * c1 + (2 * b * ⟪xi, xj⟫) * c2

theorem rot_apply (X : Points 7) (w : E) (i : Fin 7) : rot X w i = spin w (X i) := rfl

/-- 加上旋转速度时二阶变分的恒等式。 -/
theorem secondVar_rot (X u : Points 7) (ω : E) :
    secondVar f X (u + rot X ω) = secondVar f X u -
      2 * firstVar f X (projT X (fun i => spin ω (u i))) -
      firstVar f X (projT X (fun i => spin ω (rot X ω i))) := by
  have key : ∀ i j, iteratedDeriv 2 f ⟪X i, X j⟫ * edgeD X (u + rot X ω) i j ^ 2 +
      deriv f ⟪X i, X j⟫ * (2 * ⟪(u + rot X ω) i, (u + rot X ω) j⟫ -
        ⟪X i, X j⟫ * (‖(u + rot X ω) i‖ ^ 2 + ‖(u + rot X ω) j‖ ^ 2)) =
      iteratedDeriv 2 f ⟪X i, X j⟫ * edgeD X u i j ^ 2 +
        deriv f ⟪X i, X j⟫ * (2 * ⟪u i, u j⟫ - ⟪X i, X j⟫ * (‖u i‖ ^ 2 + ‖u j‖ ^ 2)) -
      2 * (deriv f ⟪X i, X j⟫ * edgeD X (projT X (fun i => spin ω (u i))) i j) -
      deriv f ⟪X i, X j⟫ * edgeD X (projT X (fun i => spin ω (rot X ω i))) i j := by
    intro i j
    have h := rot_term (iteratedDeriv 2 f ⟪X i, X j⟫) (deriv f ⟪X i, X j⟫) ω (u i) (u j)
      (X i) (X j)
    simp only [edgeD, projT, Pi.add_apply, rot_apply]
    linear_combination h
  unfold secondVar firstVar
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  linarith [key i j]

/-! ## 一般坐标图 -/

section gen
variable {φ : Vec 11 → Points 7}

theorem line_gen {x w : Vec 11} {s : ℝ} (hd : DifferentiableAt ℝ φ (x + s • w)) :
    HasDerivAt (fun t : ℝ => φ (x + t • w)) (fderiv ℝ φ (x + s • w) w) s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  exact hd.hasFDerivAt.comp_hasDerivAt s hl

theorem tangent_gen (hu : ∀ x, UnitPoints (φ x)) {x : Vec 11} (hd : DifferentiableAt ℝ φ x)
    (w : Vec 11) : Tangent (φ x) (fderiv ℝ φ x w) := by
  intro i
  have hd' : DifferentiableAt ℝ φ (x + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
  have hc := hasDerivAt_point (line_gen hd') i
  have h1 := hc.inner ℝ hc
  have hconst : (fun t : ℝ => ⟪φ (x + t • w) i, φ (x + t • w) i⟫) = fun _ => 1 := by
    funext t
    rw [real_inner_self_eq_norm_sq, hu _ i, one_pow]
  rw [hconst] at h1
  have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [zero_smul, add_zero] at h0
  have hc2 : ⟪φ x i, fderiv ℝ φ x w i⟫ = ⟪fderiv ℝ φ x w i, φ x i⟫ := real_inner_comm _ _
  show ⟪φ x i, fderiv ℝ φ x w i⟫ = 0
  linarith

theorem line_eventually_diff {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0) (w : Vec 11) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (x0 + s • w) := by
  have hφd : ∀ᶠ y in 𝓝 x0, DifferentiableAt ℝ φ y :=
    (hC2.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hcont : Tendsto (fun s : ℝ => x0 + s • w) (𝓝 0) (𝓝 x0) := by
    have : Continuous (fun s : ℝ => x0 + s • w) := by fun_prop
    simpa using this.tendsto 0
  exact hcont.eventually hφd

theorem curve_gen (hf : ∀ t, HasDerivAt f (f1 t) t) {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0)
    (w : Vec 11) : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Energy (dot f) (φ (x0 + s • w)))
      (firstTerm (fun (_ _ : Fin 7) t => f1 t) (φ (x0 + s • w)) (fderiv ℝ φ (x0 + s • w) w))
        s := by
  filter_upwards [line_eventually_diff hC2 w] with s hs
  exact hasDerivAt_pairSum (F := fun _ _ => f) (fun _ _ t => hf t) (line_gen hs)

/-- 局部极小推出驻点。 -/
theorem stat_gen (hfc : ContDiff ℝ 2 f) (hf : ∀ t, HasDerivAt f (f1 t) t)
    {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0)
    (htr : ∀ v, Tangent (φ x0) v →
      ∃ w : Vec 11, ∃ ω : E, v = fderiv ℝ φ x0 w + rot (φ x0) ω)
    (hmin : IsLocalMin (fun x => Energy (dot f) (φ x)) x0) :
    ∀ v, Tangent (φ x0) v → firstVar f (φ x0) v = 0 := by
  have hGc : ContDiffAt ℝ 2 (fun x => Energy (dot f) (φ x)) x0 :=
    (energy_contDiff hfc).contDiffAt.comp x0 hC2
  have hz : fderiv ℝ (fun x => Energy (dot f) (φ x)) x0 = 0 := IsLocalMin.fderiv_eq_zero hmin
  have h0 (w : Vec 11) : firstVar f (φ x0) (fderiv ℝ φ x0 w) = 0 := by
    have h := fderiv_eq (hGc.differentiableAt (by norm_num)) (curve_gen hf hC2 w).self_of_nhds
    simp only [zero_smul, add_zero] at h
    rw [hz, zero_apply, firstTerm_eq0 hf] at h
    exact h.symm
  intro v hv
  obtain ⟨w, ω, rfl⟩ := htr v hv
  rw [firstVar_add, h0, firstVar_rot, add_zero]

theorem accel_deriv {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0) (w : Vec 11) :
    HasDerivAt (fun s : ℝ => fderiv ℝ φ (x0 + s • w) w) (fderiv ℝ (fderiv ℝ φ) x0 w w) 0 := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) x0 :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => x0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x0
  have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x0) (x0 + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]; exact hdd.hasFDerivAt
  have hc1 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (x0 + s • w)) (fderiv ℝ (fderiv ℝ φ) x0 w) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) hl
  have hc := hc1.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have e : fderiv ℝ (fderiv ℝ φ) x0 w w + fderiv ℝ φ (x0 + (0 : ℝ) • w) 0 =
      fderiv ℝ (fderiv ℝ φ) x0 w w := by
    rw [map_zero, add_zero]
  rw [e] at hc
  exact hc

/-- 驻点处坐标海森矩阵等于导数像的二阶变分。 -/
theorem hess_gen (hu : ∀ x, UnitPoints (φ x)) (hfc : ContDiff ℝ 2 f)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0)
    (hstat : ∀ v, Tangent (φ x0) v → firstVar f (φ x0) v = 0) (w : Vec 11) :
    hessAt (fun x => Energy (dot f) (φ x)) x0 w = secondVar f (φ x0) (fderiv ℝ φ x0 w) := by
  have hGc : ContDiffAt ℝ 2 (fun x => Energy (dot f) (φ x)) x0 :=
    (energy_contDiff hfc).contDiffAt.comp x0 hC2
  have h1d := accel_deriv hC2 w
  have hΓ : HasDerivAt (fun s : ℝ => φ (x0 + s • w)) (fderiv ℝ φ (x0 + (0 : ℝ) • w) w) 0 :=
    line_gen (by rw [zero_smul, add_zero]; exact hC2.differentiableAt (by norm_num))
  have h2 := hasDerivAt_firstTerm (F1 := fun (_ _ : Fin 7) t => f1 t)
    (F2 := fun (_ _ : Fin 7) t => f2 t) (fun _ _ t => hf1 t) hΓ h1d
  have hh := hess_eq hGc (curve_gen hf hC2 w) h2
  simp only [zero_smul, add_zero] at hh
  rw [hh, secondTerm_gen hf hf1]
  have htan : Tangent (φ x0)
      (fun i => fderiv ℝ (fderiv ℝ φ) x0 w w i + ‖fderiv ℝ φ x0 w i‖ ^ 2 • φ x0 i) := by
    intro i
    have hk0 : (fun s : ℝ => ⟪φ (x0 + s • w) i, fderiv ℝ φ (x0 + s • w) w i⟫) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => (0 : ℝ) := by
      filter_upwards [line_eventually_diff hC2 w] with s hs
      exact tangent_gen hu hs w i
    have hk1 := (hasDerivAt_point hΓ i).inner ℝ (hasDerivAt_point h1d i)
    have hk2 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hk0
    have he := hk1.unique hk2
    simp only [zero_smul, add_zero] at he
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu x0 i]
    rw [real_inner_self_eq_norm_sq] at he
    linarith
  rw [hstat _ htan, add_zero]

/-- 坐标海森矩阵正定推出非退化。 -/
theorem nondeg_gen (hu : ∀ x, UnitPoints (φ x)) (hfc : ContDiff ℝ 2 f)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {x0 : Vec 11} (hC2 : ContDiffAt ℝ 2 φ x0)
    (htr : ∀ v, Tangent (φ x0) v →
      ∃ w : Vec 11, ∃ ω : E, v = fderiv ℝ φ x0 w + rot (φ x0) ω)
    (hmin : IsLocalMin (fun x => Energy (dot f) (φ x)) x0)
    (hhess : ∀ w, w ≠ 0 → 0 < hessAt (fun x => Energy (dot f) (φ x)) x0 w) :
    Nondegenerate f (φ x0) := by
  have hstat := stat_gen hfc hf hC2 htr hmin
  intro v hv hnot
  obtain ⟨w, ω, hvw⟩ := htr v hv
  have hw : w ≠ 0 := by
    rintro rfl
    apply hnot
    rw [hvw, map_zero, zero_add]
    exact rot_mem.mp ⟨ω, rfl⟩
  have hinv := secondVar_rot (f := f) (φ x0) (fderiv ℝ φ x0 w) ω
  rw [hstat _ (projT_tangent (hu x0) _), hstat _ (projT_tangent (hu x0) _), mul_zero, sub_zero,
    sub_zero] at hinv
  rw [hvw, hinv, ← hess_gen hu hfc hf hf1 hC2 hstat w]
  exact hhess w hw

end gen

end Sphere.Work.M529
