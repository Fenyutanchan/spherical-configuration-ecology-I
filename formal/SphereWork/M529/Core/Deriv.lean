import SphereWork.M529.Core.Smooth
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# M529：沿曲线的一阶与二阶导数

对逐边的势族 `F i j`，曲线 `Γ` 上的配对和 `pairSum F (Γ t)` 的一阶导数与二阶导数公式；
以及二阶连续可微函数沿直线的二阶导数等于 `hessAt`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

variable {n : ℕ}

/-- 逐边势族的配对和。 -/
def pairSum (F : Fin n → Fin n → ℝ → ℝ) (X : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j ⟪X i, X j⟫

theorem energy_eq_pairSum (f : ℝ → ℝ) (X : Points n) :
    Energy (dot f) X = pairSum (fun _ _ => f) X := rfl

/-- 一阶导数的被加项。 -/
def firstTerm (F1 : Fin n → Fin n → ℝ → ℝ) (X V : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    F1 i j ⟪X i, X j⟫ * (⟪V i, X j⟫ + ⟪X i, V j⟫)

/-- 二阶导数的值。 -/
def secondTerm (F1 F2 : Fin n → Fin n → ℝ → ℝ) (X V A : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (F2 i j ⟪X i, X j⟫ * (⟪V i, X j⟫ + ⟪X i, V j⟫) ^ 2 +
      F1 i j ⟪X i, X j⟫ * (⟪A i, X j⟫ + 2 * ⟪V i, V j⟫ + ⟪X i, A j⟫))

/-- 逐点取分量的导数。 -/
theorem hasDerivAt_point {Γ : ℝ → Points n} {V : Points n} {t : ℝ} (h : HasDerivAt Γ V t)
    (i : Fin n) : HasDerivAt (fun s => Γ s i) (V i) t :=
  (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => E) (φ := Γ) (φ' := V)).mp h i

/-- 由分量的导数得到整体导数。 -/
theorem hasDerivAt_points {Γ : ℝ → Points n} {V : Points n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => Γ s i) (V i) t) : HasDerivAt Γ V t :=
  (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => E) (φ := Γ) (φ' := V)).mpr h

section curve
variable {F F1 F2 : Fin n → Fin n → ℝ → ℝ}

theorem hasDerivAt_pairSum (hF : ∀ i j t, HasDerivAt (F i j) (F1 i j t) t)
    {Γ : ℝ → Points n} {V : Points n} {t : ℝ} (hΓ : HasDerivAt Γ V t) :
    HasDerivAt (fun s => pairSum F (Γ s)) (firstTerm F1 (Γ t) V) t := by
  unfold pairSum firstTerm
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hi : HasDerivAt (fun s => Γ s i) (V i) t := hasDerivAt_point hΓ i
  have hj : HasDerivAt (fun s => Γ s j) (V j) t := hasDerivAt_point hΓ j
  have hin := hi.inner ℝ hj
  have hc := HasDerivAt.comp (h := fun s => ⟪Γ s i, Γ s j⟫) (h₂ := F i j) t (hF i j _) hin
  exact hc.congr_deriv (by ring)

theorem hasDerivAt_firstTerm (hF1 : ∀ i j t, HasDerivAt (F1 i j) (F2 i j t) t)
    {Γ Γ1 : ℝ → Points n} {A : Points n}
    (hΓ : HasDerivAt Γ (Γ1 0) 0) (hΓ1 : HasDerivAt Γ1 A 0) :
    HasDerivAt (fun s => firstTerm F1 (Γ s) (Γ1 s)) (secondTerm F1 F2 (Γ 0) (Γ1 0) A) 0 := by
  unfold firstTerm secondTerm
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hi : HasDerivAt (fun s => Γ s i) (Γ1 0 i) 0 := hasDerivAt_point hΓ i
  have hj : HasDerivAt (fun s => Γ s j) (Γ1 0 j) 0 := hasDerivAt_point hΓ j
  have ai : HasDerivAt (fun s => Γ1 s i) (A i) 0 := hasDerivAt_point hΓ1 i
  have aj : HasDerivAt (fun s => Γ1 s j) (A j) 0 := hasDerivAt_point hΓ1 j
  have hin := hi.inner ℝ hj
  have hc := HasDerivAt.comp (h := fun s => ⟪Γ s i, Γ s j⟫) (h₂ := F1 i j) (0 : ℝ)
    (hF1 i j _) hin
  have he := (ai.inner ℝ hj).add (hi.inner ℝ aj)
  refine (hc.mul he).congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply]
  ring

end curve

/-! ## 直线上的导数 -/

section line
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {x w : V}

theorem line_hasDerivAt {t : ℝ} (hG : DifferentiableAt ℝ G (x + t • w)) :
    HasDerivAt (fun s => G (x + s • w)) (fderiv ℝ G (x + t • w) w) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  exact hG.hasFDerivAt.comp_hasDerivAt t hl

theorem line_eventually (hG : ContDiffAt ℝ 2 G x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => G (x + s • w)) (fderiv ℝ G (x + t • w) w) t := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G y := hG.eventually (by simp)
  have hcont : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • w) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hcont.eventually hev] with t ht
  exact line_hasDerivAt (ht.differentiableAt (by norm_num))

theorem line_second (hG : ContDiffAt ℝ 2 G x) :
    HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • w) w) (hessAt G x w) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (m := 1) (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hc := hd.comp_hasDerivAt (0 : ℝ) hl
  have h := hc.clm_apply (hasDerivAt_const (0 : ℝ) w)
  unfold hessAt
  refine h.congr_deriv ?_
  simp

/-- 二阶导数经曲线计算。 -/
theorem hess_eq (hG : ContDiffAt ℝ 2 G x) {D1 : ℝ → ℝ} {D2 : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => G (x + s • w)) (D1 t) t)
    (h2 : HasDerivAt D1 D2 0) : hessAt G x w = D2 := by
  have he : D1 =ᶠ[𝓝 0] fun t => fderiv ℝ G (x + t • w) w := by
    filter_upwards [h1, line_eventually (w := w) hG] with t ha hb
    exact ha.unique hb
  exact (line_second hG).unique (h2.congr_of_eventuallyEq he.symm)

/-- 一阶导数经曲线计算。 -/
theorem fderiv_eq (hG : DifferentiableAt ℝ G x) {D : ℝ}
    (h : HasDerivAt (fun s : ℝ => G (x + s • w)) D 0) : fderiv ℝ G x w = D := by
  have h0 := line_hasDerivAt (t := 0) (w := w) (by rwa [zero_smul, add_zero])
  rw [zero_smul, add_zero] at h0
  exact h0.unique h

end line

end Sphere.Work.M529
