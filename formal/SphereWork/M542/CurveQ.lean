import SphereWork.M542.Gen
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# M542：沿曲线的二阶导数等于二次型

对单位点组曲线 `Γ`，加权能量 `Λ(Y) = ∑_{i<j} (f(G) + W G)` 沿曲线的一阶导数为
`∑_{i<j} (f'(G) + W) edgeD`，二阶导数为
`∑_{i<j} [f''(G) edgeD² + c(⟪A_i, Z_j⟫ + 2⟪V_i, V_j⟫ + ⟪Z_i, A_j⟫)]`。
单位长度给出 `⟪A_i, Z_i⟫ = -‖V_i‖²`；合力平行于点时 `∑_{i<j} c(⟪A_i, Z_j⟫ + ⟪Z_i, A_j⟫) = ∑_i λ_i ⟪A_i, Z_i⟫`，
于是二阶导数等于二次型 `Q(V)`。逐边求导的引理改编自本人已合并的 `SphereWork/M543/Deriv.lean`（PR #831）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem hasDerivAt_point {n : ℕ} {Γ : ℝ → Points n} {V : Points n} {t : ℝ}
    (h : HasDerivAt Γ V t) (i : Fin n) : HasDerivAt (fun s => Γ s i) (V i) t :=
  (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => E) (φ := Γ) (φ' := V)).mp h i

theorem hasDerivAt_points {n : ℕ} {Γ : ℝ → Points n} {V : Points n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => Γ s i) (V i) t) : HasDerivAt Γ V t :=
  (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => E) (φ := Γ) (φ' := V)).mpr h

section curve
variable {f f1 f2 : ℝ → ℝ} (W : Fin 8 → Fin 8 → ℝ)

/-- 加权能量。 -/
def lam (f : ℝ → ℝ) (Y : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (f ⟪Y i, Y j⟫ + W i j * ⟪Y i, Y j⟫)

/-- 加权能量的一阶导数。 -/
def lam1 (f1 : ℝ → ℝ) (Y V : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (f1 ⟪Y i, Y j⟫ + W i j) * edgeD Y V i j

/-- 加权能量的二阶导数。 -/
def lam2 (f1 f2 : ℝ → ℝ) (Y V A : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
    (f2 ⟪Y i, Y j⟫ * edgeD Y V i j ^ 2 +
      (f1 ⟪Y i, Y j⟫ + W i j) * (⟪A i, Y j⟫ + 2 * ⟪V i, V j⟫ + ⟪Y i, A j⟫))

theorem hasDerivAt_lam (hf : ∀ t, HasDerivAt f (f1 t) t) {Γ : ℝ → Points 8} {V : Points 8}
    {t : ℝ} (hΓ : HasDerivAt Γ V t) :
    HasDerivAt (fun s => lam W f (Γ s)) (lam1 W f1 (Γ t) V) t := by
  unfold lam lam1
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hi : HasDerivAt (fun s => Γ s i) (V i) t := hasDerivAt_point hΓ i
  have hj : HasDerivAt (fun s => Γ s j) (V j) t := hasDerivAt_point hΓ j
  have hin := hi.inner ℝ hj
  have hc := HasDerivAt.comp (h := fun s => ⟪Γ s i, Γ s j⟫) (h₂ := f) t (hf _) hin
  have hW := hin.const_mul (W i j)
  refine (hc.add hW).congr_deriv ?_
  unfold edgeD
  ring

theorem hasDerivAt_lam1 (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) {Γ Γ1 : ℝ → Points 8} {A : Points 8}
    {t0 : ℝ} (hΓ : HasDerivAt Γ (Γ1 t0) t0) (hΓ1 : HasDerivAt Γ1 A t0) :
    HasDerivAt (fun s => lam1 W f1 (Γ s) (Γ1 s)) (lam2 W f1 f2 (Γ t0) (Γ1 t0) A) t0 := by
  unfold lam1 lam2
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hi : HasDerivAt (fun s => Γ s i) (Γ1 t0 i) t0 := hasDerivAt_point hΓ i
  have hj : HasDerivAt (fun s => Γ s j) (Γ1 t0 j) t0 := hasDerivAt_point hΓ j
  have ai : HasDerivAt (fun s => Γ1 s i) (A i) t0 := hasDerivAt_point hΓ1 i
  have aj : HasDerivAt (fun s => Γ1 s j) (A j) t0 := hasDerivAt_point hΓ1 j
  have hin := hi.inner ℝ hj
  have hc := HasDerivAt.comp (h := fun s => ⟪Γ s i, Γ s j⟫) (h₂ := f1) t0 (hf1 _) hin
  have he := (ai.inner ℝ hj).add (hi.inner ℝ aj)
  refine ((hc.add_const (W i j)).mul he).congr_deriv ?_
  unfold edgeD
  simp only [Function.comp_apply, Pi.add_apply]
  ring

end curve

/-! ## 单位长度给出的加速度分量 -/

theorem accel_inner {Γ Γ1 : ℝ → Points 8} {A : Points 8} {t0 : ℝ}
    (hΓ : ∀ᶠ t in 𝓝 t0, HasDerivAt Γ (Γ1 t) t) (hΓ1 : HasDerivAt Γ1 A t0)
    (hunit : ∀ᶠ t in 𝓝 t0, ∀ i, ‖Γ t i‖ = 1) (i : Fin 8) :
    ⟪A i, Γ t0 i⟫ = -‖Γ1 t0 i‖ ^ 2 := by
  -- `⟪Γ₁ t i, Γ t i⟫` 在 `t₀` 附近为零
  have hz : ∀ᶠ t in 𝓝 t0, ⟪Γ1 t i, Γ t i⟫ = 0 := by
    have hev : ∀ᶠ t in 𝓝 t0, ∀ᶠ s in 𝓝 t, ⟪Γ s i, Γ s i⟫ = 1 := by
      filter_upwards [hunit.eventually_nhds] with t ht
      filter_upwards [ht] with s hs
      rw [real_inner_self_eq_norm_sq, hs i, one_pow]
    filter_upwards [hΓ, hev] with t ht hs
    have hi := hasDerivAt_point ht i
    have h2 := hi.inner ℝ hi
    have h3 : HasDerivAt (fun s => ⟪Γ s i, Γ s i⟫) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hs
    have := h2.unique h3
    have e : ⟪Γ t i, Γ1 t i⟫ = ⟪Γ1 t i, Γ t i⟫ := real_inner_comm _ _
    linarith
  have hi0 := hasDerivAt_point (hΓ.self_of_nhds) i
  have ai := hasDerivAt_point hΓ1 i
  have hd := ai.inner ℝ hi0
  have h0 : HasDerivAt (fun t => ⟪Γ1 t i, Γ t i⟫) 0 t0 :=
    (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hz
  have := hd.unique h0
  rw [real_inner_self_eq_norm_sq] at this
  linarith

/-! ## 二阶导数等于二次型 -/

section main
variable {f f1 f2 : ℝ → ℝ} {W : Fin 8 → Fin 8 → ℝ}

theorem lam2_eq_qform (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hW : ∀ i j, W i j = W j i) {Z V A : Points 8}
    (hpar : ∀ i, force Z (cc f Z W) i = ⟪force Z (cc f Z W) i, Z i⟫ • Z i)
    (hA : ∀ i, ⟪A i, Z i⟫ = -‖V i‖ ^ 2) :
    lam2 W f1 f2 Z V A = qform f Z W V := by
  have hd : deriv f = f1 := funext fun t => (hf t).deriv
  have hd2 : iteratedDeriv 2 f = f2 := by
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact (hf1 t).deriv
  have hcs := cc_symm f Z W hW
  have key : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      cc f Z W i j * (⟪A i, Z j⟫ + ⟪Z i, A j⟫) =
      -∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        cc f Z W i j * ⟪Z i, Z j⟫ * (‖V i‖ ^ 2 + ‖V j‖ ^ 2) := by
    have h1 := csum_grad Z A (cc f Z W) hcs
    unfold edgeD at h1
    rw [h1, pair_split (fun i j => cc f Z W i j * ⟪Z i, Z j⟫)
      (fun i j => by rw [hcs, real_inner_comm]) (fun i => ‖V i‖ ^ 2), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hpar i, real_inner_smul_right, hA i, ← force_inner]
    ring
  unfold lam2 qform bform
  rw [hd2]
  have e : ∀ i j, f2 ⟪Z i, Z j⟫ * edgeD Z V i j ^ 2 +
      (f1 ⟪Z i, Z j⟫ + W i j) * (⟪A i, Z j⟫ + 2 * ⟪V i, V j⟫ + ⟪Z i, A j⟫) =
      (f2 ⟪Z i, Z j⟫ * (edgeD Z V i j * edgeD Z V i j) +
        cc f Z W i j * (⟪V i, V j⟫ + ⟪V i, V j⟫ - ⟪Z i, Z j⟫ * (⟪V i, V i⟫ + ⟪V j, V j⟫))) +
      (cc f Z W i j * (⟪A i, Z j⟫ + ⟪Z i, A j⟫) +
        cc f Z W i j * ⟪Z i, Z j⟫ * (‖V i‖ ^ 2 + ‖V j‖ ^ 2)) := by
    intro i j
    unfold cc
    rw [hd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  simp only [e, sum_add_distrib, key]
  ring

/-- 沿单位曲线，加权能量的二阶导数等于二次型。 -/
theorem iter2_lam {Γ Γ1 : ℝ → Points 8} {A : Points 8} {t0 : ℝ}
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hW : ∀ i j, W i j = W j i)
    (hΓ : ∀ᶠ t in 𝓝 t0, HasDerivAt Γ (Γ1 t) t) (hΓ1 : HasDerivAt Γ1 A t0)
    (hunit : ∀ᶠ t in 𝓝 t0, ∀ i, ‖Γ t i‖ = 1)
    (hpar : ∀ i, force (Γ t0) (cc f (Γ t0) W) i =
      ⟪force (Γ t0) (cc f (Γ t0) W) i, Γ t0 i⟫ • Γ t0 i)
    {g : ℝ → ℝ} {K : ℝ} (hg : ∀ᶠ t in 𝓝 t0, lam W f (Γ t) = g t + K) :
    iteratedDeriv 2 g t0 = qform f (Γ t0) W (Γ1 t0) := by
  have hd1 : deriv g =ᶠ[𝓝 t0] fun t => lam1 W f1 (Γ t) (Γ1 t) := by
    filter_upwards [hΓ.eventually_nhds, hg.eventually_nhds] with t ht hgt
    have h1 := hasDerivAt_lam W hf ht.self_of_nhds
    have h2 : HasDerivAt (fun s => g s + K) (lam1 W f1 (Γ t) (Γ1 t)) t :=
      h1.congr_of_eventuallyEq (by filter_upwards [hgt] with s hs; exact hs.symm)
    have h3 : HasDerivAt g (lam1 W f1 (Γ t) (Γ1 t)) t := by
      have := h2.sub_const K
      simpa using this
    exact h3.deriv
  have h2 := hasDerivAt_lam1 W hf1 hΓ.self_of_nhds hΓ1
  rw [lam2_eq_qform hf hf1 hW hpar (accel_inner hΓ hΓ1 hunit)] at h2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
  exact h2.deriv

end main

end Sphere.Work.M542
