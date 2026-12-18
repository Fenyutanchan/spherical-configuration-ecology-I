/- 本文件改编自已合并的 `SphereWork/M564/Circle.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Circle.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Circle.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Spherical paths and their two derivatives, adapted for the present penalty proof
   from SphereProofs/M125.lean by @rofmulc18k (PR #599),
   1a96a1fea7544efd22b3ca7182007a12871bc535, CC BY-NC 4.0. -/
import SphereTasks.Part1B
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
namespace Sphere.Work.M567
open Sphere.Tasks

namespace Circle
variable {n : ℕ}

def q (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖) * Real.sin (s * ‖v i‖)) • X i + Real.cos (s * ‖v i‖) • v i

def rvec (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖ ^ 2) * Real.cos (s * ‖v i‖)) • X i +
    (-(‖v i‖) * Real.sin (s * ‖v i‖)) • v i

private lemma hasDerivAt_lin (s r : ℝ) :
    HasDerivAt (fun t : ℝ => t * r) r s := by
  simpa using (hasDerivAt_id s).mul_const r

private lemma hasDerivAt_sin_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t * r)) (Real.cos (s * r) * r) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (s * r)).comp s (hasDerivAt_lin s r)

private lemma hasDerivAt_cos_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t * r)) (-(Real.sin (s * r) * r)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (s * r)).comp s (hasDerivAt_lin s r)

lemma hasDerivAt_sphericalPath_apply (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalPath X v t i) (q X v i s) s := by
  by_cases hv : v i = 0
  · have hconst : (fun t : ℝ => sphericalPath X v t i) = fun _ => X i := by
      funext t
      simp [sphericalPath, hv]
    have hq : q X v i s = 0 := by simp [q, hv]
    rw [hconst, hq]
    exact hasDerivAt_const s (X i)
  · have hr : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hcos := hasDerivAt_cos_mul s ‖v i‖
    have hsin := hasDerivAt_sin_mul s ‖v i‖
    have hsin_div : HasDerivAt (fun t : ℝ => Real.sin (t * ‖v i‖) / ‖v i‖)
        (Real.cos (s * ‖v i‖)) s := by
      have h := hsin.div_const (‖v i‖)
      convert h using 1
      field_simp [hr]
    have hsum := (hcos.smul_const (X i)).add (hsin_div.smul_const (v i))
    have hfun : (fun t : ℝ => sphericalPath X v t i) =
        fun t : ℝ => Real.cos (t * ‖v i‖) • X i +
          (Real.sin (t * ‖v i‖) / ‖v i‖) • v i := by
      rfl
    rw [hfun]
    convert hsum using 1
    simp only [q]
    congr 1
    · congr 1
      ring

lemma hasDerivAt_q (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (q X v i) (rvec X v i s) s := by
  let r := ‖v i‖
  have hsin := hasDerivAt_sin_mul s r
  have hcos := hasDerivAt_cos_mul s r
  have hsc1 : HasDerivAt (fun t : ℝ => -r * Real.sin (t * r))
      ((-r) * (Real.cos (s * r) * r)) s := by
    simpa using hsin.const_mul (-r)
  have hsc2 : HasDerivAt (fun t : ℝ => Real.cos (t * r))
      (-(Real.sin (s * r) * r)) s := hcos
  have hsum := (hsc1.smul_const (X i)).add (hsc2.smul_const (v i))
  have hfun : q X v i = fun t : ℝ => (-r * Real.sin (t * r)) • X i +
      Real.cos (t * r) • v i := by
    rfl
  rw [hfun]
  convert hsum using 1
  simp only [rvec, r]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

lemma p_zero (X v : Points n) (i : Fin n) :
    sphericalPath X v 0 i = X i := by
  simp [sphericalPath]

lemma q_zero (X v : Points n) (i : Fin n) :
    q X v i 0 = v i := by
  simp [q]

lemma rvec_zero (X v : Points n) (i : Fin n) :
    rvec X v i 0 = (-(‖v i‖ ^ 2)) • X i := by
  simp [rvec]




lemma sphericalPath_norm (X v : Points n) (hX : Configuration X) (hv : Tangent X v)
    (i : Fin n) (s : ℝ) : ‖sphericalPath X v s i‖ = 1 := by
  by_cases hw : v i = 0
  · simp [sphericalPath, hw, hX.2 i]
  · have hr : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let r := ‖v i‖
    let a := Real.cos (s * r)
    let b := Real.sin (s * r) / r
    have hperp : ⟪a • X i, b • v i⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hv i]
      simp
    have h1 : ‖a • X i‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hX.2 i, mul_one, sq_abs]
    have h2 : ‖b • v i‖ ^ 2 = Real.sin (s * r) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hb : b ^ 2 * r ^ 2 = Real.sin (s * r) ^ 2 := by
        dsimp [b]
        rw [div_pow]
        field_simp [hr]
        exact mul_div_cancel_left₀ _ (by simpa [r] using hr)
      simpa [r, sq] using hb
    have hnorm2 : ‖sphericalPath X v s i‖ ^ 2 = 1 := by
      have hpath : sphericalPath X v s i = a • X i + b • v i := rfl
      rw [hpath, norm_add_sq_real, hperp, h1, h2]
      simp only [mul_zero, add_zero]
      dsimp [a]
      nlinarith [Real.sin_sq_add_cos_sq (s * r)]
    nlinarith [norm_nonneg (sphericalPath X v s i)]


def g (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, sphericalPath X v s j⟫

def g' (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, q X v j s⟫ + ⟪q X v i s, sphericalPath X v s j⟫

lemma hasDerivAt_g (X v : Points n) (i j : Fin n) (s : ℝ) :
    HasDerivAt (g X v i j) (g' X v i j s) s := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_sphericalPath_apply X v i s)
    (hasDerivAt_sphericalPath_apply X v j s)
  change HasDerivAt (fun t : ℝ => ⟪sphericalPath X v t i, sphericalPath X v t j⟫)
    (⟪sphericalPath X v s i, q X v j s⟫ + ⟪q X v i s, sphericalPath X v s j⟫) s
  convert h using 1

lemma g_zero (X v : Points n) (i j : Fin n) :
    g X v i j 0 = ⟪X i, X j⟫ := by
  simp [g, p_zero]

lemma g'_zero (X v : Points n) (i j : Fin n) :
    g' X v i j 0 = edgeD X v i j := by
  simp [g', edgeD, p_zero, q_zero, add_comm]

lemma hasDerivAt_g'_zero (X v : Points n) (i j : Fin n) :
    HasDerivAt (g' X v i j)
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) 0 := by
  have hp_i := hasDerivAt_sphericalPath_apply X v i 0
  have hp_j := hasDerivAt_sphericalPath_apply X v j 0
  have hq_i := hasDerivAt_q X v i 0
  have hq_j := hasDerivAt_q X v j 0
  have h1 : HasDerivAt (fun s => ⟪sphericalPath X v s i, q X v j s⟫)
      (⟪sphericalPath X v 0 i, rvec X v j 0⟫ + ⟪q X v i 0, q X v j 0⟫) 0 :=
    HasDerivAt.inner ℝ hp_i hq_j
  have h2 : HasDerivAt (fun s => ⟪q X v i s, sphericalPath X v s j⟫)
      (⟪q X v i 0, q X v j 0⟫ + ⟪rvec X v i 0, sphericalPath X v 0 j⟫) 0 :=
    HasDerivAt.inner ℝ hq_i hp_j
  have h := h1.add h2
  convert h using 1
  · rfl
  · simp only [p_zero, q_zero, rvec_zero]
    rw [real_inner_smul_right, real_inner_smul_left]
    ring

private lemma inner_lt_one_of_config (X : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ⟪X i, X j⟫ < 1 := by
  have hne : X i - X j ≠ 0 := by
    intro h
    have heq : X i = X j := sub_eq_zero.mp h
    exact (ne_of_lt hij) (hX.1 heq)
  have hpos : 0 < ‖X i - X j‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq := norm_sub_sq_real (X i) (X j)
  rw [hX.2 i, hX.2 j] at hsq
  nlinarith

private lemma eventually_g_lt_one (X v : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ∀ᶠ s in 𝓝 (0 : ℝ), g X v i j s < 1 := by
  have hcont : ContinuousAt (g X v i j) 0 := (hasDerivAt_g X v i j 0).continuousAt
  have hlt : g X v i j 0 < 1 := by
    simpa [g_zero] using inner_lt_one_of_config X hX hij
  exact hcont.eventually_lt continuousAt_const hlt


private lemma deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt f (deriv f x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  exact (hcat.differentiableAt (by norm_num)).hasDerivAt

private lemma deriv_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt (deriv f) ((iteratedDeriv 2 f) x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  have hcd1 : ContDiffAt ℝ 1 (deriv f) x := hcat.derivWithin (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv f) x := hcd1.differentiableAt (by norm_num)
  have h := hdiff.hasDerivAt
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  simpa [htwo] using h

private lemma hasDerivAt_edgeF {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => f (g X v i j s))
      (deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt f (deriv f ⟪X i, X j⟫) (g X v i j 0) := by
    simpa [g_zero] using hfd
  have hg0 := hasDerivAt_g X v i j 0
  have hcomp := hfd'.comp 0 hg0
  simpa [Function.comp_def, g'_zero] using hcomp

private lemma hasDerivAt_edgeH {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => deriv f (g X v i j s) * g' X v i j s)
      (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
       deriv f ⟪X i, X j⟫ *
        (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt (deriv f) ((iteratedDeriv 2 f) ⟪X i, X j⟫)
      (g X v i j 0) := by
    simpa [g_zero] using hfd
  have hg0 := hasDerivAt_g X v i j 0
  have hcomp : HasDerivAt (fun s => deriv f (g X v i j s))
      ((iteratedDeriv 2 f ⟪X i, X j⟫) * edgeD X v i j) 0 := by
    have h := hfd'.comp 0 hg0
    simpa [Function.comp_def, g'_zero] using h
  have hprod := hcomp.mul (hasDerivAt_g'_zero X v i j)
  convert hprod using 1
  simp [g'_zero, g_zero]
  ring

private lemma injective_of_inner_lt_one {Y : Points n}
    (hYnorm : ∀ i, ‖Y i‖ = 1)
    (hlt : ∀ i j : Fin n, i < j → ⟪Y i, Y j⟫ < 1) : Function.Injective Y := by
  intro i j hij
  by_contra hne
  have hne' : i ≠ j := hne
  rcases lt_or_gt_of_ne hne' with hltij | hgtij
  · have h := hlt i j hltij
    have hi : ⟪Y i, Y j⟫ = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, hYnorm j]
      norm_num
    linarith
  · have h := hlt j i hgtij
    have hj : ⟪Y j, Y i⟫ = 1 := by
      rw [← hij, real_inner_self_eq_norm_sq, hYnorm i]
      norm_num
    linarith

private lemma eventually_all_g_lt_one (X v : Points n) (hX : Configuration X) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin n, i < j → g X v i j s < 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i < j
  · filter_upwards [eventually_g_lt_one X v hX hij] with s hs
    intro _
    exact hs
  · exact Filter.Eventually.of_forall (fun s h => absurd h hij)

private lemma eventually_configuration (X v : Points n) (hX : Configuration X)
    (hv : Tangent X v) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Configuration (sphericalPath X v s) := by
  filter_upwards [eventually_all_g_lt_one X v hX] with s hs
  refine ⟨?_, fun i => sphericalPath_norm X v hX hv i s⟩
  exact injective_of_inner_lt_one
    (fun i => sphericalPath_norm X v hX hv i s) hs


private lemma hasDerivAt_energy {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (fun s => Energy (dot f) (sphericalPath X v s)) (firstVar f X v) 0 := by
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (g X v i j s))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_edgeF hf hX (Finset.mem_filter.mp hj).2
  simpa [Energy, dot, firstVar, g] using hsum

private lemma hasDerivAt_deriv_energy {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (deriv (fun s => Energy (dot f) (sphericalPath X v s)))
      (secondVar f X v) 0 := by
  have heq : deriv (fun s => Energy (dot f) (sphericalPath X v s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (g X v i j s) * g' X v i j s := by
    filter_upwards [eventually_all_g_lt_one X v hX] with s hs
    have hderiv : HasDerivAt
        (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (g X v i j s))
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          deriv f (g X v i j s) * g' X v i j s) s := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j hj
      have hlt := hs i j (Finset.mem_filter.mp hj).2
      have hcat : ContDiffAt ℝ 2 f (g X v i j s) :=
        hf.contDiffAt (isOpen_Iio.mem_nhds hlt)
      have hdiff : DifferentiableAt ℝ f (g X v i j s) :=
        hcat.differentiableAt (by norm_num)
      have hcomp := hdiff.hasDerivAt.comp s (hasDerivAt_g X v i j s)
      simpa [Function.comp_def] using hcomp
    have hfun : (fun s => Energy (dot f) (sphericalPath X v s)) =
        fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (g X v i j s) := by
      funext t
      simp [Energy, dot, g]
    rw [hfun]
    exact hderiv.deriv
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (g X v i j s) * g' X v i j s)
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
         deriv f ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_edgeH hf hX (Finset.mem_filter.mp hj).2
  have hres := hsum.congr_of_eventuallyEq heq
  simpa [secondVar] using hres

end Circle

theorem circle_variation : M125 := by
  intro n f X v hf hX hv
  dsimp only
  exact ⟨Circle.eventually_configuration X v hX hv,
    Circle.hasDerivAt_energy hf hX,
    Circle.hasDerivAt_deriv_energy hf hX⟩

end Sphere.Work.M567
