import SphereWork.M529.M3.NCurve
import SphereWork.M529.M3.LineHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere.Tasks
open Curves

/-- Inner product along the normalized affine curve. -/
abbrev edgeCurve {n : ℕ} (X w : Points n) (i j : Fin n) (t : ℝ) : ℝ :=
  ⟪ncurve X w i t, ncurve X w j t⟫

lemma edgeCurve_zero {X w : Points n} {i j : Fin n} (hXi : ‖X i‖ = 1) (hXj : ‖X j‖ = 1) :
    edgeCurve X w i j 0 = ⟪X i, X j⟫ := by
  simp [edgeCurve, ncurve_zero hXi, ncurve_zero hXj]

lemma edgeCurve_hasDerivAt {X w : Points n} {i j : Fin n}
    (hXi : ‖X i‖ = 1) (hXj : ‖X j‖ = 1)
    (hi : ⟪X i, w i⟫ = 0) (hj : ⟪X j, w j⟫ = 0) (t : ℝ) :
    HasDerivAt (edgeCurve X w i j)
      (⟪ncurve X w i t, ncurveD X w j t⟫ + ⟪ncurveD X w i t, ncurve X w j t⟫) t := by
  have h := HasDerivAt.inner ℝ (ncurve_hasDerivAt hXi hi t) (ncurve_hasDerivAt hXj hj t)
  simpa [edgeCurve] using h

lemma edgeCurve_deriv_zero {X w : Points n} {i j : Fin n}
    (hXi : ‖X i‖ = 1) (hXj : ‖X j‖ = 1)
    (hi : ⟪X i, w i⟫ = 0) (hj : ⟪X j, w j⟫ = 0) :
    deriv (edgeCurve X w i j) 0 = edgeD X w i j := by
  rw [(edgeCurve_hasDerivAt hXi hXj hi hj 0).deriv]
  simp [ncurve_zero hXi, ncurve_zero hXj, ncurveD, rfun_zero, edgeD, add_comm]

lemma edgeCurve_second_zero {X w : Points n} {i j : Fin n}
    (hXi : ‖X i‖ = 1) (hXj : ‖X j‖ = 1)
    (hi : ⟪X i, w i⟫ = 0) (hj : ⟪X j, w j⟫ = 0) :
    HasDerivAt (deriv (edgeCurve X w i j))
      (2 * ⟪w i, w j⟫ - ⟪X i, X j⟫ * (‖w i‖ ^ 2 + ‖w j‖ ^ 2)) 0 := by
  let D : ℝ → ℝ := fun t =>
    ⟪ncurve X w i t, ncurveD X w j t⟫ + ⟪ncurveD X w i t, ncurve X w j t⟫
  have hfun : deriv (edgeCurve X w i j) = fun t => D t := by
    funext t
    exact (edgeCurve_hasDerivAt hXi hXj hi hj t).deriv
  rw [hfun]
  -- derivatives of the four factors at 0
  have hni := ncurve_hasDerivAt hXi hi 0
  have hnj := ncurve_hasDerivAt hXj hj 0
  have hdni := ncurve_second_zero hXi hi
  have hdnj := ncurve_second_zero hXj hj
  have hDj0 : ncurveD X w j 0 = w j := by
    simp [ncurveD, rfun_zero]
  have hDi0 : ncurveD X w i 0 = w i := by
    simp [ncurveD, rfun_zero]
  have hdnj' : HasDerivAt (ncurveD X w j) (-(‖w j‖ ^ 2) • X j) 0 := by
    have hfunD : ncurveD X w j = deriv (ncurve X w j) := by
      funext s
      exact ((ncurve_hasDerivAt hXj hj s).deriv).symm
    rw [hfunD]
    exact hdnj
  have hdni' : HasDerivAt (ncurveD X w i) (-(‖w i‖ ^ 2) • X i) 0 := by
    have hfunD : ncurveD X w i = deriv (ncurve X w i) := by
      funext s
      exact ((ncurve_hasDerivAt hXi hi s).deriv).symm
    rw [hfunD]
    exact hdni
  have h1 : HasDerivAt (fun t => ⟪ncurve X w i t, ncurveD X w j t⟫)
      (⟪X i, -(‖w j‖ ^ 2) • X j⟫ + ⟪w i, w j⟫) 0 := by
    have h := HasDerivAt.inner ℝ hni hdnj'
    simpa [ncurve_zero hXi, hDi0, hDj0] using h
  have h2 : HasDerivAt (fun t => ⟪ncurveD X w i t, ncurve X w j t⟫)
      (⟪-(‖w i‖ ^ 2) • X i, X j⟫ + ⟪w i, w j⟫) 0 := by
    have h := HasDerivAt.inner ℝ hdni' hnj
    simpa [ncurve_zero hXj, hDi0, hDj0, add_comm] using h
  have h := h1.add h2
  convert h using 1
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

lemma edgeCurve_inner_lt_one {X w : Points n} {i j : Fin n} (hX : Configuration X)
    (hw : Tangent X w) (hij : i < j) : ∀ᶠ t in 𝓝 (0 : ℝ), edgeCurve X w i j t < 1 := by
  have hcont : ContinuousAt (edgeCurve X w i j) 0 :=
    (edgeCurve_hasDerivAt (hX.2 i) (hX.2 j) (hw i) (hw j) 0).continuousAt
  have hlt : edgeCurve X w i j 0 < 1 := by
    rw [edgeCurve_zero (hX.2 i) (hX.2 j)]
    exact inner_lt_one_of_config X hX hij
  exact hcont.eventually_lt continuousAt_const hlt

lemma eventually_all_edgeCurve_lt_one {X w : Points n} (hX : Configuration X)
    (hw : Tangent X w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n, i < j → edgeCurve X w i j t < 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i < j
  · filter_upwards [edgeCurve_inner_lt_one hX hw hij] with t ht _
    exact ht
  · exact Eventually.of_forall fun t h => absurd h hij

lemma hasDerivAt_energy_ncurve {f : ℝ → ℝ} {X w : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    (hw : Tangent X w) :
    HasDerivAt (fun t : ℝ => Energy (dot f) (ncurve X w · t)) (firstVar f X w) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (edgeCurve X w i j t))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * edgeD X w i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hij
    have hij' := (Finset.mem_filter.mp hij).2
    have hlt := inner_lt_one_of_config X hX hij'
    have hfd := Curves.deriv_of_contDiffOn_two hf hlt
    have hfd' : HasDerivAt f (deriv f ⟪X i, X j⟫) (edgeCurve X w i j 0) := by
      simpa [edgeCurve_zero (hX.2 i) (hX.2 j)] using hfd
    have hcomp := hfd'.comp 0 (edgeCurve_hasDerivAt (hX.2 i) (hX.2 j) (hw i) (hw j) 0)
    simpa [Function.comp_def, ncurve_zero (hX.2 i), ncurve_zero (hX.2 j),
      ncurveD, rfun_zero, edgeD, add_comm] using hcomp
  have hfun : (fun t : ℝ => Energy (dot f) (ncurve X w · t)) =
      fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (edgeCurve X w i j t) := by
    funext t
    simp [Energy, dot, edgeCurve]
  rw [hfun]
  simpa [firstVar] using hsum

lemma hasDerivAt_deriv_energy_ncurve {f : ℝ → ℝ} {X w : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    (hw : Tangent X w) :
    HasDerivAt (deriv (fun t : ℝ => Energy (dot f) (ncurve X w · t)))
      (secondVar f X w) 0 := by
  have heq : deriv (fun t : ℝ => Energy (dot f) (ncurve X w · t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (edgeCurve X w i j t) * deriv (edgeCurve X w i j) t := by
    filter_upwards [eventually_all_edgeCurve_lt_one (X := X) (w := w) hX hw] with t ht
    have hderiv : HasDerivAt
        (fun t : ℝ => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (edgeCurve X w i j t))
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          deriv f (edgeCurve X w i j t) * deriv (edgeCurve X w i j) t) t := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j hij
      have hij' := (Finset.mem_filter.mp hij).2
      have hlt := ht i j hij'
      have hcat : ContDiffAt ℝ 2 f (edgeCurve X w i j t) :=
        hf.contDiffAt (isOpen_Iio.mem_nhds hlt)
      have hdiff : DifferentiableAt ℝ f (edgeCurve X w i j t) :=
        hcat.differentiableAt (by norm_num)
      have hcomp := hdiff.hasDerivAt.comp t
        (edgeCurve_hasDerivAt (hX.2 i) (hX.2 j) (hw i) (hw j) t)
      simpa [Function.comp_def, (edgeCurve_hasDerivAt (hX.2 i) (hX.2 j) (hw i) (hw j) t).deriv]
        using hcomp
    have hfun : (fun t : ℝ => Energy (dot f) (ncurve X w · t)) =
        fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (edgeCurve X w i j t) := by
      funext s
      simp [Energy, dot, edgeCurve]
    rw [hfun]
    exact hderiv.deriv
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (edgeCurve X w i j t) * deriv (edgeCurve X w i j) t)
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X w i j) ^ 2 +
         deriv f ⟪X i, X j⟫ *
          (2 * ⟪w i, w j⟫ - ⟪X i, X j⟫ * (‖w i‖ ^ 2 + ‖w j‖ ^ 2)))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hij
    have hij' := (Finset.mem_filter.mp hij).2
    have hlt := inner_lt_one_of_config X hX hij'
    have hfd := Curves.deriv_deriv_of_contDiffOn_two hf hlt
    have hfd' : HasDerivAt (deriv f) ((iteratedDeriv 2 f) ⟪X i, X j⟫)
        (edgeCurve X w i j 0) := by
      simpa [edgeCurve_zero (hX.2 i) (hX.2 j)] using hfd
    have hcomp := hfd'.comp 0 (edgeCurve_hasDerivAt (hX.2 i) (hX.2 j) (hw i) (hw j) 0)
    have hcomp' : HasDerivAt (fun t => deriv f (edgeCurve X w i j t))
        ((iteratedDeriv 2 f ⟪X i, X j⟫) * edgeD X w i j) 0 := by
      simpa [Function.comp_def, ncurve_zero (hX.2 i), ncurve_zero (hX.2 j),
        ncurveD, rfun_zero, edgeD, add_comm] using hcomp
    have hsecond := edgeCurve_second_zero (X := X) (w := w) (i := i) (j := j)
      (hX.2 i) (hX.2 j) (hw i) (hw j)
    have hprod := hcomp'.mul hsecond
    convert hprod using 1
    rw [edgeCurve_deriv_zero (hX.2 i) (hX.2 j) (hw i) (hw j)]
    rw [edgeCurve_zero (hX.2 i) (hX.2 j)]
    ring
  have hres := hsum.congr_of_eventuallyEq heq
  simpa [secondVar] using hres

lemma iteratedDeriv_two_energy_ncurve {f : ℝ → ℝ} {X w : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    (hw : Tangent X w) :
    iteratedDeriv 2 (fun t : ℝ => Energy (dot f) (ncurve X w · t)) 0 =
      secondVar f X w := by
  have htwo : iteratedDeriv 2 (fun t : ℝ => Energy (dot f) (ncurve X w · t)) =
      deriv (deriv (fun t : ℝ => Energy (dot f) (ncurve X w · t))) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htwo]
  exact (hasDerivAt_deriv_energy_ncurve hf hX hw).deriv


lemma normChart_line_eq_ncurve {n d : ℕ} (X : Points n) (L : Vec d →ₗ[ℝ] Points n)
    (v : Vec d) (t : ℝ) :
    normChart X L (t • v) = fun i => ncurve X (L v) i t := by
  funext i
  simp [normChart, ncurve, map_smul]

lemma contDiffAt_energy_normChart {n d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {X : Points n} (hX : Configuration X)
    (L : Vec d →ₗ[ℝ] Points n) :
    ContDiffAt ℝ 2 (fun y => Energy (dot f) (normChart X L y)) 0 := by
  have hnc := contDiffAt_normChart X hX.2 L
  have hcoord : ∀ i : Fin n, ContDiffAt ℝ 2 (fun y : Vec d => normChart X L y i) 0 :=
    fun i => (contDiffAt_pi.mp hnc) i
  unfold Energy
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hinner : ContDiffAt ℝ 2
      (fun y : Vec d => ⟪normChart X L y i, normChart X L y j⟫) 0 :=
    ContDiffAt.inner ℝ (hcoord i) (hcoord j)
  have h0 : (fun y : Vec d => ⟪normChart X L y i, normChart X L y j⟫) 0 =
      ⟪X i, X j⟫ := by
    simp [normChart_zero X hX.2 L]
  have hlt : ⟪X i, X j⟫ < 1 := inner_lt_one_of_config X hX hij
  have hf' : ContDiffAt ℝ 2 f ((fun y : Vec d => ⟪normChart X L y i, normChart X L y j⟫) 0) := by
    rw [h0]
    exact hf.contDiffAt (isOpen_Iio.mem_nhds hlt)
  simpa [Function.comp_def, dot] using hf'.comp 0 hinner

lemma hessAt_energy_normChart {n d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {X : Points n} (hX : Configuration X)
    (L : Vec d →ₗ[ℝ] Points n) (hL : ∀ y : Vec d, Tangent X (L y)) (v : Vec d) :
    hessAt (fun y => Energy (dot f) (normChart X L y)) 0 v = secondVar f X (L v) := by
  rw [hessAt_eq_iteratedDeriv_two_line (contDiffAt_energy_normChart hf hX L) v]
  have hfun : (fun t : ℝ => Energy (dot f) (normChart X L (0 + t • v))) =
      fun t : ℝ => Energy (dot f) (fun i => ncurve X (L v) i t) := by
    funext t
    rw [zero_add, normChart_line_eq_ncurve]
  rw [hfun]
  exact iteratedDeriv_two_energy_ncurve hf hX (hL v)

end Sphere.Proofs.M529Work.M3
