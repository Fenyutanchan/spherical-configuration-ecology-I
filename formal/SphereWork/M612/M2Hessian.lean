import SphereWork.M612.Final
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Work.M612
open Sphere Sphere.Tasks

/-! ## The rational chart components -/

/-- Cosine-like component of the stereographic chart at radius `r`. -/
def chartC (r t : ℝ) : ℝ := (1 - t ^ 2 * r) / (1 + t ^ 2 * r)
/-- Sine-like component of the stereographic chart at radius `r`. -/
def chartS (r t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2 * r)

lemma chartC_zero (r : ℝ) : chartC r 0 = 1 := by simp [chartC]
lemma chartS_zero (r : ℝ) : chartS r 0 = 0 := by simp [chartS]

lemma hasDerivAt_chartC (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (chartC r) (-4 * r * t / (1 + t ^ 2 * r) ^ 2) t := by
  unfold chartC
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * r) (2 * t * r) t := by
    simpa using h1.mul_const r
  have hnum : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * r) (-2 * t * r) t := by
    have h3 := HasDerivAt.const_sub (1:ℝ) h2
    convert h3 using 1
    ring
  have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * r) (2 * t * r) t := by
    have h3 := HasDerivAt.const_add (1:ℝ) h2
    convert h3 using 1
  have hne : (1 + t ^ 2 * r) ≠ 0 := by
    have : 0 ≤ t ^ 2 * r := mul_nonneg (sq_nonneg t) hr
    linarith
  have h := hnum.div hden hne
  convert h using 1
  field_simp
  ring

lemma hasDerivAt_chartS (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (chartS r) (2 * (1 - t ^ 2 * r) / (1 + t ^ 2 * r) ^ 2) t := by
  unfold chartS
  have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * r) (2 * t * r) t := by
    simpa using h1.mul_const r
  have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * r) (2 * t * r) t := by
    have h3 := HasDerivAt.const_add (1:ℝ) h2
    convert h3 using 1
  have hne : (1 + t ^ 2 * r) ≠ 0 := by
    have : 0 ≤ t ^ 2 * r := mul_nonneg (sq_nonneg t) hr
    linarith
  have h := hnum.div hden hne
  convert h using 1
  field_simp
  ring

lemma deriv_chartC (r : ℝ) (hr : 0 ≤ r) :
    deriv (chartC r) = fun t : ℝ => -4 * r * t / (1 + t ^ 2 * r) ^ 2 :=
  funext fun t => (hasDerivAt_chartC r hr t).deriv

lemma deriv_chartS (r : ℝ) (hr : 0 ≤ r) :
    deriv (chartS r) = fun t : ℝ => 2 * (1 - t ^ 2 * r) / (1 + t ^ 2 * r) ^ 2 :=
  funext fun t => (hasDerivAt_chartS r hr t).deriv

lemma hasDerivAt_deriv_chartC_zero (r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (deriv (chartC r)) (-4 * r) 0 := by
  rw [deriv_chartC r hr]
  have hnum : HasDerivAt (fun t : ℝ => -4 * r * t) (-4 * r) 0 := by
    have h := HasDerivAt.const_mul (-4 * r) (hasDerivAt_id (0 : ℝ))
    simpa using h
  have hden : HasDerivAt (fun t : ℝ => (1 + t ^ 2 * r) ^ 2) 0 0 := by
    have hbase : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * r) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0:ℝ)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * r) 0 0 := by
        simpa using h1.mul_const r
      have h3 := HasDerivAt.const_add (1:ℝ) h2
      simpa using h3
    have hc := hbase.pow 2
    convert hc using 1
    ring
  have hne : ((1 + (0 : ℝ) ^ 2 * r) ^ 2) ≠ 0 := by norm_num
  have h := hnum.div hden hne
  convert h using 1
  norm_num

lemma hasDerivAt_deriv_chartS_zero (r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (deriv (chartS r)) 0 0 := by
  rw [deriv_chartS r hr]
  have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - t ^ 2 * r)) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0:ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * r) 0 0 := by
      simpa using h1.mul_const r
    have h3 := HasDerivAt.const_sub (1:ℝ) h2
    have h4 := HasDerivAt.const_mul (2:ℝ) h3
    simpa using h4
  have hden : HasDerivAt (fun t : ℝ => (1 + t ^ 2 * r) ^ 2) 0 0 := by
    have hbase : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * r) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0:ℝ)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * r) 0 0 := by
        simpa using h1.mul_const r
      have h3 := HasDerivAt.const_add (1:ℝ) h2
      simpa using h3
    have hc := hbase.pow 2
    convert hc using 1
    ring
  have hne : ((1 + (0 : ℝ) ^ 2 * r) ^ 2) ≠ 0 := by norm_num
  have h := hnum.div hden hne
  convert h using 1
  norm_num

lemma iteratedDeriv_two_chartC_zero (r : ℝ) (hr : 0 ≤ r) :
    iteratedDeriv 2 (chartC r) 0 = -4 * r := by
  have h2 : iteratedDeriv 2 (chartC r) = deriv (deriv (chartC r)) := by
    simp [iteratedDeriv_succ]
  rw [h2]
  exact (hasDerivAt_deriv_chartC_zero r hr).deriv

lemma iteratedDeriv_two_chartS_zero (r : ℝ) (hr : 0 ≤ r) :
    iteratedDeriv 2 (chartS r) 0 = 0 := by
  have h2 : iteratedDeriv 2 (chartS r) = deriv (deriv (chartS r)) := by
    simp [iteratedDeriv_succ]
  rw [h2]
  exact (hasDerivAt_deriv_chartS_zero r hr).deriv

lemma criticalMode_zero_apply (i : Fin 7) : criticalMode (0 : ℝ × ℝ) i = 0 := by
  unfold criticalMode
  split_ifs <;> simp [xyz]

lemma chart_apply (w : Points 7) (t : ℝ) (i : Fin 7) :
    pentChart 0 (t • w) i =
      chartC (‖w i‖ ^ 2) t • bipyramid i + chartS (‖w i‖ ^ 2) t • w i := by
  unfold pentChart chartC chartS
  dsimp only
  rw [criticalMode_zero_apply, zero_add]
  simp only [Pi.smul_apply]
  have hnorm : ‖t • w i‖ ^ 2 = t ^ 2 * ‖w i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm]
  rw [smul_add]
  have h2 : (2 : ℝ) • (t • w i) = (2 * t) • w i := by rw [smul_smul]
  rw [h2, smul_smul, smul_smul]
  congr 1
  · rw [div_eq_mul_inv, mul_comm]
  · rw [div_eq_mul_inv]
    ring

/-! ## Derivatives of the chart curve and pair inner products -/

/-- Squared norm of the `i`-th component. -/
def chartR (w : Points 7) (i : Fin 7) : ℝ := ‖w i‖ ^ 2

/-- The chart curve at `t` in the direction `w`, in the coordinates of `B`. -/
def Xi (w : Points 7) (i : Fin 7) (t : ℝ) : E :=
  chartC (chartR w i) t • B i + chartS (chartR w i) t • w i

lemma chartR_nonneg (w : Points 7) (i : Fin 7) : 0 ≤ chartR w i := by
  unfold chartR; positivity

lemma Xi_apply (w : Points 7) (i : Fin 7) (t : ℝ) :
    Xi w i t = pentChart 0 (t • w) i := by
  rw [chart_apply, bip_eq]
  rfl

lemma contDiffAt_chartC' {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ContDiffAt ℝ 2 (chartC r) t := by
  unfold chartC
  have hne : 1 + t ^ 2 * r ≠ 0 := by nlinarith [sq_nonneg t, hr]
  fun_prop

lemma contDiffAt_chartS' {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ContDiffAt ℝ 2 (chartS r) t := by
  unfold chartS
  have hne : 1 + t ^ 2 * r ≠ 0 := by nlinarith [sq_nonneg t, hr]
  fun_prop

lemma contDiffAt_Xi (w : Points 7) (i : Fin 7) (t : ℝ) : ContDiffAt ℝ 2 (Xi w i) t := by
  unfold Xi
  exact ((contDiffAt_chartC' (chartR_nonneg w i) t).smul_const (B i)).add
    ((contDiffAt_chartS' (chartR_nonneg w i) t).smul_const (w i))

lemma hasDerivAt_Xi (w : Points 7) (i : Fin 7) (t : ℝ) :
    HasDerivAt (Xi w i)
      (deriv (chartC (chartR w i)) t • B i + deriv (chartS (chartR w i)) t • w i) t := by
  unfold Xi
  have hC := (hasDerivAt_chartC (chartR w i) (chartR_nonneg w i) t).smul_const (B i)
  have hS := (hasDerivAt_chartS (chartR w i) (chartR_nonneg w i) t).smul_const (w i)
  have hsum := hC.add hS
  convert hsum using 1
  ext s
  rw [deriv_chartC (chartR w i) (chartR_nonneg w i),
      deriv_chartS (chartR w i) (chartR_nonneg w i)]

lemma hasDerivAt_Xi_deriv (w : Points 7) (i : Fin 7) (t : ℝ) :
    HasDerivAt (Xi w i) (deriv (Xi w i) t) t := by
  have h := hasDerivAt_Xi w i t
  rw [h.deriv]
  exact h

lemma Xi_zero (w : Points 7) (i : Fin 7) : Xi w i 0 = B i := by
  unfold Xi
  simp [chartC_zero, chartS_zero]

lemma deriv_Xi_zero (w : Points 7) (i : Fin 7) : deriv (Xi w i) 0 = (2 : ℝ) • w i := by
  rw [(hasDerivAt_Xi w i 0).deriv]
  rw [deriv_chartC (chartR w i) (chartR_nonneg w i),
      deriv_chartS (chartR w i) (chartR_nonneg w i)]
  simp

lemma hasDerivAt_deriv_Xi_zero (w : Points 7) (i : Fin 7) :
    HasDerivAt (deriv (Xi w i)) ((-4 * ‖w i‖ ^ 2) • B i) 0 := by
  have hfun : deriv (Xi w i) = fun t =>
      deriv (chartC (chartR w i)) t • B i + deriv (chartS (chartR w i)) t • w i := by
    funext t
    exact (hasDerivAt_Xi w i t).deriv
  rw [hfun]
  have hC := (hasDerivAt_deriv_chartC_zero (chartR w i) (chartR_nonneg w i)).smul_const (B i)
  have hS := (hasDerivAt_deriv_chartS_zero (chartR w i) (chartR_nonneg w i)).smul_const (w i)
  have hsum := hC.add hS
  convert hsum using 1
  · ext s
    simp [chartR]

/-- The pair inner product along the chart curve. -/
def tij (w : Points 7) (i j : Fin 7) : ℝ → ℝ := fun t => ⟪Xi w i t, Xi w j t⟫

lemma hasDerivAt_tij (w : Points 7) (i j : Fin 7) (t : ℝ) :
    HasDerivAt (tij w i j)
      (⟪Xi w i t, deriv (Xi w j) t⟫ + ⟪deriv (Xi w i) t, Xi w j t⟫) t := by
  unfold tij
  exact HasDerivAt.inner ℝ (hasDerivAt_Xi_deriv w i t) (hasDerivAt_Xi_deriv w j t)

lemma deriv_tij_zero (w : Points 7) (i j : Fin 7) :
    deriv (tij w i j) 0 = 2 * edgeD bipyramid w i j := by
  rw [(hasDerivAt_tij w i j 0).deriv]
  rw [Xi_zero, Xi_zero, deriv_Xi_zero, deriv_Xi_zero, bip_eq]
  unfold edgeD
  simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  ring

lemma hasDerivAt_deriv_tij_zero (w : Points 7) (i j : Fin 7) :
    HasDerivAt (deriv (tij w i j))
      (4 * (2 * ⟪w i, w j⟫ -
        ⟪bipyramid i, bipyramid j⟫ * (‖w i‖ ^ 2 + ‖w j‖ ^ 2))) 0 := by
  have hfun : deriv (tij w i j) = fun t =>
      ⟪Xi w i t, deriv (Xi w j) t⟫ + ⟪deriv (Xi w i) t, Xi w j t⟫ := by
    funext t
    exact (hasDerivAt_tij w i j t).deriv
  rw [hfun]
  have hA : HasDerivAt (fun t => ⟪Xi w i t, deriv (Xi w j) t⟫)
      (⟪Xi w i 0, (-4 * ‖w j‖ ^ 2) • B j⟫ +
        ⟪deriv (Xi w i) 0, deriv (Xi w j) 0⟫) 0 :=
    HasDerivAt.inner ℝ (hasDerivAt_Xi_deriv w i 0) (hasDerivAt_deriv_Xi_zero w j)
  have hB : HasDerivAt (fun t => ⟪deriv (Xi w i) t, Xi w j t⟫)
      (⟪deriv (Xi w i) 0, deriv (Xi w j) 0⟫ +
        ⟪(-4 * ‖w i‖ ^ 2) • B i, Xi w j 0⟫) 0 :=
    HasDerivAt.inner ℝ (hasDerivAt_deriv_Xi_zero w i) (hasDerivAt_Xi_deriv w j 0)
  have hsum := hA.add hB
  rw [Xi_zero, Xi_zero, deriv_Xi_zero, deriv_Xi_zero] at hsum
  convert hsum using 1
  rw [bip_eq]
  simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  ring

lemma contDiffAt_tij (w : Points 7) (i j : Fin 7) (t : ℝ) :
    ContDiffAt ℝ 2 (tij w i j) t := by
  unfold tij
  exact ContDiffAt.inner ℝ (contDiffAt_Xi w i t) (contDiffAt_Xi w j t)

lemma tij_zero (w : Points 7) (i j : Fin 7) :
    tij w i j 0 = ⟪bipyramid i, bipyramid j⟫ := by
  unfold tij
  rw [Xi_zero, Xi_zero, bip_eq]

lemma iteratedDeriv_two_tij_zero (w : Points 7) (i j : Fin 7) :
    iteratedDeriv 2 (tij w i j) 0 =
      4 * (2 * ⟪w i, w j⟫ -
        ⟪bipyramid i, bipyramid j⟫ * (‖w i‖ ^ 2 + ‖w j‖ ^ 2)) := by
  have h : iteratedDeriv 2 (tij w i j) = deriv (deriv (tij w i j)) := by
    simp [iteratedDeriv_succ]
  rw [h]
  exact (hasDerivAt_deriv_tij_zero w i j).deriv

/-- The Hessian of the energy along the chart in the direction `w`. -/
theorem iteratedDeriv_two_chart_energy (f : ℝ → ℝ) (w : Points 7)
    (hf : ∀ i j : Fin 7, i < j → ContDiffAt ℝ 2 f ⟪bipyramid i, bipyramid j⟫) :
    iteratedDeriv 2 (fun t : ℝ => Energy (dot f) (pentChart 0 (t • w))) 0 =
      4 * secondVar f bipyramid w := by
  have hfun : (fun t : ℝ => Energy (dot f) (pentChart 0 (t • w))) =
      fun t : ℝ => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        f (tij w i j t) := by
    funext t
    unfold Energy dot
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [← Xi_apply w i t, ← Xi_apply w j t]
    rfl
  rw [hfun]
  have hInnerC : ∀ i : Fin 7, ContDiffAt ℝ 2
      (fun t : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        f (tij w i j t)) 0 := by
    intro i
    apply ContDiffAt.sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hfij : ContDiffAt ℝ 2 f (tij w i j 0) := by
      simpa only [tij_zero] using hf i j hij
    exact hfij.comp 0 (contDiffAt_tij w i j 0)
  rw [iteratedDeriv_fun_sum (I := Finset.univ)
    (f := fun i t => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      f (tij w i j t)) (fun i _ => hInnerC i)]
  have hInnerSum : ∀ i : Fin 7,
      iteratedDeriv 2 (fun t : ℝ =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f (tij w i j t)) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        iteratedDeriv 2 (fun t : ℝ => f (tij w i j t)) 0 := by
    intro i
    rw [iteratedDeriv_fun_sum]
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hfij : ContDiffAt ℝ 2 f (tij w i j 0) := by
      simpa only [tij_zero] using hf i j hij
    exact hfij.comp 0 (contDiffAt_tij w i j 0)
  simp only [hInnerSum]
  have hcomp : ∀ i j : Fin 7, i < j →
      iteratedDeriv 2 (fun t : ℝ => f (tij w i j t)) 0 =
        iteratedDeriv 2 f (tij w i j 0) * (deriv (tij w i j) 0) ^ 2 +
          deriv f (tij w i j 0) * iteratedDeriv 2 (tij w i j) 0 := by
    intro i j hij
    have hfij : ContDiffAt ℝ 2 f (tij w i j 0) := by
      simpa only [tij_zero] using hf i j hij
    have h := iteratedDeriv_vcomp_two (g := f) (f := tij w i j) (x := 0)
      hfij (contDiffAt_tij w i j 0)
    rw [show (f ∘ tij w i j) = (fun t : ℝ => f (tij w i j t)) from rfl] at h
    rw [h, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, fderiv_eq_deriv_mul]
    simp only [Fin.prod_univ_two, smul_eq_mul]
    ring
  trans ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      (iteratedDeriv 2 f (tij w i j 0) * (deriv (tij w i j) 0) ^ 2 +
        deriv f (tij w i j 0) * iteratedDeriv 2 (tij w i j) 0)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact hcomp i j (Finset.mem_filter.mp hj).2
  · simp only [bip_eq]
    unfold secondVar
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDeriv_two_tij_zero, deriv_tij_zero, tij_zero]
    simp only [bip_eq]
    unfold edgeD
    ring

/-- First derivative of the energy along the chart in the direction `w`. -/
theorem deriv_chart_energy_zero (f : ℝ → ℝ) (w : Points 7)
    (hf : ∀ i j : Fin 7, i < j → DifferentiableAt ℝ f ⟪bipyramid i, bipyramid j⟫) :
    deriv (fun t : ℝ => Energy (dot f) (pentChart 0 (t • w))) 0 =
      2 * firstVar f bipyramid w := by
  have hfun : (fun t : ℝ => Energy (dot f) (pentChart 0 (t • w))) =
      fun t : ℝ => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        f (tij w i j t) := by
    funext t
    unfold Energy dot
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [← Xi_apply w i t, ← Xi_apply w j t]
    rfl
  rw [hfun]
  have hInnerDiff : ∀ i : Fin 7, DifferentiableAt ℝ
      (fun t : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        f (tij w i j t)) 0 := by
    intro i
    apply DifferentiableAt.fun_sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hfij : DifferentiableAt ℝ f ⟪bipyramid i, bipyramid j⟫ := hf i j hij
    rw [← tij_zero w i j] at hfij
    exact hfij.comp 0 (hasDerivAt_tij w i j 0).differentiableAt
  rw [deriv_fun_sum (fun i _ => hInnerDiff i)]
  have hInnerDeriv : ∀ i : Fin 7,
      deriv (fun t : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        f (tij w i j t)) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        deriv f ⟪bipyramid i, bipyramid j⟫ * (2 * edgeD bipyramid w i j) := by
    intro i
    rw [deriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hfij : DifferentiableAt ℝ f ⟪bipyramid i, bipyramid j⟫ := hf i j hij
      rw [← tij_zero w i j] at hfij
      have hd0 := (hasDerivAt_tij w i j 0).deriv
      have hd := hfij.hasDerivAt.comp 0 (hasDerivAt_tij w i j 0)
      change HasDerivAt (fun t : ℝ => f (tij w i j t))
        (deriv f (tij w i j 0) *
          (⟪Xi w i 0, deriv (Xi w j) 0⟫ + ⟪deriv (Xi w i) 0, Xi w j 0⟫)) 0 at hd
      rw [hd.deriv, ← hd0, deriv_tij_zero, tij_zero]
    · intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hfij : DifferentiableAt ℝ f ⟪bipyramid i, bipyramid j⟫ := hf i j hij
      rw [← tij_zero w i j] at hfij
      exact hfij.comp 0 (hasDerivAt_tij w i j 0).differentiableAt
  simp only [hInnerDeriv]
  unfold firstVar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Sphere.Work.M612
