import SphereWork.M529.M3.Curves
import SphereWork.M529.M3.Slice
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FunProp
set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- Velocity at 0 of a curve in `Points 7`. -/
def cvel (γ : ℝ → Points 7) : Points 7 := fun i => deriv (fun t => γ t i) 0

/-- Acceleration at 0 of a curve in `Points 7`. -/
def cacc (γ : ℝ → Points 7) : Points 7 := fun i => iteratedDeriv 2 (fun t => γ t i) 0

lemma contDiffAt_component {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0) (i : Fin 7) :
    ContDiffAt ℝ 2 (fun t => γ t i) 0 :=
  (contDiffAt_pi.mp hγ) i

lemma hasDerivAt_component {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0) (i : Fin 7) :
    HasDerivAt (fun t => γ t i) (cvel γ i) 0 := by
  exact ((contDiffAt_component hγ i).differentiableAt (by norm_num)).hasDerivAt

lemma hasDerivAt_deriv_component {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiffAt ℝ 2 g 0) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
  have hcd1 : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv g) 0 := hcd1.differentiableAt (by norm_num)
  have htwo : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  simpa [htwo] using hdiff.hasDerivAt

lemma hasDerivAt_cacc_component {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0) (i : Fin 7) :
    HasDerivAt (deriv (fun t => γ t i)) (cacc γ i) 0 := by
  simpa [cacc] using hasDerivAt_deriv_component (g := fun t => γ t i)
    (contDiffAt_component hγ i)

lemma deriv_inner_curve_eventually {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (i j : Fin 7) :
    deriv (fun t => ⟪γ t i, γ t j⟫) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => ⟪γ t i, deriv (fun s => γ s j) t⟫ +
        ⟪deriv (fun s => γ s i) t, γ t j⟫ := by
  have hγe : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t :=
    hγ.eventually (by norm_num)
  filter_upwards [hγe] with t ht
  have hi : HasDerivAt (fun s => γ s i) (deriv (fun s => γ s i) t) t :=
    (((contDiffAt_pi.mp ht) i).differentiableAt (by norm_num)).hasDerivAt
  have hj : HasDerivAt (fun s => γ s j) (deriv (fun s => γ s j) t) t :=
    (((contDiffAt_pi.mp ht) j).differentiableAt (by norm_num)).hasDerivAt
  exact (hi.inner ℝ hj).deriv

lemma inner_second_curve {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (i j : Fin 7) :
    HasDerivAt (deriv (fun t => ⟪γ t i, γ t j⟫))
      (2 * ⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫ + ⟪γ 0 i, cacc γ j⟫) 0 := by
  have hev := deriv_inner_curve_eventually hγ i j
  have h_i := hasDerivAt_component hγ i
  have h_j := hasDerivAt_component hγ j
  have h_i' := hasDerivAt_cacc_component hγ i
  have h_j' := hasDerivAt_cacc_component hγ j
  have h2 : HasDerivAt (fun t => ⟪γ t i, deriv (fun s => γ s j) t⟫)
      (⟪γ 0 i, cacc γ j⟫ + ⟪cvel γ i, cvel γ j⟫) 0 := by
    simpa [cvel, cacc] using HasDerivAt.inner ℝ h_i h_j'
  have h1 : HasDerivAt (fun t => ⟪deriv (fun s => γ s i) t, γ t j⟫)
      (⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫) 0 := by
    simpa [cvel, cacc] using HasDerivAt.inner ℝ h_i' h_j
  have hsum := h2.add h1
  have hsum' : HasDerivAt (fun t => ⟪γ t i, deriv (fun s => γ s j) t⟫ +
      ⟪deriv (fun s => γ s i) t, γ t j⟫)
      (2 * ⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫ + ⟪γ 0 i, cacc γ j⟫) 0 := by
    convert hsum using 1
    ring
  refine hsum'.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  rw [ht]

lemma inner_first_curve {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (i j : Fin 7) :
    HasDerivAt (fun t => ⟪γ t i, γ t j⟫) (edgeD (γ 0) (cvel γ) i j) 0 := by
  have h_i := hasDerivAt_component hγ i
  have h_j := hasDerivAt_component hγ j
  simpa [edgeD, cvel, add_comm] using HasDerivAt.inner ℝ h_i h_j

end Sphere.Work.M529

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- Velocity of a curve at a point `t`. -/
def velAt (γ : ℝ → Points 7) (t : ℝ) : Points 7 := fun i => deriv (fun s => γ s i) t

/-- Tangential acceleration: acceleration plus the normal centripetal correction. -/
def ctanAcc (γ : ℝ → Points 7) : Points 7 :=
  fun i => cacc γ i + ‖cvel γ i‖ ^ 2 • γ 0 i

lemma cacc_tangent {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖γ t i‖ = 1) :
    Tangent (γ 0) (ctanAcc γ) := by
  intro i
  have hq : (fun t : ℝ => ⟪γ t i, γ t i⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hunit] with t ht
    rw [real_inner_self_eq_norm_sq, ht i]
    norm_num
  have hq' : (deriv fun t : ℝ => ⟪γ t i, γ t i⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    simpa [deriv_const] using hq.deriv
  have h0 : HasDerivAt (deriv fun t : ℝ => ⟪γ t i, γ t i⟫) (0 : ℝ) 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq hq'
  have hsec := inner_second_curve hγ i i
  have heq : 2 * ⟪cvel γ i, cvel γ i⟫ + ⟪cacc γ i, γ 0 i⟫ + ⟪γ 0 i, cacc γ i⟫ = 0 :=
    hsec.unique h0
  have hxc : ‖γ 0 i‖ = 1 := hunit.self_of_nhds i
  simp only [ctanAcc]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxc]
  have hcomm : ⟪cacc γ i, γ 0 i⟫ = ⟪γ 0 i, cacc γ i⟫ := real_inner_comm _ _
  rw [hcomm, real_inner_self_eq_norm_sq] at heq
  nlinarith


lemma hasDerivAt_energy_curve {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {γ : ℝ → Points 7} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hcfg : Configuration (γ t)) :
    HasDerivAt (fun s => Energy (dot f) (γ s)) (firstVar f (γ t) (velAt γ t)) t := by
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (⟪γ s i, γ s j⟫))
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (⟪γ t i, γ t j⟫) * edgeD (γ t) (velAt γ t) i j) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    have hlt := Sphere.Proofs.M529Work.M3.Curves.inner_lt_one_of_config (γ t) hcfg hij
    have hfd : HasDerivAt f (deriv f (⟪γ t i, γ t j⟫)) (⟪γ t i, γ t j⟫) :=
      Sphere.Proofs.M529Work.M3.Curves.deriv_of_contDiffOn_two hf hlt
    have hi : HasDerivAt (fun s => γ s i) (deriv (fun s => γ s i) t) t :=
      (((contDiffAt_pi.mp hγ) i).differentiableAt (by norm_num)).hasDerivAt
    have hj' : HasDerivAt (fun s => γ s j) (deriv (fun s => γ s j) t) t :=
      (((contDiffAt_pi.mp hγ) j).differentiableAt (by norm_num)).hasDerivAt
    have hτ : HasDerivAt (fun s => ⟪γ s i, γ s j⟫) (edgeD (γ t) (velAt γ t) i j) t := by
      have h := HasDerivAt.inner ℝ hi hj'
      simpa [velAt, edgeD, add_comm] using h
    have hcomp := hfd.comp t hτ
    simpa [Function.comp_def, dot] using hcomp
  simpa [Energy, dot, firstVar] using hsum

lemma deriv_energy_curve_eventually {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (hcfg : ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t)) :
    deriv (fun t : ℝ => Energy (dot f) (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => firstVar f (γ t) (velAt γ t) := by
  have hγe : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := hγ.eventually (by norm_num)
  filter_upwards [hγe, hcfg] with t ht hc
  exact (hasDerivAt_energy_curve hf ht hc).deriv

lemma hasDerivAt_firstVar_curve {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (hcfg0 : Configuration (γ 0))
    (hcfg : ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t)) :
    HasDerivAt (fun t : ℝ => firstVar f (γ t) (velAt γ t))
      (secondVar f (γ 0) (cvel γ) + firstVar f (γ 0) (ctanAcc γ)) 0 := by
  have hγe : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := hγ.eventually (by norm_num)
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (⟪γ t i, γ t j⟫) * edgeD (γ t) (velAt γ t) i j)
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 f (⟪γ 0 i, γ 0 j⟫) * (edgeD (γ 0) (cvel γ) i j) ^ 2 +
          deriv f (⟪γ 0 i, γ 0 j⟫) *
            (2 * ⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫ + ⟪γ 0 i, cacc γ j⟫))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    have hlt0 := Sphere.Proofs.M529Work.M3.Curves.inner_lt_one_of_config (γ 0) hcfg0 hij
    have hτ1 := inner_first_curve hγ i j
    have hτ2 := inner_second_curve hγ i j
    have hfd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f (⟪γ 0 i, γ 0 j⟫)) (⟪γ 0 i, γ 0 j⟫) :=
      Sphere.Proofs.M529Work.M3.Curves.deriv_deriv_of_contDiffOn_two hf hlt0
    have hA : HasDerivAt (fun t : ℝ => deriv f (⟪γ t i, γ t j⟫))
        (iteratedDeriv 2 f (⟪γ 0 i, γ 0 j⟫) * edgeD (γ 0) (cvel γ) i j) 0 := by
      have hcomp := hfd2.comp 0 hτ1
      simpa [Function.comp_def, smul_eq_mul] using hcomp
    have hB0 : deriv (fun t : ℝ => ⟪γ t i, γ t j⟫) 0 = edgeD (γ 0) (cvel γ) i j :=
      hτ1.deriv
    have hprod := hA.mul hτ2
    have hprod' : HasDerivAt
        (fun t : ℝ => deriv f (⟪γ t i, γ t j⟫) * deriv (fun s : ℝ => ⟪γ s i, γ s j⟫) t)
        (iteratedDeriv 2 f (⟪γ 0 i, γ 0 j⟫) * (edgeD (γ 0) (cvel γ) i j) ^ 2 +
          deriv f (⟪γ 0 i, γ 0 j⟫) *
            (2 * ⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫ + ⟪γ 0 i, cacc γ j⟫)) 0 := by
      convert hprod using 1
      rw [hB0]; ring
    have hev : (fun t : ℝ => deriv f (⟪γ t i, γ t j⟫) * edgeD (γ t) (velAt γ t) i j)
        =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ =>
          deriv f (⟪γ t i, γ t j⟫) * deriv (fun s : ℝ => ⟪γ s i, γ s j⟫) t := by
      filter_upwards [deriv_inner_curve_eventually hγ i j] with t ht
      rw [ht]
      simp [velAt, edgeD, add_comm]
    refine hprod'.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact ht
  have hsum' : HasDerivAt
      (fun t : ℝ => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (⟪γ t i, γ t j⟫) * edgeD (γ t) (velAt γ t) i j)
      (secondVar f (γ 0) (cvel γ) + firstVar f (γ 0) (ctanAcc γ)) 0 := by
    convert hsum using 1
    unfold secondVar firstVar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ctanAcc, Pi.add_apply, edgeD, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simpa [firstVar] using hsum'

lemma energy_second_curve {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (hcfg0 : Configuration (γ 0))
    (hcfg : ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t)) :
    iteratedDeriv 2 (fun t : ℝ => Energy (dot f) (γ t)) 0 =
      secondVar f (γ 0) (cvel γ) + firstVar f (γ 0) (ctanAcc γ) := by
  have h1 := deriv_energy_curve_eventually hf hγ hcfg
  have h2 := hasDerivAt_firstVar_curve hf hγ hcfg0 hcfg
  have htwo : iteratedDeriv 2 (fun t : ℝ => Energy (dot f) (γ t)) =
      deriv (deriv (fun t : ℝ => Energy (dot f) (γ t))) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htwo]
  rw [h1.deriv_eq]
  exact h2.deriv


lemma cvel_tangent {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖γ t i‖ = 1) :
    Tangent (γ 0) (cvel γ) := by
  intro i
  have hq : (fun t : ℝ => ⟪γ t i, γ t i⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hunit] with t ht
    rw [real_inner_self_eq_norm_sq, ht i]
    norm_num
  have hzero : deriv (fun t : ℝ => ⟪γ t i, γ t i⟫) 0 = 0 := by
    simpa using hq.deriv_eq
  have hfirst := inner_first_curve hγ i i
  have heq : edgeD (γ 0) (cvel γ) i i = 0 := hfirst.deriv.symm.trans hzero
  simp only [edgeD] at heq
  have hcomm : ⟪cvel γ i, γ 0 i⟫ = ⟪γ 0 i, cvel γ i⟫ := real_inner_comm _ _
  rw [hcomm] at heq
  linarith

end Sphere.Work.M529
