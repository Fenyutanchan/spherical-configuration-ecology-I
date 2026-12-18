import SphereWork.M612.M4MultiBridge
import SphereWork.M612.M4QevenBridge
import SphereWork.M612.M4AnalyticBridge
import SphereWork.M612.M4SeriesInvariance
import SphereWork.M612.M4CoordBridge
import SphereWork.M612.M4FinalBridge
import SphereWork.M612.M3Descent
import SphereWork.M612.M1PentInvariant
import SphereWork.M612.M1SymmetryFull
import SphereWork.M612.M2Assemble
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M4
open Sphere Sphere.Tasks
open Sphere.Work.M612.M2
open Sphere.Work.M612.M1

abbrev P2' := (ℝ × ℝ) × (ℝ × ℝ)

def coordLin : P2' →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  map_add' := by intro p q; ext i; fin_cases i <;> simp
  map_smul' := by intro c p; ext i; fin_cases i <;> simp

def coordL : P2' →L[ℝ] (Fin 4 → ℝ) := coordLin.toContinuousLinearMap

def invCoordLin : (Fin 4 → ℝ) →ₗ[ℝ] P2' where
  toFun x := ((x 0, x 1), (x 2, x 3))
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro c x; ext <;> simp

def invCoordL : (Fin 4 → ℝ) →L[ℝ] P2' := invCoordLin.toContinuousLinearMap

@[simp] lemma coordL_apply (p : P2') : coordL p = ![p.1.1, p.1.2, p.2.1, p.2.2] := rfl
@[simp] lemma invCoordL_apply (x : Fin 4 → ℝ) : invCoordL x = ((x 0, x 1), (x 2, x 3)) := rfl
@[simp] lemma invCoordL_coordL (p : P2') : invCoordL (coordL p) = p := by ext <;> simp
@[simp] lemma coordL_invCoordL (x : Fin 4 → ℝ) : coordL (invCoordL x) = x := by ext i; fin_cases i <;> simp

def coeff4 (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ) (α : Fin 4 → ℕ) : ℝ :=
  diagCoeffFin 4 (∑ i, α i) (p (∑ i, α i)) α

lemma coeff4_eq_diagCoeffFin_of_mem {p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ} {N : ℕ}
    {α : Fin 4 → ℕ} (hα : α ∈ multiIndices 4 N) :
    coeff4 p α = diagCoeffFin 4 N (p N) α := by
  rw [coeff4, (mem_multiIndices.mp hα).2]

lemma diag_expand_coeff4 (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ) (N : ℕ)
    (x : Fin 4 → ℝ) :
    p N (fun _ : Fin N => x) =
      ∑ α ∈ multiIndices 4 N, coeff4 p α * ∏ i, x i ^ α i := by
  rw [diag_expand_fin]
  apply Finset.sum_congr rfl
  intro α hα
  rw [coeff4_eq_diagCoeffFin_of_mem hα]

lemma abs_coeff4_le (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hp : ∀ N, ‖p N‖ ≤ C * r ^ N) (α : Fin 4 → ℕ) :
    |coeff4 p α| ≤ C * (4 * r) ^ (∑ i, α i) := by
  set N := ∑ i, α i
  have h1 := abs_diagCoeffFin_le 4 N (p N) α
  calc |coeff4 p α| ≤ (4 : ℝ) ^ N * ‖p N‖ := by simpa [coeff4, N] using h1
    _ ≤ (4 : ℝ) ^ N * (C * r ^ N) := by gcongr; exact hp N
    _ = C * (4 * r) ^ N := by rw [mul_pow]; ring

lemma coeff4_bound (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ) (hrad : 0 < p.radius) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ α : Fin 4 → ℕ, |coeff4 p α| ≤ C * R ^ (-(∑ i, α i : ℤ)) := by
  obtain ⟨C, r, hC, hr, hp⟩ := FormalMultilinearSeries.le_mul_pow_of_radius_pos p hrad
  refine ⟨C, 1 / (4 * r + 1), le_of_lt hC, by positivity, ?_⟩
  intro α
  have h := abs_coeff4_le p (le_of_lt hC) (le_of_lt hr) (fun N => hp N) α
  have hA : 4 * r ≤ (1 / (4 * r + 1))⁻¹ := by
    rw [inv_div]
    nlinarith [hr]
  have hzpow : ((1 / (4 * r + 1) : ℝ)) ^ (-(∑ i, α i : ℤ)) =
      ((1 / (4 * r + 1))⁻¹) ^ (∑ i, α i) := by
    have hsumz : (∑ i : Fin 4, ((α i : ℕ) : ℤ)) = ((∑ i : Fin 4, α i : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hsumz, zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow]
  exact h.trans (by gcongr)

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere.Work.M612.M2

lemma product_eventually_of_analytic
    {f : P2' → ℝ} (hf : AnalyticAt ℝ f 0)
    (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hEv : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      f (q, R z) = f (q, z)) :
    ∀ᶠ p : P2' in 𝓝 0, f (p.1, R p.2) = f (p.1, p.2) := by
  obtain ⟨ρ, hρpos, hfan⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨δq, hδqpos, hδq⟩ := Metric.mem_nhds_iff.mp hEv
  set K : ℝ := ‖R‖ + 1
  have hKpos : 0 < K := by positivity
  let δz : ℝ := ρ / (4 * K)
  have hδzpos : 0 < δz := by positivity
  have hδzlt : δz < ρ := by
    have h1 : 0 < 4 * K := by positivity
    have h4 : (1 : ℝ) < 4 * K := by
      have hRnn : 0 ≤ ‖R‖ := norm_nonneg R
      dsimp [K]
      linarith
    have h := mul_lt_mul_of_pos_left h4 hρpos
    rw [div_lt_iff₀ h1]
    simpa using h
  have hKδ : K * δz < ρ := by
    have hKne : K ≠ 0 := ne_of_gt hKpos
    have hEq : K * δz = ρ / 4 := by
      dsimp [δz]
      field_simp [hKne]
    rw [hEq]
    linarith
  let δ : ℝ := min δq δz
  have hδpos : 0 < δ := lt_min hδqpos hδzpos
  have hmem_nhds : Metric.ball (0 : P2') δ ∈ 𝓝 (0 : P2') :=
    Metric.ball_mem_nhds 0 hδpos
  filter_upwards [hmem_nhds] with p hp
  have hpnorm : ‖p‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hqδq : ‖p.1‖ < δq := by
    have h1 : ‖p.1‖ ≤ ‖p‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hpnorm (min_le_left _ _))
  have hqδz : ‖p.1‖ < δz := by
    have h1 : ‖p.1‖ ≤ ‖p‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hpnorm (min_le_right _ _))
  have hzδz : ‖p.2‖ < δz := by
    have h1 : ‖p.2‖ ≤ ‖p‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hpnorm (min_le_right _ _))
  -- hqev is inner eventual equality at q = p.1
  have hqev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, f (p.1, R z) = f (p.1, z) :=
    hδq (by simpa [Metric.mem_ball, dist_zero_right] using hqδq)
  -- analyticity on ball 0 δz of both functions
  have hAn1 : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => f (p.1, z)) (Metric.ball 0 δz) := by
    intro z hz
    have hzδz' : ‖z‖ < δz := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hqρ : ‖(p.1, z)‖ < ρ := by
      rw [Prod.norm_def]
      exact max_lt (lt_trans hqδz hδzlt) (lt_trans hzδz' hδzlt)
    have hmaps : AnalyticAt ℝ (fun z' : ℝ × ℝ => ((p.1, z') : P2')) z := by
      have h1 : AnalyticAt ℝ (fun _ : ℝ × ℝ => p.1) z := analyticAt_const
      have h2 : AnalyticAt ℝ (fun z' : ℝ × ℝ => z') z := analyticAt_id
      simpa using h1.prod h2
    have hcomp := AnalyticAt.comp (g := f) (f := fun z' : ℝ × ℝ => ((p.1, z') : P2'))
      (hfan (p.1, z) (by simpa [Metric.mem_ball, dist_zero_right] using hqρ)) hmaps
    simpa [Function.comp_def] using hcomp
  have hAn2 : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => f (p.1, R z)) (Metric.ball 0 δz) := by
    intro z hz
    have hzδz' : ‖z‖ < δz := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hRzρ : ‖(p.1, R z)‖ < ρ := by
      rw [Prod.norm_def]
      apply max_lt (lt_trans hqδz hδzlt)
      have hRz : ‖R z‖ ≤ ‖R‖ * ‖z‖ := R.le_opNorm z
      have h1 : ‖R‖ * ‖z‖ < K * δz := by
        have h2 : ‖R‖ ≤ K := by dsimp [K]; linarith [norm_nonneg R]
        have h3 : 0 ≤ ‖z‖ := norm_nonneg z
        calc ‖R‖ * ‖z‖ ≤ K * ‖z‖ := by gcongr
          _ < K * δz := by gcongr
      have hlt : ‖R z‖ < ρ := lt_of_le_of_lt (le_trans hRz (le_of_lt h1)) hKδ
      simpa using hlt
    have hmaps : AnalyticAt ℝ (fun z' : ℝ × ℝ => ((p.1, R z') : P2')) z := by
      have h1 : AnalyticAt ℝ (fun _ : ℝ × ℝ => p.1) z := analyticAt_const
      have h2 : AnalyticAt ℝ (fun z' : ℝ × ℝ => R z') z := R.analyticAt z
      simpa using h1.prod h2
    have hcomp := AnalyticAt.comp (g := f) (f := fun z' : ℝ × ℝ => ((p.1, R z') : P2'))
      (hfan (p.1, R z) (by simpa [Metric.mem_ball, dist_zero_right] using hRzρ)) hmaps
    simpa [Function.comp_def] using hcomp
  have hEqOn : Set.EqOn (fun z : ℝ × ℝ => f (p.1, R z)) (fun z : ℝ × ℝ => f (p.1, z))
      (Metric.ball (0 : ℝ × ℝ) δz) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAn2 hAn1
      isPreconnected_ball (Metric.mem_ball_self hδzpos) hqev
  have hzδ : ‖p.2‖ < δz := hzδz
  exact hEqOn (by simpa [Metric.mem_ball, dist_zero_right] using hzδ)

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere.Work.M612.M1

lemma univariate_poly_eq_zero_fin {M : ℕ} (a : ℕ → ℝ)
    (h : ∀ x : ℝ, ∑ i ∈ Finset.range M, a i * x ^ i = 0) :
    ∀ i < M, a i = 0 := by
  let p : Polynomial ℝ := ∑ i ∈ Finset.range M, Polynomial.C (a i) * Polynomial.X ^ i
  have hp : p = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_zero]
    simpa [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using h x
  intro i hi
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff i) hp
  simp only [Polynomial.coeff_zero, p, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j hj hji
    simp [Ne.symm hji]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

lemma bivariate_triangular_eq_zero {N : ℕ} (a : ℕ → ℕ → ℝ)
    (h : ∀ x y : ℝ, ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i), a i j * x ^ i * y ^ j = 0) :
    ∀ i j, i + j ≤ N → a i j = 0 := by
  intro i0 j0 hij0
  have hi0 : i0 < N + 1 := by omega
  -- fix y
  have hb : ∀ i < N + 1, ∀ y : ℝ, ∑ j ∈ Finset.range (N + 1 - i), a i j * y ^ j = 0 := by
    intro i hi y
    let b : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (N + 1 - i), a i j * y ^ j
    have hpoly : ∀ x : ℝ, ∑ i ∈ Finset.range (N + 1), b i * x ^ i = 0 := by
      intro x
      have := h x y
      simpa [b, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using this
    exact univariate_poly_eq_zero_fin b hpoly i hi
  have hby := hb i0 hi0
  let c : ℕ → ℝ := fun j => a i0 j
  have hpoly : ∀ y : ℝ, ∑ j ∈ Finset.range (N + 1 - i0), c j * y ^ j = 0 := by
    intro y
    simpa [c] using hby y
  exact univariate_poly_eq_zero_fin c hpoly j0 (by omega)

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere.Work.M612.M1

def mk4 (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]

@[simp] lemma mk4_apply0 (a b c d : ℕ) : mk4 a b c d 0 = a := rfl
@[simp] lemma mk4_apply1 (a b c d : ℕ) : mk4 a b c d 1 = b := rfl
@[simp] lemma mk4_apply2 (a b c d : ℕ) : mk4 a b c d 2 = c := rfl
@[simp] lemma mk4_apply3 (a b c d : ℕ) : mk4 a b c d 3 = d := rfl

lemma sum_multiIndices4 (f : (Fin 4 → ℕ) → ℝ) (N : ℕ) :
    ∑ α ∈ multiIndices 4 N, f α =
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i),
      ∑ k ∈ Finset.range (N - i - j + 1),
        f (mk4 i j k (N - i - j - k)) := by
  let T : Finset (Σ i : ℕ, Σ j : ℕ, ℕ) :=
    (Finset.range (N + 1)).sigma (fun i =>
      (Finset.range (N + 1 - i)).sigma (fun j => Finset.range (N - i - j + 1)))
  let g : (Σ i : ℕ, Σ j : ℕ, ℕ) → ℝ := fun t =>
    f (mk4 t.1 t.2.1 t.2.2 (N - t.1 - t.2.1 - t.2.2))
  have hT : (∑ t ∈ T, g t) =
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i),
      ∑ k ∈ Finset.range (N - i - j + 1),
        f (mk4 i j k (N - i - j - k)) := by
    dsimp [g]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_sigma]
  rw [← hT]
  refine Finset.sum_bij (s := multiIndices 4 N) (t := T) (f := f) (g := g)
    (fun α hα => ⟨α 0, ⟨α 1, α 2⟩⟩) ?_ ?_ ?_ ?_
  · intro α hα
    have hm := mem_multiIndices.mp hα
    have hsum : α 0 + α 1 + α 2 + α 3 = N := by
      have hs := hm.2
      rwa [Fin.sum_univ_four] at hs
    have h0 := hm.1 0
    have h1 := hm.1 1
    have h2 := hm.1 2
    simp only [T, Finset.mem_sigma, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  · intro α hα β hβ hEq
    have h0 : α 0 = β 0 := congrArg (fun t : Σ i : ℕ, Σ j : ℕ, ℕ => t.1) hEq
    have h1 : α 1 = β 1 := congrArg (fun t : Σ i : ℕ, Σ j : ℕ, ℕ => t.2.1) hEq
    have h2 : α 2 = β 2 := congrArg (fun t : Σ i : ℕ, Σ j : ℕ, ℕ => t.2.2) hEq
    have hsα : α 0 + α 1 + α 2 + α 3 = N := by
      have hs := (mem_multiIndices.mp hα).2
      rwa [Fin.sum_univ_four] at hs
    have hsβ : β 0 + β 1 + β 2 + β 3 = N := by
      have hs := (mem_multiIndices.mp hβ).2
      rwa [Fin.sum_univ_four] at hs
    have h3 : α 3 = β 3 := by omega
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · intro t ht
    refine ⟨mk4 t.1 t.2.1 t.2.2 (N - t.1 - t.2.1 - t.2.2), ?_, ?_⟩
    · simp only [T, Finset.mem_sigma, Finset.mem_range] at ht
      rcases ht with ⟨hi, hj, hk⟩
      rw [mem_multiIndices]
      constructor
      · intro i
        fin_cases i <;> simp [mk4] <;> omega
      · simp [mk4, Fin.sum_univ_four]
        omega
    · simp [g, mk4]
  · intro α hα
    have hsα : α 0 + α 1 + α 2 + α 3 = N := by
      have hs := (mem_multiIndices.mp hα).2
      rwa [Fin.sum_univ_four] at hs
    have hαeq : α = mk4 (α 0) (α 1) (α 2) (N - α 0 - α 1 - α 2) := by
      funext i
      fin_cases i <;> simp [mk4] <;> omega
    exact congrArg f hαeq

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere.Work.M612.M1

def polyEval (c : (Fin 4 → ℕ) → ℝ) (N : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ α ∈ multiIndices 4 N, c α * ∏ i, x i ^ α i

lemma polyEval_group (c : (Fin 4 → ℕ) → ℝ) (N : ℕ) (q1 q2 z1 z2 : ℝ) :
    polyEval c N ![q1, q2, z1, z2] =
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i),
        q1 ^ i * q2 ^ j *
          (∑ k ∈ Finset.range (N - i - j + 1),
            c (mk4 i j k (N - i - j - k)) * z1 ^ k * z2 ^ (N - i - j - k)) := by
  unfold polyEval
  rw [sum_multiIndices4]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hprod : (∏ t : Fin 4, (![q1, q2, z1, z2] : Fin 4 → ℝ) t ^ (mk4 i j k (N - i - j - k)) t)
      = q1 ^ i * q2 ^ j * z1 ^ k * z2 ^ (N - i - j - k) := by
    rw [Fin.prod_univ_four]
    simp [mk4]
  rw [hprod]
  ring

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere.Work.M612.M1

def liftR (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x 0, x 1, (R (x 2, x 3)).1, (R (x 2, x 3)).2]
      map_add' := by
        intro x y
        ext i
        fin_cases i
        · simp
        · simp
        · simpa using congrArg Prod.fst (R.map_add (x 2, x 3) (y 2, y 3))
        · simpa using congrArg Prod.snd (R.map_add (x 2, x 3) (y 2, y 3))
      map_smul' := by
        intro c x
        ext i
        fin_cases i
        · simp
        · simp
        · simpa using congrArg Prod.fst (R.map_smul c (x 2, x 3))
        · simpa using congrArg Prod.snd (R.map_smul c (x 2, x 3)) }

@[simp] lemma liftR_apply (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : Fin 4 → ℝ) :
    liftR R x = ![x 0, x 1, (R (x 2, x 3)).1, (R (x 2, x 3)).2] := rfl

@[simp] lemma liftR_mk4 (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a b c d : ℝ) :
    liftR R ![a, b, c, d] = ![a, b, (R (c, d)).1, (R (c, d)).2] := by
  ext i
  fin_cases i <;> simp

def zPoly (c : (Fin 4 → ℕ) → ℝ) (β0 β1 n : ℕ) (z1 z2 : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c (mk4 β0 β1 k (n - k)) * z1 ^ k * z2 ^ (n - k)

lemma zPoly_invariant {c : (Fin 4 → ℕ) → ℝ} (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hInv : ∀ N (x : Fin 4 → ℝ), polyEval c N (liftR R x) = polyEval c N x)
    (β0 β1 n : ℕ) (z1 z2 : ℝ) :
    zPoly c β0 β1 n (R (z1, z2)).1 (R (z1, z2)).2 = zPoly c β0 β1 n z1 z2 := by
  let N := β0 + β1 + n
  have hzero : ∀ q1 q2 : ℝ,
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i),
        (zPoly c i j (N - i - j) (R (z1, z2)).1 (R (z1, z2)).2 -
          zPoly c i j (N - i - j) z1 z2) * q1 ^ i * q2 ^ j = 0 := by
    intro q1 q2
    have h := hInv N ![q1, q2, z1, z2]
    rw [liftR_mk4, polyEval_group, polyEval_group] at h
    have h' : (∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1 - i),
          q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) (R (z1, z2)).1 (R (z1, z2)).2) =
        (∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1 - i),
          q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) z1 z2) := by
      simpa [zPoly] using h
    have hsub : (∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1 - i),
          q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) (R (z1, z2)).1 (R (z1, z2)).2) -
        (∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1 - i),
          q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) z1 z2) = 0 := sub_eq_zero.mpr h'
    rw [← hsub]
    simp only [Finset.sum_sub_distrib, sub_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      ring
    · apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      ring
  have hdiff := bivariate_triangular_eq_zero
    (fun i j => zPoly c i j (N - i - j) (R (z1, z2)).1 (R (z1, z2)).2 -
      zPoly c i j (N - i - j) z1 z2) hzero β0 β1 (by dsimp [N]; omega)
  have hNn : N - β0 - β1 = n := by dsimp [N]; omega
  simpa [hNn] using sub_eq_zero.mp hdiff

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

lemma sum_range_reflect_real (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), f (N - j)) = ∑ k ∈ Finset.range (N + 1), f k := by
  refine Finset.sum_bij (fun j hj => N - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨N - k, by rw [Finset.mem_range]; omega, by omega⟩
  · intro j hj
    rfl

lemma diagCoeff_polySeries_eq (a : ℕ → ℝ) (N : ℕ) (k : ℕ) (hk : k ≤ N) :
    diagCoeff N (polySeries (fun M l => a (M - l)) N) k = a k := by
  let D := polySeries (fun M l => a (M - l)) N
  have hdiag : ∀ x y : ℝ, D (fun _ => (x, y)) =
      ∑ k ∈ Finset.range (N + 1), a k * x ^ k * y ^ (N - k) := by
    intro x y
    dsimp [D]
    rw [polySeries_apply_diag]
    have h1 : (∑ l ∈ Finset.range (N + 1), a (N - l) * x ^ (N - l) * y ^ l) =
        ∑ k ∈ Finset.range (N + 1), a k * x ^ k * y ^ (N - k) := by
      calc (∑ l ∈ Finset.range (N + 1), a (N - l) * x ^ (N - l) * y ^ l)
          = ∑ j ∈ Finset.range (N + 1),
              a (N - j) * x ^ (N - j) * y ^ (N - (N - j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [Nat.sub_sub_self hjle]
        _ = ∑ k ∈ Finset.range (N + 1), a k * x ^ k * y ^ (N - k) :=
            sum_range_reflect_real N (fun k => a k * x ^ k * y ^ (N - k))
    exact h1
  have hpoly : ∀ x : ℝ, ∑ k ∈ Finset.range (N + 1),
      (a k - diagCoeff N D k) * x ^ k = 0 := by
    intro x
    have h := hdiag x 1
    have h2 := diag_expand N D x 1
    rw [h2] at h
    simp only [one_pow, mul_one] at h
    have h' : (∑ k ∈ Finset.range (N + 1), diagCoeff N D k * x ^ k) =
        ∑ k ∈ Finset.range (N + 1), a k * x ^ k := by
      simpa [diagCoeff] using h
    calc (∑ k ∈ Finset.range (N + 1), (a k - diagCoeff N D k) * x ^ k)
        = (∑ k ∈ Finset.range (N + 1), a k * x ^ k) -
            (∑ k ∈ Finset.range (N + 1), diagCoeff N D k * x ^ k) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
      _ = 0 := by rw [h', sub_self]
  have hzero := univariate_poly_eq_zero_fin (fun k => a k - diagCoeff N D k) hpoly k (by omega)
  exact (sub_eq_zero.mp hzero).symm

lemma diagCoeff_polySeries_trigPoly_eq (a : ℕ → ℝ) (N : ℕ) :
    trigPoly N (diagCoeff N (polySeries (fun M l => a (M - l)) N)) = trigPoly N a := by
  unfold trigPoly
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [diagCoeff_polySeries_eq a N k hk']

lemma homogeneous_even_eq_Qeven (m : ℕ) (a : ℕ → ℝ)
    (hrot : ∀ θ : ℝ, trigValue (2 * m) a (θ + Real.pi / 5) = trigValue (2 * m) a θ)
    (hmir : ∀ θ : ℝ, trigValue (2 * m) a (-θ) = trigValue (2 * m) a θ)
    (x y : ℝ) :
    (∑ k ∈ Finset.range (2 * m + 1), a k * x ^ k * y ^ (2 * m - k)) =
      Qeven m a (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) := by
  let D := polySeries (fun M l => a (M - l)) (2 * m)
  have htrig : ∀ θ : ℝ,
      trigValue (2 * m) (diagCoeff (2 * m) D) θ = trigValue (2 * m) a θ := by
    intro θ
    unfold trigValue
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [diagCoeff_polySeries_eq a (2 * m) k hk']
  have hrotD : ∀ θ : ℝ, trigValue (2 * m) (diagCoeff (2 * m) D) (θ + Real.pi / 5) =
      trigValue (2 * m) (diagCoeff (2 * m) D) θ := by
    intro θ; rw [htrig (θ + Real.pi / 5), htrig θ]; exact hrot θ
  have hmirD : ∀ θ : ℝ, trigValue (2 * m) (diagCoeff (2 * m) D) (-θ) =
      trigValue (2 * m) (diagCoeff (2 * m) D) θ := by
    intro θ; rw [htrig (-θ), htrig θ]; exact hmir θ
  have hD := diag_eq_Qeven m D hrotD hmirD x y
  have hleft : D (fun _ => (x, y)) =
      ∑ k ∈ Finset.range (2 * m + 1), a k * x ^ k * y ^ (2 * m - k) := by
    dsimp [D]
    rw [polySeries_apply_diag]
    rw [← sum_range_reflect_real (2 * m) (fun k => a k * x ^ k * y ^ (2 * m - k))]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_sub_self hk']
  have hQ : Qeven m (diagCoeff (2 * m) D) (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) =
      Qeven m a (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) := by
    have hpoly := diagCoeff_polySeries_trigPoly_eq a (2 * m)
    dsimp [D]
    unfold Qeven
    simp only [hpoly]
  rw [hleft, hQ] at hD
  exact hD

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

def chebCoeff (k l : ℕ) : ℝ := (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l

lemma Rfun_eq_sum (k : ℕ) (s v : ℝ) :
    Rfun k s v = ∑ l ∈ Finset.range (k + 1),
      (1 / 2 : ℝ) * chebCoeff k l * (2 * v) ^ l * s ^ (5 * (k - l)) := by
  unfold Rfun chebCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

lemma sum_Icc_range_swap (M : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.range (k + 1), F k l) =
      ∑ l ∈ Finset.range (M + 1),
        ∑ k ∈ Finset.Icc 1 M, if l ≤ k then F k l else 0 := by
  have h1 : ∀ k ∈ Finset.Icc 1 M,
      (∑ l ∈ Finset.range (k + 1), F k l) =
        ∑ l ∈ Finset.range (M + 1), if l ≤ k then F k l else 0 := by
    intro k hk
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hrange : Finset.range (k + 1) =
        (Finset.range (M + 1)).filter (fun l => l ≤ k) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hrange, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

def Cseq (c : (Fin 4 → ℕ) → ℝ) (β0 β1 m : ℕ) : ℕ → ℝ :=
  fun k => c (mk4 β0 β1 k (2 * m - k))

def aSeqC (c : (Fin 4 → ℕ) → ℝ) (β0 β1 m : ℕ) : ℕ → ℝ :=
  fun j => ((trigPoly (2 * m) (Cseq c β0 β1 m)).coeff j).re

def dcoeff (c : (Fin 4 → ℕ) → ℝ) (α : Fin 4 → ℕ) : ℝ :=
  let b0 := α 0
  let b1 := α 1
  let a := α 2
  let l := α 3
  let m := a + 5 * l
  let A := aSeqC c b0 b1 m
  (if l = 0 then A (2 * m) else 0) +
    ∑ k ∈ Finset.Icc 1 (m / 5),
      if l ≤ k then A (2 * m + 10 * k) * chebCoeff k l * (2 : ℝ) ^ l else 0

lemma dcoeff_mk4 (c : (Fin 4 → ℕ) → ℝ) (β0 β1 a l : ℕ) :
    dcoeff c (mk4 β0 β1 a l) =
      let m := a + 5 * l
      let A := aSeqC c β0 β1 m
      (if l = 0 then A (2 * m) else 0) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          if l ≤ k then A (2 * m + 10 * k) * chebCoeff k l * (2 : ℝ) ^ l else 0 := rfl

lemma Qeven_eq_dcoeff_sum (c : (Fin 4 → ℕ) → ℝ) (β0 β1 m : ℕ) (s v : ℝ) :
    Qeven m (Cseq c β0 β1 m) s v =
      ∑ l ∈ Finset.range (m / 5 + 1),
        dcoeff c (mk4 β0 β1 (m - 5 * l) l) * s ^ (m - 5 * l) * v ^ l := by
  have hQ : Qeven m (Cseq c β0 β1 m) s v =
      aSeqC c β0 β1 m (2 * m) * s ^ m +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          ∑ l ∈ Finset.range (k + 1),
            aSeqC c β0 β1 m (2 * m + 10 * k) * chebCoeff k l * (2 : ℝ) ^ l *
              s ^ (m - 5 * l) * v ^ l := by
    unfold Qeven
    simp only [aSeqC]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Rfun_eq_sum]
    have hkM : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
    have h5k : 5 * k ≤ m := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hkM
      omega
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpow : (m - 5 * k) + 5 * (k - l) = m - 5 * l := by omega
    have h1 : s ^ (m - 5 * k) * s ^ (5 * (k - l)) = s ^ (m - 5 * l) := by
      rw [← pow_add, hpow]
    have h2 : (2 * v) ^ l = (2 : ℝ) ^ l * v ^ l := by rw [mul_pow]
    rw [h2]
    calc 2 * ((trigPoly (2 * m) (Cseq c β0 β1 m)).coeff (2 * m + 10 * k)).re *
          s ^ (m - 5 * k) *
          ((1 / 2 : ℝ) * chebCoeff k l * ((2 : ℝ) ^ l * v ^ l) * s ^ (5 * (k - l)))
        = (((trigPoly (2 * m) (Cseq c β0 β1 m)).coeff (2 * m + 10 * k)).re *
            chebCoeff k l * (2 : ℝ) ^ l) *
            (s ^ (m - 5 * k) * s ^ (5 * (k - l))) * v ^ l := by ring
      _ = (((trigPoly (2 * m) (Cseq c β0 β1 m)).coeff (2 * m + 10 * k)).re *
            chebCoeff k l * (2 : ℝ) ^ l) *
            s ^ (m - 5 * l) * v ^ l := by rw [h1]
  rw [hQ]
  rw [sum_Icc_range_swap (m / 5) (fun k l =>
    aSeqC c β0 β1 m (2 * m + 10 * k) * chebCoeff k l * (2 : ℝ) ^ l *
      s ^ (m - 5 * l) * v ^ l)]
  have hbase : aSeqC c β0 β1 m (2 * m) * s ^ m =
      ∑ l ∈ Finset.range (m / 5 + 1),
        (if l = 0 then aSeqC c β0 β1 m (2 * m) else 0) *
          s ^ (m - 5 * l) * v ^ l := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro l hl hne
      simp [hne]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hbase, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hlM : l ≤ m / 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h5l : 5 * l ≤ m := by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hlM
    omega
  have hm : m - 5 * l + 5 * l = m := Nat.sub_add_cancel h5l
  have hd : dcoeff c (mk4 β0 β1 (m - 5 * l) l) =
      (if l = 0 then aSeqC c β0 β1 m (2 * m) else 0) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          if l ≤ k then
            aSeqC c β0 β1 m (2 * m + 10 * k) * chebCoeff k l * (2 : ℝ) ^ l else 0 := by
    rw [dcoeff_mk4]
    simp only [hm]
  rw [hd, add_mul, add_mul]
  simp only [Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hlk : l ≤ k <;> simp [hlk]

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

def rotCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        (Real.cos (Real.pi / 5) * z.1 - Real.sin (Real.pi / 5) * z.2,
         Real.sin (Real.pi / 5) * z.1 + Real.cos (Real.pi / 5) * z.2)
      map_add' := by
        intro x y
        ext <;> simp <;> ring
      map_smul' := by
        intro c x
        ext <;> simp <;> ring }

def mirCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1, -z.2)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro c x; ext <;> simp }

@[simp] lemma rotCLM_apply (z : ℝ × ℝ) :
    rotCLM z = (Real.cos (Real.pi / 5) * z.1 - Real.sin (Real.pi / 5) * z.2,
      Real.sin (Real.pi / 5) * z.1 + Real.cos (Real.pi / 5) * z.2) := rfl

@[simp] lemma mirCLM_apply (z : ℝ × ℝ) : mirCLM z = (z.1, -z.2) := rfl

lemma rotCLM_eq_phaseTurn (z : ℝ × ℝ) : rotCLM z = phaseTurn (Real.pi / 5) z := rfl
lemma mirCLM_eq_phaseMirror (z : ℝ × ℝ) : mirCLM z = phaseMirror z := rfl

lemma phaseTurn_iterate (a : ℝ) (k : ℕ) (z : ℝ × ℝ) :
    (phaseTurn a)^[k] z = phaseTurn (k * a) z := by
  induction k generalizing z with
  | zero =>
      have h0 : phaseTurn (0 : ℝ) z = z := by
        rw [phaseTurn_apply]
        ext <;> simp
      simpa using h0.symm
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [ih z, phaseTurn_add]
      have h : a + (k : ℝ) * a = ((k + 1 : ℕ) : ℝ) * a := by
        push_cast
        ring
      rw [h]

lemma phaseTurn_pi (z : ℝ × ℝ) : phaseTurn Real.pi z = (-z.1, -z.2) := by
  ext <;> simp [phaseTurn]

lemma rotCLM_iterate_five (z : ℝ × ℝ) : (rotCLM^[5]) z = (-z.1, -z.2) := by
  have hfun : (⇑rotCLM : (ℝ × ℝ) → (ℝ × ℝ)) = ⇑(phaseTurn (Real.pi / 5)) := by
    funext w
    exact rotCLM_eq_phaseTurn w
  change (⇑rotCLM)^[5] z = (-z.1, -z.2)
  rw [hfun, phaseTurn_iterate]
  have h5 : (5 : ℕ) * (Real.pi / 5) = Real.pi := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [h5, phaseTurn_pi]

lemma rotCLM_cos_sin (θ : ℝ) :
    rotCLM (Real.cos θ, Real.sin θ) =
      (Real.cos (θ + Real.pi / 5), Real.sin (θ + Real.pi / 5)) := by
  ext <;> simp [rotCLM, Real.cos_add, Real.sin_add] <;> ring

lemma mirCLM_cos_sin (θ : ℝ) :
    mirCLM (Real.cos θ, Real.sin θ) = (Real.cos (-θ), Real.sin (-θ)) := by
  ext <;> simp [mirCLM, Real.cos_neg, Real.sin_neg]

lemma zPoly_neg (c : (Fin 4 → ℕ) → ℝ) (β0 β1 n : ℕ) (z1 z2 : ℝ) :
    zPoly c β0 β1 n (-z1) (-z2) = (-1 : ℝ) ^ n * zPoly c β0 β1 n z1 z2 := by
  unfold zPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (-z1) ^ k = (-1 : ℝ) ^ k * z1 ^ k := neg_pow z1 k
  have h2 : (-z2) ^ (n - k) = (-1 : ℝ) ^ (n - k) * z2 ^ (n - k) := neg_pow z2 (n - k)
  rw [h1, h2]
  have hp : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  calc c (mk4 β0 β1 k (n - k)) * ((-1 : ℝ) ^ k * z1 ^ k) *
        ((-1 : ℝ) ^ (n - k) * z2 ^ (n - k))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) *
          (c (mk4 β0 β1 k (n - k)) * z1 ^ k * z2 ^ (n - k)) := by ring
    _ = (-1 : ℝ) ^ n * (c (mk4 β0 β1 k (n - k)) * z1 ^ k * z2 ^ (n - k)) := by rw [hp]

lemma zPoly_iterate_invariant {c : (Fin 4 → ℕ) → ℝ} {β0 β1 n : ℕ}
    (hInv : ∀ z1 z2 : ℝ,
      zPoly c β0 β1 n (rotCLM (z1, z2)).1 (rotCLM (z1, z2)).2 = zPoly c β0 β1 n z1 z2)
    (k : ℕ) (z1 z2 : ℝ) :
    zPoly c β0 β1 n ((rotCLM^[k] (z1, z2)).1) ((rotCLM^[k] (z1, z2)).2) =
      zPoly c β0 β1 n z1 z2 := by
  induction k generalizing z1 z2 with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hInv ((rotCLM^[k] (z1, z2)).1) ((rotCLM^[k] (z1, z2)).2)
      exact h1.trans (ih z1 z2)

lemma zPoly_odd_eq_zero_of_invariant {c : (Fin 4 → ℕ) → ℝ} {β0 β1 n : ℕ}
    (hInv : ∀ z1 z2 : ℝ,
      zPoly c β0 β1 n (rotCLM (z1, z2)).1 (rotCLM (z1, z2)).2 = zPoly c β0 β1 n z1 z2)
    (hn : Odd n) (z1 z2 : ℝ) : zPoly c β0 β1 n z1 z2 = 0 := by
  have h5 := zPoly_iterate_invariant hInv 5 z1 z2
  rw [rotCLM_iterate_five] at h5
  have hneg := zPoly_neg c β0 β1 n z1 z2
  have hodd : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
  rw [hneg, hodd] at h5
  linarith

lemma coeff_odd_eq_zero_of_invariant {c : (Fin 4 → ℕ) → ℝ} {β0 β1 n : ℕ}
    (hInv : ∀ z1 z2 : ℝ,
      zPoly c β0 β1 n (rotCLM (z1, z2)).1 (rotCLM (z1, z2)).2 = zPoly c β0 β1 n z1 z2)
    (hn : Odd n) (k : ℕ) (hk : k ≤ n) :
    c (mk4 β0 β1 k (n - k)) = 0 := by
  have hpoly : ∀ t : ℝ,
      ∑ j ∈ Finset.range (n + 1), c (mk4 β0 β1 j (n - j)) * t ^ j = 0 := by
    intro t
    have h := zPoly_odd_eq_zero_of_invariant hInv hn t 1
    simpa [zPoly, mul_assoc] using h
  exact univariate_poly_eq_zero_fin (fun j => c (mk4 β0 β1 j (n - j))) hpoly k (by omega)

lemma zPoly_eq_trigValue (c : (Fin 4 → ℕ) → ℝ) (β0 β1 m : ℕ) (θ : ℝ) :
    zPoly c β0 β1 (2 * m) (Real.cos θ) (Real.sin θ) =
      trigValue (2 * m) (Cseq c β0 β1 m) θ := by
  simp [zPoly, trigValue, Cseq]

lemma zPoly_even_invariance_Qeven {c : (Fin 4 → ℕ) → ℝ} {β0 β1 m : ℕ}
    (hrot : ∀ z1 z2 : ℝ,
      zPoly c β0 β1 (2 * m) (rotCLM (z1, z2)).1 (rotCLM (z1, z2)).2 =
        zPoly c β0 β1 (2 * m) z1 z2)
    (hmir : ∀ z1 z2 : ℝ,
      zPoly c β0 β1 (2 * m) (mirCLM (z1, z2)).1 (mirCLM (z1, z2)).2 =
        zPoly c β0 β1 (2 * m) z1 z2)
    (x y : ℝ) :
    zPoly c β0 β1 (2 * m) x y =
      Qeven m (Cseq c β0 β1 m) (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) := by
  have hrotT : ∀ θ : ℝ,
      trigValue (2 * m) (Cseq c β0 β1 m) (θ + Real.pi / 5) =
        trigValue (2 * m) (Cseq c β0 β1 m) θ := by
    intro θ
    rw [← zPoly_eq_trigValue c β0 β1 m (θ + Real.pi / 5),
      ← zPoly_eq_trigValue c β0 β1 m θ]
    have hp := congrArg (fun z : ℝ × ℝ => zPoly c β0 β1 (2 * m) z.1 z.2)
      (rotCLM_cos_sin θ)
    rw [← hp]
    exact hrot (Real.cos θ) (Real.sin θ)
  have hmirT : ∀ θ : ℝ,
      trigValue (2 * m) (Cseq c β0 β1 m) (-θ) =
        trigValue (2 * m) (Cseq c β0 β1 m) θ := by
    intro θ
    rw [← zPoly_eq_trigValue c β0 β1 m (-θ), ← zPoly_eq_trigValue c β0 β1 m θ]
    have hp := congrArg (fun z : ℝ × ℝ => zPoly c β0 β1 (2 * m) z.1 z.2)
      (mirCLM_cos_sin θ)
    rw [← hp]
    exact hmir (Real.cos θ) (Real.sin θ)
  have h := homogeneous_even_eq_Qeven m (Cseq c β0 β1 m) hrotT hmirT x y
  simpa [zPoly, Cseq] using h

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

lemma dcoeff_eq_qevenCoeff (c : (Fin 4 → ℕ) → ℝ) (β0 β1 a l : ℕ) :
    dcoeff c (mk4 β0 β1 a l) =
      qevenCoeff (a + 5 * l) (Cseq c β0 β1 (a + 5 * l)) l := by
  rw [dcoeff_mk4]
  unfold qevenCoeff
  let m := a + 5 * l
  let A : ℕ → ℝ := fun j =>
    ((trigPoly (2 * m) (Cseq c β0 β1 m)).coeff j).re
  have hA : aSeqC c β0 β1 m = A := rfl
  simp only [hA]
  have hbase : (if l = 0 then A (2 * m) else 0) =
      (if l = 0 then A (2 * m) else 0) := rfl
  congr 1
  have hIcc : Finset.Icc (max 1 l) (m / 5) =
      (Finset.Icc 1 (m / 5)).filter (fun k => l ≤ k) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [hIcc, Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hl : l ≤ k <;> simp [hl, aSeqC, chebCoeff]

lemma succ_le_two_pow_nat (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      calc ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        _ ≤ 2 * ((n : ℝ) + 1) := h2
        _ ≤ 2 * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

lemma factor_bound (m n : ℕ) (hm : m ≤ 5 * n) :
    ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) ≤
      (2 : ℝ) ^ (120 * n + 10) := by
  have hm1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 3) := by
    have h1 : (m : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast hm
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := succ_le_two_pow_nat n
    have h3 : (m : ℝ) + 1 ≤ 5 * ((n : ℝ) + 1) := by linarith
    have h4 : 5 * ((n : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ n := by gcongr
    have h5 : (5 : ℝ) * (2 : ℝ) ^ n ≤ (8 : ℝ) * (2 : ℝ) ^ n := by
      gcongr; norm_num
    calc (m : ℝ) + 1 ≤ 5 * ((n : ℝ) + 1) := h3
      _ ≤ 5 * (2 : ℝ) ^ n := h4
      _ ≤ 8 * (2 : ℝ) ^ n := h5
      _ = (2 : ℝ) ^ (n + 3) := by
          rw [pow_add]
          norm_num
          ring
  have h2m1 : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
    have h2m : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    calc ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := h2m
      _ ≤ 2 * (2 : ℝ) ^ (n + 3) := by gcongr
      _ = (2 : ℝ) ^ (n + 4) := by
          rw [pow_add]
          ring
  have h8m : (8 : ℝ) ^ m ≤ (2 : ℝ) ^ (15 * n) := by
    have h1 : (8 : ℝ) ^ m ≤ (8 : ℝ) ^ (5 * n) := by
      apply pow_le_pow_right₀ (by norm_num)
      exact hm
    have h2 : (8 : ℝ) ^ (5 * n) = ((2 : ℝ) ^ (15 * n)) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, ← pow_mul]
      congr 1
      omega
    exact h1.trans_eq h2
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 3) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (15 * n) := one_le_pow₀ (by norm_num)
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (n+3),
      pow_pos (by norm_num : (0:ℝ) < 2) (15*n)]
  have hsecond : 1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m ≤
      (2 : ℝ) ^ (16 * n + 5) := by
    have hprod : ((m : ℝ) + 1) * (8 : ℝ) ^ m ≤
        (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n) := by
      exact mul_le_mul hm1 h8m (by positivity) (by positivity)
    have hprod' : 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m ≤
        2 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n)) := by
      calc 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m
          = 2 * (((m : ℝ) + 1) * (8 : ℝ) ^ m) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n)) := by gcongr
    have hthree : 1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m ≤
        3 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n)) := by linarith
    have h4 : (3 : ℝ) ≤ 4 := by norm_num
    calc 1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m
        ≤ 3 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n)) := hthree
      _ ≤ 4 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n)) := by gcongr
      _ = (2 : ℝ) ^ (16 * n + 5) := by
          have hpow : (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (15 * n) =
              (2 : ℝ) ^ (16 * n + 3) := by rw [← pow_add]; congr 1; omega
          rw [hpow, show (16 * n + 5) = (16 * n + 3) + 2 by omega, pow_add]
          norm_num
          ring
  calc ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m)
      ≤ (2 : ℝ) ^ (n + 4) * (2 : ℝ) ^ (16 * n + 5) :=
        mul_le_mul h2m1 hsecond (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (17 * n + 9) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ (2 : ℝ) ^ (120 * n + 10) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

lemma mk4_eta (α : Fin 4 → ℕ) : mk4 (α 0) (α 1) (α 2) (α 3) = α := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma sum_mk4 (a b c d : ℕ) :
    (∑ i : Fin 4, mk4 a b c d i) = a + b + c + d := by
  rw [Fin.sum_univ_four]
  simp [mk4]

set_option maxRecDepth 4000 in
lemma abs_dcoeff_le {c : (Fin 4 → ℕ) → ℝ} {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hR1 : R ≤ 1)
    (hc : ∀ α : Fin 4 → ℕ, |c α| ≤ C * R ^ (-(∑ i, α i : ℤ))) :
    ∃ (Cd Rd : ℝ), 0 < Cd ∧ 0 < Rd ∧
      ∀ α : Fin 4 → ℕ, |dcoeff c α| ≤ Cd * Rd ^ (-(∑ i, α i : ℤ)) := by
  let B : ℝ := (2 : ℝ) ^ 120 * (R⁻¹) ^ 10
  have hBpos : 0 < B := by positivity
  let Cd : ℝ := C * (2 : ℝ) ^ 10
  have hCdpos : 0 < Cd := by positivity
  let Rd : ℝ := 1 / (B + 1)
  have hRdpos : 0 < Rd := by positivity
  refine ⟨Cd, Rd, hCdpos, hRdpos, ?_⟩
  intro α
  set b0 := α 0
  set b1 := α 1
  set a := α 2
  set l := α 3
  set n := ∑ i : Fin 4, α i
  set m := a + 5 * l
  have hα : α = mk4 b0 b1 a l := (mk4_eta α).symm
  have hn : n = b0 + b1 + a + l := by
    dsimp [n, b0, b1, a, l]
    rw [Fin.sum_univ_four]
  have hmn : m ≤ 5 * n := by
    dsimp [m]; omega
  have hlm : l ≤ m := by dsimp [m]; omega
  -- bound on S
  let S : ℝ := ∑ k ∈ Finset.range (2 * m + 1), |Cseq c b0 b1 m k|
  have hSnonneg : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ ((2 * m + 1 : ℕ) : ℝ) * (C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ))) := by
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        |Cseq c b0 b1 m k| ≤ C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by
      intro k hk
      have hk2 : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h := hc (mk4 b0 b1 k (2 * m - k))
      have hsum : (∑ i : Fin 4, ((mk4 b0 b1 k (2 * m - k)) i : ℤ)) =
          ((b0 + b1 + 2 * m : ℕ) : ℤ) := by
        have hnat : (∑ i : Fin 4, mk4 b0 b1 k (2 * m - k) i) = b0 + b1 + 2 * m := by
          rw [sum_mk4]
          omega
        rw [← hnat, Nat.cast_sum]
      simpa [Cseq, hsum] using h
    dsimp [S]
    calc (∑ k ∈ Finset.range (2 * m + 1), |Cseq c b0 b1 m k|)
        ≤ ∑ k ∈ Finset.range (2 * m + 1),
            C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := Finset.sum_le_sum hterm
      _ = ((2 * m + 1 : ℕ) : ℝ) * (C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- apply qeven bound
  have hd_eq : dcoeff c α = qevenCoeff m (Cseq c b0 b1 m) l := by
    rw [hα, dcoeff_eq_qevenCoeff]
  have hq := abs_qevenCoeff_le m (Cseq c b0 b1 m) l (by omega : l ≤ m)
  have hd1 : |dcoeff c α| ≤ S * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by
    rw [hd_eq]
    simpa [S] using hq
  -- bounds on powers
  have hN0le : b0 + b1 + 2 * m ≤ 10 * n := by omega
  have hRinv1 : (1 : ℝ) ≤ R⁻¹ := (one_le_inv₀ hR).mpr hR1
  have hRpow : R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) ≤ (R⁻¹) ^ (10 * n) := by
    have h1 : R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) = (R⁻¹) ^ (b0 + b1 + 2 * m) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h1]
    exact pow_le_pow_right₀ hRinv1 hN0le
  have hBpow : B ^ n = (2 : ℝ) ^ (120 * n) * ((R⁻¹) ^ 10) ^ n := by
    dsimp [B]
    rw [mul_pow, ← pow_mul]
  have h2pow : (2 : ℝ) ^ (120 * n + 10) = (2 : ℝ) ^ 10 * (2 : ℝ) ^ (120 * n) := by
    rw [pow_add]
    ring
  have hfac := factor_bound m n hmn
  have hd2 : |dcoeff c α| ≤
      C * ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) *
        R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by
    have hSpos : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ))) := by positivity
    have hFnonneg : 0 ≤ 1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m := by positivity
    calc |dcoeff c α| ≤ S * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := hd1
      _ ≤ (((2 * m + 1 : ℕ) : ℝ) * (C * R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)))) *
            (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by gcongr
      _ = C * ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) *
            R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by ring
  have hd3 : |dcoeff c α| ≤ C * (2 : ℝ) ^ (120 * n + 10) * (R⁻¹) ^ (10 * n) := by
    have hfac_nonneg : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by positivity
    have hRpow_nonneg : 0 ≤ R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by positivity
    calc |dcoeff c α|
        ≤ C * ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) *
            R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := hd2
      _ ≤ C * (2 : ℝ) ^ (120 * n + 10) *
            R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by
          have h1 : ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) ≤
              (2 : ℝ) ^ (120 * n + 10) := hfac
          have h2 : C * (((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m)) ≤
              C * (2 : ℝ) ^ (120 * n + 10) := by gcongr
          calc C * ((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) *
                R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ))
              = (C * (((2 * m + 1 : ℕ) : ℝ) * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m))) *
                R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by ring
            _ ≤ (C * (2 : ℝ) ^ (120 * n + 10)) *
                R ^ (-((b0 + b1 + 2 * m : ℕ) : ℤ)) := by gcongr
      _ ≤ C * (2 : ℝ) ^ (120 * n + 10) * (R⁻¹) ^ (10 * n) := by
          have h2 := mul_le_mul_of_nonneg_left hRpow (by positivity : (0:ℝ) ≤ C * (2:ℝ)^(120*n+10))
          exact h2
  have hd4 : |dcoeff c α| ≤ Cd * B ^ n := by
    calc |dcoeff c α| ≤ C * (2 : ℝ) ^ (120 * n + 10) * (R⁻¹) ^ (10 * n) := hd3
      _ = Cd * B ^ n := by
          dsimp [Cd, B]
          rw [h2pow, mul_pow, ← pow_mul]
          ring
  have hB_le : B ≤ Rd⁻¹ := by
    dsimp [Rd]
    have hB1 : 0 < B + 1 := by positivity
    field_simp
    linarith
  have hBpow_le : B ^ n ≤ (Rd⁻¹) ^ n := by
    exact pow_le_pow_left₀ (le_of_lt hBpos) hB_le n
  have hR'z : Rd ^ (-(∑ i, α i : ℤ)) = (Rd⁻¹) ^ n := by
    have hcast : (∑ i : Fin 4, ((α i : ℕ) : ℤ)) = (n : ℤ) := by
      dsimp [n]
      rw [← Nat.cast_sum]
    rw [hcast, zpow_neg, zpow_natCast, inv_pow]
  rw [hR'z]
  exact hd4.trans (mul_le_mul_of_nonneg_left hBpow_le (le_of_lt hCdpos))

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

def fin4EquivProd : (Fin 4 → ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun α := ((α 0, α 1), (α 2, α 3))
  invFun t := ![t.1.1, t.1.2, t.2.1, t.2.2]
  left_inv α := by funext i; fin_cases i <;> rfl
  right_inv t := by ext <;> rfl

set_option maxHeartbeats 800000 in
lemma summable_fin4_prod_pow (r : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    Summable fun α : Fin 4 → ℕ => ∏ i, r i ^ α i := by
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hr3 := hr 3
  have h0 : Summable fun k : ℕ => r 0 ^ k :=
    summable_geometric_of_lt_one hr0.1 hr0.2
  have h1 : Summable fun k : ℕ => r 1 ^ k :=
    summable_geometric_of_lt_one hr1.1 hr1.2
  have h2 : Summable fun k : ℕ => r 2 ^ k :=
    summable_geometric_of_lt_one hr2.1 hr2.2
  have h3 : Summable fun k : ℕ => r 3 ^ k :=
    summable_geometric_of_lt_one hr3.1 hr3.2
  have h01 : Summable fun p : ℕ × ℕ => r 0 ^ p.1 * r 1 ^ p.2 :=
    h0.mul_of_nonneg h1 (fun _ => pow_nonneg hr0.1 _) (fun _ => pow_nonneg hr1.1 _)
  have h23 : Summable fun p : ℕ × ℕ => r 2 ^ p.1 * r 3 ^ p.2 :=
    h2.mul_of_nonneg h3 (fun _ => pow_nonneg hr2.1 _) (fun _ => pow_nonneg hr3.1 _)
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun t =>
    (r 0 ^ t.1.1 * r 1 ^ t.1.2) * (r 2 ^ t.2.1 * r 3 ^ t.2.2)
  have hprod : Summable g :=
    h01.mul_of_nonneg h23 (fun _ => mul_nonneg (pow_nonneg hr0.1 _) (pow_nonneg hr1.1 _))
      (fun _ => mul_nonneg (pow_nonneg hr2.1 _) (pow_nonneg hr3.1 _))
  have hcomp0 : Summable (fun α : Fin 4 → ℕ => g (fin4EquivProd α)) :=
    (fin4EquivProd.summable_iff (f := g)).mpr hprod
  refine hcomp0.congr ?_
  intro α
  simp only [g]
  change (r 0 ^ α 0 * r 1 ^ α 1) * (r 2 ^ α 2 * r 3 ^ α 3) = _
  rw [Fin.prod_univ_four]
  ring

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

lemma zpow_sum_mul_prod_abs (R : ℝ) (hR : R ≠ 0) (x : Fin 4 → ℝ) (α : Fin 4 → ℕ) :
    R ^ (-(∑ i, α i : ℤ)) * ∏ i, |x i| ^ α i =
      ∏ i, (|x i| / R) ^ α i := by
  have hsum : (∑ i : Fin 4, ((α i : ℕ) : ℤ)) =
      ((α 0 + α 1 + α 2 + α 3 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_four]; push_cast; rfl
  rw [hsum, zpow_neg, zpow_natCast]
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  rw [pow_add, pow_add, pow_add]
  rw [div_pow, div_pow, div_pow, div_pow]
  field_simp [hR]

lemma summable_monomial_fin4 (c : (Fin 4 → ℕ) → ℝ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R)
    (hbound : ∀ α : Fin 4 → ℕ, |c α| ≤ C * R ^ (-(∑ i, α i : ℤ)))
    {x : Fin 4 → ℝ} (hx : ∀ i, |x i| < R) :
    Summable fun α : Fin 4 → ℕ => c α * ∏ i, x i ^ α i := by
  let r : Fin 4 → ℝ := fun i => |x i| / R
  have hr : ∀ i, 0 ≤ r i ∧ r i < 1 := by
    intro i
    constructor
    · dsimp [r]; positivity
    · dsimp [r]
      rw [div_lt_one hR]
      exact hx i
  have hgeom := summable_fin4_prod_pow r hr
  have hmaj : Summable fun α : Fin 4 → ℕ => C * ∏ i, r i ^ α i := hgeom.mul_left C
  refine Summable.of_norm_bounded hmaj ?_
  intro α
  have hprod_abs : |∏ i, x i ^ α i| = ∏ i, |x i| ^ α i := by
    rw [Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [abs_pow]
  have hnonneg : 0 ≤ ∏ i, |x i| ^ α i := by positivity
  rw [Real.norm_eq_abs, abs_mul, hprod_abs]
  have hboundα := hbound α
  have hrpow : (0 : ℝ) ≤ R ^ (-(∑ i, α i : ℤ)) := by positivity
  calc |c α| * ∏ i, |x i| ^ α i
      ≤ (C * R ^ (-(∑ i, α i : ℤ))) * ∏ i, |x i| ^ α i := by
        exact mul_le_mul_of_nonneg_right hboundα hnonneg
    _ = C * (R ^ (-(∑ i, α i : ℤ)) * ∏ i, |x i| ^ α i) := by ring
    _ = C * ∏ i, r i ^ α i := by
        rw [zpow_sum_mul_prod_abs R hR.ne' x α]

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

def Wt (α : Fin 4 → ℕ) : ℕ := α 0 + α 1 + 2 * α 2 + 10 * α 3

def wMulti (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.range (N + 1))).filter (fun α => Wt α = N)

def quadMulti (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.range (N + 1))).filter
    (fun q => q 0 + q 1 + 2 * q 2 = N ∧ 5 * q 3 ≤ q 2)

lemma mem_wMulti {N : ℕ} {α : Fin 4 → ℕ} :
    α ∈ wMulti N ↔ (∀ i, α i ≤ N) ∧ Wt α = N := by
  unfold wMulti Wt
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨h, hW⟩
    refine ⟨fun i => ?_, hW⟩
    have := h i
    omega
  · rintro ⟨h, hW⟩
    refine ⟨fun i => ?_, hW⟩
    exact Nat.lt_succ_of_le (h i)

lemma mem_quadMulti {N : ℕ} {q : Fin 4 → ℕ} :
    q ∈ quadMulti N ↔
      (∀ i, q i ≤ N) ∧ q 0 + q 1 + 2 * q 2 = N ∧ 5 * q 3 ≤ q 2 := by
  unfold quadMulti
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨h, hsum, h5⟩
    refine ⟨fun i => ?_, hsum, h5⟩
    have := h i
    omega
  · rintro ⟨h, hsum, h5⟩
    refine ⟨fun i => ?_, hsum, h5⟩
    exact Nat.lt_succ_of_le (h i)

lemma sum_wMulti_eq_sum_quad (f : (Fin 4 → ℕ) → ℝ) (N : ℕ) :
    ∑ α ∈ wMulti N, f α =
      ∑ q ∈ quadMulti N, f (mk4 (q 0) (q 1) (q 2 - 5 * q 3) (q 3)) := by
  refine Finset.sum_bij'
    (fun α _ => mk4 (α 0) (α 1) (α 2 + 5 * α 3) (α 3))
    (fun q _ => mk4 (q 0) (q 1) (q 2 - 5 * q 3) (q 3))
    ?hi ?hj ?hleft ?hright ?h
  · intro α hα
    rw [mem_wMulti] at hα
    rcases hα with ⟨hle, hW⟩
    rw [mem_quadMulti]
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have h3 := hle 3
    rw [Wt] at hW
    constructor
    · intro i
      fin_cases i <;> simp [mk4] <;> omega
    constructor
    · simp [mk4]
      omega
    · simp [mk4]
  · intro q hq
    rw [mem_quadMulti] at hq
    rcases hq with ⟨hle, hsum, h5⟩
    rw [mem_wMulti]
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have h3 := hle 3
    constructor
    · intro i
      fin_cases i <;> simp [mk4] <;> omega
    · simp [mk4, Wt]
      omega
  · intro α hα
    rw [mem_wMulti] at hα
    have hle := hα.1
    have hW := hα.2
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have hsum : α 0 + α 1 + 2 * α 2 + 10 * α 3 = N := hW
    have h5 : 5 * α 3 ≤ α 2 + 5 * α 3 := by omega
    simp only [mk4_apply0, mk4_apply1, mk4_apply2, mk4_apply3]
    -- compare functions
    congr 1
    funext i
    fin_cases i <;> simp [mk4] <;> omega
  · intro q hq
    rw [mem_quadMulti] at hq
    rcases hq with ⟨hle, hsum, h5⟩
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    simp only [mk4_apply0, mk4_apply1, mk4_apply2, mk4_apply3]
    congr 1
    funext i
    fin_cases i <;> simp [mk4] <;> omega
  · intro α hα
    rw [mem_wMulti] at hα
    have hle := hα.1
    have hW := hα.2
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have hsum : α 0 + α 1 + 2 * α 2 + 10 * α 3 = N := hW
    congr 1
    funext i
    fin_cases i <;> simp [mk4] <;> omega

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

lemma sum_quadMulti_eq_nested (F : (Fin 4 → ℕ) → ℝ) (N : ℕ) :
    ∑ q ∈ quadMulti N, F q =
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1),
      ∑ m ∈ Finset.range (N + 1),
        if i + j + 2 * m = N then
          ∑ l ∈ Finset.range (m / 5 + 1), F (mk4 i j m l)
        else 0 := by
  let T : Finset (Σ i : ℕ, Σ j : ℕ, Σ m : ℕ, ℕ) :=
    (Finset.range (N + 1)).sigma (fun i =>
      (Finset.range (N + 1)).sigma (fun j =>
        (Finset.range (N + 1)).sigma (fun m => Finset.range (m / 5 + 1))))
  let Tf : Finset (Σ i : ℕ, Σ j : ℕ, Σ m : ℕ, ℕ) :=
    T.filter (fun t => t.1 + t.2.1 + 2 * t.2.2.1 = N)
  have hTf : (∑ t ∈ Tf, F (mk4 t.1 t.2.1 t.2.2.1 t.2.2.2)) =
      ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1),
      ∑ m ∈ Finset.range (N + 1),
        if i + j + 2 * m = N then
          ∑ l ∈ Finset.range (m / 5 + 1), F (mk4 i j m l)
        else 0 := by
    dsimp [Tf, T]
    rw [Finset.sum_filter]
    simp only [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hcond : i + j + 2 * m = N
    · simp [hcond]
    · simp [hcond]
  rw [← hTf]
  refine Finset.sum_bij'
    (fun q _ => (⟨q 0, ⟨q 1, ⟨q 2, q 3⟩⟩⟩ : Σ i : ℕ, Σ j : ℕ, Σ m : ℕ, ℕ))
    (fun t _ => mk4 t.1 t.2.1 t.2.2.1 t.2.2.2)
    ?hi ?hj ?hleft ?hright ?h
  · intro q hq
    rw [mem_quadMulti] at hq
    rcases hq with ⟨hle, hsum, h5⟩
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    simp only [Tf, T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, ?_⟩
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by norm_num)]
      omega
    · omega
  · intro t ht
    rw [mem_quadMulti]
    dsimp [Tf, T] at ht
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at ht
    rcases ht with ⟨⟨hi, hj, hm, hl⟩, hcond⟩
    have hl' : 5 * t.2.2.2 ≤ t.2.2.1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by norm_num)] at hl
      omega
    constructor
    · intro r
      fin_cases r <;> simp [mk4] <;> omega
    constructor
    · simp [mk4]
      omega
    · simp [mk4]
      omega
  · intro q hq
    dsimp
    exact mk4_eta q
  · intro t ht
    dsimp
  · intro q hq
    exact congrArg F (mk4_eta q).symm

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

lemma zPoly_eq_zero_of_coeff_zero {c : (Fin 4 → ℕ) → ℝ} {β0 β1 n : ℕ}
    (h : ∀ k ≤ n, c (mk4 β0 β1 k (n - k)) = 0) :
    zPoly c β0 β1 n = fun _ _ => 0 := by
  funext z1 z2
  unfold zPoly
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [h k hk']

lemma sum_range_condition_zPoly {c : (Fin 4 → ℕ) → ℝ} {i j N : ℕ} {z1 z2 : ℝ}
    (hodd : ∀ n, Odd n → zPoly c i j n z1 z2 = 0)
    (hij : i + j ≤ N) :
    (∑ m ∈ Finset.range (N + 1),
      if i + j + 2 * m = N then zPoly c i j (2 * m) z1 z2 else 0)
      = zPoly c i j (N - i - j) z1 z2 := by
  by_cases he : Even (N - i - j)
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    have hcond : i + j + 2 * k = N := by omega
    rw [Finset.sum_eq_single k]
    · simp [hcond, hk]
    · intro m hm hne
      by_cases h : i + j + 2 * m = N
      · exfalso; apply hne; omega
      · simp [h]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · have ho : Odd (N - i - j) := Nat.not_even_iff_odd.mp he
    rw [hodd _ ho]
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨k, hk⟩ := ho
    have hnot : i + j + 2 * m ≠ N := by omega
    simp [hnot]

lemma polyEval_eq_quad_sum {c : (Fin 4 → ℕ) → ℝ}
    {z1 z2 : ℝ}
    (hodd : ∀ i j n, Odd n → zPoly c i j n z1 z2 = 0)
    (heven : ∀ i j m, zPoly c i j (2 * m) z1 z2 =
      Qeven m (Cseq c i j m) (z1 ^ 2 + z2 ^ 2) (tenthHarmonic (z1, z2)))
    (N : ℕ) (q1 q2 : ℝ) :
    polyEval c N ![q1, q2, z1, z2] =
      ∑ q ∈ quadMulti N,
        q1 ^ (q 0) * q2 ^ (q 1) * qevenCoeff (q 2) (Cseq c (q 0) (q 1) (q 2)) (q 3) *
          (z1 ^ 2 + z2 ^ 2) ^ (q 2 - 5 * q 3) * tenthHarmonic (z1, z2) ^ (q 3) := by
  let s := z1 ^ 2 + z2 ^ 2
  let v := tenthHarmonic (z1, z2)
  rw [polyEval_group, sum_quadMulti_eq_nested]
  simp only [mk4_apply0, mk4_apply1, mk4_apply2, mk4_apply3]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  -- inner m sum simplifies for every j
  let H : ℕ → ℝ := fun j =>
    ∑ m ∈ Finset.range (N + 1),
      if i + j + 2 * m = N then
        ∑ l ∈ Finset.range (m / 5 + 1),
          q1 ^ i * q2 ^ j * qevenCoeff m (Cseq c i j m) l *
            (z1 ^ 2 + z2 ^ 2) ^ (m - 5 * l) * tenthHarmonic (z1, z2) ^ l
      else 0
  have hH : ∀ j, i + j ≤ N →
      H j = q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) z1 z2 := by
    intro j hij
    have hG : ∀ m : ℕ,
        (∑ l ∈ Finset.range (m / 5 + 1),
          q1 ^ i * q2 ^ j * qevenCoeff m (Cseq c i j m) l *
            (z1 ^ 2 + z2 ^ 2) ^ (m - 5 * l) * tenthHarmonic (z1, z2) ^ l)
        = q1 ^ i * q2 ^ j * zPoly c i j (2 * m) z1 z2 := by
      intro m
      have hfac : (∑ l ∈ Finset.range (m / 5 + 1),
          q1 ^ i * q2 ^ j * qevenCoeff m (Cseq c i j m) l *
            (z1 ^ 2 + z2 ^ 2) ^ (m - 5 * l) * tenthHarmonic (z1, z2) ^ l)
          = (q1 ^ i * q2 ^ j) *
            ∑ l ∈ Finset.range (m / 5 + 1),
              qevenCoeff m (Cseq c i j m) l *
                (z1 ^ 2 + z2 ^ 2) ^ (m - 5 * l) * tenthHarmonic (z1, z2) ^ l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      rw [hfac]
      have hQ := Qeven_eq_sum_qevenCoeff m (Cseq c i j m) (z1 ^ 2 + z2 ^ 2) (tenthHarmonic (z1, z2))
      rw [← hQ]
      rw [heven i j m]
    have hsum := sum_range_condition_zPoly (c := c) (i := i) (j := j) (N := N)
      (z1 := z1) (z2 := z2) (fun n hn => hodd i j n hn) hij
    calc H j
        = ∑ m ∈ Finset.range (N + 1),
            if i + j + 2 * m = N then
              q1 ^ i * q2 ^ j * zPoly c i j (2 * m) z1 z2
            else 0 := by
          dsimp [H]
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hcond : i + j + 2 * m = N
          · simp [hcond, hG m]
          · simp [hcond]
      _ = q1 ^ i * q2 ^ j *
            (∑ m ∈ Finset.range (N + 1),
              if i + j + 2 * m = N then zPoly c i j (2 * m) z1 z2 else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hcond : i + j + 2 * m = N <;> simp [hcond]
      _ = q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) z1 z2 := by rw [hsum]
  -- rewrite RHS j-range to match polyEval_group
  have hsubset : Finset.range (N + 1 - i) ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  have hzero : ∀ j ∈ Finset.range (N + 1), j ∉ Finset.range (N + 1 - i) → H j = 0 := by
    intro j hj hjn
    rw [Finset.mem_range] at hj hjn
    have hnot : N < i + j := by omega
    dsimp [H]
    apply Finset.sum_eq_zero
    intro m hm
    have hcond : i + j + 2 * m ≠ N := by omega
    simp [hcond]
  change (∑ j ∈ Finset.range (N + 1 - i),
      q1 ^ i * q2 ^ j * zPoly c i j (N - i - j) z1 z2) =
    ∑ j ∈ Finset.range (N + 1), H j
  have hbig : (∑ j ∈ Finset.range (N + 1), H j) =
      ∑ j ∈ Finset.range (N + 1 - i), H j :=
    (Finset.sum_subset hsubset hzero).symm
  rw [hbig]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N - i := by
    rw [Finset.mem_range] at hj
    omega
  have hij : i + j ≤ N := by omega
  exact (hH j hij).symm

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

def fiberMulti (w : (Fin 4 → ℕ) → ℕ) (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.range (N + 1))).filter (fun α => w α = N)

lemma mem_fiberMulti {w : (Fin 4 → ℕ) → ℕ} {N : ℕ} {α : Fin 4 → ℕ} :
    α ∈ fiberMulti w N ↔ (∀ i, α i ≤ N) ∧ w α = N := by
  unfold fiberMulti
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨fun i => ?_, hw⟩
    have := h i
    omega
  · rintro ⟨h, hw⟩
    refine ⟨fun i => ?_, hw⟩
    exact Nat.lt_succ_of_le (h i)

lemma tsum_fiber_eq_sum (w : (Fin 4 → ℕ) → ℕ)
    (hw : ∀ N α, w α = N → ∀ i, α i ≤ N)
    (F : (Fin 4 → ℕ) → ℝ) (N : ℕ) :
    (∑' x : {α : Fin 4 → ℕ // w α = N}, F x.1) =
      ∑ α ∈ fiberMulti w N, F α := by
  change (∑' x : ({α : Fin 4 → ℕ | w α = N} : Set (Fin 4 → ℕ)), F x.1) = _
  rw [tsum_subtype]
  have hzero : ∀ α ∉ fiberMulti w N, ({α | w α = N}.indicator F) α = 0 := by
    intro α hα
    rw [Set.indicator_apply]
    have hwne : w α ≠ N := by
      intro h
      apply hα
      rw [mem_fiberMulti]
      exact ⟨hw N α h, h⟩
    simp [hwne]
  rw [tsum_eq_sum hzero]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Set.indicator_apply, if_pos]
  exact (Finset.mem_filter.mp hα).2

lemma tsum_eq_tsum_fiber (w : (Fin 4 → ℕ) → ℕ)
    (hw : ∀ N α, w α = N → ∀ i, α i ≤ N)
    {F : (Fin 4 → ℕ) → ℝ} (hF : Summable F) :
    ∑' α, F α = ∑' N : ℕ, ∑ α ∈ fiberMulti w N, F α := by
  let e := Equiv.sigmaFiberEquiv w
  have hcomp0 : Summable (fun p : (N : ℕ) × {α : Fin 4 → ℕ // w α = N} => F (e p)) :=
    (e.summable_iff (f := F)).mpr hF
  have hcomp : Summable (fun p : (N : ℕ) × {α : Fin 4 → ℕ // w α = N} => F p.2.1) := by
    refine hcomp0.congr ?_
    intro p
    rfl
  calc ∑' α, F α = ∑' p : (N : ℕ) × {α : Fin 4 → ℕ // w α = N}, F (e p) :=
        (Equiv.tsum_eq e F).symm
    _ = ∑' N : ℕ, ∑' x : {α : Fin 4 → ℕ // w α = N}, F x.1 := by
        rw [Summable.tsum_sigma hcomp0]
        rfl
    _ = ∑' N : ℕ, ∑ α ∈ fiberMulti w N, F α := by
        apply tsum_congr
        intro N
        exact tsum_fiber_eq_sum w hw F N

lemma fiberMulti_total_eq_multiIndices (N : ℕ) :
    fiberMulti (fun α : Fin 4 → ℕ => ∑ i, α i) N = multiIndices 4 N := by
  ext α
  rw [mem_fiberMulti, mem_multiIndices]

lemma fourVarSeries_eq_tsum {c : (Fin 4 → ℕ) → ℝ} {x : Fin 4 → ℝ}
    (hF : Summable fun α : Fin 4 → ℕ => c α * ∏ i, x i ^ α i) :
    fourVarSeries c x = ∑' α : Fin 4 → ℕ, c α * ∏ i, x i ^ α i := by
  unfold fourVarSeries
  have htot : ∀ (N : ℕ) (α : Fin 4 → ℕ), (∑ i, α i) = N → ∀ i, α i ≤ N := by
    intro N α hN i
    have hle : α i ≤ ∑ j, α j :=
      Finset.single_le_sum (fun j hj => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega
  rw [tsum_eq_tsum_fiber (fun α : Fin 4 → ℕ => ∑ i, α i) htot hF]
  apply tsum_congr
  intro N
  rw [fiberMulti_total_eq_multiIndices N]

lemma fourVarSeries_weighted {d : (Fin 4 → ℕ) → ℝ} {x : Fin 4 → ℝ}
    (hF : Summable fun α : Fin 4 → ℕ => d α * ∏ i, x i ^ α i) :
    fourVarSeries d x =
      ∑' N : ℕ, ∑ α ∈ wMulti N, d α * ∏ i, x i ^ α i := by
  rw [fourVarSeries_eq_tsum hF]
  have hW : ∀ (N : ℕ) (α : Fin 4 → ℕ), Wt α = N → ∀ i, α i ≤ N := by
    intro N α hN i
    have hle1 : α i ≤ Wt α := by
      fin_cases i <;> simp [Wt] <;> omega
    omega
  have h := tsum_eq_tsum_fiber Wt hW hF
  simpa [wMulti, fiberMulti, Wt] using h

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M2

lemma turnCLM_eq_rotCLM : turnCLM (Real.pi / 5) = rotCLM := by
  apply ContinuousLinearMap.ext
  intro z
  ext <;> simp [turnCLM_apply, phaseTurn, rotCLM]

lemma mirrorCLM_eq_mirCLM : mirrorCLM = mirCLM := by
  apply ContinuousLinearMap.ext
  intro z
  ext <;> simp [mirrorCLM_apply, phaseMirror, mirCLM]

lemma p2Equiv_turnP2 (p : P2) :
    p2Equiv (turnP2 (Real.pi / 5) p) =
      liftR (turnCLM (Real.pi / 5)) (p2Equiv p) := by
  ext i
  fin_cases i <;> simp [p2Equiv_apply, turnP2_apply, liftR_apply, turnCLM_apply, phaseTurn]

lemma p2Equiv_mirrorP2 (p : P2) :
    p2Equiv (mirrorP2 p) = liftR mirrorCLM (p2Equiv p) := by
  ext i
  fin_cases i <;> simp [p2Equiv_apply, mirrorP2_apply, liftR_apply, mirrorCLM_apply, phaseMirror]

lemma comp_eventuallyEq_of_eventuallyEq {f g : R4 → ℝ}
    (hev : f =ᶠ[𝓝 (0 : R4)] g) (L : R4 →L[ℝ] R4) (hL0 : L 0 = 0) :
    f ∘ L =ᶠ[𝓝 (0 : R4)] g ∘ L := by
  have hcont : ContinuousAt L 0 := L.continuous.continuousAt
  have ht : Tendsto L (𝓝 0) (𝓝 (L 0)) := hcont.tendsto
  rw [hL0] at ht
  exact ht.eventually hev

lemma invariance_fourVarSeries {f : R4 → ℝ} {c : (Fin 4 → ℕ) → ℝ}
    (hev : f =ᶠ[𝓝 (0 : R4)] fourVarSeries c)
    (L : R4 →L[ℝ] R4) (hL0 : L 0 = 0)
    (hinv : f ∘ L =ᶠ[𝓝 (0 : R4)] f) :
    fourVarSeries c ∘ L =ᶠ[𝓝 (0 : R4)] fourVarSeries c := by
  have h1 : f ∘ L =ᶠ[𝓝 (0 : R4)] fourVarSeries c ∘ L :=
    comp_eventuallyEq_of_eventuallyEq hev L hL0
  filter_upwards [h1, hinv, hev] with x hx1 hxinv hx
  change fourVarSeries c (L x) = fourVarSeries c x
  change (fourVarSeries c ∘ L) x = fourVarSeries c x
  rw [← hx1, hxinv, hx]

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M3

lemma weighted_term_eq (c : (Fin 4 → ℕ) → ℝ) {i j m l : ℕ} (h5 : 5 * l ≤ m)
    (q1 q2 s v : ℝ) :
    dcoeff c (mk4 i j (m - 5 * l) l) *
      (q1 ^ i * q2 ^ j * s ^ (m - 5 * l) * v ^ l) =
    q1 ^ i * q2 ^ j * qevenCoeff m (Cseq c i j m) l *
      s ^ (m - 5 * l) * v ^ l := by
  rw [dcoeff_eq_qevenCoeff]
  have hm : (m - 5 * l) + 5 * l = m := Nat.sub_add_cancel h5
  rw [hm]
  ring

lemma fourVarSeries_d_eq_c (c : (Fin 4 → ℕ) → ℝ) {Cd Rd : ℝ}
    (hCd : 0 < Cd) (hRd : 0 < Rd)
    (hdbound : ∀ α : Fin 4 → ℕ, |dcoeff c α| ≤ Cd * Rd ^ (-(∑ i, α i : ℤ)))
    (hodd : ∀ i j n z1 z2, Odd n → zPoly c i j n z1 z2 = 0)
    (heven : ∀ i j m z1 z2,
      zPoly c i j (2 * m) z1 z2 =
        Qeven m (Cseq c i j m) (z1 ^ 2 + z2 ^ 2) (tenthHarmonic (z1, z2)))
    (q1 q2 z1 z2 : ℝ)
    (hy : ∀ i, |(![q1, q2, z1 ^ 2 + z2 ^ 2, tenthHarmonic (z1, z2)] : Fin 4 → ℝ) i| < Rd) :
    fourVarSeries (dcoeff c) ![q1, q2, z1 ^ 2 + z2 ^ 2, tenthHarmonic (z1, z2)] =
      fourVarSeries c ![q1, q2, z1, z2] := by
  let y : Fin 4 → ℝ := ![q1, q2, z1 ^ 2 + z2 ^ 2, tenthHarmonic (z1, z2)]
  let x : Fin 4 → ℝ := ![q1, q2, z1, z2]
  have hsumd : Summable fun α : Fin 4 → ℕ => dcoeff c α * ∏ i, y i ^ α i :=
    summable_monomial_fin4 (dcoeff c) (le_of_lt hCd) hRd hdbound hy
  rw [fourVarSeries_weighted (d := dcoeff c) (x := y) hsumd]
  unfold fourVarSeries
  apply tsum_congr
  intro N
  have hinner : (∑ α ∈ wMulti N, dcoeff c α * ∏ i, y i ^ α i) =
      ∑ q ∈ quadMulti N,
        q1 ^ (q 0) * q2 ^ (q 1) * qevenCoeff (q 2) (Cseq c (q 0) (q 1) (q 2)) (q 3) *
          (z1 ^ 2 + z2 ^ 2) ^ (q 2 - 5 * q 3) * tenthHarmonic (z1, z2) ^ (q 3) := by
    rw [sum_wMulti_eq_sum_quad (fun α => dcoeff c α * ∏ i, y i ^ α i) N]
    apply Finset.sum_congr rfl
    intro q hq
    rw [mem_quadMulti] at hq
    rcases hq with ⟨hle, hsum, h5⟩
    have hprod : (∏ i : Fin 4, y i ^ (mk4 (q 0) (q 1) (q 2 - 5 * q 3) (q 3)) i) =
        q1 ^ (q 0) * q2 ^ (q 1) * (z1 ^ 2 + z2 ^ 2) ^ (q 2 - 5 * q 3) *
          tenthHarmonic (z1, z2) ^ (q 3) := by
      rw [Fin.prod_univ_four]
      simp [y, mk4]
    rw [hprod]
    have ht := weighted_term_eq c (i := q 0) (j := q 1) (m := q 2) (l := q 3) h5
      q1 q2 (z1 ^ 2 + z2 ^ 2) (tenthHarmonic (z1, z2))
    rw [← ht]
  rw [hinner]
  have hpoly := polyEval_eq_quad_sum (c := c) (z1 := z1) (z2 := z2)
    (fun i j n hn => hodd i j n z1 z2 hn)
    (fun i j m => heven i j m z1 z2) N q1 q2
  unfold polyEval at hpoly
  exact hpoly.symm

end Sphere.Work.M612.M4

namespace Sphere.Work.M612.M4

open Sphere Sphere.Tasks
open Sphere.Work.M612.M1
open Sphere.Work.M612.M2
open Sphere.Work.M612.M3

lemma continuous_tenthHarmonic : Continuous (fun z : ℝ × ℝ => tenthHarmonic z) := by
  unfold tenthHarmonic
  fun_prop

theorem generic_descent_proof : GenericDescentInterface := by
  intro f hf hrot hmir
  let g : R4 → ℝ := fun x => f (p2Equiv.symm x)
  have hg : AnalyticAt ℝ g 0 := (analyticAt_p2_comp_iff f).mp hf
  obtain ⟨c, C, R, hCpos, hRpos, hbound, hev⟩ := exists_coeff_bound_of_analyticAt hg
  -- translate invariance of f to invariance of g under the lifted linear maps
  have hg_turn : g ∘ (liftR (turnCLM (Real.pi / 5))) =ᶠ[𝓝 (0 : R4)] g := by
    have hcont : ContinuousAt (fun x : R4 => p2Equiv.symm x) (0 : R4) :=
      p2Equiv.symm.continuous.continuousAt
    filter_upwards [hcont.eventually hrot] with x hx
    change f (p2Equiv.symm (liftR (turnCLM (Real.pi / 5)) x)) = f (p2Equiv.symm x)
    have hsymm : p2Equiv.symm (liftR (turnCLM (Real.pi / 5)) x) =
        turnP2 (Real.pi / 5) (p2Equiv.symm x) := by
      apply p2Equiv.injective
      rw [p2Equiv.apply_symm_apply]
      exact (p2Equiv_turnP2 (p2Equiv.symm x)).symm
    rw [hsymm]
    simpa [Function.comp_def] using hx
  have hg_mir : g ∘ (liftR mirrorCLM) =ᶠ[𝓝 (0 : R4)] g := by
    have hcont : ContinuousAt (fun x : R4 => p2Equiv.symm x) (0 : R4) :=
      p2Equiv.symm.continuous.continuousAt
    filter_upwards [hcont.eventually hmir] with x hx
    change f (p2Equiv.symm (liftR mirrorCLM x)) = f (p2Equiv.symm x)
    have hsymm : p2Equiv.symm (liftR mirrorCLM x) = mirrorP2 (p2Equiv.symm x) := by
      apply p2Equiv.injective
      rw [p2Equiv.apply_symm_apply]
      exact (p2Equiv_mirrorP2 (p2Equiv.symm x)).symm
    rw [hsymm]
    simpa [Function.comp_def] using hx
  have hLturn0 : liftR (turnCLM (Real.pi / 5)) 0 = 0 := by
    ext i
    fin_cases i <;> simp [liftR, turnCLM_apply, phaseTurn]
  have hLmir0 : liftR mirrorCLM 0 = 0 := by
    ext i
    fin_cases i <;> simp [liftR, mirrorCLM_apply, phaseMirror]
  have hinv_turn := invariance_fourVarSeries (f := g) (c := c) hev
    (liftR (turnCLM (Real.pi / 5))) hLturn0 hg_turn
  have hinv_mir := invariance_fourVarSeries (f := g) (c := c) hev
    (liftR mirrorCLM) hLmir0 hg_mir
  have hpoly_turn : ∀ N (x : R4),
      polyEval c N (liftR (turnCLM (Real.pi / 5)) x) = polyEval c N x := by
    intro N x
    have h := fourVarSeries_homog_invariant c hCpos hRpos hbound
      (liftR (turnCLM (Real.pi / 5))) hLturn0 hinv_turn N x
    simpa [polyEval] using h
  have hpoly_mir : ∀ N (x : R4),
      polyEval c N (liftR mirrorCLM x) = polyEval c N x := by
    intro N x
    have h := fourVarSeries_homog_invariant c hCpos hRpos hbound
      (liftR mirrorCLM) hLmir0 hinv_mir N x
    simpa [polyEval] using h
  have hz_turn : ∀ β0 β1 n z1 z2,
      zPoly c β0 β1 n (turnCLM (Real.pi / 5) (z1, z2)).1
        (turnCLM (Real.pi / 5) (z1, z2)).2 = zPoly c β0 β1 n z1 z2 := by
    intro β0 β1 n z1 z2
    exact zPoly_invariant (turnCLM (Real.pi / 5)) hpoly_turn β0 β1 n z1 z2
  have hz_mir : ∀ β0 β1 n z1 z2,
      zPoly c β0 β1 n (mirrorCLM (z1, z2)).1
        (mirrorCLM (z1, z2)).2 = zPoly c β0 β1 n z1 z2 := by
    intro β0 β1 n z1 z2
    exact zPoly_invariant mirrorCLM hpoly_mir β0 β1 n z1 z2
  have hz_turn_rot : ∀ β0 β1 n z1 z2,
      zPoly c β0 β1 n (rotCLM (z1, z2)).1 (rotCLM (z1, z2)).2 =
        zPoly c β0 β1 n z1 z2 := by
    intro β0 β1 n z1 z2
    rw [← turnCLM_eq_rotCLM]
    exact hz_turn β0 β1 n z1 z2
  have hz_mir_rot : ∀ β0 β1 n z1 z2,
      zPoly c β0 β1 n (mirCLM (z1, z2)).1 (mirCLM (z1, z2)).2 =
        zPoly c β0 β1 n z1 z2 := by
    intro β0 β1 n z1 z2
    rw [← mirrorCLM_eq_mirCLM]
    exact hz_mir β0 β1 n z1 z2
  have hodd : ∀ i j n z1 z2, Odd n → zPoly c i j n z1 z2 = 0 := by
    intro i j n z1 z2 hn
    exact zPoly_odd_eq_zero_of_invariant (hz_turn_rot i j n) hn z1 z2
  have heven : ∀ i j m z1 z2,
      zPoly c i j (2 * m) z1 z2 =
        Qeven m (Cseq c i j m) (z1 ^ 2 + z2 ^ 2) (tenthHarmonic (z1, z2)) := by
    intro i j m z1 z2
    exact zPoly_even_invariance_Qeven (β0 := i) (β1 := j) (m := m)
      (fun z1 z2 => hz_turn_rot i j (2 * m) z1 z2)
      (fun z1 z2 => hz_mir_rot i j (2 * m) z1 z2) z1 z2
  -- normalize R to <= 1 and bound dcoeff
  let R0 : ℝ := min R 1
  have hR0pos : 0 < R0 := lt_min hRpos zero_lt_one
  have hR0le1 : R0 ≤ 1 := min_le_right _ _
  have hR0leR : R0 ≤ R := min_le_left _ _
  have hbound0 : ∀ α : Fin 4 → ℕ, |c α| ≤ C * R0 ^ (-(∑ i, α i : ℤ)) := by
    intro α
    have h := hbound α
    have hzle : R ^ (-(∑ i, α i : ℤ)) ≤ R0 ^ (-(∑ i, α i : ℤ)) := by
      have hsum_cast : (∑ i : Fin 4, ((α i : ℕ) : ℤ)) = ((∑ i : Fin 4, α i : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hsum_cast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      apply inv_anti₀
      · exact pow_pos hR0pos _
      · exact pow_le_pow_left₀ (le_of_lt hR0pos) hR0leR _
    exact h.trans (mul_le_mul_of_nonneg_left hzle (le_of_lt hCpos))
  obtain ⟨Cd, Rd, hCdpos, hRdpos, hdbound⟩ :=
    abs_dcoeff_le hCpos hR0pos hR0le1 hbound0
  -- define P
  let P : P2 → ℝ := fun p => fourVarSeries (dcoeff c) (p2Equiv p)
  have hPan : AnalyticAt ℝ P 0 := by
    obtain ⟨r, hrpos, hball⟩ :=
      fourVarSeries_hasFPowerSeriesOnBall (dcoeff c) hCdpos hRdpos hdbound
    have hfour : AnalyticAt ℝ (fourVarSeries (dcoeff c)) 0 := hball.analyticAt
    have hp2 : AnalyticAt ℝ (fun p : P2 => (p2Equiv p : R4)) (0 : P2) :=
      (p2Equiv : P2 →L[ℝ] R4).analyticAt 0
    have hp2zero : p2Equiv (0 : P2) = 0 := by
      ext i; fin_cases i <;> simp [p2Equiv_apply]
    have hfour0 : AnalyticAt ℝ (fourVarSeries (dcoeff c)) (p2Equiv (0 : P2)) := by
      rw [hp2zero]; exact hfour
    have hcomp := AnalyticAt.comp (g := fun x : R4 => fourVarSeries (dcoeff c) x)
      (f := fun p : P2 => (p2Equiv p : R4)) hfour0 hp2
    simpa [P, Function.comp_def] using hcomp
  refine ⟨P, hPan, ?_⟩
  apply eventually_slice_of_eventually_prod
  -- eventual equality on a neighborhood of 0 in P2
  have hev_p : ∀ᶠ p : P2 in 𝓝 0, f p = fourVarSeries c (p2Equiv p) := by
    have hcont : Tendsto (fun p : P2 => (p2Equiv p : R4)) (𝓝 (0 : P2)) (𝓝 (0 : R4)) := by
      have h0 : p2Equiv (0 : P2) = 0 := by
        ext i; fin_cases i <;> simp [p2Equiv_apply]
      have hc : ContinuousAt (fun p : P2 => (p2Equiv p : R4)) (0 : P2) :=
        p2Equiv.continuous.continuousAt
      simpa [ContinuousAt, h0] using hc
    filter_upwards [hcont.eventually hev] with p hp
    have hp' : g (p2Equiv p) = fourVarSeries c (p2Equiv p) := hp
    have hsymm : p2Equiv.symm (p2Equiv p) = p := p2Equiv.symm_apply_apply p
    simpa [g, Function.comp_def, hsymm] using hp
  have hsmall : ∀ᶠ p : P2 in 𝓝 0,
      ∀ i, |(![p.1.1, p.1.2, p.2.1 ^ 2 + p.2.2 ^ 2, tenthHarmonic p.2] : Fin 4 → ℝ) i| < Rd := by
    let vec : P2 → (Fin 4 → ℝ) := fun p =>
      ![p.1.1, p.1.2, p.2.1 ^ 2 + p.2.2 ^ 2, tenthHarmonic p.2]
    have hvec_cont : Continuous vec := by
      apply continuous_pi
      intro i
      fin_cases i
      · simpa [vec] using (by fun_prop : Continuous (fun p : P2 => p.1.1))
      · simpa [vec] using (by fun_prop : Continuous (fun p : P2 => p.1.2))
      · simpa [vec] using (by fun_prop : Continuous (fun p : P2 => p.2.1 ^ 2 + p.2.2 ^ 2))
      · have hsnd : Continuous (fun p : P2 => p.2) := continuous_snd
        simpa [vec, Function.comp_def] using continuous_tenthHarmonic.comp hsnd
    have h0vec : vec (0 : P2) = 0 := by
      ext i
      fin_cases i <;> simp [vec, tenthHarmonic]
    have hnorm : ∀ᶠ p : P2 in 𝓝 0, ‖vec p‖ < Rd := by
      have hc : Tendsto vec (𝓝 (0 : P2)) (𝓝 (vec 0)) := hvec_cont.continuousAt.tendsto
      rw [h0vec] at hc
      exact hc.norm.eventually (gt_mem_nhds (by simpa using hRdpos))
    filter_upwards [hnorm] with p hp i
    have hle : |vec p i| ≤ ‖vec p‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (vec p) i
    have hlt : |vec p i| < Rd := lt_of_le_of_lt hle hp
    simpa [vec] using hlt
  filter_upwards [hev_p, hsmall] with p hp_eq hp_small
  have hP_eval : P (p.1, pentInvariant p.2) =
      fourVarSeries (dcoeff c) ![p.1.1, p.1.2, p.2.1 ^ 2 + p.2.2 ^ 2, tenthHarmonic p.2] := by
    simp [P, p2Equiv_apply, pentInvariant]
  rw [hP_eval]
  rw [fourVarSeries_d_eq_c c hCdpos hRdpos hdbound hodd heven
    p.1.1 p.1.2 p.2.1 p.2.2 hp_small]
  have hp_eq' : fourVarSeries c ![p.1.1, p.1.2, p.2.1, p.2.2] = f p := by
    simpa [p2Equiv_apply] using hp_eq.symm
  simpa using hp_eq' 

end Sphere.Work.M612.M4
