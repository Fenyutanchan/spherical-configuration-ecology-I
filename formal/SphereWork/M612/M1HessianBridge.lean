import SphereWork.M612.M2Setup
import SphereWork.M612.M2Analytic
import SphereWork.M612.M2Hessian
import SphereWork.M612.M1StrictMin
import SphereWork.M612.M1Coercivity
import SphereWork.M612.M1ReducedComparison

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Metric

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks
open Sphere.Work.M612
open Sphere.Work.M612.M2

/-- Analyticity of `F 0` at every inner value, from joint analyticity of `F`. -/
lemma analyticAt_F_zero
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    {t : ℝ} (ht : t ∈ InnerValues bipyramid) :
    AnalyticAt ℝ (fun s : ℝ => F 0 s) t := by
  let j : ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ContinuousLinearMap.prod
      (0 : ℝ →L[ℝ] (ℝ × ℝ))
      (ContinuousLinearMap.id ℝ ℝ)
  have hj : j t = ((0 : ℝ × ℝ), t) := by simp [j]
  have hcomp := (hF t ht).comp (f := j) (j.analyticAt t)
  -- hcomp : AnalyticAt ℝ (fun s => (fun p => F p.1 p.2) (j s)) t
  have hfun : (fun s : ℝ => ((fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (j s))) =
      (fun s : ℝ => F 0 s) := by
    funext s
    simp [j]
  rw [← hfun]
  exact hcomp


/-- The Hessian in the stable coordinates of `Phi` at the origin is four times
the classical second variation of the energy. -/
theorem iteratedFDeriv_two_Phi_zero
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (v : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 (fun x : Fin d → ℝ => Phi F 0 0 x) 0 (fun _ : Fin 2 => v)
      = 4 * secondVar (F 0) bipyramid (U v) := by
  let Φ : (Fin d → ℝ) → ℝ := fun x => Phi F 0 0 x
  let j : (Fin d → ℝ) →L[ℝ] (P2 × (Fin d → ℝ)) :=
    ContinuousLinearMap.inr ℝ P2 (Fin d → ℝ)
  have hj : ∀ x : Fin d → ℝ, j x = ((0 : P2), x) := by intro x; rfl
  have hPhiA : AnalyticAt ℝ
      (fun r : P2 × (Fin d → ℝ) => Phi F (qOf r) (zOf r) (xOf r)) 0 :=
    Phi_analytic hF
  have hcompA := hPhiA.comp (f := j) (j.analyticAt 0)
  have hΦanalytic : AnalyticAt ℝ Φ 0 := by
    have hfun : (fun x : Fin d → ℝ =>
        (fun r : P2 × (Fin d → ℝ) => Phi F (qOf r) (zOf r) (xOf r)) (j x)) = Φ := by
      funext x
      simp [Φ, j, Phi, chart, qOf, zOf, xOf]
    rw [← hfun]
    exact hcompA
  have hΦC2 : ContDiffAt ℝ 2 Φ 0 := hΦanalytic.contDiffAt
  have hline := iteratedDeriv_two_line (Φ := Φ) (x := (0 : Fin d → ℝ)) (h := v) (t := 0)
    (by simpa using hΦC2)
  -- hline : iteratedDeriv 2 (fun s => Φ (0 + s • v)) 0 = iteratedFDeriv 2 Φ 0 (fun _ => v)
  have hEq : (fun s : ℝ => Φ (0 + s • v)) =
      (fun s : ℝ => Energy (dot (F 0)) (pentChart 0 (s • U v))) := by
    funext s
    simp [Φ, Phi, chart, map_smul]
  have hfC2 : ∀ i j : Fin 7, i < j →
      ContDiffAt ℝ 2 (F 0) ⟪bipyramid i, bipyramid j⟫ := by
    intro i j hij
    have ht : ⟪bipyramid i, bipyramid j⟫ ∈ InnerValues bipyramid := ⟨i, j, hij, rfl⟩
    exact (analyticAt_F_zero hF ht).contDiffAt
  have hchart := iteratedDeriv_two_chart_energy (F 0) (U v) hfC2
  have hmain := hline
  rw [hEq] at hmain
  -- hmain : iteratedDeriv 2 (fun s => Energy ... (pentChart 0 (s • U v))) 0 = iteratedFDeriv 2 Φ 0 ...
  rw [hchart] at hmain
  simpa [Φ] using hmain.symm


lemma norm_le_coordEquiv_U (v : Fin d → ℝ) :
    ‖v‖ ≤ ‖coordEquiv.toContinuousLinearMap‖ * ‖U v‖ := by
  let w : H := ⟨U v, U_mem_stable v⟩
  have hw : (w : Points 7) = U v := rfl
  have hcoord : coordEquiv w = v := by
    have hu := U_coordEquiv w
    rw [hw] at hu
    exact U_injective hu
  have h := norm_U_coordEquiv_le w
  rw [hcoord, hw] at h
  exact h

/-- Uniform positivity of the Hessian at the origin in stable coordinates. -/
theorem stable_hessian_Phi_bound
    {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w : Points 7, inStableBlock w → w ≠ 0 →
      0 < secondVar (F 0) bipyramid w) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin d → ℝ,
      c * ‖v‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun x : Fin d → ℝ => Phi F 0 0 x) 0 (fun _ : Fin 2 => v) := by
  obtain ⟨c0, hc0, hbound⟩ := stable_secondVar_lower_bound (f := F 0) hpos
  let L : H →L[ℝ] (Fin d → ℝ) := coordEquiv.toContinuousLinearMap
  let C : ℝ := ‖L‖ + 1
  have hCpos : 0 < C := by positivity
  have hC1 : 1 ≤ C := by
    have hL : 0 ≤ ‖L‖ := norm_nonneg L
    dsimp [C]; linarith
  refine ⟨4 * c0 / C ^ 2, by positivity, ?_⟩
  intro v
  rw [iteratedFDeriv_two_Phi_zero hF v]
  have hb := hbound (U v) (U_mem_stable v)
  have hnorm : ‖v‖ ≤ C * ‖U v‖ := by
    have h := norm_le_coordEquiv_U v
    have hle : ‖L‖ ≤ C := by dsimp [C]; linarith
    calc ‖v‖ ≤ ‖L‖ * ‖U v‖ := h
      _ ≤ C * ‖U v‖ := by gcongr
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖U v‖ ^ 2 := by
    have h := mul_le_mul hnorm hnorm (norm_nonneg v) (by positivity)
    have h2 : (C * ‖U v‖) * (C * ‖U v‖) = C ^ 2 * ‖U v‖ ^ 2 := by ring
    simpa [sq] using h.trans_eq h2
  calc 4 * c0 / C ^ 2 * ‖v‖ ^ 2
      ≤ 4 * c0 / C ^ 2 * (C ^ 2 * ‖U v‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (c0 * ‖U v‖ ^ 2) := by
        field_simp [ne_of_gt hCpos]
    _ ≤ 4 * secondVar (F 0) bipyramid (U v) := by
        exact mul_le_mul_of_nonneg_left hb (by norm_num)

end Sphere.Work.M612.M1
