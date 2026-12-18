import SphereWork.M612.M2Setup
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Linear

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

/-- Coordinate projection from `E = EuclideanSpace ℝ (Fin 3)`. -/
def eProj (j : Fin 3) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

/-- Coordinate projection from `Points 7`. -/
def pProj (i : Fin 7) : Points 7 →L[ℝ] E :=
  ContinuousLinearMap.proj i

@[simp] lemma eProj_apply (j : Fin 3) (v : E) : eProj j v = v j := rfl
@[simp] lemma pProj_apply (i : Fin 7) (X : Points 7) : pProj i X = X i := rfl

/-! ### Linearity of `criticalMode` -/

lemma criticalMode_add (z w : ℝ × ℝ) :
    criticalMode (z + w) = criticalMode z + criticalMode w := by
  funext i
  by_cases hi : i.val < 2
  · apply PiLp.ext; intro j; fin_cases j <;> simp [criticalMode, hi, xyz]
  · apply PiLp.ext; intro j; fin_cases j <;> simp [criticalMode, hi, xyz] <;> ring

lemma criticalMode_smul (c : ℝ) (z : ℝ × ℝ) :
    criticalMode (c • z) = c • criticalMode z := by
  funext i
  by_cases hi : i.val < 2
  · apply PiLp.ext; intro j; fin_cases j <;> simp [criticalMode, hi, xyz]
  · apply PiLp.ext; intro j; fin_cases j <;> simp [criticalMode, hi, xyz] <;> ring

def criticalCLM : (ℝ × ℝ) →L[ℝ] Points 7 :=
  LinearMap.toContinuousLinearMap
    { toFun := criticalMode
      map_add' := criticalMode_add
      map_smul' := criticalMode_smul }

@[simp] lemma criticalCLM_apply (z : ℝ × ℝ) : criticalCLM z = criticalMode z := rfl

lemma criticalMode_zero : criticalMode (0 : ℝ × ℝ) = 0 := by
  simpa using criticalMode_smul 0 0

/-! ### Analyticity helpers -/

lemma analyticAt_euclidean_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {x : X} :
    AnalyticAt ℝ f x ↔ ∀ j : Fin 3, AnalyticAt ℝ (fun y => f y j) x := by
  constructor
  · intro hf j
    exact AnalyticAt.comp (g := eProj j) (f := f)
      ((eProj j).analyticAt (f x)) hf
  · intro h
    have h' : AnalyticAt ℝ (fun y : X => (fun j : Fin 3 => f y j)) x :=
      (analyticAt_pi_iff (f := fun (j : Fin 3) (y : X) => f y j)).mpr h
    have h2 : AnalyticAt ℝ (fun y : X => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun j : Fin 3 => f y j)) x :=
      AnalyticAt.comp (g := fun q : Fin 3 → ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm q)
        (f := fun y : X => fun j : Fin 3 => f y j)
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.analyticAt _) h'
    refine h2.congr ?_
    filter_upwards with y
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply (f y)

lemma analyticAt_pi_iff' {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {Fm : ι → Type*} [∀ i, NormedAddCommGroup (Fm i)]
    [∀ i, NormedSpace ℝ (Fm i)] {g : X → (i : ι) → Fm i} {x : X} :
    AnalyticAt ℝ g x ↔ ∀ i, AnalyticAt ℝ (fun y => g y i) x := by
  simpa using (analyticAt_pi_iff (f := fun (i : ι) (y : X) => g y i) (e := x))

lemma analyticAt_normSq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → E} {x : X} (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => ‖g y‖ ^ 2) x := by
  have hp : AnalyticAt ℝ (fun y : X => (g y, g y)) x := hg.prod hg
  have hbil := (innerSL ℝ).analyticAt_bilinear (g x, g x)
  have h := AnalyticAt.comp (g := fun p : E × E => (innerSL ℝ) p.1 p.2)
    (f := fun y : X => (g y, g y)) hbil hp
  simpa [Function.comp_def, real_inner_self_eq_norm_sq] using h

/-! ### The parameter projections -/

def qOf (r : P2 × (Fin d → ℝ)) : ℝ × ℝ := r.1.1
def zOf (r : P2 × (Fin d → ℝ)) : ℝ × ℝ := r.1.2
def xOf (r : P2 × (Fin d → ℝ)) : Fin d → ℝ := r.2

lemma qOf_analytic (r0 : P2 × (Fin d → ℝ)) : AnalyticAt ℝ qOf r0 := by
  have h := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).analyticAt r0.1 |>.comp
    ((ContinuousLinearMap.fst ℝ P2 (Fin d → ℝ)).analyticAt r0)
  exact h

lemma zOf_analytic (r0 : P2 × (Fin d → ℝ)) : AnalyticAt ℝ zOf r0 := by
  have h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).analyticAt r0.1 |>.comp
    ((ContinuousLinearMap.fst ℝ P2 (Fin d → ℝ)).analyticAt r0)
  exact h

lemma xOf_analytic (r0 : P2 × (Fin d → ℝ)) : AnalyticAt ℝ xOf r0 := by
  have h := (ContinuousLinearMap.snd ℝ P2 (Fin d → ℝ)).analyticAt r0
  exact h

lemma linArg_analytic (r0 : P2 × (Fin d → ℝ)) :
    AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) => criticalMode (zOf r) + U (xOf r)) r0 := by
  have hz : AnalyticAt ℝ (fun r => criticalMode (zOf r)) r0 := by
    have h := AnalyticAt.comp (g := criticalMode) (f := zOf)
      (criticalCLM.analyticAt (zOf r0)) (zOf_analytic r0)
    simpa [criticalCLM_apply, Function.comp_def] using h
  have hx : AnalyticAt ℝ (fun r => U (xOf r)) r0 := by
    exact AnalyticAt.comp (g := U) (f := xOf) (U.analyticAt (xOf r0)) (xOf_analytic r0)
  exact hz.add hx

/-- The chart, as a function of `(q,z,x)`. -/
def chartParam (r : P2 × (Fin d → ℝ)) : Points 7 :=
  pentChart (zOf r) (U (xOf r))

lemma chartParam_analytic (r0 : P2 × (Fin d → ℝ)) :
    AnalyticAt ℝ chartParam r0 := by
  have hpi : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) => fun i : Fin 7 => chartParam r i) r0 := by
    refine (analyticAt_pi_iff' (g := fun (r : P2 × (Fin d → ℝ)) => fun i : Fin 7 => chartParam r i)).mpr ?_
    intro i
    have hu : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
        criticalMode (zOf r) i + U (xOf r) i) r0 := by
      have hlin := linArg_analytic r0
      exact AnalyticAt.comp (g := pProj i) (f := fun r => criticalMode (zOf r) + U (xOf r))
        ((pProj i).analyticAt _) hlin
    have hnorm := analyticAt_normSq hu
    have hden : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
        1 + ‖criticalMode (zOf r) i + U (xOf r) i‖ ^ 2) r0 :=
      analyticAt_const.add hnorm
    have hne : (1 + ‖criticalMode (zOf r0) i + U (xOf r0) i‖ ^ 2) ≠ 0 := by
      have := norm_nonneg (criticalMode (zOf r0) i + U (xOf r0) i)
      nlinarith
    have hinv := hden.inv hne
    have hnum : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
        (1 - ‖criticalMode (zOf r) i + U (xOf r) i‖ ^ 2) • bipyramid i +
          (2 : ℝ) • (criticalMode (zOf r) i + U (xOf r) i)) r0 := by
      refine ((analyticAt_const.sub hnorm).smul (analyticAt_const (v := bipyramid i))).add ?_
      exact (analyticAt_const (v := (2 : ℝ))).smul hu
    have hres := hinv.smul hnum
    exact hres.congr (Filter.Eventually.of_forall fun r => rfl)
  exact hpi

/-! ### Analyticity of the energy -/

lemma chart_component_analytic (r0 : P2 × (Fin d → ℝ)) (i : Fin 7) :
    AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) => chartParam r i) r0 :=
  (analyticAt_pi_iff' (g := chartParam) (x := r0)).mp (chartParam_analytic r0) i

lemma chart_inner_analytic (r0 : P2 × (Fin d → ℝ)) (i j : Fin 7) :
    AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
      ⟪chartParam r i, chartParam r j⟫) r0 := by
  have hi := chart_component_analytic r0 i
  have hj := chart_component_analytic r0 j
  have hp : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
      (chartParam r i, chartParam r j)) r0 := hi.prod hj
  have hbil := (innerSL ℝ).analyticAt_bilinear (chartParam r0 i, chartParam r0 j)
  have h := AnalyticAt.comp (g := fun p : E × E => (innerSL ℝ) p.1 p.2)
    (f := fun r : P2 × (Fin d → ℝ) => (chartParam r i, chartParam r j)) hbil hp
  simpa [Function.comp_def] using h

lemma chartParam_zero_zero : chartParam (0 : P2 × (Fin d → ℝ)) = bipyramid := by
  funext i
  have hc : criticalMode (zOf (0 : P2 × (Fin d → ℝ))) = 0 := by
    simp [zOf, criticalMode_zero]
  have hx : U (xOf (0 : P2 × (Fin d → ℝ))) = 0 := by
    simp [xOf, U]
  simp [chartParam, pentChart, hc, hx]

lemma Phi_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) => Phi F (qOf r) (zOf r) (xOf r)) 0 := by
  unfold Phi
  have hsum : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        F (qOf r) ⟪chartParam r i, chartParam r j⟫) 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    let t0 : ℝ := ⟪bipyramid i, bipyramid j⟫
    have ht0 : t0 ∈ InnerValues bipyramid := ⟨i, j, hij, rfl⟩
    have hq := qOf_analytic (0 : P2 × (Fin d → ℝ))
    have hinner := chart_inner_analytic (0 : P2 × (Fin d → ℝ)) i j
    have hpair : AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) =>
        (qOf r, ⟪chartParam r i, chartParam r j⟫)) 0 := hq.prod hinner
    have hval : (fun r : P2 × (Fin d → ℝ) =>
        (qOf r, ⟪chartParam r i, chartParam r j⟫)) 0 = ((0 : ℝ × ℝ), t0) := by
      simp [qOf, t0, chartParam_zero_zero]
    have hcomp := AnalyticAt.comp_of_eq
      (g := fun p : (ℝ × ℝ) × ℝ => F p.1 p.2)
      (f := fun r : P2 × (Fin d → ℝ) =>
        (qOf r, ⟪chartParam r i, chartParam r j⟫))
      (hF t0 ht0) hpair hval
    simpa [Function.comp_def] using hcomp
  refine hsum.congr ?_
  filter_upwards with r
  simp only [Energy, dot, chart, chartParam, qOf, zOf, xOf]

end Sphere.Work.M612.M2
