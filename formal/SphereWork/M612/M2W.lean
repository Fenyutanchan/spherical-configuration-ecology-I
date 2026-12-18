import SphereWork.M612.M2Analytic
import SphereWork.M612.M2Inverse
import SphereWork.M612.M2Hessian
import SphereWork.M612.M1Coercivity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

/-! ## The analytic gradient map on the stable block -/

/-- The stable coordinate space. -/
abbrev V := Fin d → ℝ
/-- Its continuous dual. -/
abbrev Dual := V →L[ℝ] ℝ

/-- Joint energy in the parameter, critical and stable coordinates. -/
def Φc (F : (ℝ × ℝ) → ℝ → ℝ) (r : P2 × V) : ℝ := Phi F r.1.1 r.1.2 r.2

lemma Φc_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    AnalyticAt ℝ (Φc F) 0 := by
  have h := Phi_analytic (F := F) hF
  change AnalyticAt ℝ (fun r : P2 × (Fin d → ℝ) => Phi F r.1.1 r.1.2 r.2) 0
  exact h

/-- The gradient of the energy in the stable coordinates. -/
def grad (F : (ℝ × ℝ) → ℝ → ℝ) (r : P2 × V) : Dual :=
  (fderiv ℝ (Φc F) r).comp (ContinuousLinearMap.inr ℝ P2 V)

/-- Linear map precomposing with the inclusion `V → P2 × V`. -/
def precompInr : ((P2 × V) →L[ℝ] ℝ) →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ V (P2 × V) ℝ).flip (ContinuousLinearMap.inr ℝ P2 V)

lemma grad_apply (F : (ℝ × ℝ) → ℝ → ℝ) (r : P2 × V) (v : V) :
    grad F r v = fderiv ℝ (Φc F) r (ContinuousLinearMap.inr ℝ P2 V v) := rfl

lemma grad_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    AnalyticAt ℝ (grad F) 0 := by
  have hfd : AnalyticAt ℝ (fderiv ℝ (Φc F)) 0 := (Φc_analytic hF).fderiv
  have hT : AnalyticAt ℝ precompInr (fderiv ℝ (Φc F) 0) := precompInr.analyticAt _
  have h := AnalyticAt.comp (g := precompInr) (f := fderiv ℝ (Φc F)) hT hfd
  change AnalyticAt ℝ (fun r : P2 × V =>
    (fderiv ℝ (Φc F) r).comp (ContinuousLinearMap.inr ℝ P2 V)) 0
  simpa [precompInr, ContinuousLinearMap.compL_apply, Function.comp_def] using h

/-- The map `(p,x) ↦ (p, grad F (p,x))`. -/
def Psi (F : (ℝ × ℝ) → ℝ → ℝ) : P2 × V → P2 × Dual :=
  fun r => (r.1, grad F r)

lemma Psi_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    AnalyticAt ℝ (Psi F) 0 := by
  have hfst : AnalyticAt ℝ (fun r : P2 × V => r.1) 0 := analyticAt_fst
  have hg : AnalyticAt ℝ (grad F) 0 := grad_analytic hF
  change AnalyticAt ℝ (fun r : P2 × V => (r.1, grad F r)) 0
  exact hfst.prod hg

/-! ### Slice and line derivative lemmas -/

lemma fderiv_apply_eq_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ g x v = deriv (fun t : ℝ => g (x + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg.hasFDerivAt hline (by simp)
  simpa [Function.comp_def] using hcomp.deriv.symm

lemma iteratedDeriv_two_line_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → ℝ} {v : E} (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv 2 (fun t : ℝ => g (t • v)) 0 =
      iteratedFDeriv ℝ 2 g 0 (fun _ : Fin 2 => v) := by
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • v) 0 := by fun_prop
  have hg0 : AnalyticAt ℝ g (((0 : ℝ) • v)) := by simpa using hg
  have hgC : ContDiffAt ℝ 2 g (((0 : ℝ) • v)) := hg0.contDiffAt
  have h := iteratedDeriv_vcomp_two (g := g) (f := fun t : ℝ => t • v) (x := 0)
    hgC hline
  have hderiv : deriv (fun t : ℝ => t • v) 0 = v := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa using h1.deriv
  have hsecond : iteratedDeriv 2 (fun t : ℝ => t • v) 0 = 0 := by
    have h2 : iteratedDeriv 2 (fun t : ℝ => t • v) =
        deriv (deriv (fun t : ℝ => t • v)) := by simp [iteratedDeriv_succ]
    rw [h2]
    have hd : deriv (fun t : ℝ => t • v) = fun _ => v := by
      funext t
      have h1 := ((hasDerivAt_id t).smul_const v)
      simpa using h1.deriv
    rw [hd]
    simp
  rw [hderiv, hsecond] at h
  simpa [Function.comp_def] using h

lemma analyticAt_F_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    {t : ℝ} (ht : t ∈ InnerValues bipyramid) :
    AnalyticAt ℝ (F 0) t := by
  have hlin : AnalyticAt ℝ (fun s : ℝ => ((0 : ℝ × ℝ), s)) t := by
    have h1 : AnalyticAt ℝ (fun _ : ℝ => (0 : ℝ × ℝ)) t := analyticAt_const
    have h2 : AnalyticAt ℝ (fun s : ℝ => s) t := analyticAt_id
    simpa using h1.prod h2
  have hcomp := AnalyticAt.comp (g := fun p : (ℝ × ℝ) × ℝ => F p.1 p.2)
    (f := fun s : ℝ => ((0 : ℝ × ℝ), s)) (hF t ht) hlin
  simpa [Function.comp_def] using hcomp

lemma contDiffAt_F_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    {t : ℝ} (ht : t ∈ InnerValues bipyramid) :
    ContDiffAt ℝ 2 (F 0) t :=
  (analyticAt_F_zero hF ht).contDiffAt

lemma iteratedFDeriv_two_Phi_eq {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (x : V) :
    iteratedFDeriv ℝ 2 (Φc F) 0 (fun _ : Fin 2 => ((0 : P2), x)) =
      4 * secondVar (F 0) bipyramid (U x) := by
  have hΦa : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  have h := iteratedDeriv_two_line_eq_iteratedFDeriv (g := Φc F)
    (v := ((0 : P2), x)) hΦa
  rw [← h]
  have hline : (fun t : ℝ => Φc F (t • ((0 : P2), x))) =
      fun t : ℝ => Energy (dot (F 0)) (pentChart 0 (t • U x)) := by
    funext t
    simp [Φc, Phi, chart, U.map_smul]
  rw [hline]
  apply iteratedDeriv_two_chart_energy
  intro i j hij
  exact contDiffAt_F_zero hF ⟨i, j, hij, rfl⟩

lemma fderiv_grad_apply_eq {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (x v : V) :
    fderiv ℝ (grad F) 0 (ContinuousLinearMap.inr ℝ P2 V x) v =
      iteratedFDeriv ℝ 2 (Φc F) 0
        (fun k : Fin 2 => if k = 0 then ContinuousLinearMap.inr ℝ P2 V x
          else ContinuousLinearMap.inr ℝ P2 V v) := by
  have hΦa : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  have hgrad_diff : DifferentiableAt ℝ (grad F) 0 := (grad_analytic hF).differentiableAt
  have hc_diff : DifferentiableAt ℝ (fderiv ℝ (Φc F)) 0 := hΦa.fderiv.differentiableAt
  -- first: derivative of the evaluation of grad at a constant vector
  have h1 := fderiv_clm_apply (c := grad F) (u := fun _ : P2 × V => v)
    hgrad_diff (differentiableAt_const (c := v))
  have h1' : fderiv ℝ (fun y : P2 × V => grad F y v) 0 =
      (fderiv ℝ (grad F) 0).flip v := by
    simpa using h1
  have e1 : fderiv ℝ (fun y : P2 × V => grad F y v) 0
        (ContinuousLinearMap.inr ℝ P2 V x) =
      fderiv ℝ (grad F) 0 (ContinuousLinearMap.inr ℝ P2 V x) v := by
    rw [h1']
    simp [ContinuousLinearMap.flip_apply]
  -- second: grad F y v = fderiv (Φc F) y (inr v)
  have e2 : (fun y : P2 × V => grad F y v) =
      fun y : P2 × V => fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v) := by
    funext y
    rfl
  have h2 := fderiv_clm_apply (c := fderiv ℝ (Φc F))
    (u := fun _ : P2 × V => ContinuousLinearMap.inr ℝ P2 V v)
    hc_diff (differentiableAt_const (c := ContinuousLinearMap.inr ℝ P2 V v))
  have h2' : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) 0 =
      (fderiv ℝ (fderiv ℝ (Φc F)) 0).flip (ContinuousLinearMap.inr ℝ P2 V v) := by
    simpa using h2
  have e3 : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) 0
        (ContinuousLinearMap.inr ℝ P2 V x) =
      fderiv ℝ (fderiv ℝ (Φc F)) 0 (ContinuousLinearMap.inr ℝ P2 V x)
        (ContinuousLinearMap.inr ℝ P2 V v) := by
    rw [h2']
    simp [ContinuousLinearMap.flip_apply]
  rw [← e1, e2, e3, iteratedFDeriv_two_apply]
  simp

lemma fderiv_Phi_zero_zero_apply {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (v : V) :
    fderiv ℝ (Φc F) 0 (ContinuousLinearMap.inr ℝ P2 V v) = 0 := by
  have hΦa : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  have hd := fderiv_apply_eq_deriv_line (g := Φc F) (x := (0 : P2 × V))
    (v := ContinuousLinearMap.inr ℝ P2 V v) hΦa.differentiableAt
  rw [hd]
  have hline : (fun t : ℝ => Φc F (0 + t • ContinuousLinearMap.inr ℝ P2 V v)) =
      fun t : ℝ => Energy (dot (F 0)) (pentChart 0 (t • U v)) := by
    funext t
    simp [Φc, Phi, chart, U.map_smul, ContinuousLinearMap.inr_apply]
  rw [hline]
  rw [deriv_chart_energy_zero (F 0) (U v)]
  · have ht : Tangent bipyramid (U v) := (U_mem_stable v).1.1
    rw [stationary_all (F 0) (U v) ht]
    ring
  · intro i j hij
    exact (analyticAt_F_zero hF ⟨i, j, hij, rfl⟩).differentiableAt

lemma grad_zero_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    grad F 0 = 0 := by
  ext v
  rw [grad_apply]
  exact fderiv_Phi_zero_zero_apply hF v

lemma Psi_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    Psi F 0 = 0 := by
  simp [Psi, grad_zero_zero hF]

/-- The derivative of `grad` in the parameter directions. -/
def Acoef (F : (ℝ × ℝ) → ℝ → ℝ) : P2 →L[ℝ] Dual :=
  (fderiv ℝ (grad F) 0).comp (ContinuousLinearMap.inl ℝ P2 V)

/-- The derivative of `grad` in the stable directions. -/
def Lcoef (F : (ℝ × ℝ) → ℝ → ℝ) : V →L[ℝ] Dual :=
  (fderiv ℝ (grad F) 0).comp (ContinuousLinearMap.inr ℝ P2 V)

lemma Lcoef_apply (F : (ℝ × ℝ) → ℝ → ℝ) (x : V) :
    Lcoef F x = fderiv ℝ (grad F) 0 (ContinuousLinearMap.inr ℝ P2 V x) := rfl

lemma Lcoef_injective {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    Function.Injective (Lcoef F) := by
  have hker : ∀ x : V, Lcoef F x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hLxx : (Lcoef F x) x = 0 := by rw [hx]; rfl
    have hval := fderiv_grad_apply_eq hF x x
    rw [Lcoef_apply, hval] at hLxx
    have hfun : (fun k : Fin 2 => if k = 0 then
          ContinuousLinearMap.inr ℝ P2 V x else ContinuousLinearMap.inr ℝ P2 V x) =
        (fun _ : Fin 2 => ((0 : P2), x)) := by
      funext k
      split_ifs <;> rfl
    rw [hfun, iteratedFDeriv_two_Phi_eq hF x] at hLxx
    have hUx : U x ≠ 0 := by
      intro h0
      apply hne
      apply U_injective
      rw [h0, map_zero]
    have hposx : 0 < secondVar (F 0) bipyramid (U x) := hpos (U x) (U_mem_stable x) hUx
    linarith
  intro x y hxy
  have hsub : Lcoef F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have := hker (x - y) hsub
  exact sub_eq_zero.mp this

lemma finrank_V_dual : Module.finrank ℝ V = Module.finrank ℝ Dual := by
  classical
  have h1 : Module.finrank ℝ Dual = Module.finrank ℝ (Module.Dual ℝ V) := by
    exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).symm.finrank_eq
  rw [h1, Subspace.dual_finrank_eq]

lemma fderiv_Psi_apply {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (p : P2) (x : V) :
    fderiv ℝ (Psi F) 0 (p, x) = (p, fderiv ℝ (grad F) 0 (p, x)) := by
  have hfst : DifferentiableAt ℝ (fun r : P2 × V => r.1) 0 := differentiableAt_fst
  have hg : DifferentiableAt ℝ (grad F) 0 := (grad_analytic hF).differentiableAt
  have h := hfst.fderiv_prodMk hg
  change fderiv ℝ (fun r : P2 × V => (r.1, grad F r)) 0 (p, x) = _
  rw [h]
  simp [fderiv_fst]

lemma fderiv_Psi_injective {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    Function.Injective (fderiv ℝ (Psi F) 0) := by
  have hlin : ∀ r : P2 × V, fderiv ℝ (Psi F) 0 r = 0 → r = 0 := by
    intro r hr
    obtain ⟨p, x⟩ := r
    rw [fderiv_Psi_apply hF p x] at hr
    have hp : p = 0 := by
      have := congrArg Prod.fst hr
      simpa using this
    have hgx : fderiv ℝ (grad F) 0 (0, x) = 0 := by
      have := congrArg Prod.snd hr
      simpa [hp] using this
    have hLx : Lcoef F x = 0 := by
      rw [Lcoef_apply]
      simpa [ContinuousLinearMap.inr_apply] using hgx
    have hx : x = 0 := Lcoef_injective hF hpos (by rw [hLx, map_zero])
    simp [hp, hx]
  have hsub : fderiv ℝ (Psi F) 0 (0 - 0) = 0 := by simp
  -- use linearity on a general difference
  intro r1 r2 h
  have hdiff : fderiv ℝ (Psi F) 0 (r1 - r2) = 0 := by
    rw [map_sub, h, sub_self]
  have := hlin (r1 - r2) hdiff
  exact sub_eq_zero.mp this

/-- The derivative of `Psi` at the origin as a continuous linear equivalence. -/
def PsiEquiv {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    (P2 × V) ≃L[ℝ] (P2 × Dual) := by
  let D : (P2 × V) →L[ℝ] (P2 × Dual) := fderiv ℝ (Psi F) 0
  have hinj : Function.Injective D := fderiv_Psi_injective hF hpos
  have hdim : Module.finrank ℝ (P2 × V) = Module.finrank ℝ (P2 × Dual) := by
    calc Module.finrank ℝ (P2 × V)
        = Module.finrank ℝ P2 + Module.finrank ℝ V := Module.finrank_prod
      _ = Module.finrank ℝ P2 + Module.finrank ℝ Dual := by rw [finrank_V_dual]
      _ = Module.finrank ℝ (P2 × Dual) := (Module.finrank_prod).symm
  let e : (P2 × V) ≃ₗ[ℝ] (P2 × Dual) :=
    LinearMap.linearEquivOfInjective D.toLinearMap hinj hdim
  exact e.toContinuousLinearEquiv

lemma PsiEquiv_coe {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    (PsiEquiv hF hpos : (P2 × V) →L[ℝ] (P2 × Dual)) = fderiv ℝ (Psi F) 0 := by
  rfl

lemma exists_localSolution {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∃ g : P2 × Dual → P2 × V,
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ r in 𝓝 0, g (Psi F r) = r) ∧
      (∀ᶠ y in 𝓝 0, Psi F (g y) = y) := by
  obtain ⟨g, hgan, hgfa, hleft, hright⟩ :=
    analyticAt_localInverse (f := Psi F) (a := 0) (f' := PsiEquiv hF hpos)
      (Psi_analytic hF) (by rw [PsiEquiv_coe])
  have hpsi0 : Psi F 0 = 0 := Psi_zero hF
  rw [hpsi0] at hgan hgfa hright
  refine ⟨g, hgan, hgfa, hleft, hright⟩

section FixedF
variable {F : (ℝ × ℝ) → ℝ → ℝ}
  (hF : ∀ t ∈ InnerValues bipyramid,
    AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
  (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)

/-- A chosen local inverse of `Psi F` at the origin. -/
def localInv : P2 × Dual → P2 × V :=
  Classical.choose (exists_localSolution hF hpos)

lemma localInv_analytic : AnalyticAt ℝ (localInv hF hpos) 0 :=
  (Classical.choose_spec (exists_localSolution hF hpos)).1

lemma localInv_zero : localInv hF hpos 0 = 0 :=
  (Classical.choose_spec (exists_localSolution hF hpos)).2.1

lemma localInv_left : ∀ᶠ r in 𝓝 0, localInv hF hpos (Psi F r) = r :=
  (Classical.choose_spec (exists_localSolution hF hpos)).2.2.1

lemma localInv_right : ∀ᶠ y in 𝓝 0, Psi F (localInv hF hpos y) = y :=
  (Classical.choose_spec (exists_localSolution hF hpos)).2.2.2

/-- The analytic stable solution `x(q,z)`. -/
def xSol : P2 → V := fun p => (localInv hF hpos (p, (0 : Dual))).2

lemma xSol_analytic : AnalyticAt ℝ (xSol hF hpos) 0 := by
  have hg := localInv_analytic hF hpos
  have hlin : AnalyticAt ℝ (fun p : P2 => (p, (0 : Dual))) 0 := by
    have h1 : AnalyticAt ℝ (fun p : P2 => p) 0 := analyticAt_id
    have h2 : AnalyticAt ℝ (fun _ : P2 => (0 : Dual)) 0 := analyticAt_const
    simpa using h1.prod h2
  have hcomp : AnalyticAt ℝ (fun p : P2 => localInv hF hpos (p, (0 : Dual))) 0 := by
    have := AnalyticAt.comp (g := localInv hF hpos) (f := fun p : P2 => (p, (0 : Dual))) hg hlin
    simpa [Function.comp_def] using this
  have hzero : localInv hF hpos ((0 : P2), (0 : Dual)) = 0 := by
    change localInv hF hpos (0 : P2 × Dual) = 0
    exact localInv_zero hF hpos
  have hsnd : AnalyticAt ℝ (fun y : P2 × V => y.2)
      (localInv hF hpos ((0 : P2), (0 : Dual))) := by
    rw [hzero]
    exact (ContinuousLinearMap.snd ℝ P2 V).analyticAt 0
  have := AnalyticAt.comp (g := fun y : P2 × V => y.2)
    (f := fun p : P2 => localInv hF hpos (p, (0 : Dual))) hsnd hcomp
  change AnalyticAt ℝ (fun p : P2 => (localInv hF hpos (p, (0 : Dual))).2) 0
  simpa [Function.comp_def] using this

lemma xSol_zero : xSol hF hpos 0 = 0 := by
  unfold xSol
  have h0 : ((0 : P2), (0 : Dual)) = (0 : P2 × Dual) := rfl
  rw [h0, localInv_zero]
  rfl

lemma xSol_critical : ∀ᶠ p in 𝓝 0, grad F (p, xSol hF hpos p) = 0 := by
  have hcont : ContinuousAt (fun p : P2 => (p, (0 : Dual))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hright := localInv_right hF hpos
  have hev : ∀ᶠ p in 𝓝 0, Psi F (localInv hF hpos (p, (0 : Dual))) = (p, (0 : Dual)) :=
    hcont.eventually hright
  filter_upwards [hev] with p hp
  have hfst := congrArg Prod.fst hp
  have hsnd := congrArg Prod.snd hp
  have hloc : localInv hF hpos (p, (0 : Dual)) = (p, xSol hF hpos p) := by
    apply Prod.ext
    · exact hfst
    · rfl
  rw [hloc] at hsnd
  exact hsnd

lemma xSol_unique : ∀ᶠ r : P2 × V in 𝓝 0,
    grad F r = 0 → r.2 = xSol hF hpos r.1 := by
  have hleft := localInv_left hF hpos
  filter_upwards [hleft] with r hr hgrad
  have hpsi : Psi F r = (r.1, (0 : Dual)) := by
    simp [Psi, hgrad]
  rw [hpsi] at hr
  have hs := congrArg Prod.snd hr
  exact hs.symm

end FixedF

/-- `InnerValues bipyramid` is a finite set. -/
lemma finite_innerValues : (InnerValues bipyramid).Finite := by
  refine (Set.finite_range (fun p : Fin 7 × Fin 7 =>
    ⟪bipyramid p.1, bipyramid p.2⟫)).subset ?_
  rintro t ⟨i, j, hij, rfl⟩
  exact ⟨(i, j), rfl⟩

lemma eventually_analyticAt_F {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ (F q) t := by
  rw [Set.Finite.eventually_all finite_innerValues]
  intro t ht
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (q, t) := by
    have hcont : Tendsto (fun q : ℝ × ℝ => (q, t)) (𝓝 0) (𝓝 ((0 : ℝ × ℝ), t)) := by
      have h2 : Tendsto (fun q : ℝ × ℝ => (q, t)) (𝓝 0) (𝓝 (0, t)) :=
        (tendsto_id : Tendsto (fun q : ℝ × ℝ => q) (𝓝 0) (𝓝 0)).prodMk_nhds
          (tendsto_const_nhds (x := t))
      simpa using h2
    exact hcont.eventually (hF t ht).eventually_analyticAt
  filter_upwards [h1] with q hq
  have hlin : AnalyticAt ℝ (fun s : ℝ => (q, s)) t := by
    have hq0 : AnalyticAt ℝ (fun _ : ℝ => q) t := analyticAt_const
    simpa using hq0.prod (analyticAt_id (𝕜 := ℝ) (E := ℝ))
  have hcomp := AnalyticAt.comp (g := fun p : (ℝ × ℝ) × ℝ => F p.1 p.2)
    (f := fun s : ℝ => (q, s)) hq hlin
  simpa [Function.comp_def] using hcomp

lemma grad_z_zero_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, grad F ((q, 0), 0) = 0 := by
  have hEvF := eventually_analyticAt_F hF
  have hEvΦ : ∀ᶠ r : P2 × V in 𝓝 0, AnalyticAt ℝ (Φc F) r :=
    (Φc_analytic hF).eventually_analyticAt
  have hc : ContinuousAt (fun q : ℝ × ℝ => (((q, (0 : ℝ × ℝ)), (0 : V)))) 0 := by
    apply ContinuousAt.prodMk
    · exact ContinuousAt.prodMk continuousAt_id continuousAt_const
    · exact continuousAt_const
  filter_upwards [hEvF, hc.tendsto.eventually hEvΦ] with q hq hqΦ
  ext v
  rw [grad_apply]
  have hdiff : DifferentiableAt ℝ (Φc F) (((q, (0 : ℝ × ℝ)), (0 : V))) := hqΦ.differentiableAt
  have hd := fderiv_apply_eq_deriv_line (g := Φc F) (x := (((q, (0 : ℝ × ℝ)), (0 : V))))
    (v := ContinuousLinearMap.inr ℝ P2 V v) hdiff
  rw [hd]
  have hline : (fun t : ℝ => Φc F (((q, (0 : ℝ × ℝ)), (0 : V)) +
        t • ContinuousLinearMap.inr ℝ P2 V v)) =
      fun t : ℝ => Energy (dot (F q)) (pentChart 0 (t • U v)) := by
    funext t
    simp [Φc, Phi, chart, U.map_smul, ContinuousLinearMap.inr_apply]
  rw [hline, deriv_chart_energy_zero (F q) (U v)]
  · have ht : Tangent bipyramid (U v) := (U_mem_stable v).1.1
    rw [stationary_all (F q) (U v) ht]
    simp
  · intro i j hij
    exact (hq _ ⟨i, j, hij, rfl⟩).differentiableAt

/-- The analytic stable critical point `W` of the problem. -/
def Wgen {F : (ℝ × ℝ) → ℝ → ℝ} (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (q z : ℝ × ℝ) : Points 7 :=
  U (xSol hF hpos (q, z))

lemma Wgen_analytic {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    AnalyticAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) => Wgen (F := F) hF hpos x.1 x.2) 0 := by
  have hx := xSol_analytic hF hpos
  have hU : AnalyticAt ℝ U (xSol hF hpos 0) := U.analyticAt _
  have h := AnalyticAt.comp (g := U) (f := xSol hF hpos) hU hx
  simpa [Wgen, Function.comp_def] using h

lemma Wgen_mem_stable {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (q z : ℝ × ℝ) : inStableBlock (Wgen (F := F) hF hpos q z) :=
  U_mem_stable _

lemma Wgen_zero_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    Wgen (F := F) hF hpos 0 0 = 0 := by
  change U (xSol hF hpos (0 : P2)) = 0
  rw [xSol_zero]
  simp

lemma Wgen_z_zero_eventually {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, Wgen (F := F) hF hpos q 0 = 0 := by
  have hgrad := grad_z_zero_eventually hF
  have hleft := localInv_left hF hpos
  have hc : ContinuousAt (fun q : ℝ × ℝ => (((q, (0 : ℝ × ℝ)), (0 : V)))) 0 := by
    apply ContinuousAt.prodMk
    · exact ContinuousAt.prodMk continuousAt_id continuousAt_const
    · exact continuousAt_const
  filter_upwards [hgrad, hc.tendsto.eventually hleft] with q hg hl
  have hpsi : Psi F (((q, (0 : ℝ × ℝ)), (0 : V))) = ((q, (0 : ℝ × ℝ)), (0 : Dual)) := by
    simp [Psi, hg]
  rw [hpsi] at hl
  have hs := congrArg Prod.snd hl
  have hx : xSol hF hpos (q, 0) = 0 := by
    simpa [xSol] using hs
  simp [Wgen, hx]

end Sphere.Work.M612.M2
