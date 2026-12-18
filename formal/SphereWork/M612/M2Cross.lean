import SphereWork.M612.M2W
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

lemma pentChart_zero_of (z : ℝ × ℝ) (w : Points 7) :
    pentChart z w = pentChart 0 (criticalMode z + w) := by
  funext i
  unfold pentChart
  simp [criticalMode_zero_apply]

/-! ## Vanishing of the critical-stable mixed Hessian at the origin -/

lemma iteratedDeriv_two_Phi_line {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (u : P2 × V) :
    iteratedDeriv 2 (fun t : ℝ => Φc F (t • u)) 0 =
      iteratedFDeriv ℝ 2 (Φc F) 0 (fun _ : Fin 2 => u) := by
  have hΦa : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  exact iteratedDeriv_two_line_eq_iteratedFDeriv (g := Φc F) (v := u) hΦa

lemma iteratedFDeriv_two_eq_fderiv_fderiv {F : (ℝ × ℝ) → ℝ → ℝ} (u v : P2 × V) :
    iteratedFDeriv ℝ 2 (Φc F) 0 (fun k : Fin 2 => if k = 0 then u else v) =
      fderiv ℝ (fderiv ℝ (Φc F)) 0 u v := by
  simpa using iteratedFDeriv_two_apply (f := Φc F) (z := 0)
    (m := fun k : Fin 2 => if k = 0 then u else v)

lemma iteratedFDeriv_two_self_eq {F : (ℝ × ℝ) → ℝ → ℝ} (u : P2 × V) :
    iteratedFDeriv ℝ 2 (Φc F) 0 (fun _ : Fin 2 => u) =
      fderiv ℝ (fderiv ℝ (Φc F)) 0 u u := by
  simpa using iteratedFDeriv_two_apply (f := Φc F) (z := 0)
    (m := fun _ : Fin 2 => u)

lemma mixed_second_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (z : ℝ × ℝ) (v : V) :
    fderiv ℝ (fderiv ℝ (Φc F)) 0
      (ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z))
      (ContinuousLinearMap.inr ℝ P2 V v) = 0 := by
  -- abbreviate E = P2 × V, a = inl (0,z), b = inr v
  let a : P2 × V := ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z)
  let b : P2 × V := ContinuousLinearMap.inr ℝ P2 V v
  let L : (P2 × V) →L[ℝ] ((P2 × V) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (Φc F)) 0
  have hsymm : L b a = L a b := by
    have hCω : ContDiffAt ℝ ω (Φc F) 0 := (Φc_analytic hF).contDiffAt
    have hs := hCω.isSymmSndFDerivAt_of_omega.iteratedFDeriv_cons (x := (0 : P2 × V))
      (v := a) (w := b)
    -- hs : iteratedFDeriv 2 (Φc F) 0 ![a,b] = iteratedFDeriv 2 ... ![b,a]
    have h1 := iteratedFDeriv_two_eq_fderiv_fderiv (F := F) a b
    have h2 := iteratedFDeriv_two_eq_fderiv_fderiv (F := F) b a
    have hcons : (![a, b] : Fin 2 → P2 × V) = fun k => if k = 0 then a else b := by
      funext k; fin_cases k <;> rfl
    have hcons' : (![b, a] : Fin 2 → P2 × V) = fun k => if k = 0 then b else a := by
      funext k; fin_cases k <;> rfl
    rw [hcons, hcons'] at hs
    rw [h1, h2] at hs
    exact hs.symm
  have hdiag : L (a + b) (a + b) = L a a + L a b + L b a + L b b := by
    simp only [map_add, add_apply]
    ring
  -- diagonal values
  have hLaa : L a a = 4 * secondVar (F 0) bipyramid (criticalMode z) := by
    rw [← iteratedFDeriv_two_self_eq (F := F) a]
    have h := iteratedDeriv_two_Phi_line (F := F) hF a
    rw [← h]
    have hline : (fun t : ℝ => Φc F (t • a)) =
        fun t : ℝ => Energy (dot (F 0)) (pentChart 0 (t • criticalMode z)) := by
      funext t
      have ht : t • a = ((((0 : ℝ × ℝ), t • z)), (0 : V)) := by
        ext <;> simp [a, ContinuousLinearMap.inl_apply]
      rw [ht]
      dsimp [Φc, Phi, chart]
      rw [pentChart_zero_of, criticalMode_smul]
      simp
    rw [hline]
    apply iteratedDeriv_two_chart_energy
    intro i j hij
    exact contDiffAt_F_zero hF ⟨i, j, hij, rfl⟩
  have hLbb : L b b = 4 * secondVar (F 0) bipyramid (U v) := by
    rw [← iteratedFDeriv_two_self_eq (F := F) b]
    have h := iteratedDeriv_two_Phi_line (F := F) hF b
    rw [← h]
    have hline : (fun t : ℝ => Φc F (t • b)) =
        fun t : ℝ => Energy (dot (F 0)) (pentChart 0 (t • U v)) := by
      funext t
      simp [b, Φc, Phi, chart, U.map_smul, ContinuousLinearMap.inr_apply]
    rw [hline]
    apply iteratedDeriv_two_chart_energy
    intro i j hij
    exact contDiffAt_F_zero hF ⟨i, j, hij, rfl⟩
  have hLaabb : L (a + b) (a + b) =
      4 * secondVar (F 0) bipyramid (criticalMode z + U v) := by
    rw [← iteratedFDeriv_two_self_eq (F := F) (a + b)]
    have h := iteratedDeriv_two_Phi_line (F := F) hF (a + b)
    rw [← h]
    have hline : (fun t : ℝ => Φc F (t • (a + b))) =
        fun t : ℝ => Energy (dot (F 0)) (pentChart 0 (t • (criticalMode z + U v))) := by
      funext t
      have ht : t • (a + b) = ((((0 : ℝ × ℝ), t • z)), (t • v)) := by
        ext <;> simp [a, b, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [ht]
      dsimp [Φc, Phi, chart]
      have hchart : pentChart (t • z) (U (t • v)) =
          pentChart 0 (t • (criticalMode z + U v)) := by
        rw [pentChart_zero_of, criticalMode_smul (c := t) z, U.map_smul t v, ← smul_add]
      rw [hchart]
    rw [hline]
    apply iteratedDeriv_two_chart_energy
    intro i j hij
    exact contDiffAt_F_zero hF ⟨i, j, hij, rfl⟩
  have hsplit := split_all (F 0) z (U v) (U_mem_stable v)
  have hzeroStable : inStableBlock (0 : Points 7) := by
    refine ⟨⟨fun i => by simp [Tangent], fun v hv => by simp⟩, fun z' => by simp⟩
  have hsplit0 := split_all (F 0) z 0 hzeroStable
  -- hsplit0 : secondVar ... (criticalMode z + 0) = 5D|z|^2 + secondVar ... 0
  have hsv0 : secondVar (F 0) bipyramid (0 : Points 7) = 0 := by
    simpa [bip_eq] using sv_zero (F 0)
  rw [hsv0, add_zero] at hsplit0
  have hEq : L (a + b) (a + b) = L a a + L b b := by
    rw [hLaabb, hLaa, hLbb, hsplit, hsplit0]
    ring
  have h2 : 2 * L a b = 0 := by
    rw [hsymm] at hdiag
    linarith
  linarith

lemma fderiv_grad_apply_general {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (u : P2 × V) (v : V) :
    fderiv ℝ (grad F) 0 u v =
      fderiv ℝ (fderiv ℝ (Φc F)) 0 u (ContinuousLinearMap.inr ℝ P2 V v) := by
  have hΦa : AnalyticAt ℝ (Φc F) 0 := Φc_analytic hF
  have hgrad_diff : DifferentiableAt ℝ (grad F) 0 := (grad_analytic hF).differentiableAt
  have hc_diff : DifferentiableAt ℝ (fderiv ℝ (Φc F)) 0 := hΦa.fderiv.differentiableAt
  have h1 := fderiv_clm_apply (c := grad F) (u := fun _ : P2 × V => v)
    hgrad_diff (differentiableAt_const (c := v))
  have h1' : fderiv ℝ (fun y : P2 × V => grad F y v) 0 =
      (fderiv ℝ (grad F) 0).flip v := by
    simpa using h1
  have e1 : fderiv ℝ (fun y : P2 × V => grad F y v) 0 u =
      fderiv ℝ (grad F) 0 u v := by
    rw [h1']
    simp [ContinuousLinearMap.flip_apply]
  have e2 : (fun y : P2 × V => grad F y v) =
      fun y : P2 × V => fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v) := by
    funext y; rfl
  have h2 := fderiv_clm_apply (c := fderiv ℝ (Φc F))
    (u := fun _ : P2 × V => ContinuousLinearMap.inr ℝ P2 V v)
    hc_diff (differentiableAt_const (c := ContinuousLinearMap.inr ℝ P2 V v))
  have h2' : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) 0 =
      (fderiv ℝ (fderiv ℝ (Φc F)) 0).flip (ContinuousLinearMap.inr ℝ P2 V v) := by
    simpa using h2
  have e3 : fderiv ℝ (fun y : P2 × V =>
        fderiv ℝ (Φc F) y (ContinuousLinearMap.inr ℝ P2 V v)) 0 u =
      fderiv ℝ (fderiv ℝ (Φc F)) 0 u (ContinuousLinearMap.inr ℝ P2 V v) := by
    rw [h2']
    simp [ContinuousLinearMap.flip_apply]
  rw [← e1, e2, e3]

lemma fderiv_grad_apply_inl_zero {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (z : ℝ × ℝ) (v : V) :
    fderiv ℝ (grad F) 0
      (ContinuousLinearMap.inl ℝ P2 V ((0 : ℝ × ℝ), z)) v = 0 := by
  rw [fderiv_grad_apply_general hF]
  exact mixed_second_zero hF z v

/-- The stable solution has zero derivative in the critical `z` directions at the origin. -/
lemma xSol_fderiv_apply_z {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    (z : ℝ × ℝ) :
    fderiv ℝ (xSol hF hpos) 0 ((0 : ℝ × ℝ), z) = 0 := by
  let p0 : P2 := ((0 : ℝ × ℝ), z)
  let φ : P2 → P2 × V := fun p => (p, xSol hF hpos p)
  have hφ0 : φ 0 = 0 := by
    simp [φ, xSol_zero]
  have hcrit : (fun p : P2 => grad F (p, xSol hF hpos p)) =ᶠ[𝓝 0] (fun _ => (0 : Dual)) :=
    xSol_critical hF hpos
  have hfd_zero : fderiv ℝ (fun p : P2 => grad F (p, xSol hF hpos p)) 0 = 0 := by
    rw [hcrit.fderiv_eq]
    simp
  have hx_diff : DifferentiableAt ℝ (xSol hF hpos) 0 :=
    (xSol_analytic hF hpos).differentiableAt
  have hφ_diff : DifferentiableAt ℝ φ 0 := by
    simpa [φ] using (differentiableAt_id (x := (0 : P2))).prodMk hx_diff
  have hgrad_diff : DifferentiableAt ℝ (grad F) (φ 0) := by
    rw [hφ0]
    exact (grad_analytic hF).differentiableAt
  have hchain := fderiv_comp (g := grad F) (f := φ) (x := 0) hgrad_diff hφ_diff
  rw [hφ0] at hchain
  have hcomp_eq : (fun p : P2 => grad F (p, xSol hF hpos p)) = grad F ∘ φ := rfl
  rw [hcomp_eq, hchain] at hfd_zero
  have hp0 : fderiv ℝ (grad F) 0 (fderiv ℝ φ 0 p0) = 0 := by
    have := congrArg (fun L : P2 →L[ℝ] Dual => L p0) hfd_zero
    simpa using this
  have hφderiv : fderiv ℝ φ 0 p0 = (p0, fderiv ℝ (xSol hF hpos) 0 p0) := by
    have h := (differentiableAt_id (x := (0 : P2))).fderiv_prodMk hx_diff
    have := congrArg (fun L : P2 →L[ℝ] (P2 × V) => L p0) h
    simpa [φ, fderiv_id, ContinuousLinearMap.prod_apply] using this
  rw [hφderiv] at hp0
  have hdecomp : (p0, fderiv ℝ (xSol hF hpos) 0 p0) =
      ContinuousLinearMap.inl ℝ P2 V p0 +
        ContinuousLinearMap.inr ℝ P2 V (fderiv ℝ (xSol hF hpos) 0 p0) := by
    ext <;> simp
  rw [hdecomp, map_add] at hp0
  have hA : fderiv ℝ (grad F) 0 (ContinuousLinearMap.inl ℝ P2 V p0) = 0 := by
    ext v
    rw [fderiv_grad_apply_inl_zero hF z v]
    rfl
  rw [hA, zero_add] at hp0
  have hL : Lcoef F (fderiv ℝ (xSol hF hpos) 0 p0) = 0 := by
    simpa [Lcoef] using hp0
  have hzero : fderiv ℝ (xSol hF hpos) 0 p0 = 0 := by
    apply Lcoef_injective hF hpos
    simpa [hL]
  simpa [p0] using hzero

end Sphere.Work.M612.M2
