import SphereWork.M612.M2Assemble
import SphereWork.M612.M1PentInvariant

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators ContDiff
open Filter Set Metric

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks
open Sphere.Work.M612.M1

set_option maxHeartbeats 2000000

/-- Equivariance of the stable critical response under a geometric symmetry,
derived from the strict comparison property. -/
lemma Wgen_equivariance_of_comparison {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w)
    {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (T0 : T 0 = 0) (Tc : ContinuousAt (T : (ℝ × ℝ) → (ℝ × ℝ)) 0)
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      Wgen (F := F) hF hpos q (T z) = diagonalAction Q σ (Wgen (F := F) hF hpos q z) := by
  let S : Points 7 ≃ Points 7 := diagonalAction Q σ
  have hS_norm : ∀ w, ‖S w‖ = ‖w‖ := fun w => diagonalAction_norm Q σ w
  have hS_stable : ∀ w, inStableBlock (S w) ↔ inStableBlock w :=
    actionStable T fp cm
  have hS_symm_norm : ∀ w, ‖S.symm w‖ = ‖w‖ := by
    intro w
    calc ‖S.symm w‖ = ‖S (S.symm w)‖ := (hS_norm (S.symm w)).symm
      _ = ‖w‖ := by rw [S.apply_symm_apply]
  have hS_symm_stable : ∀ w, inStableBlock (S.symm w) ↔ inStableBlock w := by
    intro w
    have := hS_stable (S.symm w)
    simpa [S.apply_symm_apply] using this.symm
  have hEnergy : ∀ (f : ℝ → ℝ) (z : ℝ × ℝ) (x : Points 7),
      Energy (dot f) (pentChart (T z) (S x)) = Energy (dot f) (pentChart z x) := by
    intro f z x
    rw [← actionChart T fp cm z x, diagonalAction_energy]
  obtain ⟨δ₀, hδ₀, hcomp⟩ :=
    Sphere.Work.M612.M1.reducedPent_comparison_of_critical (F := F) hF hpos
      (x := xSol hF hpos) (xSol_zero hF hpos)
      (xSol_analytic hF hpos).continuousAt (xSol_slice_critical hF hpos)
  have hWsmall := Wgen_norm_little_eventually hF hpos
  have hqsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖q‖ < δ₀ / 2 :=
    continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hδ₀))
  filter_upwards [hWsmall, hqsmall] with q hWsmallq hqsmallq
  have hT_tend : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa [T0] using Tc.tendsto
  have hz_small : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖z‖ < δ₀ / 2 :=
    continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hδ₀))
  have hTz_small : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖T z‖ < δ₀ / 2 :=
    hT_tend.eventually (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hδ₀)))
  have hWTz_small : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      ‖Wgen (F := F) hF hpos q (T z)‖ ≤ (1 / 4 : ℝ) * ‖T z‖ :=
    hT_tend.eventually hWsmallq
  filter_upwards [hz_small, hTz_small, hWsmallq, hWTz_small] with
    z hzsmall hTzsmall hWzsmall hWTzsmall
  by_contra hne
  let xz : Points 7 := Wgen (F := F) hF hpos q z
  let xTz : Points 7 := Wgen (F := F) hF hpos q (T z)
  have hxz_stable : inStableBlock xz := Wgen_mem_stable hF hpos q z
  have hxTz_stable : inStableBlock xTz := Wgen_mem_stable hF hpos q (T z)
  have hSxz_stable : inStableBlock (S xz) := (hS_stable xz).mpr hxz_stable
  have hSsymm_stable : inStableBlock (S.symm xTz) := (hS_symm_stable xTz).mpr hxTz_stable
  have hxz_norm : ‖xz‖ < δ₀ := by
    dsimp [xz]
    have := hWzsmall
    have hzpos : 0 ≤ ‖z‖ := norm_nonneg _
    linarith
  have hxTz_norm : ‖xTz‖ < δ₀ := by
    dsimp [xTz]
    have := hWTzsmall
    have hzpos : 0 ≤ ‖T z‖ := norm_nonneg _
    linarith
  have hSxz_norm : ‖S xz‖ < δ₀ := by rw [hS_norm]; exact hxz_norm
  have hSsymm_norm : ‖S.symm xTz‖ < δ₀ := by rw [hS_symm_norm]; exact hxTz_norm
  have hpq_z : ‖(q, z)‖ < δ₀ := by
    rw [Prod.norm_def]
    apply max_lt
    · simpa using (lt_trans hqsmallq (by linarith : δ₀ / 2 < δ₀))
    · have : ‖z‖ < δ₀ := by linarith
      simpa using this
  have hpq_Tz : ‖(q, T z)‖ < δ₀ := by
    rw [Prod.norm_def]
    apply max_lt
    · simpa using (lt_trans hqsmallq (by linarith : δ₀ / 2 < δ₀))
    · have : ‖T z‖ < δ₀ := by linarith
      simpa using this
  -- comparison at (q,T z) with w = S xz
  have hne1 : S xz ≠ U (xSol hF hpos (q, T z)) := by
    intro h
    apply hne
    simpa [xTz, xz, Wgen] using h.symm
  have hlt1 := hcomp (q, T z) (S xz) hpq_Tz hSxz_stable hSxz_norm hne1
  have hlt1' : Energy (dot (F q)) (pentChart (T z) xTz) <
      Energy (dot (F q)) (pentChart (T z) (S xz)) := by
    have h := hlt1
    rw [← Phi_xSol_eq_energy_Wgen hF hpos q (T z)]
    simpa [xTz] using h
  rw [hEnergy (F q) z xz] at hlt1'
  -- comparison at (q,z) with w = S.symm xTz
  have hne2 : S.symm xTz ≠ U (xSol hF hpos (q, z)) := by
    intro h
    apply hne
    calc Wgen (F := F) hF hpos q (T z) = xTz := rfl
      _ = S (S.symm xTz) := (S.apply_symm_apply xTz).symm
      _ = S (U (xSol hF hpos (q, z))) := by rw [h]
      _ = S (Wgen (F := F) hF hpos q z) := rfl
  have hlt2 := hcomp (q, z) (S.symm xTz) hpq_z hSsymm_stable hSsymm_norm hne2
  have hlt2' : Energy (dot (F q)) (pentChart z xz) <
      Energy (dot (F q)) (pentChart z (S.symm xTz)) := by
    have h := hlt2
    rw [← Phi_xSol_eq_energy_Wgen hF hpos q z]
    simpa [xz] using h
  have hEnergy2 : Energy (dot (F q)) (pentChart z (S.symm xTz)) =
      Energy (dot (F q)) (pentChart (T z) xTz) := by
    have := hEnergy (F q) z (S.symm xTz)
    -- hEnergy ... : E(Tz, S(S.symm xTz)) = E(z, S.symm xTz)
    simpa [S.apply_symm_apply] using this.symm
  rw [hEnergy2] at hlt2'
  linarith

/-- Invariance of the reduced energy under the dihedral generators. -/
theorem PsiRed_invariance_dihedral {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ∀ t ∈ InnerValues bipyramid,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (0, t))
    (hpos : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w) :
    (∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      PsiRed hF hpos (q, phaseTurn (Real.pi / 5) z) = PsiRed hF hpos (q, z)) ∧
    (∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      PsiRed hF hpos (q, phaseMirror z) = PsiRed hF hpos (q, z)) := by
  constructor
  · have hEq := Wgen_equivariance_of_comparison (F := F) hF hpos
      (Q := splitIso.symm) (σ := splitIndex.symm) (T := phaseTurn (Real.pi / 5))
      (by simp [phaseTurn]) ((continuous_phaseTurn _).continuousAt)
      rot10Fix rot10Critical
    filter_upwards [hEq] with q hq
    filter_upwards [hq] with z hz
    have hchart := actionChart (T := phaseTurn (Real.pi / 5))
      (Q := splitIso.symm) (σ := splitIndex.symm)
      rot10Fix rot10Critical z (Wgen (F := F) hF hpos q z)
    -- energy relation
    have hE : Energy (dot (F q))
          (pentChart (phaseTurn (Real.pi / 5) z) (Wgen (F := F) hF hpos q (phaseTurn (Real.pi / 5) z))) =
        Energy (dot (F q)) (pentChart z (Wgen (F := F) hF hpos q z)) := by
      rw [hz, ← hchart]
      exact diagonalAction_energy _ _ _ _
    simp only [PsiRed_apply]
    rw [hE]
  · have hEq := Wgen_equivariance_of_comparison (F := F) hF hpos
      (Q := mirrorIso) (σ := mirrorIndex) (T := phaseMirror)
      (by simp [phaseMirror]) continuous_phaseMirror.continuousAt
      mirrorFix mirrorCritical
    filter_upwards [hEq] with q hq
    filter_upwards [hq] with z hz
    have hchart := actionChart (T := phaseMirror)
      (Q := mirrorIso) (σ := mirrorIndex)
      mirrorFix mirrorCritical z (Wgen (F := F) hF hpos q z)
    have hE : Energy (dot (F q))
          (pentChart (phaseMirror z) (Wgen (F := F) hF hpos q (phaseMirror z))) =
        Energy (dot (F q)) (pentChart z (Wgen (F := F) hF hpos q z)) := by
      rw [hz, ← hchart]
      exact diagonalAction_energy _ _ _ _
    simp only [PsiRed_apply]
    rw [hE]

end Sphere.Work.M612.M2
