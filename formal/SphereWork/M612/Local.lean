import SphereTasks.Part6
import Mathlib.Tactic.Linarith

namespace Sphere.Work.M612

open Sphere Sphere.Tasks Filter
open scoped Topology

/-- Strict minimization on one neighborhood makes the chosen response equivariant. -/
theorem localEquivariance
    {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (T : ℝ × ℝ → ℝ × ℝ)
    (T0 : T 0 = 0) (Tc : ContinuousAt T 0) (S : Points 7 ≃ Points 7)
    (normS : ∀ w, ‖S w‖ = ‖w‖)
    (stableS : ∀ w, inStableBlock (S w) ↔ inStableBlock w)
    (energyS : ∀ z w, Energy (dot f) (pentChart (T z) (S w)) =
      Energy (dot f) (pentChart z w)) :
    ∀ᶠ z in 𝓝 0, W (T z) = S (W z) := by
  obtain ⟨_hw0, _hwa, _hpa, d, hd, hmin⟩ := h
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖z‖ < d :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0 : ℝ × ℝ)‖ < d by simpa using hd))
  have nearT : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖T z‖ < d := by
    have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa [T0] using Tc.tendsto
    exact ht.eventually near
  filter_upwards [near,nearT] with z hz htz
  obtain ⟨hWs,hWn,hWE,hWlt⟩ := hmin z hz
  obtain ⟨hTs,hTn,hTE,hTlt⟩ := hmin (T z) htz
  by_contra hne
  have h1 := hTlt (S (W z)) ((stableS _).mpr hWs) (by simpa only [normS] using hWn)
    (Ne.symm hne)
  have hSinv : S.symm (W (T z)) ≠ W z := by
    intro he
    apply hne
    simpa using congrArg S he
  have hSinvStable : inStableBlock (S.symm (W (T z))) :=
    (stableS _).mp (by simpa using hTs)
  have hSinvNorm : ‖S.symm (W (T z))‖ < d := by
    rw [← normS (S.symm (W (T z))), S.apply_symm_apply]
    exact hTn
  have h2 := hWlt (S.symm (W (T z))) hSinvStable hSinvNorm hSinv
  rw [energyS, ← hWE] at h1
  have e := energyS z (S.symm (W (T z)))
  rw [S.apply_symm_apply, ← hTE] at e
  rw [← e] at h2
  exact (not_lt_of_ge h2.le h1)

/-- The two explicitly defined amplitudes have separated signs. -/
theorem amplitudeBounds : pentAmp 1 < -1 ∧ 1 < pentAmp 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  have h : 21/10 < Real.sqrt 5 := by
    by_contra! hle
    have hm := mul_nonneg hn (sub_nonneg.mpr hle)
    nlinarith
  constructor
  · norm_num [pentAmp]
    linarith
  · norm_num [pentAmp]
    linarith

end Sphere.Work.M612
