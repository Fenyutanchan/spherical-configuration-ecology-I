import SphereWork.M612.M4MultiBridge
import Mathlib.Analysis.Analytic.ConvergenceRadius

noncomputable section
open scoped Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M4
open Sphere.Work.M612.M1

/-- Forward direction of the four-variable series bridge: every real-analytic function on
`Fin 4 → ℝ` at `0` is eventually given by a four-variable series whose monomial coefficients
are exponentially bounded. -/
theorem exists_coeff_bound_of_analyticAt
    {f : (Fin 4 → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ (c : (Fin 4 → ℕ) → ℝ) (C R : ℝ), 0 < C ∧ 0 < R ∧
      (∀ α : Fin 4 → ℕ, |c α| ≤ C * R ^ (-(∑ i, α i : ℤ))) ∧
      ∀ᶠ x : Fin 4 → ℝ in 𝓝 0, f x = fourVarSeries c x := by
  obtain ⟨p, hp⟩ := hf
  have hradpos : 0 < p.radius := hp.radius_pos
  obtain ⟨C₀, r₀, hC₀, hr₀, hboundp⟩ := p.le_mul_pow_of_radius_pos hradpos
  let c : (Fin 4 → ℕ) → ℝ := fun α =>
    diagCoeffFin 4 (∑ i, α i) (p (∑ i, α i)) α
  let R : ℝ := 1 / (4 * r₀ + 1)
  have hR : 0 < R := by positivity
  refine ⟨c, C₀, R, hC₀, hR, ?_, ?_⟩
  · intro α
    have hcard : |diagCoeffFin 4 (∑ i, α i) (p (∑ i, α i)) α| ≤
        (4 : ℝ) ^ (∑ i, α i) * ‖p (∑ i, α i)‖ :=
      abs_diagCoeffFin_le 4 (∑ i, α i) (p (∑ i, α i)) α
    have hnp := hboundp (∑ i, α i)
    have hpowR : R ^ (-(∑ i, α i : ℤ)) = (4 * r₀ + 1) ^ (∑ i, α i) := by
      have hz : (-(∑ i, α i : ℤ)) = -((∑ i, α i : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast]
      simp [R]
    calc |c α| ≤ (4 : ℝ) ^ (∑ i, α i) * ‖p (∑ i, α i)‖ := hcard
      _ ≤ (4 : ℝ) ^ (∑ i, α i) * (C₀ * r₀ ^ (∑ i, α i)) := by gcongr
      _ = C₀ * ((4 : ℝ) * r₀) ^ (∑ i, α i) := by rw [mul_pow]; ring
      _ ≤ C₀ * (4 * r₀ + 1) ^ (∑ i, α i) := by
          have hr0 : 0 ≤ r₀ := le_of_lt hr₀
          have hbase : (4 : ℝ) * r₀ ≤ 4 * r₀ + 1 := by linarith
          have hpow := pow_le_pow_left₀ (by positivity) hbase (∑ i, α i)
          exact mul_le_mul_of_nonneg_left hpow (le_of_lt hC₀)
      _ = C₀ * R ^ (-(∑ i, α i : ℤ)) := by rw [hpowR]
  · have hev := hp.eventually_hasSum
    filter_upwards [hev] with x hx
    have hsum : (∑' M : ℕ, p M (fun _ : Fin M => x)) = fourVarSeries c x := by
      unfold fourVarSeries
      apply tsum_congr
      intro M
      rw [diag_expand_fin (p M) x]
      apply Finset.sum_congr rfl
      intro α hα
      have hαsum : ∑ i, α i = M := (mem_multiIndices.mp hα).2
      simp only [c]
      rw [← hαsum]
    have hfx : f x = ∑' M : ℕ, p M (fun _ : Fin M => x) := by
      simpa using hx.tsum_eq.symm
    rw [hfx, hsum]

end Sphere.Work.M612.M4
