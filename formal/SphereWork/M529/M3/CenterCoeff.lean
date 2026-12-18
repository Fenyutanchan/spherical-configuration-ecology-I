import SphereWork.M529.Geo526.GapMargin
import SphereWork.M529.Geo526.Assembly
import SphereWork.M529.Numeric.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Numeric
open Sphere.Proofs.M529Work.Geo526

lemma internal_M523 : M523 := M523_proved
lemma internal_M524 : M524 := M524_proved
lemma internal_M525 : M525 := verifiedM525

lemma sevenCoef3_pos_eventually {s : ℝ} (hs : sevenThreshold ≤ s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < sevenCoef 3 s (codeM + δ) := by
  rcases lt_or_eq_of_le hs with hs' | he
  · have h0 : 0 < sevenCoef 3 s codeM := (above_threshold_coeff_pos internal_M523 hs').2
    exact (capCoef_tendsto 3 s).eventually (isOpen_Ioi.mem_nhds h0)
  · subst s
    have h0 : 0 < sevenCoef 3 sevenThreshold codeM :=
      (threshold_coeff_margin internal_M523 internal_M524).2.1
    exact (capCoef_tendsto 3 sevenThreshold).eventually (isOpen_Ioi.mem_nhds h0)

set_option maxHeartbeats 800000 in
lemma sevenCoef2_pos_eventually {s : ℝ} (hs : sevenThreshold ≤ s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < sevenCoef 2 s (codeM + δ) := by
  obtain ⟨r, C, hr, hC, hTaylor⟩ := trueEnergyTaylor s
  obtain ⟨η, hη, hmargin⟩ := eventualStrictMargin internal_M523 internal_M524 hs C 1
  have hB := sevenCoef3_pos_eventually hs
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := by
    have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact this
  filter_upwards [hmargin, hB, hsmall, self_mem_nhdsWithin] with δ hmar hb hδ1 hδ
  have hδpos : 0 < δ := hδ
  have hL : 0 ≤ ((sevenL + η) * δ) * sevenCoef 3 s (codeM + δ) +
      6 * remAllowance C 1 δ := by
    have h1 : 0 ≤ (sevenL + η) * δ := mul_nonneg (add_nonneg sevenL_pos.le hη.le) hδpos.le
    have h2 : 0 ≤ remAllowance C 1 δ := by
      unfold remAllowance
      positivity
    nlinarith [mul_nonneg h1 hb.le, h2]
  linarith

end Sphere.Proofs.M529Work.M3
