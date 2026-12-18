import SphereTasks.Part5
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks Filter
open scoped BigOperators Topology

noncomputable section

/-- A first-order cap constraint converts a true near-code minimizer into a
uniform triangle coordinate bound. Only a little-o remainder is needed. -/
lemma eventual_gap_coordinate
    (G : ℝ × Vec 3 → ℝ) (d : (ℝ × Vec 3) →L[ℝ] ℝ)
    (hG : HasFDerivAt G d 0) (hzero : G 0 = 0) (i : Fin 3)
    {D L C η : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hη : 0 < η)
    (hlin : ∀ δ : ℝ, ∀ z : Vec 3, (∑ j, z j) = 0 → d (δ,z) = D*(z i-L*δ)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ j, z j) = 0 → ‖z‖ ≤ C*δ →
      G (δ,z) ≤ 0 → z i ≤ (L+η)*δ := by
  let c : ℝ := D*η/(C+1)
  have hc₁ : 0 < C+1 := by linarith only [hC]
  have hc : 0 < c := div_pos (mul_pos hD hη) hc₁
  have hbound := hG.isLittleO.bound hc
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  have ht : 0 < r/(C+1) := div_pos hr hc₁
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r/(C+1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin, hδ] with δ hδp hδb
  intro z hz hzn hgc
  have hp : 0 < δ := hδp
  have hn : ‖(δ,z)‖ ≤ (C+1)*δ := by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hp]
    refine max_le ?_ ?_
    · nlinarith only [mul_nonneg hC hp.le]
    · nlinarith only [hzn,hp]
  have hs : (δ,z) ∈ Metric.ball (0 : ℝ × Vec 3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hc₁).mp hδb)
  have hbr := hb (δ,z) hs
  change ‖G (δ,z)-G 0-d ((δ,z)-0)‖ ≤ c*‖(δ,z)-0‖ at hbr
  rw [hzero, sub_zero, sub_zero, hlin δ z hz, Real.norm_eq_abs] at hbr
  have hcb : c*((C+1)*δ) = D*(η*δ) := by
    dsimp [c]
    field_simp [hc₁.ne']
    <;> ring
  have hl := (abs_le.mp (hbr.trans (mul_le_mul_of_nonneg_left hn hc.le))).1
  rw [hcb] at hl
  have hin : z i - L*δ ≤ η*δ := (mul_le_mul_iff_of_pos_left hD).mp (by linarith only [hl,hgc])
  nlinarith only [hin]

/-- Making the three little-o bounds simultaneous retains the exact skew plane. -/
lemma eventual_all_gap_coordinates
    (G : Fin 3 → (ℝ × Vec 3 → ℝ)) (d : Fin 3 → (ℝ × Vec 3) →L[ℝ] ℝ)
    (hG : ∀ i, HasFDerivAt (G i) (d i) 0) (hzero : ∀ i, G i 0 = 0)
    {D L C η : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hη : 0 < η)
    (hlin : ∀ i δ (z : Vec 3), (∑ j, z j) = 0 → d i (δ,z) = D*(z i-L*δ)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ j, z j) = 0 → ‖z‖ ≤ C*δ →
      (∀ i, G i (δ,z) ≤ 0) → ∀ i, z i ≤ (L+η)*δ := by
  have ht i := eventual_gap_coordinate (G i) (d i) (hG i) (hzero i) i hD hC hη (hlin i)
  filter_upwards [ht 0, ht 1, ht 2] with δ h0 h1 h2
  intro z hz hzn hg i
  fin_cases i
  · exact h0 z hz hzn (hg 0)
  · exact h1 z hz hzn (hg 1)
  · exact h2 z hz hzn (hg 2)

lemma positiveGapMargin {A B ε : ℝ → ℝ} {a K B₀ : ℝ}
    (hK : Tendsto (fun t => A t/t) (𝓝[>] 0) (𝓝 K))
    (hB : Tendsto B (𝓝[>] 0) (𝓝 B₀))
    (hε : Tendsto (fun t => ε t/t) (𝓝[>] 0) (𝓝 0))
    (hgap : a*B₀ < K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (a*t)*B t + 6*ε t < A t := by
  have hl : Tendsto (fun t => a*B t + 6*(ε t/t)) (𝓝[>] 0) (𝓝 (a*B₀)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.mul hB).add (tendsto_const_nhds.mul hε) :
        Tendsto (fun t => a*B t + 6*(ε t/t)) (𝓝[>] 0) (𝓝 (a*B₀+6*0)))
  filter_upwards [self_mem_nhdsWithin, hl.eventually_lt hK hgap] with t ht h
  have ht' : 0 < t := ht
  have h' := (lt_div_iff₀ ht').mp h
  have hmul : ε t/t*t = ε t := div_mul_cancel₀ _ ht'.ne'
  nlinarith only [h',hmul]

end

end Sphere.Proofs.M529Work.Geo526
