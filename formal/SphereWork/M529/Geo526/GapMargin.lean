import SphereWork.M529.Geo526.TaylorCoeffs
import SphereWork.M529.Geo526.LowerSlopes
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks Filter Set
open scoped Topology BigOperators

noncomputable section

lemma norm_sq_le_gapSquare (z : Vec 3) : ‖z‖^2 ≤ gapSquare z := by
  have hQ : 0 ≤ gapSquare z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hnorm : ‖z‖ ≤ Real.sqrt (gapSquare z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hz : z i^2 ≤ gapSquare z :=
      Finset.single_le_sum (f := fun j : Fin 3 => z j^2)
        (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (Real.sqrt_nonneg _) (show (2 : ℕ) ≠ 0 by decide)
    rw [Real.sq_sqrt hQ, Real.norm_eq_abs, sq_abs] at hh
    exact hh.not_ge hz
  have hl := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
  simpa only [Real.sq_sqrt hQ] using hl

def remAllowance (C C₀ δ : ℝ) : ℝ := (C/24)*(C₀*δ)^2

lemma remainder_absorb {z : Vec 3} {C C₀ δ R : ℝ} (hC : 0 ≤ C)
    (hzn : ‖z‖ ≤ C₀*δ) (habs : |R| ≤ C*‖z‖^4/24) :
    -remAllowance C C₀ δ*gapSquare z ≤ R := by
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hzn 2
  have hQ := norm_sq_le_gapSquare z
  have hf : ‖z‖^4 ≤ (C₀*δ)^2*gapSquare z := by
    calc
      _ = ‖z‖^2*‖z‖^2 := by ring
      _ ≤ _ := mul_le_mul hsq hQ (sq_nonneg _) (sq_nonneg _)
  have hh : C*‖z‖^4/24 ≤ remAllowance C C₀ δ*gapSquare z := by
    unfold remAllowance
    calc
      _ ≤ C*((C₀*δ)^2*gapSquare z)/24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC) (by norm_num)
      _ = _ := by ring
  rw [neg_mul]
  exact (neg_le_neg hh).trans (abs_le.mp habs).1

lemma remAllowance_small (C C₀ : ℝ) :
    Tendsto (fun δ => remAllowance C C₀ δ/δ) (𝓝[>] 0) (𝓝 0) := by
  let k : ℝ := (C/24)*C₀^2
  have h : Continuous (fun δ : ℝ => k*δ) := continuous_const.mul continuous_id
  have hlim : Tendsto (fun δ : ℝ => k*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have hp : 0 < δ := hd
  dsimp [k,remAllowance]
  field_simp [hp.ne']
  <;> ring

private lemma capShift_deriv : HasDerivAt (fun δ : ℝ => codeM+δ) 1 0 := by
  exact (hasDerivAt_id' (0 : ℝ)).const_add codeM

lemma capCoef_tendsto (n : ℕ) (s : ℝ) :
    Tendsto (fun δ => sevenCoef n s (codeM+δ)) (𝓝[>] 0) (𝓝 (sevenCoef n s codeM)) := by
  have hat : ContinuousAt (fun δ : ℝ => codeM+δ) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hshift : Tendsto (fun δ : ℝ => codeM+δ) (𝓝[>] 0) (𝓝 codeM) := by
    have hs : Tendsto (fun δ : ℝ => codeM+δ) (𝓝 0) (𝓝 (codeM+(0 : ℝ))) := hat
    rw [add_zero] at hs
    exact hs.mono_left nhdsWithin_le_nhds
  have houter : Tendsto (sevenCoef n s) (𝓝 codeM) (𝓝 (sevenCoef n s codeM)) :=
    (sevenCoef_differentiableAt n s).continuousAt
  exact houter.comp hshift

private lemma criticalQuadSlope (h523 : M523) (h524 : M524) :
    Tendsto (fun δ : ℝ => sevenCoef 2 sevenThreshold (codeM+δ)/δ)
      (𝓝[>] 0) (𝓝 (deriv (sevenCoef 2 sevenThreshold) codeM)) := by
  let A := fun δ : ℝ => sevenCoef 2 sevenThreshold (codeM+δ)
  let K := deriv (sevenCoef 2 sevenThreshold) codeM
  have hA0 : sevenCoef 2 sevenThreshold codeM = 0 := (threshold_coeff_margin h523 h524).1
  have ha : HasDerivAt A K 0 := by
    have hd : HasDerivAt (sevenCoef 2 sevenThreshold) K (codeM+(0 : ℝ)) := by
      rw [add_zero]
      exact (sevenCoef_differentiableAt 2 sevenThreshold).hasDerivAt
    simpa [A,Function.comp_def] using hd.comp 0 capShift_deriv
  have hp := hasDerivAt_iff_tendsto_slope_zero.mp ha
  have hf : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  simpa only [A,hA0,add_zero,zero_add,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using hp.mono_left hf

lemma eventualStrictMargin (h523 : M523) (h524 : M524) {s : ℝ} (hs : sevenThreshold ≤ s)
    (C C₀ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ((sevenL+η)*δ)*sevenCoef 3 s (codeM+δ) + 6*remAllowance C C₀ δ <
        sevenCoef 2 s (codeM+δ) := by
  rcases lt_or_eq_of_le hs with hs' | he
  · refine ⟨1,one_pos,?_⟩
    have hshift : Tendsto (fun δ : ℝ => (sevenL+1)*δ) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (fun δ : ℝ => (sevenL+1)*δ) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hre : Tendsto (remAllowance C C₀) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (remAllowance C C₀) := by unfold remAllowance; fun_prop
      simpa [remAllowance] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun δ => ((sevenL+1)*δ)*sevenCoef 3 s (codeM+δ) +
        6*remAllowance C C₀ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul,mul_zero,add_zero] using
        ((hshift.mul (capCoef_tendsto 3 s)).add (tendsto_const_nhds.mul hre) :
          Tendsto _ _ (𝓝 (0 * sevenCoef 3 s codeM + 6 * 0)))
    exact hl.eventually_lt (capCoef_tendsto 2 s) (above_threshold_coeff_pos h523 hs').1
  · subst s
    let B := sevenCoef 3 sevenThreshold codeM
    let K := deriv (sevenCoef 2 sevenThreshold) codeM
    have hspec := threshold_coeff_margin h523 h524
    have hB : 0 < B := hspec.2.1
    have hK : sevenL*B < K := hspec.2.2
    let η := (K-sevenL*B)/(2*B)
    have hη : 0 < η := div_pos (sub_pos.mpr hK) (by positivity)
    have hηB : η*B = (K-sevenL*B)/2 := by
      dsimp only [η]
      field_simp [hB.ne']
    have hgood : (sevenL+η)*B < K := by nlinarith only [hK,hηB]
    exact ⟨η,hη,positiveGapMargin (criticalQuadSlope h523 h524)
      (capCoef_tendsto 3 sevenThreshold) (remAllowance_small C C₀) hgood⟩

end

end Sphere.Proofs.M529Work.Geo526
