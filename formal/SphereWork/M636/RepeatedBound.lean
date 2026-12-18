import SphereWork.M636.RepeatedAffine
import SphereWork.M636.CertificatePolynomial
import SphereWork.M636.CoulombTangent

namespace Sphere.Work.M636
open scoped BigOperators

noncomputable def certB : ℝ := 710606437/10000000000
noncomputable def certBeta : ℝ := 59749831/6000000000

theorem repSquare_identity (x : ℝ) :
    repSquare x = certBeta^2 - 2*(1-x)*(repDelta x)^2 := by
  norm_num [repSquare, repDelta, certBeta, repSquareCoefficients,
    repDeltaCoefficients, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

theorem repBernstein_eval (m : Fin 9) (t : ℝ) :
    dc t 29 (fun i => (repBernstein m i : ℝ)) 0 =
      ∑ k : Fin 30, (repShiftCoefficients m k : ℝ)*t^k.val := by
  unfold repBernstein
  push_cast
  rw [dc_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [dc_scale, dc_monomial t 29 k.val (by omega)]

theorem rep_cover (x : ℝ) (hl : -(9/10:ℝ) ≤ x) (hu : x ≤ 1) :
    ∃ m : Fin 9, (repLower m : ℝ) ≤ x ∧ x ≤ (repUpper m : ℝ) := by
  by_cases h0 : x ≤ -(17/40 : ℝ)
  · exact ⟨0, by simpa [repLower, neg_div] using hl, by simpa [repUpper, neg_div] using h0⟩
  by_cases h1 : x ≤ (1/20 : ℝ)
  · exact ⟨1, by simpa [repLower, neg_div] using le_of_not_ge h0, by simpa [repUpper] using h1⟩
  by_cases h2 : x ≤ (21/40 : ℝ)
  · exact ⟨2, by simpa [repLower] using le_of_not_ge h1, by simpa [repUpper] using h2⟩
  by_cases h3 : x ≤ (61/80 : ℝ)
  · exact ⟨3, by simpa [repLower] using le_of_not_ge h2, by simpa [repUpper] using h3⟩
  by_cases h4 : x ≤ (141/160 : ℝ)
  · exact ⟨4, by simpa [repLower] using le_of_not_ge h3, by simpa [repUpper] using h4⟩
  by_cases h5 : x ≤ (301/320 : ℝ)
  · exact ⟨5, by simpa [repLower] using le_of_not_ge h4, by simpa [repUpper] using h5⟩
  by_cases h6 : x ≤ (1223/1280 : ℝ)
  · exact ⟨6, by simpa [repLower] using le_of_not_ge h5, by simpa [repUpper] using h6⟩
  by_cases h7 : x ≤ (621/640 : ℝ)
  · exact ⟨7, by simpa [repLower] using le_of_not_ge h6, by simpa [repUpper] using h7⟩
  exact ⟨8, by simpa [repLower] using le_of_not_ge h7, by simpa [repUpper] using hu⟩

theorem repSquare_nonneg (x : ℝ) (hl : -(9/10:ℝ) ≤ x) (hu : x ≤ 1) :
    0 ≤ repSquare x := by
  obtain ⟨m,h₀,h₁⟩ := rep_cover x hl hu
  let a : ℝ := repLower m
  let b : ℝ := repUpper m
  have hab : a < b := by
    have h : ∀ m, repLower m < repUpper m := by decide +kernel
    dsimp [a,b]
    exact_mod_cast h m
  let t := (x-a)/(b-a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hab.le)
  have ht₁ : t ≤ 1 := (div_le_one₀ (sub_pos.mpr hab)).2 (by linarith)
  have hax : x = a+(b-a)*t := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    <;> ring
  rw [hax, repShift_identity_exact, ← repBernstein_eval]
  rw [← dc_const t 0 29 0]
  apply dc_mono t ht₀ ht₁
  intro i hi
  simp only [Nat.zero_add]
  exact_mod_cast repBernstein_nonneg m ⟨i, by omega⟩

theorem repDelta_le (x : ℝ) (hl : -(9/10:ℝ) ≤ x) (hu : x < 1) :
    repDelta x ≤ certBeta*coulombDot x := by
  have h := repSquare_nonneg x hl hu.le
  rw [repSquare_identity] at h
  let y := Real.sqrt (2*(1-x))
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hysq : y^2 = 2*(1-x) := Real.sq_sqrt (by linarith)
  have hb : 0 ≤ certBeta := by norm_num [certBeta]
  have hsq : (repDelta x*y)^2 ≤ certBeta^2 := by
    rw [mul_pow,hysq]
    nlinarith
  have hp : repDelta x*y ≤ certBeta := by
    by_contra! hn
    have H := mul_pos (sub_pos.mpr hn) (show 0 < repDelta x*y + certBeta by linarith)
    nlinarith
  change repDelta x ≤ certBeta*y⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hy).2 hp

theorem solidCheb_square (e : ℝ) : ∀ n, solidCheb e (e^2) n = e^n
  | 0 => by simp [solidCheb]
  | 1 => by simp [solidCheb]
  | n+2 => by
    rw [solidCheb, solidCheb_square e (n+1), solidCheb_square e n]
    simp only [pow_succ]
    ring

theorem certBase_diagOne (t : ℝ) :
    certBase t t 1 = ∑ k : Fin 8, gramBlock k t t * (1-t^2)^k.val := by
  unfold certBase
  simp only [← pow_two t, ← pow_two (1-t^2), solidCheb_square]

theorem certBase_oneDiag (t : ℝ) :
    certBase 1 t t = gramBlock 0 1 t := by
  unfold certBase
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, solidCheb]

set_option maxHeartbeats 4000000 in
theorem repDelta_identity (t : ℝ) : certPoly 1 t t = certB + repDelta t := by
  unfold certPoly
  rw [certBase_swap t 1 t, certBase_oneDiag, certBase_diagOne]
  norm_num [certA, certB, repDelta, repDeltaCoefficients, gramBlock, certGram, cheb,
    solidCheb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

theorem repeated_bound (t : ℝ) (hl : -(9/10:ℝ) ≤ t) (hu : t < 1) :
    certPoly 1 t t ≤ certB + certBeta*coulombDot t := by
  rw [repDelta_identity]
  exact add_le_add_right (repDelta_le t hl hu) certB

end Sphere.Work.M636