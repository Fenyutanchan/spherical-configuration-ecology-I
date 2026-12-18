import SphereWork.M636.OriginalAssembly
import SphereWork.M636.RepeatedBound
import SphereWork.M636.DistinctTreeSound
import SphereWork.M636.DistinctRootEnclosure

namespace Sphere.Work.M636

attribute [local irreducible] certPoly initialA initialD checkDistinctCert

theorem distinctBound_from_replay
    (checked : checkDistinctCert 48 0 initialBox initialA initialD = true) :
    distinctPolynomialBound := by
  intro u v w huv hvw h
  obtain ⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩,⟨hw0,hw1⟩,hgram⟩ := h
  let param := fun t : ℝ => (t+9/10)/(41/50+9/10)
  have unit (t : ℝ) (h₀ : (-9/10 : ℝ) ≤ t) (h₁ : t ≤ 41/50) :
      0 ≤ param t ∧ param t ≤ 1 := by
    dsimp [param]
    constructor
    · apply div_nonneg (by linarith) (by norm_num)
    · apply (div_le_one₀ (by norm_num : (0:ℝ) < 41/50+9/10)).2
      linarith
  have hx := unit u hu0 hu1
  have hy := unit v hv0 hv1
  have hz := unit w hw0 hw1
  have ph (t : ℝ) :
      physical initialBox.x (param t) = t ∧ physical initialBox.y (param t) = t ∧
        physical initialBox.z (param t) = t := by
    norm_num [physical, initialBox, param]
    <;> ring
  have hA : (fixedScale : ℝ) * certPoly (physical initialBox.x (param u))
      (physical initialBox.y (param v)) (physical initialBox.z (param w)) ≤
      evalT8 initialA (param u) (param v) (param w) := by
    unfold evalT8
    exact initialA_upper (param u) (param v) (param w) hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
  have hD : (fixedScale : ℝ) * gramDet3 (physical initialBox.x (param u))
      (physical initialBox.y (param v)) (physical initialBox.z (param w)) ≤
      evalT8 initialD (param u) (param v) (param w) := by
    unfold evalT8
    exact initialD_upper (param u) (param v) (param w) hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
  rw [(ph u).1,(ph v).2.1,(ph w).2.2] at hA hD
  have hS : 0 < (fixedScale : ℝ) := by norm_num [fixedScale]
  have bvalid : BoxValid initialBox := by norm_num [BoxValid,AxisValid,initialBox]
  have ht := checkDistinctCert_sound 48 0 initialBox initialA initialD bvalid checked
    (param u) (param v) (param w) hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
    (by simpa only [(ph u).1,(ph v).2.1] using huv)
    (by simpa only [(ph v).2.1,(ph w).2.2] using hvw)
    ((mul_nonneg hS.le hgram).trans hD)
  rw [(ph u).1,(ph v).2.1,(ph w).2.2] at ht
  have he := hA.trans ht
  have halpha : (alphaRat : ℝ) = originalAlpha := by norm_num [alphaRat,originalAlpha]
  rw [mul_comm (alphaRat : ℝ) (fixedScale : ℝ),mul_assoc,halpha] at he
  exact (mul_le_mul_iff_right₀ hS).1 he

theorem m636_from_replay
    (checked : checkDistinctCert 48 0 initialBox initialA initialD = true) :
    Sphere.Tasks.M636 := by
  apply m636_of_polynomial_bounds (distinctBound_from_replay checked)
  simpa only [repeatedPolynomialBound,originalB,originalBeta,certB,certBeta,neg_div] using repeated_bound

end Sphere.Work.M636
