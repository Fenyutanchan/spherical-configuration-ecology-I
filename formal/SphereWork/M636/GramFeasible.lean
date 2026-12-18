import SphereWork.M636.TangentGeometry

namespace Sphere.Work.M636
open scoped RealInnerProductSpace

def gramDet3 (u v w : ℝ) : ℝ := 1+2*u*v*w-u^2-v^2-w^2

/-- Fully algebraic Gram-determinant feasibility, including dependent or
repeated vertices. The determinant is the squared projected area. -/
theorem gramDet3_unit_nonneg (b x y : Sphere.E)
    (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ gramDet3 ⟪b,x⟫ ⟪b,y⟫ ⟪x,y⟫ := by
  obtain ⟨z,hz⟩ := exists_tangent_coordinates b hb
  have h₀ := hz x y
  have h₁ := hz x x
  have h₂ := hz y y
  rw [real_inner_self_eq_norm_sq, hx] at h₁
  rw [real_inner_self_eq_norm_sq, hy] at h₂
  simp only [one_pow, ← pow_two] at h₁ h₂
  rw [show gramDet3 ⟪b,x⟫ ⟪b,y⟫ ⟪x,y⟫ =
    (1-⟪b,x⟫^2)*(1-⟪b,y⟫^2) - (⟪x,y⟫-⟪b,x⟫*⟪b,y⟫)^2 by
      unfold gramDet3
      ring]
  rw [← h₀, ← h₁, ← h₂]
  rw [show ((z x).re^2+(z x).im^2)*((z y).re^2+(z y).im^2) -
      ((z x).re*(z y).re+(z x).im*(z y).im)^2 =
      ((z x).re*(z y).im-(z x).im*(z y).re)^2 by ring]
  exact sq_nonneg _

/-- Distinct unit vectors produce strictly nonsingular Coulomb arguments,
without requiring the whole triple to have positive Gram determinant. -/
theorem unit_inner_range (x y : Sphere.E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ y) : -(1 : ℝ) ≤ ⟪x,y⟫ ∧ ⟪x,y⟫ < 1 := by
  have ha := norm_add_sq_real x y
  have hs := norm_sub_sq_real x y
  rw [hx, hy] at ha hs
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  constructor
  · nlinarith [sq_nonneg ‖x+y‖]
  · nlinarith


end Sphere.Work.M636