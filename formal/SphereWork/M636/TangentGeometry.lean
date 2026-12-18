import SphereWork.M636.SolidCheb

namespace Sphere.Work.M636

open scoped RealInnerProductSpace BigOperators

/-- Orthogonal projection to the plane perpendicular to a unit vector,
written as complex coordinates. The coordinate proof is valid on the
degenerate (collinear) locus as well. -/
theorem exists_tangent_coordinates (b : Sphere.E) (hb : ‖b‖ = 1) :
    ∃ z : Sphere.E → ℂ, ∀ x y : Sphere.E,
    (z x).re * (z y).re + (z x).im * (z y).im =
      ⟪x,y⟫ - ⟪b,x⟫ * ⟪b,y⟫ := by
  classical
  let s : Set (Fin 3) := {0}
  let v : Fin 3 → Sphere.E := fun _ => b
  have hOrtho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := Set.mem_singleton_iff.mp i.property
    have hj : j.val = 0 := Set.mem_singleton_iff.mp j.property
    have e : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    rw [if_pos rfl]
    change ⟪b,b⟫ = 1
    rw [real_inner_self_eq_norm_sq, hb]
    norm_num
  obtain ⟨B,hB⟩ := hOrtho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Sphere.E = Fintype.card (Fin 3) by
      exact finrank_euclideanSpace)
  have hB₀ : B 0 = b := hB 0 (by simp [s])
  refine ⟨fun x => Complex.mk ⟪B 1,x⟫ ⟪B 2,x⟫, ?_⟩
  intro x y
  have h := B.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three] at h
  rw [hB₀, real_inner_comm b x, real_inner_comm (B 1) x,
    real_inner_comm (B 2) x] at h
  change ⟪B 1,x⟫ * ⟪B 1,y⟫ + ⟪B 2,x⟫ * ⟪B 2,y⟫ =
    ⟪x,y⟫ - ⟪b,x⟫ * ⟪b,y⟫
  linarith

/-- All configurations of unit vectors supply the homogeneous polynomial
solid harmonics used in the certificate. Values depend only on the
three pairwise inner products. -/
theorem exists_tangent_harmonics (b : Sphere.E) (hb : ‖b‖ = 1) :
    ∃ z : Sphere.E → ℂ, ∀ (x y : Sphere.E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ n,
    solidCheb (⟪x,y⟫ - ⟪b,x⟫ * ⟪b,y⟫)
      ((1-⟪b,x⟫^2)*(1-⟪b,y⟫^2)) n =
      (z x ^ n).re * (z y ^ n).re + (z x ^ n).im * (z y ^ n).im := by
  obtain ⟨z,hz⟩ := exists_tangent_coordinates b hb
  refine ⟨z, fun x y hx hy n => ?_⟩
  have hhx := hz x x
  have hhy := hz y y
  rw [real_inner_self_eq_norm_sq, hx] at hhx
  rw [real_inner_self_eq_norm_sq, hy] at hhy
  simp only [one_pow, ← pow_two] at hhx hhy
  rw [← hhx, ← hhy, ← hz]
  exact solidCheb_planar (z x) (z y) n


end Sphere.Work.M636