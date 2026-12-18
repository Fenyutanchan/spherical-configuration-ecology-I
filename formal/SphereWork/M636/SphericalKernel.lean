import SphereWork.M636.TangentGeometry
import SphereWork.M636.CyclicKernel

namespace Sphere.Work.M636
open scoped RealInnerProductSpace BigOperators

/-- Positivity of the actual spherical triples polynomial in diagonal Gram
coordinates. The index κ can enumerate both harmonic degree and one LDL
factor; the scalar feature can be any univariate polynomial of the base
inner product. There is no generic-position hypothesis. -/
theorem spherical_harmonic_kernel {κ : Type*} [Fintype κ]
    (X : Sphere.Points 7) (hX : ∀ i, ‖X i‖ = 1)
    (a : ℝ) (d : κ → ℕ) (w : κ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (v : Fin 7 → κ → Fin 7 → ℝ) (G : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hG : ∀ b i j, G b i j = ∑ p, w p*(v b p i*v b p j) *
      solidCheb (⟪X i,X j⟫ - ⟪X b,X i⟫ * ⟪X b,X j⟫)
        ((1-⟪X b,X i⟫^2)*(1-⟪X b,X j⟫^2)) (d p)) :
    343*a ≤ ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      (a+(G i j k+G j k i+G k i j)/3) := by
  classical
  have h := fun i => exists_tangent_harmonics (X i) (hX i)
  choose z hz using h
  apply shifted_cyclic_kernel_lower a w hw
    (fun b p i => v b p i*(z b (X i)^d p).re)
    (fun b p i => v b p i*(z b (X i)^d p).im)
  intro b i j
  rw [hG]
  apply Finset.sum_congr rfl
  intro p _
  rw [hz b (X i) (X j) (hX i) (hX j) (d p)]
  ring


end Sphere.Work.M636