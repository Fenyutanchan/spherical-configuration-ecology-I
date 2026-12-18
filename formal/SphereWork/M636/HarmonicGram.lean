import SphereSpace

namespace Sphere.Work.M636

open scoped BigOperators

/-- Weighted rank-one factors give a nonnegative ordered-pair sum.
This is the algebraic core for one base vertex and one harmonic. -/
theorem harmonicGram_sum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (weight : κ → ℝ) (hweight : ∀ k, 0 ≤ weight k)
    (re im : κ → ι → ℝ) :
    0 ≤ ∑ k, weight k * (∑ i, ∑ j,
      (re k i * re k j + im k i * im k j)) := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (hweight k)
  have sqsum (f : ι → ℝ) :
      (∑ i, ∑ j, f i * f j) = (∑ i, f i) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, sqsum]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The same certificate written in the geometrically natural order:
first fix the base vertex, then sum over the other two vertices. -/
theorem sphereKernel_sum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (weight : κ → ℝ) (hweight : ∀ k, 0 ≤ weight k)
    (re im : ι → κ → ι → ℝ) :
    0 ≤ ∑ b, ∑ i, ∑ j, ∑ k, weight k *
      (re b k i * re b k j + im b k i * im b k j) := by
  apply Finset.sum_nonneg
  intro b _
  have h := harmonicGram_sum_nonneg weight hweight (re b) (im b)
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ι))] at h
  exact h


end Sphere.Work.M636
