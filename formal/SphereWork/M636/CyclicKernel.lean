import SphereWork.M636.HarmonicGram

namespace Sphere.Work.M636
open scoped BigOperators

theorem sum_rotate (G : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G j k i) =
      ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G i j k := by
  calc
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G j k i) =
        ∑ j : Fin 7, ∑ i : Fin 7, ∑ k : Fin 7, G j k i := Finset.sum_comm
    _ = ∑ j : Fin 7, ∑ k : Fin 7, ∑ i : Fin 7, G j k i := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

theorem sum_rotate' (G : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G k i j) =
      ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G i j k := by
  calc
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G k i j) =
        ∑ i : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7, G k i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7, G k i j := Finset.sum_comm

/-- The cyclic average uses the same sum over ordered triples as the
base-vertex PSD kernel. -/
theorem shifted_cyclic_sum (a : ℝ) (G : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, (a+(G i j k+G j k i+G k i j)/3))
      = 343*a + ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, G i j k := by
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, sum_rotate G, sum_rotate' G,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem shifted_cyclic_kernel_lower {κ : Type*} [Fintype κ]
    (a : ℝ) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (re im : Fin 7 → κ → Fin 7 → ℝ) (G : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hG : ∀ i j k, G i j k = ∑ p, w p*(re i p j*re i p k+im i p j*im i p k)) :
    343*a ≤ ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, (a+(G i j k+G j k i+G k i j)/3) := by
  rw [shifted_cyclic_sum]
  have h := sphereKernel_sum_nonneg w hw re im
  simp_rw [hG]
  linarith

end Sphere.Work.M636