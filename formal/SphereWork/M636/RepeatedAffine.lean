import SphereWork.M636.RepeatedData

namespace Sphere.Work.M636
open scoped BigOperators

/-- Polynomial affine shift expressed using a kernel-efficient binomial. -/
def shiftCoefficient (n : ℕ) (p : Fin (n+1) → ℚ) (a d : ℚ) (j : Fin (n+1)) : ℚ :=
  ∑ i : Fin (n+1), p i*(Nat.fast_choose i.val j.val : ℚ)*
    a^(i.val-j.val)*d^j.val

theorem pow_affine_fin (n : ℕ) (i : Fin (n+1)) (a d t : ℝ) :
    (a+d*t)^i.val = ∑ j : Fin (n+1), (Nat.fast_choose i.val j.val : ℝ)*
      a^(i.val-j.val)*d^j.val*t^j.val := by
  simp only [← Nat.choose_eq_fast_choose]
  rw [add_comm a, add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun (k : ℕ) =>
    (i.val.choose k : ℝ)*a^(i.val-k)*d^k*t^k) (n+1)]
  calc
    _ = ∑ j ∈ Finset.range (i.val+1), (i.val.choose j : ℝ)*a^(i.val-j)*d^j*t^j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by
      apply Finset.sum_subset
      · exact Finset.range_mono i.isLt
      · intro j _ hj
        have hj' : i.val < j := by
          rw [Finset.mem_range] at hj
          omega
        simp [Nat.choose_eq_zero_of_lt hj']

theorem eval_affine_shift (n : ℕ) (p : Fin (n+1) → ℚ) (a d : ℚ) (t : ℝ) :
    (∑ i : Fin (n+1), (p i : ℝ)*((a:ℝ)+(d:ℝ)*t)^i.val) =
    ∑ j : Fin (n+1), (shiftCoefficient n p a d j : ℝ)*t^j.val := by
  simp_rw [pow_affine_fin n, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold shiftCoefficient
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem repShift_data (m : Fin 9) (k : Fin 30) :
    repShiftCoefficients m k =
      shiftCoefficient 29 repSquareCoefficients (repLower m) (repUpper m-repLower m) k := by
  have h : ∀ (m : Fin 9) (k : Fin 30),
      repShiftCoefficients m k =
        shiftCoefficient 29 repSquareCoefficients (repLower m) (repUpper m-repLower m) k := by
    decide +kernel
  exact h m k

/-- The nine affine identities, each linking a concrete normalized
polynomial from the certificate to the original squared Coulomb margin. -/
theorem repShift_identity_exact (m : Fin 9) (t : ℝ) :
    repSquare ((repLower m : ℝ) + ((repUpper m : ℝ) - (repLower m : ℝ))*t) =
      ∑ k : Fin 30, (repShiftCoefficients m k : ℝ)*t^k.val := by
  simp only [repSquare, repShift_data]
  exact_mod_cast eval_affine_shift 29 repSquareCoefficients
    (repLower m) (repUpper m-repLower m) t

end Sphere.Work.M636