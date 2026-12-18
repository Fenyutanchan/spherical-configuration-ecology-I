import SphereWork.M636.Bernstein

namespace Sphere.Work.M636

/-- Pascal's identity for the binomial-coefficient basis, after one
de Casteljau interpolation step. -/
theorem dcStep_choose (t : ℝ) (k : ℕ) :
    dcStep t (fun i => (i.choose (k+1) : ℝ)) =
      fun i => 1*(i.choose (k+1) : ℝ) + t*(Nat.choose i k : ℝ) := by
  funext i
  simp only [dcStep, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- Algebraic soundness of the root coefficient conversion:
the de Casteljau polynomial with coefficients C(i,k) is C(n,k) t^k. -/
theorem dc_choose_zero (t : ℝ) (n k : ℕ) :
    dc t n (fun i => (Nat.choose i k : ℝ)) 0 = (n.choose k : ℝ)*t^k := by
  induction n generalizing k with
  | zero => cases k <;> simp [dc]
  | succ n ih =>
    cases k with
    | zero => simp [dc_const]
    | succ k =>
      rw [dc, dcStep_choose, dc_linear, ih, ih, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

/-- Dividing by a nonzero degree-dependent binomial coefficient turns
the preceding table into a monomial converter. -/
theorem dc_monomial (t : ℝ) (n k : ℕ) (hk : k ≤ n) :
    dc t n (fun i => (Nat.choose i k : ℝ)/(n.choose k : ℝ)) 0 = t^k := by
  have hp : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have rwfun : (fun i => (Nat.choose i k : ℝ)/(n.choose k : ℝ)) =
      fun i => (n.choose k : ℝ)⁻¹*(Nat.choose i k : ℝ) + 0*(Nat.choose i k : ℝ) := by
    funext i
    simp [div_eq_mul_inv, mul_comm]
  rw [rwfun, dc_linear, dc_choose_zero, zero_mul, add_zero,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hp), one_mul]

end Sphere.Work.M636