import SphereWork.M730.Step

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


namespace Bottom

private theorem poly (k : ℝ) (hk : 0 ≤ k) :
    7*(0.660/(1+0.00812*k)) ≤
      8*((50+k+1)*0.991876 - (50+k)) +
        ((50+k)*1.011857 - (50+k+1)*0.991877)*(1.802*(1+0.01185*k)) := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : 0 ≤ 0.078243646 + 0.00931380081062*k +
      0.000192499112729412*k^2 + 0.00000346437303912*k^3 := by positivity
  linear_combination h

theorem factor_pos {n : ℕ} (hn : 50 ≤ n) : 0 ≤ (n:ℝ)*1.28 - (n+1:ℝ)*b := by
  have h : 50 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith only [h,bval.2]

theorem norm_gap (k : ℕ) :
    0 ≤ 8*((((50+k:ℕ):ℝ)+1)*r - (50+k:ℕ)) - 7*r^(50+k+1) +
      (((50+k:ℕ):ℝ)*z-(((50+k:ℕ):ℝ)+1)*r)*z^(50+k) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have h₁ : ((50+k:ℕ):ℝ)*1.011857 - (((50+k:ℕ):ℝ)+1)*0.991877 ≤
      ((50+k:ℕ):ℝ)*z-(((50+k:ℕ):ℝ)+1)*r :=
    sub_le_sub (mul_le_mul_of_nonneg_left zval (by positivity))
      (mul_le_mul_of_nonneg_left rval.2 (by positivity))
  have h₂ : 0 ≤ ((50+k:ℕ):ℝ)*1.011857 - (((50+k:ℕ):ℝ)+1)*0.991877 := by
    push_cast
    linarith
  have hp := mul_le_mul h₁ (z_lower k) (by positivity) (h₂.trans h₁)
  have hr := mul_le_mul_of_nonneg_left rval.1 (by positivity : 0 ≤ ((50+k:ℕ):ℝ)+1)
  have hu := r_upper k
  push_cast at hp hr ⊢
  linarith only [hp,hr,hu,poly k hk]

theorem gap {n : ℕ} (hn : 50 ≤ n) :
    0 ≤ 8*((n+1:ℝ)*b - n*a)*a^n - 7*b^(n+1) +
      ((n:ℝ)*1.28-(n+1:ℝ)*b)*(1.28:ℝ)^n := by
  have h : 0 ≤ 8*((n+1:ℝ)*r - n) - 7*r^(n+1) +
      ((n:ℝ)*z-(n+1:ℝ)*r)*z^n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk]
    exact norm_gap k
  have ha := apos
  have hr : a*r = b := by unfold r; field_simp
  have hz : a*z = 1.28 := by unfold z; field_simp
  have hx : a^(n+1)*r^(n+1) = b^(n+1) := by rw [← mul_pow,hr]
  have hy : a^n*z^n = (1.28:ℝ)^n := by rw [← mul_pow,hz]
  apply le_trans (mul_nonneg (pow_nonneg ha.le (n+1)) h)
  apply le_of_eq
  rw [mul_add,mul_sub,mul_left_comm (a^(n+1)) 7,hx]
  rw [pow_succ a]
  linear_combination (8*((n:ℝ)+1)*a^n - ((n:ℝ)+1)*a^n*z^n)*hr +
    ((n:ℝ)*a^n*z^n)*hz + ((n:ℝ)*1.28-((n:ℝ)+1)*b)*hy

end Bottom

end MatrixBound

end Sphere.Proofs.M730Work
