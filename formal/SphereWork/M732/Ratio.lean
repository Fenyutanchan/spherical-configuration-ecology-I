import SphereWork.M732.Powers

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Comparison of the divided difference with the even part.
    No division by the actual width is necessary, even at a coincident pair. -/

namespace Pulse

variable {p q : Pulse}

lemma Sound.step (h : p.Sound) (n : ℕ) :
    p.A (n+1)*p.R n ≤ p.R (n+1)*p.A n := by
  have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (h.rnonneg n)) (h.rw n) 2
  rw [mul_pow,sq_abs] at hs
  rw [A_next,B_eq,R]
  linarith only [hs]

lemma Sound.compare (h : p.Sound) (k : q.Sound) (hv : p.v ≤ q.v) (hw : |p.w| ≤ |q.w|) (n : ℕ) :
    p.A n*q.R n ≤ p.R n*q.A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : p.w^2 ≤ q.w^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
    have e₁ : p.w^2 ≤ p.v*q.v := by
      rw [← sq_abs,sq]
      exact mul_le_mul h (h.trans hv) (abs_nonneg _) h.v0
    have e₂ : p.w^2*p.R n*q.R n ≤ p.A n*q.A n := by
      have u := mul_le_mul_of_nonneg_right hw (k.rnonneg n)
      have v := mul_le_mul (h.rw n) (u.trans (k.rw n))
        (mul_nonneg (abs_nonneg _) (k.rnonneg n)) (h.anonneg n)
      rw [show p.w^2*p.R n*q.R n = (|p.w| * p.R n) * (|p.w| * q.R n) by
        rw [← sq_abs];ring]
      exact v
    have h₁ := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr e₂)
    have h₂ := mul_nonneg (sub_nonneg.mpr e₁) (sub_nonneg.mpr ih)
    have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr e) (k.rnonneg n)) (h.rnonneg (n+1))
    rw [R] at h₃
    rw [A_next,A_next,B_eq,B_eq,R,R]
    linarith only [h₁,h₂,h₃]

lemma Sound.propagate (h : p.Sound) (hv : 0 < p.v) {m n : ℕ} (hmn : m ≤ n)
    {x : ℝ} (hx : x*p.A m ≤ p.R m) : x*p.A n ≤ p.R n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih =>
    have hp := (pow_pos hv n).trans_le (h.alow n)
    apply (mul_le_mul_iff_left₀ hp).mp
    have t := mul_le_mul_of_nonneg_left ih (h.anonneg (n+1))
    linarith only [h.step n,t]

lemma Sound.ratio (h : p.Sound) (k : q.Sound) (hk : 0 < q.v)
    (hv : p.v ≤ q.v) (hw : |p.w| ≤ |q.w|) {m n : ℕ} (hmn : m ≤ n)
    {x : ℝ} (hx : x*q.A m ≤ q.R m) : x*p.A n ≤ p.R n := by
  have hp := (pow_pos hk n).trans_le (k.alow n)
  apply (mul_le_mul_iff_left₀ hp).mp
  have t := mul_le_mul_of_nonneg_left (k.propagate hk hmn hx) (h.anonneg n)
  linarith only [h.compare k hv hw n,t]

end Pulse

end Sphere.Proofs.M732Work
