import SphereWork.M732.Bands
import SphereWork.M732.Checker

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma peak_rv : rv peak = Qmax := by norm_num [rv,fac,peak,scale,Qmax]
lemma peak_pos : 0 < peak := by decide

lemma rv_div (x : ℤ) : rv x / Qmax = (x : ℝ) / (peak : ℝ) := by
  rw [← peak_rv,rv,rv,div_div_div_cancel_right₀ fac_ne]

lemma rv_tiny : rv 1 ≤ Qmax := by norm_num [rv,fac,scale,Qmax]

lemma half_upper (u : ℤ) : rv u/2 ≤ rv ((u+1)/2) := by
  have h : u ≤ (u+1)/2 + (u+1)/2 := by omega
  have h' := rv_le.mpr h
  rw [rv_add] at h'
  linarith only [h']

namespace Jet

lemma aLow_le (l : ℤ) (n : ℕ) : rv (aLow l n) ≤ (rv l/Qmax)^n := by
  apply (shrink_le _ (pow_pos peak_pos n)).trans
  rw [rv_mul_scale,rv_div,Int.cast_pow,Int.cast_pow,div_pow]

lemma aHigh_ge (u : ℤ) (n : ℕ) : (rv u/Qmax)^n ≤ rv (aHigh u n) := by
  have h := neg_le_neg (shrink_le (-(u^n*scale)) (pow_pos peak_pos n))
  rw [rv_neg,rv_mul_scale,Int.cast_pow,Int.cast_pow,neg_div,neg_neg] at h
  rw [aHigh,rv_neg,rv_div,div_pow]
  exact h

private lemma gain_scaled (x : ℤ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    rv ((m : ℤ)*x^(n-1)*scale^2) / ((peak^n : ℤ) : ℝ) = gain (rv x) n m := by
  rw [sq,← mul_assoc _ scale scale,rv_mul_scale]
  push_cast
  rw [gain,rv_div,div_pow]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hn,pow_succ]
  rw [← peak_rv,rv,fac]
  field_simp [show (peak : ℝ) ≠ 0 by exact_mod_cast peak_pos.ne',
    show (scale : ℝ) ≠ 0 by exact_mod_cast scale_pos.ne']

lemma rLow_le (l : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    rv (rLow l n) ≤ gain (rv l) n n := by
  exact (shrink_le _ (pow_pos peak_pos n)).trans_eq (gain_scaled _ hn _)

lemma rHigh_ge (u : ℤ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    gain (rv u) n m ≤ rv (rHigh u n m) := by
  have h := neg_le_neg (shrink_le (-((m : ℤ)*u^(n-1)*scale^2)) (pow_pos peak_pos n))
  rw [rv_neg,neg_div,neg_neg,gain_scaled _ hn] at h
  rw [rHigh,rv_neg]
  exact h

lemma aHigh_nonneg {u : ℤ} (hu : 0 ≤ rv u) (n : ℕ) : 0 ≤ rv (aHigh u n) :=
  (pow_nonneg (div_nonneg hu Qpos.le) _).trans (aHigh_ge _ _)

lemma rLow_nonneg {l : ℤ} (hl : 0 ≤ rv l) (n : ℕ) : 0 ≤ rv (rLow l n) := by
  have h := rv_nonneg.mp hl
  apply rv_nonneg.mpr
  exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg h _))
    (sq_nonneg _)) (pow_nonneg peak_pos.le _)

end Jet

end Sphere.Proofs.M732Work
