import SphereWork.M730.Powers

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-- The excess in the one-step power inequality, including the factor n. -/
def delta (n : ℕ) (b x : ℝ) :=
  ((n:ℝ)*x - (n+1:ℝ)*b)*x^n + b^(n+1)

theorem delta_succ (n : ℕ) (b x : ℝ) :
    delta (n+1) b x = b*delta n b x + (n+1:ℝ)*(x-b)^2*x^n := by
  unfold delta
  push_cast
  rw [pow_succ x,pow_succ b (n+1)]
  ring

theorem delta_ge {x b : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ b) (n : ℕ) :
    (x-b)^2 ≤ delta (n+1) b x := by
  induction n with
  | zero =>
    norm_num [delta]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [delta_succ]
    have h₀ : 0 ≤ delta (n+1) b x := (sq_nonneg _).trans ih
    exact ih.trans ((le_mul_of_one_le_left h₀ hb).trans (le_add_of_nonneg_right (by positivity)))

theorem delta_nonneg {x b : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ delta n b x := by
  obtain _|n := n
  · omega
  · exact (sq_nonneg _).trans (delta_ge hx hb n)

namespace Bottom

def a := baseA 0.265
def b := baseB 0.265
def r := b/a
def z := 1.28/a

theorem band : Band 0.265 := ⟨le_rfl,by norm_num⟩
theorem aval : a = 1.265 := by norm_num [a,baseA]
theorem bval : 1.2547 ≤ b ∧ b ≤ 1.25473 := by
  unfold b baseB
  constructor <;> linarith only [qrange.1,qrange.2]
theorem apos : 0 < a := band.a
theorem bpos : 0 < b := band.b
theorem a1 : 1 ≤ a := by linarith [aval]
theorem b1 : 1 ≤ b := by linarith [bval.1]
theorem rval : 0.991876 ≤ r ∧ r ≤ 0.991877 := by
  unfold r b baseB
  rw [le_div_iff₀ apos,div_le_iff₀ apos]
  constructor <;> linarith only [qrange.1,qrange.2,aval]
theorem zval : 1.011857 ≤ z := by
  unfold z
  rw [le_div_iff₀ apos]
  linarith [aval]

private theorem r_pow (k : ℕ) : (1+0.00812*k)*r^k ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h : (1+0.00812*((k:ℝ)+1))*r ≤ 1+0.00812*k := by
      nlinarith only [rval.2,Nat.cast_nonneg (α := ℝ) k]
    have hr : 0 ≤ r := by linarith [rval.1]
    rw [mul_comm (r^k),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hr k)).trans ih

private theorem z_pow (k : ℕ) : 1+0.01185*k ≤ z^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    refine le_trans ?_ (mul_le_mul ih zval (by norm_num)
      (pow_nonneg (by linarith [zval]) _))
    linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem z_lower (k : ℕ) : 1.802*(1+0.01185*k) ≤ z^(50+k) := by
  rw [pow_add]
  have h : 1.802 ≤ z^50 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) zval 50)
  exact mul_le_mul h (z_pow k) (by positivity) (by linarith)

theorem r_upper (k : ℕ) : r^(50+k+1) ≤ 0.660/(1+0.00812*k) := by
  rw [show 50+k+1 = 51+k by omega,pow_add,le_div_iff₀ (by positivity)]
  have h : r^51 ≤ 0.660 :=
    le_trans (pow_le_pow_left₀ (by linarith [rval.1]) rval.2 51) (by norm_num)
  rw [mul_assoc,mul_comm (r^k)]
  exact (mul_le_of_le_one_right (pow_nonneg (by linarith [rval.1]) _) (r_pow k)).trans h

end Bottom

end MatrixBound

end Sphere.Proofs.M730Work
