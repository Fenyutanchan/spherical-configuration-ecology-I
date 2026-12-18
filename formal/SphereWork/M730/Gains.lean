import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
We measure the difference from a reference edge of shifted length b in units
of the derivative of the power at b. The resulting quantity increases with
the exponent. This includes the part of the interval below b.
-/

def gain (n : ℕ) (b x : ℝ) : ℝ := (x ^ n - b ^ n) / (n * b ^ (n - 1))

private theorem step_aux {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ ((n : ℝ) * x - n - 1) * x ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h : 0 ≤ ((n : ℝ) + 1) * (x - 1)^2 * x^n := by positivity
    linear_combination ih + h

private theorem gain_eq {b : ℝ} (hb : 0 < b) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gain n b x = b * (((x / b) ^ n - 1) / n) := by
  unfold gain
  have h : b ^ n = b ^ (n - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [div_pow, h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

theorem gain_mono {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) : gain a b x ≤ gain n b x := by
  induction n, han using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    apply ih.trans
    have hn := ha.trans h
    rw [gain_eq hb _ hn, gain_eq hb _ (Nat.le_succ_of_le hn)]
    apply mul_le_mul_of_nonneg_left _ hb.le
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn' (by positivity), pow_succ]
    push_cast
    linear_combination step_aux (div_nonneg hx hb.le) n

theorem gain_tangent {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    x - b ≤ gain n b x := by
  simpa [gain] using gain_mono hb hx le_rfl hn

/-- Unnormalised second divided difference of the power at 1. -/
def curve (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => n + t * curve t n

theorem curve_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ curve t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [curve]; positivity

theorem curve_mono {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) (n : ℕ) :
    curve t n ≤ curve u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [curve, curve]
    exact add_le_add_right (mul_le_mul hu ih (curve_nonneg ht n) (ht.trans hu)) _

theorem curve_eq (x : ℝ) (n : ℕ) :
    x^n - 1 = n * (x - 1) + curve x n * (x - 1)^2 := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    rw [pow_succ, curve]
    push_cast
    linear_combination x * ih

theorem gain_curve {b x t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hx : t*b ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    x - b + curve t n / (n*b) * (x - b)^2 ≤ gain n b x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm := curve_mono ht ((le_div_iff₀ hb).mpr hx) n
  rw [gain_eq hb _ hn, curve_eq]
  calc
    _ ≤ x - b + curve (x/b) n / (n*b) * (x - b)^2 := by
      gcongr
    _ = _ := by field_simp

/-- Keep the full second-order contribution of an opposite pair. -/
private theorem pair_aux (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    c ^ (n+1) + ((n : ℝ)+1) * n / 2 * c ^ (n-1) * t^2 ≤
      ((c+t)^(n+1) + (c-t)^(n+1)) / 2 ∧
    ((n : ℝ)+1) * c^n * t^2 ≤
      t * ((c+t)^(n+1) - (c-t)^(n+1)) / 2 := by
  induction n with
  | zero => constructor <;> norm_num; linarith
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have he : (n : ℝ) * c ^ (n-1) * c = n * c ^ n := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.succ_sub_one, pow_succ, mul_assoc]
    have h₃ : c ^ (n+1) ≤ ((c+t)^(n+1) + (c-t)^(n+1)) / 2 :=
      le_trans (le_add_of_nonneg_right (by positivity)) h₁
    rw [Nat.succ_sub_one, pow_succ (c+t) (n+1), pow_succ (c-t) (n+1),
      pow_succ c (n+1)]
    push_cast
    constructor
    · linear_combination c * h₁ + h₂ - (((n : ℝ)+1) / 2 * t^2) * he
    · rw [pow_succ c n] at h₃ ⊢
      linear_combination c * h₂ + t^2 * h₃

theorem pair_lower (t : ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    c ^ n + (n : ℝ) * (n-1) / 2 * c ^ (n-2) * t^2 ≤
      ((c+t)^n + (c-t)^n) / 2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact (pair_aux t hc n).1

def pairGain (n : ℕ) (b c t : ℝ) : ℝ :=
  (gain n b (c+t) + gain n b (c-t)) / 2

theorem gain_pair {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    gain n b c + ((n : ℝ)-1)/(2*b) * (c/b)^(n-2) * t^2 ≤ pairGain n b c t := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  unfold pairGain gain
  have he : b ^ (n-1) = b ^ (n-2) * b := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [he, div_pow]
  field_simp
  linear_combination 2 * pair_lower t hc (by omega : 1 ≤ n)

end Sphere.Proofs.M730Work
