import SphereWork.M732.Powers

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Uniform estimates for all integral degrees in a closed band. -/

def Qmax : ℝ := 32/25
lemma Qpos : 0 < Qmax := by norm_num [Qmax]

def gain (x : ℝ) (n m : ℕ) : ℝ := (m : ℝ)*(x/Qmax)^(n-1)/Qmax

lemma gain_eq (x : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    gain x n m = (m : ℝ)*x^(n-1)/Qmax^n := by
  rw [gain,div_pow]
  conv_rhs => rhs; rw [← Nat.sub_add_cancel hn,pow_succ]
  field_simp [Qpos.ne',pow_ne_zero _ Qpos.ne']

private def rise (x : ℝ) (n : ℕ) := (n : ℝ)*x^(n-1)

private lemma rising {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hs : n ≤ ((n : ℝ)+1)*x) :
    rise x a ≤ rise x n := by
  induction n,han using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    push_cast at hs
    have h : n ≤ ((n : ℝ)+1)*x := by linarith only [hs,hu]
    apply (ih h).trans
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hx (n-1))
    rw [rise,rise,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show x^n=x*x^(n-1) by rw [← pow_succ',Nat.sub_add_cancel (ha.trans hn)]]
    linarith only [h']

private lemma falling {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    {n b : ℕ} (hn : 1 ≤ n) (hnb : n ≤ b) (hs : ((n : ℝ)+1)*x ≤ n) :
    rise x b ≤ rise x n := by
  induction b,hnb using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have h : ((b : ℝ)+1)*x ≤ b := by
      have h' : (n : ℝ) ≤ b := by exact_mod_cast hb
      have u := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h')
      linarith only [hs,u]
    refine le_trans ?_ ih
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hx (b-1))
    rw [rise,rise,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show x^b=x*x^(b-1) by rw [← pow_succ',Nat.sub_add_cancel (hn.trans hb)]]
    linarith only [h']

lemma gain_min {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ Qmax)
    {a n b : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) :
    min (gain x a a) (gain x b b) ≤ gain x n n := by
  have hlo := div_nonneg hx Qpos.le
  have hhi := (div_le_one Qpos).mpr hu
  rcases le_total (n : ℝ) (((n : ℝ)+1)*(x/Qmax)) with h|h
  · exact min_le_of_left_le (div_le_div_of_nonneg_right (rising hlo hhi ha han h) Qpos.le)
  · exact min_le_of_right_le
      (div_le_div_of_nonneg_right (falling hlo hhi (ha.trans han) hnb h) Qpos.le)

namespace Pulse

variable {p : Pulse} {x y : ℝ} {a n b : ℕ}

lemma lowA (h : p.Ok) (hx : 0 ≤ x) (hl : x ≤ p.v) (hn : n ≤ b) :
    (x/Qmax)^b ≤ p.A n / Qmax^n := by
  have hu : p.v ≤ Qmax := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h.2
  have hv := (div_le_one Qpos).mpr (hl.trans hu)
  apply (pow_le_pow_of_le_one (div_nonneg hx Qpos.le) hv hn).trans
  rw [div_pow]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hx hl n).trans (h.1.alow n))
    (pow_nonneg Qpos.le _)

lemma highA (h : p.Ok) (hl : p.v+|p.w| ≤ y) (hu : y ≤ Qmax) (hn : a ≤ n) :
    p.A n/Qmax^n ≤ (y/Qmax)^a := by
  have hy := (add_nonneg h.1.v0 (abs_nonneg _)).trans hl
  refine le_trans ?_ (pow_le_pow_of_le_one (div_nonneg hy Qpos.le) ((div_le_one Qpos).mpr hu) hn)
  rw [div_pow]
  exact div_le_div_of_nonneg_right (h.1.ahigh hl n) (pow_nonneg Qpos.le _)

lemma highB (h : p.Ok) (hl : p.v+|p.w| ≤ y) (hu : y ≤ Qmax) (hn : a ≤ n) :
    |p.B n| / Qmax^n ≤ (y/Qmax)^a/2 := by
  have hy := (add_nonneg h.1.v0 (abs_nonneg _)).trans hl
  have hp := pow_le_pow_of_le_one (div_nonneg hy Qpos.le) ((div_le_one Qpos).mpr hu) hn
  rw [div_pow] at hp
  refine le_trans ?_ (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2))
  rw [div_right_comm (y^n)]
  exact div_le_div_of_nonneg_right (h.1.bhigh hl n) (pow_nonneg Qpos.le _)

lemma lowR (h : p.Ok) (hx : 0 ≤ x) (hl : x ≤ p.v)
    (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) :
    min (gain x a a) (gain x b b) ≤ p.R n/Qmax^n := by
  have hu : p.v ≤ Qmax := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h.2
  apply (gain_min hx (hl.trans hu) ha han hnb).trans
  rw [gain_eq _ (ha.trans han)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg Qpos.le _)
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hl _) (by positivity)) (h.1.rlow n)

lemma highR (h : p.Ok) (hl : p.v+|p.w| ≤ y) (hu : y ≤ Qmax)
    (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) :
    p.R n/Qmax^n ≤ gain y a b := by
  have hy := (add_nonneg h.1.v0 (abs_nonneg _)).trans hl
  apply (div_le_div_of_nonneg_right (h.1.rhigh hl n) (pow_nonneg Qpos.le _)).trans
  rw [← gain_eq _ (ha.trans han),gain,gain]
  apply div_le_div_of_nonneg_right _ Qpos.le
  exact mul_le_mul (by exact_mod_cast hnb)
    (pow_le_pow_of_le_one (div_nonneg hy Qpos.le) ((div_le_one Qpos).mpr hu) (Nat.sub_le_sub_right han _))
    (pow_nonneg (div_nonneg hy Qpos.le) _) (by positivity)

end Pulse

end Sphere.Proofs.M732Work
