import SphereWork.M732.Numbers
import SphereTasks.Part7
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Soundness of the fixed-point primitives, including signed division. -/

def fac : ℝ := (scale : ℝ)
def rv (a : ℤ) : ℝ := (a : ℝ) / fac

lemma scale_pos : 0 < scale := by decide
lemma fac_pos : 0 < fac := by unfold fac; exact_mod_cast scale_pos
lemma fac_ne : fac ≠ 0 := fac_pos.ne'

@[simp] lemma rv_zero : rv 0 = 0 := by simp [rv]
@[simp] lemma rv_scale : rv scale = 1 := div_self fac_ne
@[simp] lemma rv_add (a b : ℤ) : rv (a+b) = rv a + rv b := by simp [rv, add_div]
@[simp] lemma rv_sub (a b : ℤ) : rv (a-b) = rv a - rv b := by simp [rv, sub_div]
@[simp] lemma rv_neg (a : ℤ) : rv (-a) = -rv a := by simp [rv, neg_div]

@[simp] lemma rv_le {a b : ℤ} : rv a ≤ rv b ↔ a ≤ b := by
  simp [rv, div_le_div_iff_of_pos_right fac_pos]
@[simp] lemma rv_lt {a b : ℤ} : rv a < rv b ↔ a < b := by
  simp [rv, div_lt_div_iff_of_pos_right fac_pos]
@[simp] lemma rv_nonneg {a : ℤ} : 0 ≤ rv a ↔ 0 ≤ a := by
  exact (show rv 0 = 0 from rv_zero) ▸ (rv_le (a := 0) (b := a))
@[simp] lemma rv_pos {a : ℤ} : 0 < rv a ↔ 0 < a := by
  exact (show rv 0 = 0 from rv_zero) ▸ (rv_lt (a := 0) (b := a))
@[simp] lemma rv_min (a b : ℤ) : rv (min a b) = min (rv a) (rv b) :=
  Monotone.map_min (fun _ _ h => rv_le.mpr h : Monotone rv)
@[simp] lemma rv_max (a b : ℤ) : rv (max a b) = max (rv a) (rv b) :=
  Monotone.map_max (fun _ _ h => rv_le.mpr h : Monotone rv)
@[simp] lemma rv_size (a : ℤ) : rv (size a) = |rv a| := by simp [size, abs_eq_max_neg]

lemma rv_mul_r (a b : ℤ) : rv (a*b) = rv a * b := by
  unfold rv
  push_cast
  ring

lemma rv_mul_l (a b : ℤ) : rv (a*b) = (a : ℝ) * rv b := by
  rw [mul_comm, rv_mul_r, mul_comm]

lemma rv_mul (a b : ℤ) : rv (a*b) = rv a * rv b * fac := by
  rw [rv_mul_r, show rv b = (b : ℝ)/fac from rfl]
  field_simp [fac_ne]

@[simp] lemma rv_scale_mul (a : ℤ) : rv (scale*a) = (a : ℝ) := by rw [rv_mul_r, rv_scale, one_mul]
@[simp] lemma rv_mul_scale (a : ℤ) : rv (a*scale) = (a : ℝ) := by rw [mul_comm, rv_scale_mul]

lemma floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ a / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma floor_ge (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b : ℤ) : ℝ) + 1 := by
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

lemma shrink_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    rv (a / b) ≤ rv a / b := by
  unfold rv
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (floor_le a hb) fac_pos.le

lemma shrink_ge (a : ℤ) {b : ℤ} (hb : 0 < b) :
    rv a / b ≤ rv (a / b) + rv 1 := by
  unfold rv
  rw [div_right_comm (a : ℝ), ← add_div, Int.cast_one]
  exact div_le_div_of_nonneg_right (floor_ge a hb) fac_pos.le

lemma shrink_err (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |rv a / b - rv (a / b)| ≤ rv 1 := by
  have h := shrink_le a hb
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [shrink_ge a hb]

lemma down_le (x : ℤ) {y : ℤ} (hy : 0 < y) : rv (down x y) ≤ rv x / rv y := by
  refine (shrink_le (x*scale) hy).trans ?_
  rw [rv_mul_scale, rv, rv, div_div_div_cancel_right₀ fac_ne]

lemma up_ge (x : ℤ) {y : ℤ} (hy : 0 < y) : rv x / rv y ≤ rv (up x y) := by
  simpa [up, neg_div] using neg_le_neg (down_le (-x) hy)

lemma prodLo_le (x y : ℤ) : rv (prodLo x y) ≤ rv x * rv y := by
  refine (shrink_le (x*y) scale_pos).trans ?_
  rw [rv_mul, show (scale : ℝ) = fac from rfl, mul_div_cancel_right₀ _ fac_ne]

lemma prodHi_ge (x y : ℤ) : rv x * rv y ≤ rv (prodHi x y) := by
  simpa [prodHi] using neg_le_neg (prodLo_le (-x) y)

lemma rootLo_le (n : ℤ) : rv (rootLo n) ≤ Real.sqrt (rv n) := by
  by_cases hn : 0 ≤ n
  · have h₁ : 0 ≤ rv (rootLo n) := rv_nonneg.mpr (Int.natCast_nonneg _)
    rw [Real.le_sqrt h₁ (rv_nonneg.mpr hn)]
    have h : rootLo n * rootLo n ≤ n * scale := by
      rw [← Int.toNat_of_nonneg (mul_nonneg hn scale_pos.le)]
      unfold rootLo
      exact_mod_cast Nat.sqrt_le (n*scale).toNat
    have h' := rv_le.mpr h
    rw [rv_mul, rv_mul_r] at h'
    rw [sq]
    exact (mul_le_mul_iff_left₀ fac_pos).mp h'
  · have h := Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) scale_pos.le)
    simp [rootLo, h]

lemma rootHi_ge (n : ℤ) : Real.sqrt (rv n) ≤ rv (rootHi n) := by
  apply Real.sqrt_le_iff.mpr
  have h : n * scale ≤ rootHi n * rootHi n := by
    refine le_trans (Int.le_max_left _ 0) ?_
    rw [← Int.ofNat_toNat]
    unfold rootHi rootLo
    exact_mod_cast (Nat.lt_succ_sqrt (n*scale).toNat).le
  refine ⟨rv_nonneg.mpr (add_nonneg (Int.natCast_nonneg _) (by decide)), ?_⟩
  have h' := rv_le.mpr h
  rw [rv_mul_r, rv_mul] at h'
  rw [sq]
  exact (mul_le_mul_iff_left₀ fac_pos).mp h'

end Sphere.Proofs.M732Work
