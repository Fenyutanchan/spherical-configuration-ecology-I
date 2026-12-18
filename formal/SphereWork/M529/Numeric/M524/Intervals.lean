import SphereWork.M529.Numeric.M524.ExpIVBase

namespace Sphere.Work.M524

noncomputable section
open Sphere.Work.M524.Reused

/-- Outward-rounded reciprocal, used only when the input enclosure is
strictly positive. Scaling inherited from the checked M523 intervals. -/
def ivRecip (a : IV) : IV :=
  (idivDn (S_val*S_val) a.2, idivUp (S_val*S_val) a.1)

lemma inIV_recip {a : IV} {x : ℝ} (hx : InIV a x) (ha : 0 < a.1) (hb : 0 < a.2) :
    InIV (ivRecip a) x⁻¹ := by
  have hla : 0 < (a.1 : ℝ) := by exact_mod_cast ha
  have hlb : 0 < (a.2 : ℝ) := by exact_mod_cast hb
  have hx0 : 0 < x := by
    rcases le_or_gt x 0 with hxle | hxg
    · linarith only [hx.1, mul_nonpos_of_nonneg_of_nonpos S_posR.le hxle, hla]
    · exact hxg
  have hsp : 0 < (S_nat : ℝ) * x := mul_pos S_posR hx0
  have hm : (S_nat : ℝ) ^ 2 / ((S_nat : ℝ) * x) = (S_nat : ℝ) * x⁻¹ := by
    field_simp [S_posR.ne', hx0.ne']
    <;> ring
  have hc₁ : ((idivDn (S_val*S_val) a.2 : ℤ) : ℝ) * (a.2 : ℝ) ≤ (S_nat : ℝ)^2 := by
    have h : idivDn (S_val*S_val) a.2 * a.2 ≤ S_val*S_val := idivDn_mul_le _ _ hb
    rw [pow_two, ← S_val_eq]
    exact_mod_cast h
  have hc₂ : (S_nat : ℝ)^2 ≤ ((idivUp (S_val*S_val) a.1 : ℤ) : ℝ) * (a.1 : ℝ) := by
    have h : S_val*S_val ≤ idivUp (S_val*S_val) a.1 * a.1 := le_idivUp_mul _ _ ha
    rw [pow_two, ← S_val_eq]
    exact_mod_cast h
  constructor
  · change (idivDn (S_val*S_val) a.2 : ℝ) ≤ _
    calc
      _ ≤ (S_nat : ℝ)^2 / (a.2 : ℝ) := (le_div_iff₀ hlb).2 hc₁
      _ ≤ (S_nat : ℝ)^2 / ((S_nat : ℝ) * x) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hsp hx.2
      _ = _ := hm
  · change _ ≤ (idivUp (S_val*S_val) a.1 : ℝ)
    calc
      _ = (S_nat : ℝ)^2 / ((S_nat : ℝ) * x) := hm.symm
      _ ≤ (S_nat : ℝ)^2 / (a.1 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hla hx.1
      _ ≤ _ := (div_le_iff₀ hla).2 hc₂

/-- Outward-rounded square root from the integer square root of scaled bounds.
It does not assume that the radicand is an exact integer. -/
def ivRoot (a : IV) : IV :=
  ((Nat.sqrt ((a.1 * S_val).toNat) : ℤ),
   ((Nat.sqrt ((a.2 * S_val).toNat) + 1 : ℕ) : ℤ))

lemma inIV_root {a : IV} {x : ℝ} (hx : InIV a x)
    (ha : 0 ≤ a.1) (hb : 0 ≤ a.2) (hx0 : 0 ≤ x) :
    InIV (ivRoot a) (Real.sqrt x) := by
  have hsZ : 0 ≤ S_val := by unfold S_val; decide
  let L := (a.1 * S_val).toNat
  let U := (a.2 * S_val).toNat
  have hL : ((L : ℕ) : ℤ) = a.1 * S_val := Int.toNat_of_nonneg (mul_nonneg ha hsZ)
  have hU : ((U : ℕ) : ℤ) = a.2 * S_val := Int.toNat_of_nonneg (mul_nonneg hb hsZ)
  have hl' : ((Nat.sqrt L : ℕ) : ℝ)^2 ≤ (a.1 : ℝ) * S_nat := by
    have hh : ((Nat.sqrt L : ℕ) : ℤ) * ((Nat.sqrt L : ℕ) : ℤ) ≤ (L : ℤ) := by
      exact_mod_cast Nat.sqrt_le L
    rw [hL] at hh
    rw [← S_val_eq, pow_two, ← Int.cast_mul]
    exact_mod_cast hh
  have hu' : (a.2 : ℝ) * S_nat ≤ (((Nat.sqrt U + 1 : ℕ) : ℝ))^2 := by
    have hh : (U : ℤ) ≤ ((Nat.sqrt U + 1 : ℕ) : ℤ) * ((Nat.sqrt U + 1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_succ_sqrt U))
    rw [hU] at hh
    rw [← S_val_eq, pow_two, ← Int.cast_mul]
    exact_mod_cast hh
  have hmulL := mul_le_mul_of_nonneg_right hx.1 S_posR.le
  have hmulU := mul_le_mul_of_nonneg_right hx.2 S_posR.le
  have hL2 : ((Nat.sqrt L : ℕ) : ℝ)^2 ≤ ((S_nat : ℝ)*Real.sqrt x)^2 := by
    rw [mul_pow, Real.sq_sqrt hx0]
    nlinarith only [hl', hmulL]
  have hU2 : ((S_nat : ℝ)*Real.sqrt x)^2 ≤ (((Nat.sqrt U + 1 : ℕ) : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt hx0]
    nlinarith only [hu', hmulU]
  unfold InIV ivRoot
  push_cast
  constructor
  · exact le_of_sq_le_sq hL2 (mul_nonneg S_posR.le (Real.sqrt_nonneg _))
  · apply le_of_sq_le_sq ?_ (by positivity)
    simpa only [U, Nat.cast_add, Nat.cast_one] using hU2

lemma lt_of_iv_lo {a : IV} {x y : ℝ} (h : InIV a x) (hb : (S_nat : ℝ)*y < (a.1 : ℝ)) :
    y < x := lt_of_mul_lt_mul_left (hb.trans_le h.1) S_posR.le

lemma lt_of_iv_hi {a : IV} {x y : ℝ} (h : InIV a x) (hb : (a.2 : ℝ) < (S_nat : ℝ)*y) :
    x < y := lt_of_mul_lt_mul_left (h.2.trans_lt hb) S_posR.le

end
end Sphere.Work.M524
