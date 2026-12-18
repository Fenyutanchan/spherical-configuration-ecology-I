import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace ConeFilter

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem rejectPair {r A B u v : K} (ha : 0 < A) (hb : B < 0)
    (hu : A*r ≤ u) (hv : B*r ≤ v) (h : A*v < B*u) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hv ha.le
  have h₂ := mul_le_mul_of_nonpos_left hu hb.le
  linarith

theorem rejectSign {r A u : K} (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hu : A*r ≤ u) (h : u < 0) : False :=
  h.not_ge ((mul_nonneg ha hr).trans hu)

theorem strictTriangle {x y z a b c : K}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z=1)
    (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    x*a + y*b + z*c < 0 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hx ha.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hy hb.le
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hz hc.le
  rcases hx.eq_or_lt with e|p
  · rcases hy.eq_or_lt with f|q
    · have r : 0 < z := by linarith
      linarith [mul_neg_of_pos_of_neg r hc]
    · linarith [mul_neg_of_pos_of_neg q hb]
  · linarith [mul_neg_of_pos_of_neg p ha]

#print axioms rejectPair
#print axioms rejectSign
#print axioms strictTriangle
end ConeFilter
