import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DirectionCertificate

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A common positive margin survives even when individual mixed terms are negative. -/
theorem triangle_lower {x y z a b c A B C D E F ε : K}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z=1)
    (ha : ε + a^2 ≤ A) (hb : ε + b^2 ≤ B) (hc : ε + c^2 ≤ C)
    (hd : ε - a*b/2 ≤ D) (he : ε - b*c/2 ≤ E) (hf : ε - c*a/2 ≤ F) :
    ε ≤ x^2*A + y^2*B + z^2*C + 2*(x*y*D + y*z*E + z*x*F) := by
  calc
    ε = (x+y+z)^2*ε := by rw [hs]; ring
    _ ≤ (x+y+z)^2*ε + ((a*x-b*y)^2+(b*y-c*z)^2+(c*z-a*x)^2)/2 :=
      le_add_of_nonneg_right (div_nonneg
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (by norm_num))
    _ = x^2*(ε+a^2) + y^2*(ε+b^2) + z^2*(ε+c^2) +
        2*(x*y*(ε-a*b/2) + y*z*(ε-b*c/2) + z*x*(ε-c*a/2)) := by ring
    _ ≤ _ := add_le_add
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hd (mul_nonneg hx hy))
          (mul_le_mul_of_nonneg_left he (mul_nonneg hy hz)))
        (mul_le_mul_of_nonneg_left hf (mul_nonneg hz hx))) (by norm_num))

#print axioms triangle_lower
end DirectionCertificate
