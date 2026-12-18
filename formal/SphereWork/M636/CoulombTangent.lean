import SphereWork.M636.HarmonicGram

namespace Sphere.Work.M636

/-- Coulomb energy for a unit-sphere pair with given inner product. -/
noncomputable def coulombDot (x : ℝ) : ℝ := (Real.sqrt (2*(1-x)))⁻¹

/-- Algebraic tangent lower bound. The explicit nonnegative-remainder proof
avoids any differentiability argument in the interval-certificate checker. -/
theorem coulombDot_tangent (m x : ℝ) (hm : m < 1) (hx : x < 1) :
    coulombDot m * (1 + (x-m)/(2*(1-m))) ≤ coulombDot x := by
  let q := Real.sqrt (2*(1-m))
  let y := Real.sqrt (2*(1-x))
  have hq : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hq2 : q^2 = 2*(1-m) := Real.sq_sqrt (by linarith)
  have hy2 : y^2 = 2*(1-x) := Real.sq_sqrt (by linarith)
  have he : x-m = (q^2-y^2)/2 := by linarith
  change q⁻¹ * (1 + (x-m)/(2*(1-m))) ≤ y⁻¹
  rw [he, ← hq2]
  have hid : y⁻¹ - q⁻¹*(1+((q^2-y^2)/2)/q^2) =
      ((y-q)^2*(y+2*q))/(2*y*q^3) := by
    field_simp [ne_of_gt hq, ne_of_gt hy]
    <;> ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

/-- A nonnegative scaled slope (e.g. from an integer square root) remains
valid after multiplying by the affine tangent shape. -/
theorem coulombDot_tangent_rounded (m x c : ℝ) (hm : m < 1) (hx : x < 1)
    (hc : c ≤ coulombDot m) (hf : 0 ≤ 1+(x-m)/(2*(1-m))) :
    c * (1 + (x-m)/(2*(1-m))) ≤ coulombDot x :=
  (mul_le_mul_of_nonneg_right hc hf).trans (coulombDot_tangent m x hm hx)


end Sphere.Work.M636