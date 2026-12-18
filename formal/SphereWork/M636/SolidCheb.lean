import SphereWork.M636.HarmonicGram
import Mathlib.Analysis.Complex.Basic

namespace Sphere.Work.M636

/-- The homogeneous Chebyshev recurrence, with no division by a
projection length. In particular it also works for zero projections. -/
def solidCheb (e d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => e
  | n + 2 => 2 * e * solidCheb e d (n + 1) - d * solidCheb e d n

/-- A complex power obeys the same real-part recurrence. -/
theorem solidCheb_re_pow (z : ℂ) :
    ∀ n, solidCheb z.re (z.re ^ 2 + z.im ^ 2) n = (z ^ n).re
  | 0 => by simp [solidCheb]
  | 1 => by simp [solidCheb]
  | n + 2 => by
    rw [solidCheb, solidCheb_re_pow z (n + 1), solidCheb_re_pow z n]
    simp only [pow_succ, Complex.mul_re, Complex.mul_im]
    ring

/-- For planar coordinates the homogeneous harmonic equals a dot product
of degree-n monomial features. This links polynomial kernels to Gram sums. -/
theorem solidCheb_planar (x y : ℂ) (n : ℕ) :
    solidCheb (x.re * y.re + x.im * y.im)
      ((x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2)) n =
      (x ^ n).re * (y ^ n).re + (x ^ n).im * (y ^ n).im := by
  let z : ℂ := x * (starRingEnd ℂ) y
  have hz₁ : z.re = x.re * y.re + x.im * y.im := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hz₂ : z.re ^ 2 + z.im ^ 2 =
      (x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2) := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [← hz₁, ← hz₂, solidCheb_re_pow]
  dsimp [z]
  rw [mul_pow, ← map_pow]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end Sphere.Work.M636