import SphereTasks.Part6
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Basic
import SphereWork.M612.M1SymmetryFull

set_option maxHeartbeats 400000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Real
open Complex

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks
open Sphere.Work.M612

lemma tenthHarmonic_eq_re (z : ℝ × ℝ) :
    tenthHarmonic z = ((⟨z.1, z.2⟩ : ℂ) ^ 10).re := by
  simp only [tenthHarmonic]
  have h : (⟨z.1, z.2⟩ : ℂ) = z.1 + z.2 * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  ring

lemma phaseTurn_complex (a : ℝ) (z : ℝ × ℝ) :
    (⟨(phaseTurn a z).1, (phaseTurn a z).2⟩ : ℂ) =
      Complex.exp (a * Complex.I) * ⟨z.1, z.2⟩ := by
  apply Complex.ext
  · simp [phaseTurn, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · simp [phaseTurn, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

lemma phaseTurn_pow_ten_pi5 (z : ℝ × ℝ) :
    ((⟨(phaseTurn (π / 5) z).1, (phaseTurn (π / 5) z).2⟩ : ℂ) ^ 10) =
      (⟨z.1, z.2⟩ : ℂ) ^ 10 := by
  rw [phaseTurn_complex]
  rw [mul_pow]
  have hexp : (Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) ^ 10 = 1 := by
    have h1 := Complex.exp_nat_mul (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) 10
    have harg : ((10 : ℕ) : ℂ) * (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    calc (Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) ^ 10
        = Complex.exp (((10 : ℕ) : ℂ) * (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := h1.symm
      _ = Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by rw [harg]
      _ = 1 := Complex.exp_two_pi_mul_I
  rw [hexp, one_mul]

lemma tenthHarmonic_phaseTurn_pi5 (z : ℝ × ℝ) :
    tenthHarmonic (phaseTurn (π / 5) z) = tenthHarmonic z := by
  rw [tenthHarmonic_eq_re, tenthHarmonic_eq_re, phaseTurn_pow_ten_pi5]

lemma normSq_phaseTurn (a : ℝ) (z : ℝ × ℝ) :
    (phaseTurn a z).1 ^ 2 + (phaseTurn a z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp [phaseTurn]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * Real.cos_sq_add_sin_sq a

lemma pentInvariant_phaseTurn_pi5 (z : ℝ × ℝ) :
    pentInvariant (phaseTurn (π / 5) z) = pentInvariant z := by
  simp only [pentInvariant]
  rw [normSq_phaseTurn, tenthHarmonic_phaseTurn_pi5]

lemma tenthHarmonic_phaseMirror (z : ℝ × ℝ) :
    tenthHarmonic (phaseMirror z) = tenthHarmonic z := by
  rw [tenthHarmonic_eq_re, tenthHarmonic_eq_re]
  have hconj : (⟨(phaseMirror z).1, (phaseMirror z).2⟩ : ℂ) =
      star (⟨z.1, z.2⟩ : ℂ) := by
    apply Complex.ext <;> simp [phaseMirror]
  rw [hconj]
  have hstar : (star (⟨z.1, z.2⟩ : ℂ)) ^ 10 = star ((⟨z.1, z.2⟩ : ℂ) ^ 10) :=
    (map_pow (starRingEnd ℂ) (⟨z.1, z.2⟩ : ℂ) 10).symm
  rw [hstar]
  rfl

lemma normSq_phaseMirror (z : ℝ × ℝ) :
    (phaseMirror z).1 ^ 2 + (phaseMirror z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp [phaseMirror]

lemma pentInvariant_phaseMirror (z : ℝ × ℝ) :
    pentInvariant (phaseMirror z) = pentInvariant z := by
  simp only [pentInvariant]
  rw [normSq_phaseMirror, tenthHarmonic_phaseMirror]


lemma pentInvariant_phaseTurn_pi5_iterate (k : ℕ) (z : ℝ × ℝ) :
    pentInvariant ((phaseTurn (π / 5))^[k] z) = pentInvariant z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', pentInvariant_phaseTurn_pi5, ih]

lemma pentInvariant_phaseMirror_iterate (k : ℕ) (z : ℝ × ℝ) :
    pentInvariant ((phaseMirror)^[k] z) = pentInvariant z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', pentInvariant_phaseMirror, ih]

/-- The invariant map is constant on all dihedral orbits. -/
theorem pentInvariant_dihedral (k : ℕ) (ε : Bool) (z : ℝ × ℝ) :
    pentInvariant
      (((if ε then (phaseMirror : (ℝ × ℝ) → (ℝ × ℝ)) else id) ∘
        (phaseTurn (π / 5))^[k]) z) = pentInvariant z := by
  cases ε with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      exact pentInvariant_phaseTurn_pi5_iterate k z
  | true =>
      simp only [Function.comp_apply, ↓reduceIte]
      rw [pentInvariant_phaseMirror, pentInvariant_phaseTurn_pi5_iterate]


theorem reducedP_dihedral_invariant {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7}
    {P : ℝ × ℝ → ℝ} (h : reducedPent f W P) (k : ℕ) (ε : Bool) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      P (pentInvariant
        (((if ε then (phaseMirror : (ℝ × ℝ) → (ℝ × ℝ)) else id) ∘
          (phaseTurn (π / 5))^[k]) z)) = P (pentInvariant z) := by
  filter_upwards with z
  rw [pentInvariant_dihedral]

end Sphere.Work.M612.M1
