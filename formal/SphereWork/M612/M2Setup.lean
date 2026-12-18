import SphereTasks.Part6
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M2
open Sphere Sphere.Tasks

/-- The nine-dimensional stable block as a linear submodule of `Points 7`. -/
def stableSpace : Submodule ℝ (Points 7) where
  carrier := {w | inStableBlock w}
  zero_mem' := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [Tangent]
  add_mem' := by
    intro a b ha hb
    obtain ⟨⟨ha1,ha2⟩,ha3⟩ := ha
    obtain ⟨⟨hb1,hb2⟩,hb3⟩ := hb
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      simp only [Pi.add_apply, inner_add_right, ha1 i, hb1 i, add_zero]
    · intro v hv
      simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib, ha2 v hv, hb2 v hv, add_zero]
    · intro z
      simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib, ha3 z, hb3 z, add_zero]
  smul_mem' := by
    intro c a ha
    obtain ⟨⟨ha1,ha2⟩,ha3⟩ := ha
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      rw [Pi.smul_apply, real_inner_smul_right, ha1 i, mul_zero]
    · intro v hv
      simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, ha2 v hv, mul_zero]
    · intro z
      simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, ha3 z, mul_zero]

abbrev H := stableSpace

/-- Dimension of the stable block (never needs to be evaluated). -/
def d : ℕ := Module.finrank ℝ H

def bH : Module.Basis (Fin d) ℝ H := Module.finBasis ℝ H

/-- Coordinates `Fin d → ℝ` identify with the stable block. -/
def coordEquiv : H ≃L[ℝ] (Fin d → ℝ) := bH.equivFun.toContinuousLinearEquiv

/-- Embedding of coordinates into `Points 7`; its range is the stable block. -/
def U : (Fin d → ℝ) →L[ℝ] Points 7 :=
  H.subtypeL.comp coordEquiv.symm.toContinuousLinearMap

lemma U_apply_eq (x : Fin d → ℝ) :
    U x = ((coordEquiv.symm x : H) : Points 7) := rfl

lemma U_mem_stable (x : Fin d → ℝ) : inStableBlock (U x) := by
  rw [U_apply_eq]
  exact (coordEquiv.symm x).2

lemma U_injective : Function.Injective U := by
  intro x y h
  have h' : H.subtype (coordEquiv.symm x) = H.subtype (coordEquiv.symm y) := h
  exact coordEquiv.symm.injective (Subtype.ext h')

/-- The chart restricted to the stable coordinates. -/
def chart (z : ℝ × ℝ) (x : Fin d → ℝ) : Points 7 :=
  pentChart z (U x)

/-- Energy of the family at parameter `q = (q1,q2)`, critical coordinate `z` and
stable coordinate `x`. -/
def Phi (F : (ℝ × ℝ) → ℝ → ℝ) (q z : ℝ × ℝ) (x : Fin d → ℝ) : ℝ :=
  Energy (dot (F q)) (chart z x)

/-- The joint parameter space `(q,z)`. -/
abbrev P2 := (ℝ × ℝ) × (ℝ × ℝ)

end Sphere.Work.M612.M2
