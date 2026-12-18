import SphereTasks.Part6B
import SphereAudit
import Mathlib.Tactic.FinCases

/-!
# M638: the exact seven-point input and the local Coulomb/shape bridge

The upstream proof is not imported here.  Its three final results are
explicit arguments of `m638_of_exact_inputs`, so this file is a closed
conditional Lean proof, not an assertion of the source theorems.
-/

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace
namespace Sphere.Work.M638
open Sphere Sphere.Tasks

/-- The unit/injective predicate, with the conjunction in the upstream order. -/
def unitInjective {n : ℕ} (X : Points n) :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- The upstream ordering: the equator first, then the two poles. -/
def sourceBipyramid : Points 7 := fun i =>
  let cyl := fun r a z : ℝ => xyz (r * cos a) (r * sin a) z
  if i.val < 5 then cyl 1 (2 * π * (i.val : ℝ) / 5) 0
  else if i.val = 5 then cyl 0 0 1 else cyl 0 0 (-1)

/-- Unnormalised unordered-pair Coulomb energy, as in the source project. -/
def coulomb (X : Points 7) := ∑ i : Fin 7, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹

/-- Exactly the three mathematical inputs of the pinned source development. -/
def SevenInput : Prop :=
  unitInjective sourceBipyramid ∧
  (∀ X : Points 7, unitInjective X → coulomb sourceBipyramid ≤ coulomb X) ∧
  (∀ X : Points 7, unitInjective X → coulomb X = coulomb sourceBipyramid →
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i, X i = Q (sourceBipyramid (σ i)))

/-- `Equiv.addRight 2` converts the source point order to the task's order. -/
theorem source_order (i : Fin 7) :
    sourceBipyramid i = bipyramid (i + 2) := by
  fin_cases i <;> simp [sourceBipyramid, bipyramid, polar] <;>
    congr 2 <;> ring

/-- On an admissible configuration, `rieszFamily 1` is literally reciprocal
chord length.  Distinctness supplies the positive denominator. -/
theorem coulomb_eq (X : Points 7) (hx : Configuration X) :
    Energy (dot (rieszFamily 1)) X = coulomb X := by
  unfold Energy coulomb
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr (by ext j; simp [Finset.mem_Ioi]) fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hne : X i ≠ X j := fun h => (ne_of_lt hij) (hx.1 h)
  have hd : 0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm : ‖X i - X j‖ ^ 2 = 2 - 2 * ⟪X i, X j⟫ := by
    rw [norm_sub_sq_real, hx.2 i, hx.2 j]
    ring
  unfold dot rieszFamily
  rw [← hnorm, log_pow]
  rw [show (-1 / 2 : ℝ) * (↑(2 : ℕ) * log ‖X i - X j‖) =
    -log ‖X i - X j‖ by push_cast; ring]
  rw [exp_neg, exp_log hd]

/-- The three upstream conclusions, represented definitionally using the
local synonymous definitions, imply precisely `M638`. -/
theorem m638_of_exact_inputs
    (hp : unitInjective sourceBipyramid)
    (hm : ∀ X : Points 7, unitInjective X →
      coulomb sourceBipyramid ≤ coulomb X)
    (hu : ∀ X : Points 7, unitInjective X →
      coulomb X = coulomb sourceBipyramid →
      ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i,
        X i = Q (sourceBipyramid (σ i))) : M638 := by
  have hsrc : Configuration sourceBipyramid := ⟨hp.2, hp.1⟩
  let σ := Equiv.addRight (2 : Fin 7)
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr
      ⟨LinearIsometryEquiv.refl ℝ E, σ, source_order⟩
  have hp' (i : Fin 7) : bipyramid i = sourceBipyramid (σ.symm i) := by
    rw [source_order]
    change bipyramid i = bipyramid (σ (σ.symm i))
    rw [σ.apply_symm_apply]
  have hb : Configuration bipyramid := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [hp', hp'] at h
      exact σ.symm.injective (hp.2 h)
    · rw [hp']
      exact hp.1 (σ.symm i)
  have he : Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := by
    rw [← coulomb_eq sourceBipyramid hsrc]
    exact energy_eq_of_shape_eq (dot (rieszFamily 1))
      (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hr.symm
  refine ⟨hb, fun X hx _ => ?_⟩
  have hc : unitInjective X := ⟨hx.2, hx.1⟩
  constructor
  · rw [he, coulomb_eq X hx]
    exact hm X hc
  · intro hX
    apply ((shape_eq_iff _ _).mpr (hu X hc ?_)).trans hr
    calc
      coulomb X = Energy (dot (rieszFamily 1)) X := (coulomb_eq X hx).symm
      _ = Energy (dot (rieszFamily 1)) bipyramid := hX
      _ = coulomb sourceBipyramid := he

/-- Packaged form of the same closed implication. -/
theorem m638_of_sevenInput (inp : SevenInput) : M638 :=
  m638_of_exact_inputs inp.1 inp.2.1 inp.2.2

end Sphere.Work.M638
