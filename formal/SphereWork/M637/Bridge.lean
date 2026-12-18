import SphereTasks.Part6B
import SphereAudit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# M637 external-certificate bridge

Focused local Lean checks for the seven-point Coulomb bridge:

* `source_order`: the upstream label ordering (five equatorial points, then
  poles) is a cyclic shift by `2` of the local ordering (poles first).
* `coulomb_eq`: the local `rieszFamily 1` inner-product kernel equals the
  Coulomb chord kernel `‖x - y‖⁻¹` on distinct unit points.
* `energy_bipyramid_eq_coulomb_source`: the local bipyramid energy equals the
  upstream-ordered `coulomb` energy.
* `m637_of_M608` and `m637_of_sevenInput`: the strict target `M637` follows
  from the global minimum/rigidity input, and in particular from the three
  upstream declarations packaged as `SevenInput`.

`SevenInput` is a local `Prop` definition and the final theorems are
implications, so no external theorem is introduced as an assumption of the
final implication.  The definitional
comparison of `SevenInput` with the SHA-256-verified upstream header is kept
in `.scratch/upstream/CheckBinding.lean` (scratch only, following NOTICE.md).
-/

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace
namespace Sphere.Work.M637
open Sphere
open Sphere.Tasks

/-- Local bridge definitions, identical to `formal/external/Bridges.lean`. -/
def unitInjective {n : ℕ} (X : Points n) := (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

def sourceBipyramid : Points 7 := fun i =>
  let cyl := fun r a z : ℝ => xyz (r * cos a) (r * sin a) z
  if i.val < 5 then cyl 1 (2 * π * (i.val : ℝ) / 5) 0
  else if i.val = 5 then cyl 0 0 1 else cyl 0 0 (-1)

def coulomb (X : Points 7) := ∑ i : Fin 7, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹

def SevenInput : Prop :=
  unitInjective sourceBipyramid ∧
  (∀ X : Points 7, unitInjective X → coulomb sourceBipyramid ≤ coulomb X) ∧
  (∀ X : Points 7, unitInjective X → coulomb X = coulomb sourceBipyramid →
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i, X i = Q (sourceBipyramid (σ i)))

/-- The upstream label order (five equatorial points then poles) is a cyclic
shift by 2 of the local order (poles first, then five equatorial points). -/
theorem source_order (i : Fin 7) :
    sourceBipyramid i = bipyramid (i + 2) := by
  fin_cases i <;> simp [sourceBipyramid, bipyramid, polar] <;>
    congr 2 <;> ring

/-- The local `rieszFamily 1` inner-product kernel equals the Coulomb chord
kernel `‖x - y‖⁻¹` on distinct unit points. -/
theorem coulomb_eq (X : Points 7) (hx : Configuration X) :
    Energy (dot (rieszFamily 1)) X = coulomb X := by
  unfold Energy coulomb
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr ?_ fun j hj => ?_
  · ext j; simp [Finset.mem_Ioi]
  · have hij : i < j := Finset.mem_Ioi.mp hj
    have hne : X i ≠ X j := fun h => (ne_of_lt hij) (hx.1 h)
    have hd : 0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h2 : ‖X i - X j‖ ^ 2 = 2 - 2 * ⟪X i, X j⟫ := by
      rw [norm_sub_sq_real, hx.2 i, hx.2 j]
      ring
    unfold dot rieszFamily
    rw [← h2]
    rw [log_pow]
    rw [show (-1 / 2 : ℝ) * (↑(2 : ℕ) * log ‖X i - X j‖) =
      -log ‖X i - X j‖ by push_cast; ring]
    rw [exp_neg, exp_log hd]

/-- The local bipyramid energy equals the upstream `coulomb` energy at the
upstream-ordered pentagonal bipyramid, assuming the unit/injective condition
(the first component of `SevenInput`, supplied upstream by
`pentBipyramid_mem`). -/
theorem energy_bipyramid_eq_coulomb_source (hsrc : Configuration sourceBipyramid) :
    Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := by
  let σ := Equiv.addRight (2 : Fin 7)
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ, source_order⟩
  rw [← coulomb_eq sourceBipyramid hsrc]
  exact energy_eq_of_shape_eq (dot (rieszFamily 1))
    (fun x y => by unfold dot; rw [real_inner_comm])
    (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hr.symm

/-- The conditional bridge used by `Sphere.External.seven_global`: the three
components of `SevenInput` give the local global-minimum statement `M608`. -/
theorem seven_global (inp : SevenInput) : M608 := by
  obtain ⟨hp, hm, hu⟩ := inp
  have hp' : Configuration sourceBipyramid := ⟨hp.2, hp.1⟩
  let σ := Equiv.addRight (2 : Fin 7)
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ, source_order⟩
  have hp'' (i : Fin 7) : bipyramid i = sourceBipyramid (σ.symm i) := by
    rw [source_order]
    change bipyramid i = bipyramid (σ (σ.symm i))
    rw [σ.apply_symm_apply]
  have hb : Configuration bipyramid := by
    refine ⟨fun i j h => ?_, fun i => by rw [hp'']; exact hp.1 _⟩
    rw [hp'', hp''] at h
    exact σ.symm.injective (hp.2 h)
  have he : Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := by
    rw [← coulomb_eq sourceBipyramid hp']
    exact energy_eq_of_shape_eq (dot (rieszFamily 1))
      (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hr.symm
  refine ⟨⟨hb, fun X hx => ?_⟩, fun X hx => ?_⟩
  · rw [he, coulomb_eq X hx]
    exact hm X ⟨hx.2, hx.1⟩
  · have hl := hx.2 _ hb
    rw [he, coulomb_eq X hx.1] at hl
    have hc : unitInjective X := ⟨hx.1.2, hx.1.1⟩
    exact ((shape_eq_iff _ _).mpr (hu X hc (le_antisymm hl (hm X hc)))).trans hr

/-- An equality configuration has a pair of antipodes, in either label order. -/
theorem has_antipodes (X : Points 7) (hx : Configuration X)
    (hr : shape X = shape bipyramid) : (-1 : ℝ) ∈ InnerValues X := by
  obtain ⟨Q, σ, h⟩ := (shape_eq_iff _ _).mp hr
  let i := σ.symm 0
  let j := σ.symm 1
  have hij : i ≠ j := σ.symm.injective.ne (by decide)
  have hp : bipyramid 1 = -bipyramid 0 := by
    simp [bipyramid, xyz]
    ext k
    fin_cases k <;> simp
  have hneg : X j = -X i := by
    rw [h i, h j]
    simp only [i, j, σ.apply_symm_apply, hp, map_neg]
  have hdot : ⟪X i, X j⟫ = -1 := by
    rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hx.2]
    norm_num
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hdot.symm⟩
  · exact ⟨j, i, hgt, by rw [real_inner_comm, hdot]⟩

/-- Global minimum + equality rigidity implies the strict five-slab target
`M637`: the lower bound `-99/100` on every inner product excludes the
antipodal pair forced by equality. -/
theorem m637_of_M608 (h : M608) : M637 := by
  let e := Energy (dot (rieszFamily 1)) (n := 7)
  have rigid (X : Points 7) (hx : Configuration X) (he : e X = e bipyramid) :
      shape X = shape bipyramid :=
    h.2 _ ⟨hx, fun Y hy => he.le.trans (h.1.2 Y hy)⟩
  have strict (X : Points 7) (hx : Configuration X) (lo : ℝ) (ht : -1 < lo)
      (hb : ∀ t ∈ InnerValues X, lo ≤ t) : e bipyramid < e X := by
    refine lt_of_le_of_ne (h.1.2 X hx) fun he => ?_
    exact ht.not_ge (hb _ (has_antipodes X hx (rigid X hx he.symm)))
  intro X hx hb _
  exact strict X hx (-99/100) (by norm_num) hb

/-- Conversely, the local global-minimum/rigidity statement `M608` implies the
three-component upstream interface `SevenInput` (the two global statements
and membership of the pentagonal bipyramid).  Thus the external interface is
equivalent to the local `M608`, with no normalization loss. -/
theorem sevenInput_of_M608 (h : M608) : SevenInput := by
  obtain ⟨hmin, huniq⟩ := h
  have hb : Configuration bipyramid := hmin.1
  have hsrc : Configuration sourceBipyramid := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [source_order, source_order] at hij
      exact (Equiv.addRight (2 : Fin 7)).injective (hb.1 hij)
    · rw [source_order]
      exact hb.2 (i + 2)
  have hE : Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid :=
    energy_bipyramid_eq_coulomb_source hsrc
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E,
      Equiv.addRight (2 : Fin 7), source_order⟩
  refine ⟨⟨hsrc.2, hsrc.1⟩, ?_, ?_⟩
  · intro X hx
    have hX : Configuration X := ⟨hx.2, hx.1⟩
    rw [← hE, ← coulomb_eq X hX]
    exact hmin.2 X hX
  · intro X hx heq
    have hX : Configuration X := ⟨hx.2, hx.1⟩
    have hEX : Energy (dot (rieszFamily 1)) X =
        Energy (dot (rieszFamily 1)) bipyramid := by
      rw [coulomb_eq X hX, heq, ← hE]
    have hminX : Minimum (dot (rieszFamily 1)) X := by
      refine ⟨hX, fun Y hY => ?_⟩
      rw [hEX]
      exact hmin.2 Y hY
    have hshape : shape X = shape bipyramid := huniq X hminX
    exact (shape_eq_iff X sourceBipyramid).mp (hshape.trans hr.symm)

/-- `SevenInput` is equivalent to the local global-minimum/rigidity target
`M608`. -/
theorem sevenInput_iff_M608 : SevenInput ↔ M608 :=
  ⟨seven_global, sevenInput_of_M608⟩

/-- `SevenInput` alone implies the exact target `M637`. -/
theorem m637_of_sevenInput (inp : SevenInput) : M637 :=
  m637_of_M608 (seven_global inp)


end Sphere.Work.M637
