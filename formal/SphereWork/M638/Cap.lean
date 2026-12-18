import SphereWork.M638.Bridge
import SphereWork.M638.BipyramidConfig

/-!
# The near-antipodal input, rather than the stronger global optimum

`capSpec_sound Final.hcap` has `Glue.Concl` as conclusion.  This file recovers
that comparison/rigidity conclusion after selecting a least inner-product edge
and moving it to indices `0, 1`.  No weaker one-sided energy certificate is
used for the equality case.
-/

noncomputable section
open Real
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace Sphere.Work.M638
open Sphere Sphere.Tasks

/-- The full conclusion of the source's cap argument. -/
def capConclusion (Y : Points 7) : Prop :=
  coulomb sourceBipyramid ≤ coulomb Y ∧
  (coulomb Y = coulomb sourceBipyramid →
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i,
      Y i = Q (sourceBipyramid (σ i)))

/-- Definitionally, the result of applying `Glue.capSpec_sound` to
`Final.hcap` (whose slope is `Final.a 0 = -99/100`). -/
def CapInput : Prop :=
  ∀ Y : Points 7, unitInjective Y →
    ⟪Y 0, Y 1⟫_ℝ ≤ -99/100 →
    (∀ i j, i ≠ j → ⟪Y 0, Y 1⟫_ℝ ≤ ⟪Y i, Y j⟫_ℝ) →
      capConclusion Y

/-- Any two distinct indices can be moved to `0` and `1` by one permutation. -/
theorem exists_perm_of_ne {a b : Fin 7} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0 = a ∧ σ 1 = b := by
  have h10 : (Equiv.swap (0 : Fin 7) a) 0 = a :=
    Equiv.swap_apply_left 0 a
  have hb0 : (Equiv.swap (0 : Fin 7) a).symm b ≠ 0 := by
    intro h
    apply hab
    have := congrArg (Equiv.swap (0 : Fin 7) a) h
    simp only [Equiv.apply_symm_apply, h10] at this
    exact this.symm
  refine ⟨(Equiv.swap (1 : Fin 7)
    ((Equiv.swap (0 : Fin 7) a).symm b)).trans
    (Equiv.swap (0 : Fin 7) a), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hb0.symm, h10]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.apply_symm_apply]

/-- A minimum exists among the nonempty set of 21 unordered edges. -/
theorem exists_least_edge (X : Points 7) :
    ∃ t ∈ InnerValues X, ∀ s ∈ InnerValues X, t ≤ s := by
  let IV : Finset ℝ :=
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2)).image
      (fun p => ⟪X p.1, X p.2⟫_ℝ)
  have hne : IV.Nonempty := by
    refine ⟨⟪X 0, X 1⟫_ℝ, ?_⟩
    rw [Finset.mem_image]
    exact ⟨(0, 1), by simp, rfl⟩
  refine ⟨IV.min' hne, ?_, ?_⟩
  · have hm := Finset.min'_mem IV hne
    rw [Finset.mem_image] at hm
    obtain ⟨p, hp, hpX⟩ := hm
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hpX.symm⟩
  · intro s hs
    apply Finset.min'_le
    rw [Finset.mem_image]
    obtain ⟨i, j, hij, rfl⟩ := hs
    exact ⟨(i, j), by simp [hij], rfl⟩

/-- The only mathematical source input needed for this route.  The cap
conclusion is restricted to minimal pairs; this proof performs the necessary
choice and re-labelling.  Standard bipyramid legality is proved directly, so
`pentBipyramid_mem` is not needed here. -/
theorem m638_of_capInput (hcap : CapInput) : M638 := by
  let ρ := Equiv.addRight (2 : Fin 7)
  have hb : Configuration bipyramid := configuration_bipyramid
  have hsrc : Configuration sourceBipyramid := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [source_order, source_order] at hij
      exact ρ.injective (hb.1 hij)
    · rw [source_order]
      exact hb.2 (i + 2)
  have hr : shape sourceBipyramid = shape bipyramid :=
    (shape_eq_iff _ _).mpr
      ⟨LinearIsometryEquiv.refl ℝ E, ρ, source_order⟩
  have he : Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := by
    rw [← coulomb_eq sourceBipyramid hsrc]
    exact energy_eq_of_shape_eq (dot (rieszFamily 1))
      (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hr.symm
  refine ⟨hb, fun X hx hcapX => ?_⟩
  obtain ⟨u, hu, hu_cap⟩ := hcapX
  obtain ⟨t, ht, htmin⟩ := exists_least_edge X
  have ht_cap : t ≤ -99/100 := (htmin u hu).trans hu_cap
  obtain ⟨a, b, hab, htX⟩ := ht
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_of_ne (ne_of_lt hab)
  let Y : Points 7 := fun i => X (σ i)
  have hy : Configuration Y := by
    refine ⟨fun i j hij => σ.injective (hx.1 hij), fun i => hx.2 (σ i)⟩
  have hhr : shape Y = shape X :=
    (shape_eq_iff _ _).mpr
      ⟨LinearIsometryEquiv.refl ℝ E, σ, fun i => rfl⟩
  have hYE : Energy (dot (rieszFamily 1)) Y = Energy (dot (rieszFamily 1)) X :=
    energy_eq_of_shape_eq (dot (rieszFamily 1))
      (fun x y => by unfold dot; rw [real_inner_comm])
      (fun Q x y => by unfold dot; rw [Q.inner_map_map]) hhr
  have hcapY : ⟪Y 0, Y 1⟫_ℝ ≤ -99/100 := by
    simpa only [Y, hσ0, hσ1, htX] using ht_cap
  have hminY (i j : Fin 7) (hij : i ≠ j) :
      ⟪Y 0, Y 1⟫_ℝ ≤ ⟪Y i, Y j⟫_ℝ := by
    have hσij : σ i ≠ σ j := σ.injective.ne hij
    have htij : t ≤ ⟪X (σ i), X (σ j)⟫_ℝ := by
      apply htmin
      rcases lt_or_gt_of_ne hσij with hlt | hgt
      · exact ⟨σ i, σ j, hlt, rfl⟩
      · exact ⟨σ j, σ i, hgt, by rw [real_inner_comm]⟩
    simpa only [Y, hσ0, hσ1, htX] using htij
  obtain ⟨hle, heq⟩ := hcap Y ⟨hy.2, hy.1⟩ hcapY hminY
  constructor
  · calc
      Energy (dot (rieszFamily 1)) bipyramid = coulomb sourceBipyramid := he
      _ ≤ coulomb Y := hle
      _ = Energy (dot (rieszFamily 1)) Y := (coulomb_eq Y hy).symm
      _ = Energy (dot (rieszFamily 1)) X := hYE
  · intro hXE
    have hY_eq : coulomb Y = coulomb sourceBipyramid := by
      calc
        coulomb Y = Energy (dot (rieszFamily 1)) Y := (coulomb_eq Y hy).symm
        _ = Energy (dot (rieszFamily 1)) X := hYE
        _ = Energy (dot (rieszFamily 1)) bipyramid := hXE
        _ = coulomb sourceBipyramid := he
    obtain ⟨Q, τ, hQ⟩ := heq hY_eq
    apply ((shape_eq_iff _ _).mpr ?_).trans hr
    refine ⟨Q, σ.symm.trans τ, fun i => ?_⟩
    have hi := hQ (σ.symm i)
    simpa only [Y, σ.apply_symm_apply, Equiv.trans_apply] using hi

end Sphere.Work.M638
