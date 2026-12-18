import SphereWork.M529.Contact.GapTangent

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- Sum of the three gap coordinates, as a linear map. -/
def sumLin3 : Vec 3 →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i
  map_add' z w := by simp [Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum]

/-- The two-dimensional sum-zero gap plane. -/
def Z0 : Submodule ℝ (Vec 3) := LinearMap.ker sumLin3

lemma finrank_Z0 : Module.finrank ℝ Z0 = 2 := by
  let f := sumLin3
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨![c, 0, 0], ?_⟩
    simp [f, sumLin3, Fin.sum_univ_three]
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdom : Module.finrank ℝ (Vec 3) = 3 := by
    simp [Vec]
  rw [hrange] at h
  rw [hdom] at h
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  rw [htop] at h
  change Module.finrank ℝ (LinearMap.ker f) = 2
  omega

/-- Evaluation of the nine center contact rows on the tangent space. -/
def rowMap9 (X : Points 7) :
    tanSub X →ₗ[ℝ] ({p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ) where
  toFun u p := edgeD X u.1 p.1.1 p.1.2
  map_add' u v := by
    funext p
    change edgeD X (u.1 + v.1) p.1.1 p.1.2 =
      edgeD X u.1 p.1.1 p.1.2 + edgeD X v.1 p.1.1 p.1.2
    exact edgeD_add X u.1 v.1 p.1.1 p.1.2
  map_smul' c u := by
    funext p
    change edgeD X (c • u.1) p.1.1 p.1.2 = c * edgeD X u.1 p.1.1 p.1.2
    exact edgeD_smul X u.1 c p.1.1 p.1.2

/-- Kernel of the nine center contact rows. -/
def K9 (X : Points 7) : Submodule ℝ (tanSub X) := LinearMap.ker (rowMap9 X)

/-- Rotation velocities embedded in the tangent space. -/
def rotSub (X : Points 7) : E →ₗ[ℝ] tanSub X where
  toFun a := ⟨rot X a, tangent_rot X a⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    simp [rot, map_add]
  map_smul' c a := by
    apply Subtype.ext
    funext i
    simp [rot, map_smul]

lemma rotSub_injective {X : Points 7} (hfull : FullRank X) : Function.Injective (rotSub X) := by
  intro a b h
  apply rot_inj hfull
  exact congrArg Subtype.val h

lemma rotSub_range_le_K9 (X : Points 7) :
    (rotSub X).range ≤ K9 X := by
  intro u hu
  rw [LinearMap.mem_range] at hu
  obtain ⟨a, rfl⟩ := hu
  rw [K9, LinearMap.mem_ker]
  funext p
  change edgeD X (rot X a) p.1.1 p.1.2 = 0
  exact edgeD_rot X a p.1.1 p.1.2

/-- The gap derivative restricted to the sum-zero plane, as a map into the tangent space. -/
def gapL0 (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    Z0 →ₗ[ℝ] tanSub (gapPoints M 0) where
  toFun z := ⟨gapDeriv M z.1, gapDeriv_tangent M hM0 hM1 z.1⟩
  map_add' z w := by
    apply Subtype.ext
    funext i
    change gapDeriv M (z.1 + w.1) i = gapDeriv M z.1 i + gapDeriv M w.1 i
    rw [map_add]
    rfl
  map_smul' c z := by
    apply Subtype.ext
    funext i
    change gapDeriv M (c • z.1) i = c • gapDeriv M z.1 i
    rw [map_smul]
    rfl

lemma gapL0_injective (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    Function.Injective (gapL0 M hM0 hM1) := by
  intro z w h
  apply Subtype.ext
  have heq : gapDeriv M z.1 = gapDeriv M w.1 := congrArg Subtype.val h
  have hzero : gapDeriv M (z.1 - w.1) = 0 := by
    rw [map_sub, heq, sub_self]
  have hsum : (∑ i, (z.1 - w.1) i) = 0 := by
    have hz := z.2
    have hw := w.2
    change (∑ i, z.1 i) = 0 at hz
    change (∑ i, w.1 i) = 0 at hw
    simp [Finset.sum_sub_distrib, hz, hw]
  have h0 := gapDeriv_injective_on_sumzero M hM0 hM1 hsum hzero
  exact sub_eq_zero.mp h0

lemma gapL0_range_le_K9 (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Z0} : gapL0 M hM0 hM1 z ∈ K9 (gapPoints M 0) := by
  rw [K9, LinearMap.mem_ker]
  funext p
  change edgeD (gapPoints M 0) (gapDeriv M z.1) p.1.1 p.1.2 = 0
  exact edgeD_gapDeriv_eq_zero_of_mem_S9f M hM0 hM1 z.2 p.2

lemma gapL0_range_inf_rotL_range (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    (gapL0 M hM0 hM1).range ⊓ (rotSub (gapPoints M 0)).range = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_inf] at hu
  obtain ⟨hg, hrot⟩ := hu
  rw [LinearMap.mem_range] at hg hrot
  obtain ⟨z, rfl⟩ := hg
  obtain ⟨a, ha⟩ := hrot
  have hval : rot (gapPoints M 0) a = gapDeriv M z.1 := congrArg Subtype.val ha
  have hedge : ∀ i j, edgeD (gapPoints M 0) (gapDeriv M z.1) i j = 0 := by
    intro i j
    rw [← hval]
    exact edgeD_rot _ a i j
  have hcoeff := gapCoeff_ne_zero M hM0 hM1
  have h13 := edgeD_gapDeriv_13 M hM0 hM1 z.2
  have h35 := edgeD_gapDeriv_35 M hM0 hM1 z.2
  have h15 := edgeD_gapDeriv_15 M hM0 hM1 z.2
  rw [hedge 1 3] at h13
  rw [hedge 3 5] at h35
  rw [hedge 1 5] at h15
  have h0 : z.1 0 = 0 := (mul_eq_zero.mp h13.symm).resolve_left hcoeff
  have h1 : z.1 1 = 0 := (mul_eq_zero.mp h35.symm).resolve_left hcoeff
  have h2 : z.1 2 = 0 := (mul_eq_zero.mp h15.symm).resolve_left hcoeff
  have hzvec : z.1 = 0 := by
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  have hzero : gapDeriv M z.1 = 0 := by rw [hzvec, map_zero]
  exact Subtype.ext hzero


lemma finrank_tanSub (X : Points 7) (hX : Configuration X) :
    Module.finrank ℝ (tanSub X) = 14 := by
  have h : tanSub X = (radial X).ker := by
    apply Submodule.ext
    intro u
    change Tangent X u ↔ u ∈ (radial X).ker
    rw [radial_ker]
  rw [h]
  simpa using tangent_dim (n := 7) hX.2

lemma card_S9f_subtype : Fintype.card {p : Fin 7 × Fin 7 // p ∈ S9f} = 9 := by
  rw [Fintype.card_coe]
  change S9list.toFinset.card = 9
  decide

lemma finrank_K9 {X : Points 7} (hcfg : Configuration X)
    (hsurj : Function.Surjective (rowMap9 X)) :
    Module.finrank ℝ (K9 X) = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker (rowMap9 X)
  have hrange : LinearMap.range (rowMap9 X) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hcod : Module.finrank ℝ ({p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ) = 9 := by
    rw [Module.finrank_pi]
    simp
    change S9list.toFinset.card = 9
    decide
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ({p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ)) = 9 := by
    rw [finrank_top]
    exact hcod
  rw [hrange] at h
  rw [htop] at h
  rw [finrank_tanSub X hcfg] at h
  change Module.finrank ℝ (LinearMap.ker (rowMap9 X)) = 5
  omega

lemma finrank_gapL0_range (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    Module.finrank ℝ (gapL0 M hM0 hM1).range = 2 := by
  rw [LinearMap.finrank_range_of_inj (gapL0_injective M hM0 hM1)]
  rw [finrank_Z0]

lemma finrank_rotSub_range {X : Points 7} (hfull : FullRank X) :
    Module.finrank ℝ (rotSub X).range = 3 := by
  rw [LinearMap.finrank_range_of_inj (rotSub_injective hfull)]
  simp [E]

lemma K9_eq_sup {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1/4)
    (hcfg : Configuration (gapPoints M 0)) (hfull : FullRank (gapPoints M 0))
    (hsurj : Function.Surjective (rowMap9 (gapPoints M 0))) :
    K9 (gapPoints M 0) =
      (gapL0 M hM0 hM1).range ⊔ (rotSub (gapPoints M 0)).range := by
  have hle : (gapL0 M hM0 hM1).range ⊔ (rotSub (gapPoints M 0)).range ≤
      K9 (gapPoints M 0) := by
    apply sup_le
    · intro u hu
      rw [LinearMap.mem_range] at hu
      obtain ⟨z, rfl⟩ := hu
      exact gapL0_range_le_K9 M hM0 hM1
    · exact rotSub_range_le_K9 (gapPoints M 0)
  have hdim_sup : Module.finrank ℝ
      ↥((gapL0 M hM0 hM1).range ⊔ (rotSub (gapPoints M 0)).range) = 5 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (K := ℝ) (V := tanSub (gapPoints M 0))
      (gapL0 M hM0 hM1).range (rotSub (gapPoints M 0)).range
    rw [gapL0_range_inf_rotL_range M hM0 hM1] at h
    rw [finrank_bot] at h
    rw [finrank_gapL0_range M hM0 hM1, finrank_rotSub_range hfull] at h
    omega
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [hdim_sup, finrank_K9 hcfg hsurj]

end Sphere.Work.M529
