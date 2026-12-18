import SphereWork.M529.Type.Vertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 800000
noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Type
open Sphere.Proofs.M529Work.M2Types
open Sphere.Proofs.M529Work.Geo

namespace Sphere.Proofs.M529Work.Type

private lemma fin7_casesVG (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma fin5_casesVG (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

lemma vertexZ_perm_cases {δ : ℝ} (hd : VertexData δ) :
    ∀ σ : Equiv.Perm (Fin 7),
      (∀ i j, ⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ =
        ⟪Sphere.Work.M529.vertexZ δ (σ i), Sphere.Work.M529.vertexZ δ (σ j)⟫) →
      (∀ i, σ i = i) ∨ (∀ i, σ i = swap13_46 i) := by
  intro σ hgram
  obtain ⟨hA, hP, hlt, heq⟩ := vertexData_gram_pattern hd
  have hv : ∀ i j,
      (fun a b : Fin 7 => ⟪Sphere.Work.M529.vertexZ δ a,
        Sphere.Work.M529.vertexZ δ b⟫) (σ i) (σ j) =
      (fun a b : Fin 7 => ⟪Sphere.Work.M529.vertexZ δ a,
        Sphere.Work.M529.vertexZ δ b⟫) i j := by
    intro i j
    exact (hgram i j).symm
  exact M2Types.vertex_perm_structure σ
    (fun i j => ⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫)
    hA hP hlt heq hv

lemma fullGroup_eq_pair_of_swap {X : Points 7} (hcfg : Configuration X) (hfull : FullRank X)
    (S : O) (hact : ∀ i, (S : E → E) (X i) = X (swap13_46 i))
    (hperm : ∀ σ : Equiv.Perm (Fin 7),
      (∀ i j, ⟪X i, X j⟫ = ⟪X (σ i), X (σ j)⟫) →
      (∀ i, σ i = i) ∨ (∀ i, σ i = swap13_46 i)) :
    FullGroup X = {id, (S : E → E)} := by
  ext g
  constructor
  · rintro ⟨⟨U, hU⟩, hpres⟩
    rw [← hU] at hpres
    obtain ⟨σ, hσ⟩ := exists_perm_of_preserves hcfg.1 U hpres
    have hgram : ∀ i j, ⟪X i, X j⟫ = ⟪X (σ i), X (σ j)⟫ := by
      intro i j
      calc ⟪X i, X j⟫ = ⟪U (X i), U (X j)⟫ := (U.inner_map_map (X i) (X j)).symm
        _ = ⟪X (σ i), X (σ j)⟫ := by rw [hσ i, hσ j]
    rcases hperm σ hgram with hid | hsw
    · left
      have hlm : (U : E →ₗ[ℝ] E) = LinearMap.id := by
        apply eq_of_agree_range hfull (U := (U : E →ₗ[ℝ] E)) (V := LinearMap.id)
        intro i
        change (U : E → E) (X i) = X i
        rw [hσ i, hid i]
      have hfun : (U : E → E) = id := by
        funext x
        exact congrArg (fun f : E →ₗ[ℝ] E => f x) hlm
      rw [← hU]
      exact hfun
    · right
      have hlm : (U : E →ₗ[ℝ] E) = (S : E →ₗ[ℝ] E) := by
        apply eq_of_agree_range hfull (U := (U : E →ₗ[ℝ] E)) (V := (S : E →ₗ[ℝ] E))
        intro i
        change (U : E → E) (X i) = (S : E → E) (X i)
        rw [hσ i, hsw i]
        exact (hact i).symm
      have hfun : (U : E → E) = (S : E → E) := by
        funext x
        exact congrArg (fun f : E →ₗ[ℝ] E => f x) hlm
      rw [← hU]
      exact hfun
  · intro hg
    rcases hg with h | h
    · rw [h]
      exact ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, preserves_id X⟩
    · rw [h]
      exact ⟨⟨S, rfl⟩, preserves_of_action_inj (S : E → E) S.injective swap13_46 hact⟩

lemma orbit_pair_eq {X : Points 7} {S : E → E}
    (hact : ∀ i, S (X i) = X (swap13_46 i)) (i : Fin 7) :
    orbit {id, S} (X i) = {X i, X (swap13_46 i)} := by
  ext q
  constructor
  · rintro ⟨g, hg, hq⟩
    rcases hg with rfl | rfl
    · left
      simpa using hq.symm
    · right
      rw [← hq]
      exact hact i
  · intro hq
    rcases hq with h | h
    · rw [h]
      exact ⟨id, by simp, rfl⟩
    · rw [h]
      exact ⟨S, by simp, hact i⟩

lemma eventually_vertexZ_fullRank :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), FullRank (Sphere.Work.M529.vertexZ δ) := by
  filter_upwards [Sphere.Proofs.M529Work.M3.fullRank_vertexZ_eventually] with δ hδ
  simpa [Sphere.Work.M529.vertexZ, Sphere.Proofs.M529Work.M3.vertexZ] using hδ

lemma vertexZ_orbitSizes {δ : ℝ} (hcfg : Configuration (Sphere.Work.M529.vertexZ δ))
    (S : O) (hact : ∀ i, (S : E → E) (Sphere.Work.M529.vertexZ δ i) =
      Sphere.Work.M529.vertexZ δ (swap13_46 i)) :
    OrbitSizes (Sphere.Work.M529.vertexZ δ) {id, (S : E → E)} [1, 1, 1, 2, 2] := by
  let X := Sphere.Work.M529.vertexZ δ
  let p : Fin 5 → E := ![X 0, X 2, X 5, X 1, X 4]
  have hswap0 : swap13_46 0 = 0 := by rw [swap13_46_apply]
  have hswap2 : swap13_46 2 = 2 := by rw [swap13_46_apply]
  have hswap5 : swap13_46 5 = 5 := by rw [swap13_46_apply]
  have hswap1 : swap13_46 1 = 3 := by rw [swap13_46_apply]
  have hswap4 : swap13_46 4 = 6 := by rw [swap13_46_apply]
  have ncard2 (a b : Fin 7) (hab : a ≠ b) : ({X a, X b} : Set E).ncard = 2 := by
    have hset : ({X a, X b} : Set E) = ↑(({a, b} : Finset (Fin 7)).image X) := by
      ext x; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hcfg.1]
    simp [hab]
  have hmem_iff (k : Fin 7) (i : Fin 5) :
      X k ∈ orbit {id, (S : E → E)} (p i) ↔
        (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 5) ∨
        (i = 3 ∧ (k = 1 ∨ k = 3)) ∨ (i = 4 ∧ (k = 4 ∨ k = 6)) := by
    rcases fin5_casesVG i with rfl | rfl | rfl | rfl | rfl
    · dsimp [p]; rw [orbit_pair_eq hact 0, hswap0]; simp [X, hcfg.1.eq_iff]
    · dsimp [p]; rw [orbit_pair_eq hact 2, hswap2]; simp [X, hcfg.1.eq_iff]
    · dsimp [p]; rw [orbit_pair_eq hact 5, hswap5]; simp [X, hcfg.1.eq_iff]
    · dsimp [p]; rw [orbit_pair_eq hact 1, hswap1]; simp [X, hcfg.1.eq_iff]
    · dsimp [p]; rw [orbit_pair_eq hact 4, hswap4]; simp [X, hcfg.1.eq_iff]
  refine ⟨p, ?_, ?_⟩
  · intro i
    rcases fin5_casesVG i with rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by dsimp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_pair_eq hact 0, hswap0]
      simp
    · refine ⟨⟨2, by dsimp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_pair_eq hact 2, hswap2]
      simp
    · refine ⟨⟨5, by dsimp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_pair_eq hact 5, hswap5]
      simp
    · refine ⟨⟨1, by dsimp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_pair_eq hact 1, hswap1]
      exact ncard2 1 3 (by decide)
    · refine ⟨⟨4, by dsimp [p]⟩, ?_⟩
      dsimp [p]
      rw [orbit_pair_eq hact 4, hswap4]
      exact ncard2 4 6 (by decide)
  · rintro x ⟨k, rfl⟩
    have huniq (k : Fin 7) (i0 : Fin 5) (h0 : X k ∈ orbit {id, (S : E → E)} (p i0))
        (hdec : ∀ j : Fin 5,
          ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 5) ∨
            (j = 3 ∧ (k = 1 ∨ k = 3)) ∨ (j = 4 ∧ (k = 4 ∨ k = 6))) → j = i0) :
        ∃! i : Fin 5, X k ∈ orbit {id, (S : E → E)} (p i) :=
      ⟨i0, h0, fun j hj => hdec j ((hmem_iff k j).mp hj)⟩
    rcases fin7_casesVG k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact huniq 0 0 ((hmem_iff 0 0).mpr (by decide)) (by decide)
    · exact huniq 1 3 ((hmem_iff 1 3).mpr (by decide)) (by decide)
    · exact huniq 2 1 ((hmem_iff 2 1).mpr (by decide)) (by decide)
    · exact huniq 3 3 ((hmem_iff 3 3).mpr (by decide)) (by decide)
    · exact huniq 4 4 ((hmem_iff 4 4).mpr (by decide)) (by decide)
    · exact huniq 5 2 ((hmem_iff 5 2).mpr (by decide)) (by decide)
    · exact huniq 6 4 ((hmem_iff 6 4).mpr (by decide)) (by decide)

end Sphere.Proofs.M529Work.Type

namespace Sphere.Work.M529

open Sphere.Proofs.M529Work.Type

theorem vertexZ_hasType :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (vertexZ δ) Cs [1, 1, 1, 2, 2] := by
  filter_upwards [eventually_vertexData, vertexZ_config_cap,
    Sphere.Proofs.M529Work.Type.eventually_vertexZ_fullRank]
    with δ hd hcfgcap hfull
  have hcfg := hcfgcap.1
  let w := vertexWidth δ
  let X := vertexZ δ
  let S : O := turnO (2 * (Real.pi / 3 - w)) (-1) (Or.inr rfl)
  let Q : O := turnO (-(Real.pi / 3 - w)) 1 (Or.inl rfl)
  let S0 : O := turnO 0 (-1) (Or.inr rfl)
  let Y : Points 7 := fun i => (Q : E → E) (X i)
  have hSact : ∀ i, (S : E → E) (X i) = X (swap13_46 i) := by
    intro i
    exact vertexZ_refl δ i
  have hS0act : ∀ i, (S0 : E → E) (Y i) = Y (swap13_46 i) := by
    intro i
    have h := vertexZ_rot_refl_action δ i
    dsimp [S0, Q, X, Y] at h ⊢
    exact h
  have hpermX := vertexZ_perm_cases hd
  have hFGX : FullGroup X = {id, (S : E → E)} :=
    fullGroup_eq_pair_of_swap hcfg hfull S hSact hpermX
  have hYcfg : Configuration Y := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h := congrArg (fun p : E => (Q.symm : E → E) p) hij
      have h' : X i = X j := by
        simpa [Y, LinearIsometryEquiv.symm_apply_apply] using h
      exact hcfg.1 h' 
    · intro i
      simp only [Y, Q.norm_map]
      exact hcfg.2 i
  have hYfull : FullRank Y := by
    rw [FullRank] at hfull ⊢
    have himg : (Q : E → E) '' Set.range X = Set.range Y := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    rw [← himg]
    change Submodule.span ℝ ((Q : E →ₗ[ℝ] E) '' Set.range X) = ⊤
    rw [Submodule.span_image]
    rw [hfull, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr Q.surjective
  have hpermY : ∀ σ : Equiv.Perm (Fin 7),
      (∀ i j, ⟪Y i, Y j⟫ = ⟪Y (σ i), Y (σ j)⟫) →
      (∀ i, σ i = i) ∨ (∀ i, σ i = swap13_46 i) := by
    intro σ hgram
    apply hpermX σ
    intro i j
    have h := hgram i j
    simpa [Y, Q.inner_map_map] using h
  have hFG_Y : FullGroup Y = {id, (S0 : E → E)} :=
    fullGroup_eq_pair_of_swap hYcfg hYfull S0 hS0act hpermY
  have hFG_Cs : FullGroup Y = Cs := by
    rw [hFG_Y, Cs_eq_pair]
    rfl
  refine ⟨⟨Q, hFG_Cs⟩, ?_⟩
  rw [show FullGroup X = {id, (S : E → E)} from hFGX]
  exact vertexZ_orbitSizes hcfg S hSact

end Sphere.Work.M529
