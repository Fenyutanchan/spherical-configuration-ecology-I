import SphereWork.M529.Type.Basic
import SphereWork.M529.M2.HasType
import SphereWork.M529.M3.CenterFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Type
open Sphere.Proofs.M529Work.M2Types

namespace Sphere.Proofs.M529Work.Type

private lemma fin7_casesT (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma fin3_casesT (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### Action of the six C3v elements on the center branch -/

lemma centerZ_turn_rot (δ : ℝ) (i : Fin 7) :
    turn (2 * Real.pi / 3) 1 1 (Sphere.Work.M529.centerZ δ i) =
      Sphere.Work.M529.centerZ δ (M2Types.rotPerm i) := by
  obtain ⟨h0, h1, h3, h5, h2, h4, h6⟩ :=
    Sphere.Proofs.M529Work.M3.centerZ_coords_all δ
  rcases fin7_casesT i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, turn_xyz_north, show M2Types.rotPerm 0 = 0 by decide, ← h0]
  · rw [h1, turn_polar_pos, zero_add, show M2Types.rotPerm 1 = 3 by decide, ← h3]
  · rw [h2, turn_polar_pos, show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      show M2Types.rotPerm 2 = 4 by decide, ← h4]
  · rw [h3, turn_polar_pos, show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring,
      show M2Types.rotPerm 3 = 5 by decide, ← h5]
  · rw [h4, turn_polar_pos, show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring,
      show M2Types.rotPerm 4 = 6 by decide, ← h6]
  · rw [h5, turn_polar_pos,
      show 4 * Real.pi / 3 + 2 * Real.pi / 3 = 0 + 2 * Real.pi by ring,
      polar_add_two_pi, show M2Types.rotPerm 5 = 1 by decide, ← h1]
  · rw [h6, turn_polar_pos,
      show 5 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + 2 * Real.pi by ring,
      polar_add_two_pi, show M2Types.rotPerm 6 = 2 by decide, ← h2]

lemma centerZ_turn_ref (δ : ℝ) (i : Fin 7) :
    turn 0 (-1) 1 (Sphere.Work.M529.centerZ δ i) =
      Sphere.Work.M529.centerZ δ (M2Types.refPerm i) := by
  obtain ⟨h0, h1, h3, h5, h2, h4, h6⟩ :=
    Sphere.Proofs.M529Work.M3.centerZ_coords_all δ
  rcases fin7_casesT i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, turn_xyz_north, show M2Types.refPerm 0 = 0 by decide, ← h0]
  · rw [h1, turn_polar_neg, sub_zero, show M2Types.refPerm 1 = 1 by decide, ← h1]
  · rw [h2, turn_polar_neg, show 0 - Real.pi / 3 = 5 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, show M2Types.refPerm 2 = 6 by decide, ← h6]
  · rw [h3, turn_polar_neg, show 0 - 2 * Real.pi / 3 = 4 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, show M2Types.refPerm 3 = 5 by decide, ← h5]
  · rw [h4, turn_polar_neg, show 0 - Real.pi = Real.pi - 2 * Real.pi by ring,
      polar_sub_two_pi, show M2Types.refPerm 4 = 4 by decide, ← h4]
  · rw [h5, turn_polar_neg, show 0 - 4 * Real.pi / 3 = 2 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, show M2Types.refPerm 5 = 3 by decide, ← h3]
  · rw [h6, turn_polar_neg, show 0 - 5 * Real.pi / 3 = Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, show M2Types.refPerm 6 = 2 by decide, ← h2]

def c3vPermT (j : Fin 3) (pos : Bool) : Fin 7 → Fin 7 :=
  let r := match j with
    | 0 => id
    | 1 => M2Types.rotPerm
    | 2 => M2Types.rotPerm ∘ M2Types.rotPerm
  if pos then r else r ∘ M2Types.refPerm

lemma centerZ_turn_C3v_pos (δ : ℝ) (j : Fin 3) (i : Fin 7) :
    turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1
      (Sphere.Work.M529.centerZ δ i) =
      Sphere.Work.M529.centerZ δ (c3vPermT j true i) := by
  rcases fin3_casesT j with rfl | rfl | rfl
  · rw [show (((0 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 0 by norm_num,
      turn_zero_pos]
    rfl
  · rw [show (((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 2 * Real.pi / 3 by norm_num]
    exact centerZ_turn_rot δ i
  · rw [show (((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by
      norm_num; ring, turn_add_pos, centerZ_turn_rot, centerZ_turn_rot]
    rfl

lemma centerZ_turn_C3v_neg (δ : ℝ) (j : Fin 3) (i : Fin 7) :
    turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) (-1) 1
      (Sphere.Work.M529.centerZ δ i) =
      Sphere.Work.M529.centerZ δ (c3vPermT j false i) := by
  rw [turn_neg_comp]
  rcases fin3_casesT j with rfl | rfl | rfl
  · rw [show (((0 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 0 by norm_num, turn_zero_pos]
    exact centerZ_turn_ref δ i
  · rw [show (((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 2 * Real.pi / 3 by norm_num]
    rw [centerZ_turn_ref, centerZ_turn_rot]
    rfl
  · rw [show (((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by
      norm_num; ring, turn_add_pos, centerZ_turn_ref, centerZ_turn_rot, centerZ_turn_rot]
    rfl

/-! ### Gram-pattern preservation forces one of the six C3v permutations -/

private lemma pres_of_symm_iff {P : Fin 7 → Fin 7 → Prop} {Q : ℝ → Prop}
    (f : Fin 7 → Fin 7 → ℝ)
    (hfsymm : ∀ a b, f a b = f b a)
    (hPsymm : ∀ a b, P a b → P b a)
    (hP : ∀ a b, a < b → (P a b ↔ Q (f a b)))
    (σ : Equiv.Perm (Fin 7)) (hσ : ∀ a b, f (σ a) (σ b) = f a b) :
    ∀ i j, i ≠ j → (P i j ↔ P (σ i) (σ j)) := by
  have hPany : ∀ a b, a ≠ b → (P a b ↔ Q (f a b)) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hP a b h
    · rw [show P a b ↔ P b a from ⟨hPsymm a b, hPsymm b a⟩, hP b a h, hfsymm b a]
  intro i j hij
  have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
  rw [hPany i j hij, hPany (σ i) (σ j) hne, hσ i j]

lemma centerZ_perm_cases {δ : ℝ} (hδ : 0 < δ) (hδlt : codeM + δ < 0.211) :
    ∀ σ : Equiv.Perm (Fin 7),
      (∀ i j, ⟪Sphere.Work.M529.centerZ δ i, Sphere.Work.M529.centerZ δ j⟫ =
        ⟪Sphere.Work.M529.centerZ δ (σ i), Sphere.Work.M529.centerZ δ (σ j)⟫) →
      (∀ i, σ i = i) ∨ (∀ i, σ i = M2Types.rotPerm i) ∨
      (∀ i, σ i = M2Types.rotPerm (M2Types.rotPerm i)) ∨
      (∀ i, σ i = M2Types.refPerm i) ∨
      (∀ i, σ i = M2Types.rotPerm (M2Types.refPerm i)) ∨
      (∀ i, σ i = M2Types.rotPerm (M2Types.rotPerm (M2Types.refPerm i))) := by
  intro σ hgram
  have hbase : codeM < codeM + δ := by linarith
  have h21 : 0.21 < codeM + δ := by
    linarith [M2Types.codeM_bounds.1]
  have h211 : codeM + δ < 0.211 := hδlt
  have hq : codeM + δ < 1 / 4 := by linarith
  have hCiff := M2Types.center_C9_iff hbase h21 h211 hq
  have hAiff := M2Types.center_A3_iff hbase h21 h211 hq
  have hFiff := M2Types.center_F3_iff hbase h21 h211 hq
  let f : Fin 7 → Fin 7 → ℝ := fun i j =>
    ⟪Sphere.Work.M529.centerZ δ i, Sphere.Work.M529.centerZ δ j⟫
  have hfsymm : ∀ i j, f i j = f j i := fun i j => real_inner_comm _ _
  have hfg : ∀ i j, f (σ i) (σ j) = f i j := by
    intro i j
    exact (hgram i j).symm
  have hC : ∀ i j, i ≠ j → (C9 i j ↔ C9 (σ i) (σ j)) :=
    pres_of_symm_iff (Q := fun t => t = codeM + δ) f hfsymm (fun _ _ h => C9_symm h)
      (fun a b hab => by
        have h := hCiff a b hab
        simp only [f, Sphere.Work.M529.centerZ]
        exact h.symm)
      σ hfg
  have hA' : ∀ i j, i ≠ j → (A3 i j ↔ A3 (σ i) (σ j)) :=
    pres_of_symm_iff (Q := fun t => t ∈ Set.Ioo (-0.689 : ℝ) (-0.68)) f hfsymm
      (fun _ _ h => A3_symm h)
      (fun a b hab => by
        have h := hAiff a b hab
        simp only [f, Sphere.Work.M529.centerZ]
        exact h.symm)
      σ hfg
  have hF' : ∀ i j, i ≠ j → (F3 i j ↔ F3 (σ i) (σ j)) :=
    pres_of_symm_iff (Q := fun t => t < (-0.8 : ℝ)) f hfsymm (fun _ _ h => F3_symm h)
      (fun a b hab => by
        have h := hFiff a b hab
        simp only [f, Sphere.Work.M529.centerZ]
        exact h.symm)
      σ hfg
  exact M2Types.center_perm_structure σ hA' hC hF'


/-! ### Full group and orbit structure of the center branch -/

lemma centerZ_fullGroup {δ : ℝ} (hδ : 0 < δ) (hδlt : codeM + δ < 0.211)
    (hcfg : Configuration (Sphere.Work.M529.centerZ δ)) :
    FullGroup (Sphere.Work.M529.centerZ δ) = C3v := by
  let X := Sphere.Work.M529.centerZ δ
  have hfull : FullRank X := by
    have hM0 : 0 < codeM + δ := add_pos codeM_pos_local hδ
    have hM1 : codeM + δ < 1 / 4 := by linarith
    simpa [X, Sphere.Work.M529.centerZ] using M2Types.center_fullRank hM0 hM1
  have hpcases := centerZ_perm_cases hδ hδlt
  ext g
  constructor
  · rintro ⟨⟨U, hU⟩, hpres⟩
    rw [← hU] at hpres
    obtain ⟨σ, hσ⟩ := exists_perm_of_preserves hcfg.1 U hpres
    have hgram : ∀ i j, ⟪X i, X j⟫ = ⟪X (σ i), X (σ j)⟫ := by
      intro i j
      calc ⟪X i, X j⟫ = ⟪U (X i), U (X j)⟫ := (U.inner_map_map (X i) (X j)).symm
        _ = ⟪X (σ i), X (σ j)⟫ := by rw [hσ i, hσ j]
    have mkPos (j : Fin 3) (hσeq : ∀ i, σ i = c3vPermT j true i) : g ∈ C3v := by
      have h : ∀ i, (U : E → E) (X i) =
          turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1 (X i) := by
        intro i
        rw [hσ i, hσeq i]
        exact (centerZ_turn_C3v_pos δ j i).symm
      have he := turnO_eq_of_agree hfull (Or.inl rfl) U h
      exact ⟨j, 1, Or.inl rfl, by rw [← hU]; exact he⟩
    have mkNeg (j : Fin 3) (hσeq : ∀ i, σ i = c3vPermT j false i) : g ∈ C3v := by
      have h : ∀ i, (U : E → E) (X i) =
          turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) (-1) 1 (X i) := by
        intro i
        rw [hσ i, hσeq i]
        exact (centerZ_turn_C3v_neg δ j i).symm
      have he := turnO_eq_of_agree hfull (Or.inr rfl) U h
      exact ⟨j, -1, Or.inr rfl, by rw [← hU]; exact he⟩
    rcases hpcases σ hgram with hid | hrot | hrot2 | href | hrotref | hrot2ref
    · exact mkPos 0 (fun i => by rw [hid i]; simp [c3vPermT])
    · exact mkPos 1 (fun i => by rw [hrot i]; simp [c3vPermT])
    · exact mkPos 2 (fun i => by rw [hrot2 i]; simp [c3vPermT])
    · exact mkNeg 0 (fun i => by rw [href i]; simp [c3vPermT])
    · exact mkNeg 1 (fun i => by rw [hrotref i]; simp [c3vPermT])
    · exact mkNeg 2 (fun i => by rw [hrot2ref i]; simp [c3vPermT])
  · rintro ⟨j, s, hs, rfl⟩
    rcases hs with rfl | rfl
    · let U := turnO (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 (Or.inl rfl)
      refine ⟨⟨U, rfl⟩, ?_⟩
      apply preserves_of_action_inj (turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1)
      · intro x y hxy
        exact U.injective hxy
      · intro i
        exact centerZ_turn_C3v_pos δ j i
    · let U := turnO (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) (-1) (Or.inr rfl)
      refine ⟨⟨U, rfl⟩, ?_⟩
      apply preserves_of_action_inj (turn (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) (-1) 1)
      · intro x y hxy
        exact U.injective hxy
      · intro i
        exact centerZ_turn_C3v_neg δ j i

private lemma c3vPermT_pos_zero (j : Fin 3) : c3vPermT j true 0 = 0 := by
  fin_cases j <;> rfl

private lemma c3vPermT_neg_zero (j : Fin 3) : c3vPermT j false 0 = 0 := by
  fin_cases j <;> rfl

lemma centerZ_orbit_0 (δ : ℝ) :
    orbit C3v (Sphere.Work.M529.centerZ δ 0) = {Sphere.Work.M529.centerZ δ 0} := by
  let X := Sphere.Work.M529.centerZ δ
  ext q
  constructor
  · rintro ⟨g, hg, hq⟩
    obtain ⟨j, s, hs, rfl⟩ := hg
    rcases hs with rfl | rfl
    · rw [centerZ_turn_C3v_pos, c3vPermT_pos_zero] at hq
      simpa using hq.symm
    · rw [centerZ_turn_C3v_neg, c3vPermT_neg_zero] at hq
      simpa using hq.symm
  · rintro rfl
    refine ⟨turn (((0 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
      ⟨0, 1, Or.inl rfl, rfl⟩, ?_⟩
    rw [centerZ_turn_C3v_pos, show c3vPermT 0 true 0 = 0 by rfl]

lemma centerZ_orbit_1 (δ : ℝ) :
    orbit C3v (Sphere.Work.M529.centerZ δ 1) =
      ({Sphere.Work.M529.centerZ δ 1, Sphere.Work.M529.centerZ δ 3,
        Sphere.Work.M529.centerZ δ 5} : Set E) := by
  let X := Sphere.Work.M529.centerZ δ
  ext q
  constructor
  · rintro ⟨g, hg, hq⟩
    obtain ⟨j, s, hs, rfl⟩ := hg
    rcases hs with rfl | rfl
    · rw [centerZ_turn_C3v_pos] at hq
      have hm : c3vPermT j true 1 = 1 ∨ c3vPermT j true 1 = 3 ∨ c3vPermT j true 1 = 5 := by
        fin_cases j <;> decide
      rw [← hq]
      rcases hm with h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
    · rw [centerZ_turn_C3v_neg] at hq
      have hm : c3vPermT j false 1 = 1 ∨ c3vPermT j false 1 = 3 ∨ c3vPermT j false 1 = 5 := by
        fin_cases j <;> decide
      rw [← hq]
      rcases hm with h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
  · intro hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with h | h | h
    · rw [h]
      refine ⟨turn (((0 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨0, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1
    · rw [h]
      refine ⟨turn (((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨1, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1
    · rw [h]
      refine ⟨turn (((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨2, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1

lemma centerZ_orbit_2 (δ : ℝ) :
    orbit C3v (Sphere.Work.M529.centerZ δ 2) =
      ({Sphere.Work.M529.centerZ δ 2, Sphere.Work.M529.centerZ δ 4,
        Sphere.Work.M529.centerZ δ 6} : Set E) := by
  let X := Sphere.Work.M529.centerZ δ
  ext q
  constructor
  · rintro ⟨g, hg, hq⟩
    obtain ⟨j, s, hs, rfl⟩ := hg
    rcases hs with rfl | rfl
    · rw [centerZ_turn_C3v_pos] at hq
      have hm : c3vPermT j true 2 = 2 ∨ c3vPermT j true 2 = 4 ∨ c3vPermT j true 2 = 6 := by
        fin_cases j <;> decide
      rw [← hq]
      rcases hm with h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
    · rw [centerZ_turn_C3v_neg] at hq
      have hm : c3vPermT j false 2 = 2 ∨ c3vPermT j false 2 = 4 ∨ c3vPermT j false 2 = 6 := by
        fin_cases j <;> decide
      rw [← hq]
      rcases hm with h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
  · intro hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with h | h | h
    · rw [h]
      refine ⟨turn (((0 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨0, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1
    · rw [h]
      refine ⟨turn (((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨1, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1
    · rw [h]
      refine ⟨turn (((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) 1 1,
        ⟨2, 1, Or.inl rfl, rfl⟩, ?_⟩
      rw [centerZ_turn_C3v_pos]
      congr 1

lemma centerZ_orbitSizes {δ : ℝ} (hcfg : Configuration (Sphere.Work.M529.centerZ δ)) :
    OrbitSizes (Sphere.Work.M529.centerZ δ) C3v [1, 3, 3] := by
  let X := Sphere.Work.M529.centerZ δ
  let p : Fin 3 → E := ![X 0, X 1, X 2]
  refine ⟨p, ?_, ?_⟩
  · intro i
    rcases fin3_casesT i with rfl | rfl | rfl
    · refine ⟨⟨0, rfl⟩, ?_⟩
      dsimp [p]
      rw [centerZ_orbit_0, Set.ncard_singleton]
    · refine ⟨⟨1, rfl⟩, ?_⟩
      dsimp [p]
      rw [centerZ_orbit_1]
      have hset : ({X 1, X 3, X 5} : Set E) = ↑(({1, 3, 5} : Finset (Fin 7)).image X) := by
        ext x; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hcfg.1]
      decide
    · refine ⟨⟨2, rfl⟩, ?_⟩
      dsimp [p]
      rw [centerZ_orbit_2]
      have hset : ({X 2, X 4, X 6} : Set E) = ↑(({2, 4, 6} : Finset (Fin 7)).image X) := by
        ext x; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hcfg.1]
      decide
  · rintro x ⟨k, rfl⟩
    have horb (k : Fin 7) (i : Fin 3) : X k ∈ orbit C3v (p i) ↔
        (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
        (i = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6)) := by
      rcases fin3_casesT i with rfl | rfl | rfl
      · dsimp [p]
        rw [centerZ_orbit_0, Set.mem_singleton_iff]
        constructor
        · intro hk; exact Or.inl ⟨rfl, hcfg.1 hk⟩
        · rintro (⟨_, hk⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rw [hk]
          · exact absurd h (by decide)
          · exact absurd h (by decide)
      · dsimp [p]
        rw [centerZ_orbit_1]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl ⟨trivial, Or.inl (hcfg.1 h)⟩)
          · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inl (hcfg.1 h))⟩)
          · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inr (hcfg.1 h))⟩)
        · rintro (⟨h, _⟩ | ⟨_, hk | hk | hk⟩ | ⟨h, _⟩)
          · exact absurd h (by decide)
          · rw [hk]; exact Or.inl rfl
          · rw [hk]; exact Or.inr (Or.inl rfl)
          · rw [hk]; exact Or.inr (Or.inr rfl)
          · exact absurd h (by decide)
      · dsimp [p]
        rw [centerZ_orbit_2]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr ⟨trivial, Or.inl (hcfg.1 h)⟩)
          · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inl (hcfg.1 h))⟩)
          · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inr (hcfg.1 h))⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hk | hk | hk⟩)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · rw [hk]; exact Or.inl rfl
          · rw [hk]; exact Or.inr (Or.inl rfl)
          · rw [hk]; exact Or.inr (Or.inr rfl)
    have huniq (k : Fin 7) (i0 : Fin 3) (h0 : X k ∈ orbit C3v (p i0))
        (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
          (j = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6))) → j = i0) :
        ∃! i : Fin 3, X k ∈ orbit C3v (p i) :=
      ⟨i0, h0, fun j hj => hdec j ((horb k j).mp hj)⟩
    rcases fin7_casesT k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact huniq 0 0 ((horb 0 0).mpr (by decide)) (by decide)
    · exact huniq 1 1 ((horb 1 1).mpr (by decide)) (by decide)
    · exact huniq 2 2 ((horb 2 2).mpr (by decide)) (by decide)
    · exact huniq 3 1 ((horb 3 1).mpr (by decide)) (by decide)
    · exact huniq 4 2 ((horb 4 2).mpr (by decide)) (by decide)
    · exact huniq 5 1 ((horb 5 1).mpr (by decide)) (by decide)
    · exact huniq 6 2 ((horb 6 2).mpr (by decide)) (by decide)

end Sphere.Proofs.M529Work.Type

namespace Sphere.Work.M529

open Sphere.Proofs.M529Work.Type

theorem centerZ_hasType :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (centerZ δ) C3v [1, 3, 3] := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 0.211 - codeM := by
    have hpos : (0 : ℝ) < 0.211 - codeM := by
      have := Sphere.Work.M529.codeM_isRoot_local
      linarith [this.1, this.2.1]
    exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [hsmall, self_mem_nhdsWithin, centerZ_config_cap] with δ hδlt hδpos hcfgcap
  have hδ0 : 0 < δ := hδpos
  have hMlt : codeM + δ < 0.211 := by linarith
  have hFG := centerZ_fullGroup (δ := δ) hδ0 hMlt hcfgcap.1
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, by simpa using hFG⟩, ?_⟩
  rw [hFG]
  exact centerZ_orbitSizes hcfgcap.1

end Sphere.Work.M529
