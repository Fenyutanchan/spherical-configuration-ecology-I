import SphereWork.M529.M2.Bridges
import SphereWork.M529.M3.FullRank7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs.M529Work.M2Types

open Sphere Sphere.Tasks Sphere.Proofs.M529Work.Geo
open Filter Topology
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ### Pair relations recording the Gram equality/order pattern -/

def A3 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 2 ∨ j = 4 ∨ j = 6)) ∨ (j = 0 ∧ (i = 2 ∨ i = 4 ∨ i = 6))

def C9 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 6)) ∨ (j = 1 ∧ (i = 2 ∨ i = 6)) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (j = 4 ∧ i = 5) ∨
  (i = 5 ∧ j = 6) ∨ (j = 5 ∧ i = 6)

def F3 (i j : Fin 7) : Prop :=
  (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
  (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
  (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3)

def P12 (i j : Fin 7) : Prop :=
  C9 i j ∨ (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2)

lemma A3_symm {i j : Fin 7} (h : A3 i j) : A3 j i := by
  fin_cases i <;> fin_cases j <;> simp_all [A3]

lemma C9_symm {i j : Fin 7} (h : C9 i j) : C9 j i := by
  fin_cases i <;> fin_cases j <;> simp_all [C9]

lemma F3_symm {i j : Fin 7} (h : F3 i j) : F3 j i := by
  fin_cases i <;> fin_cases j <;> simp_all [F3]

lemma P12_symm {i j : Fin 7} (h : P12 i j) : P12 j i := by
  fin_cases i <;> fin_cases j <;> simp_all [P12, C9]

lemma A3_force (σ : Equiv.Perm (Fin 7))
    (hA : ∀ i j : Fin 7, i ≠ j → (A3 i j ↔ A3 (σ i) (σ j))) :
    σ 0 = 0 ∧ ∀ i : Fin 7, (i = 2 ∨ i = 4 ∨ i = 6) → (σ i = 2 ∨ σ i = 4 ∨ σ i = 6) := by
  have h02 : A3 (σ 0) (σ 2) := (hA 0 2 (by decide)).mp (by simp [A3])
  have h04 : A3 (σ 0) (σ 4) := (hA 0 4 (by decide)).mp (by simp [A3])
  unfold A3 at h02 h04
  have h0 : σ 0 = 0 := by
    by_contra hne
    rcases h02 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hne h
    · have h2 : σ 2 = 0 := h
      rcases h04 with ⟨h', _⟩ | ⟨h', _⟩
      · exact hne h'
      · have h4 : σ 4 = 0 := h'
        have h24 : (2 : Fin 7) = 4 := σ.injective (h2.trans h4.symm)
        exact absurd h24 (by decide)
  refine ⟨h0, fun i hi => ?_⟩
  have hAi : A3 0 i := by rcases hi with rfl | rfl | rfl <;> simp [A3]
  have hni : (0 : Fin 7) ≠ i := by rcases hi with rfl | rfl | rfl <;> decide
  have h := (hA 0 i hni).mp hAi
  rw [h0] at h
  simpa [A3] using h

def rotPerm : Fin 7 → Fin 7 := ![0, 3, 4, 5, 6, 1, 2]
def refPerm : Fin 7 → Fin 7 := ![0, 1, 6, 5, 4, 3, 2]

lemma center_perm_structure (σ : Equiv.Perm (Fin 7))
    (hA : ∀ i j : Fin 7, i ≠ j → (A3 i j ↔ A3 (σ i) (σ j)))
    (hC : ∀ i j : Fin 7, i ≠ j → (C9 i j ↔ C9 (σ i) (σ j)))
    (hF : ∀ i j : Fin 7, i ≠ j → (F3 i j ↔ F3 (σ i) (σ j))) :
    (∀ i, σ i = i) ∨ (∀ i, σ i = rotPerm i) ∨
    (∀ i, σ i = rotPerm (rotPerm i)) ∨
    (∀ i, σ i = refPerm i) ∨
    (∀ i, σ i = rotPerm (refPerm i)) ∨
    (∀ i, σ i = rotPerm (rotPerm (refPerm i))) := by
  obtain ⟨h0, hL⟩ := A3_force σ hA
  have hU (j : Fin 7) (hj : j = 1 ∨ j = 3 ∨ j = 5) :
      σ j = 1 ∨ σ j = 3 ∨ σ j = 5 := by
    have hCj : C9 0 j := by rcases hj with rfl | rfl | rfl <;> simp [C9]
    have hnj : (0 : Fin 7) ≠ j := by rcases hj with rfl | rfl | rfl <;> decide
    have h := (hC 0 j hnj).mp hCj
    rw [h0] at h
    simpa [C9] using h
  have hF14 : F3 (σ 1) (σ 4) := (hF 1 4 (by decide)).mp (by simp [F3])
  have hF36 : F3 (σ 3) (σ 6) := (hF 3 6 (by decide)).mp (by simp [F3])
  have hF52 : F3 (σ 5) (σ 2) := (hF 5 2 (by decide)).mp (by simp [F3])
  have h1 := hU 1 (by simp)
  have h3 := hU 3 (by simp)
  have h5 := hU 5 (by simp)
  rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3
  · exfalso; exact absurd (σ.injective (h1.trans h3.symm)) (by decide)
  · -- (1,3): identity
    have h5' : σ 5 = 5 := by
      rcases h5 with h5 | h5 | h5
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
      · exact h5
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    left; intro i; fin_cases i <;> simp_all
  · -- (1,5): reflection
    have h5' : σ 5 = 3 := by
      rcases h5 with h5 | h5 | h5
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
      · exact h5
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    right; right; right; left; intro i; fin_cases i <;> simp_all [refPerm]
  · -- (3,1): rot ∘ ref
    have h5' : σ 5 = 5 := by
      rcases h5 with h5 | h5 | h5
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
      · exact h5
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    right; right; right; right; left; intro i; fin_cases i <;> simp_all [rotPerm, refPerm]
  · exfalso; exact absurd (σ.injective (h1.trans h3.symm)) (by decide)
  · -- (3,5): rotation
    have h5' : σ 5 = 1 := by
      rcases h5 with h5 | h5 | h5
      · exact h5
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    right; left; intro i; fin_cases i <;> simp_all [rotPerm]
  · -- (5,1): rot^2
    have h5' : σ 5 = 3 := by
      rcases h5 with h5 | h5 | h5
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
      · exact h5
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    right; right; left; intro i; fin_cases i <;> simp_all [rotPerm]
  · -- (5,3): rot^2 ∘ ref
    have h5' : σ 5 = 1 := by
      rcases h5 with h5 | h5 | h5
      · exact h5
      · exact absurd (σ.injective (h5.trans h3.symm)) (by decide)
      · exact absurd (σ.injective (h5.trans h1.symm)) (by decide)
    simp [F3, h1] at hF14; simp [F3, h3] at hF36; simp [F3, h5'] at hF52
    right; right; right; right; right; intro i; fin_cases i <;> simp_all [rotPerm, refPerm]
  · exfalso; exact absurd (σ.injective (h1.trans h3.symm)) (by decide)

def swap13_46 : Equiv.Perm (Fin 7) := Equiv.swap 1 3 * Equiv.swap 4 6

lemma vertex_perm_structure (σ : Equiv.Perm (Fin 7)) (v : Fin 7 → Fin 7 → ℝ)
    (hA : ∀ i j : Fin 7, i ≠ j → (v i j ∈ Set.Ioo (-0.689) (-0.68) ↔ A3 i j))
    (hP : ∀ i j : Fin 7, i ≠ j → (0 < v i j ↔ P12 i j))
    (hlt : v 0 2 < v 0 4) (heq : v 0 4 = v 0 6)
    (hv : ∀ i j : Fin 7, v (σ i) (σ j) = v i j) :
    (∀ i, σ i = i) ∨ (∀ i, σ i = swap13_46 i) := by
  have hApres : ∀ i j : Fin 7, i ≠ j → (A3 i j ↔ A3 (σ i) (σ j)) := by
    intro i j hij
    have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    rw [← hA i j hij, ← hA (σ i) (σ j) hne, hv]
  have hPpres : ∀ i j : Fin 7, i ≠ j → (P12 i j ↔ P12 (σ i) (σ j)) := by
    intro i j hij
    have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    rw [← hP i j hij, ← hP (σ i) (σ j) hne, hv]
  obtain ⟨h0, hL⟩ := A3_force σ hApres
  have hσ2 : σ 2 = 2 := by
    have h2mem := hL 2 (by simp)
    have hlt' : v 0 (σ 2) < v 0 (σ 4) := by
      have := hv 0 2; have := hv 0 4
      rw [h0] at *
      linarith [hlt]
    have heq' : v 0 (σ 4) = v 0 (σ 6) := by
      have h1 := hv 0 4; have h2 := hv 0 6
      rw [h0] at h1 h2
      linarith [heq]
    rcases h2mem with h2 | h2 | h2
    · exact h2
    · exfalso
      have h4mem := hL 4 (by simp)
      rcases h4mem with h4 | h4 | h4
      · rw [h2, h4] at hlt'
        linarith [hlt]
      · exact absurd (σ.injective (h2.trans h4.symm)) (by decide)
      · rw [h2, h4] at hlt'
        linarith [heq, hlt]
    · exfalso
      have h4mem := hL 4 (by simp)
      rcases h4mem with h4 | h4 | h4
      · rw [h2, h4] at hlt'
        linarith [hlt, heq, hlt']
      · rw [h2] at hlt'
        rw [h4] at hlt'
        have hsv : v 0 6 < v 0 6 := by
          rw [heq] at hlt'; exact hlt'
        exact lt_irrefl _ hsv
      · exact absurd (σ.injective (h2.trans h4.symm)) (by decide)
  have hP0 : ∀ j : Fin 7, P12 0 j ↔ (j = 1 ∨ j = 3 ∨ j = 5) := by
    intro j; fin_cases j <;> simp [P12, C9]
  have hP1 : ∀ j : Fin 7, P12 1 j ↔ (j = 0 ∨ j = 2 ∨ j = 6) := by
    intro j; fin_cases j <;> simp [P12, C9]
  have hP2 : ∀ j : Fin 7, P12 2 j ↔ (j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 6) := by
    intro j; fin_cases j <;> simp [P12, C9]
  have hP3 : ∀ j : Fin 7, P12 3 j ↔ (j = 0 ∨ j = 2 ∨ j = 4) := by
    intro j; fin_cases j <;> simp [P12, C9]
  -- σ fixes 0 and 2, preserves L = {4,6}, and preserves U = {1,3,5}
  have h46 : σ 4 = 4 ∨ σ 4 = 6 := by
    have hm := hL 4 (by simp)
    rcases hm with h | h | h
    · exact absurd (σ.injective (h.trans hσ2.symm)) (by decide)
    · left; exact h
    · right; exact h
  have h66 : σ 6 = 4 ∨ σ 6 = 6 := by
    have hm := hL 6 (by simp)
    rcases hm with h | h | h
    · exact absurd (σ.injective (h.trans hσ2.symm)) (by decide)
    · left; exact h
    · right; exact h
  have hσ1 : σ 1 = 1 ∨ σ 1 = 3 := by
    have hm : σ 1 = 1 ∨ σ 1 = 3 ∨ σ 1 = 5 := by
      have := (hPpres 0 1 (by decide)).mp (by simp [P12, C9])
      rw [h0] at this
      exact (hP0 (σ 1)).mp this
    have hm2 : σ 1 = 1 ∨ σ 1 = 3 ∨ σ 1 = 4 ∨ σ 1 = 6 := by
      have := (hPpres 2 1 (by decide)).mp (by simp [P12, C9])
      rw [hσ2] at this
      exact (hP2 (σ 1)).mp this
    rcases hm with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rcases hm2 with h2 | h2 | h2 | h2 <;> exact absurd (h.symm.trans h2) (by decide)
  rcases hσ1 with h1 | h1
  · -- identity
    have h3 : σ 3 = 3 := by
      have hm : σ 3 = 1 ∨ σ 3 = 3 ∨ σ 3 = 5 := by
        have := (hPpres 0 3 (by decide)).mp (by simp [P12, C9])
        rw [h0] at this
        exact (hP0 (σ 3)).mp this
      rcases hm with h | h | h
      · exact absurd (σ.injective (h.trans h1.symm)) (by decide)
      · exact h
      · have hm2 : σ 3 = 1 ∨ σ 3 = 3 ∨ σ 3 = 4 ∨ σ 3 = 6 := by
          have := (hPpres 2 3 (by decide)).mp (by simp [P12, C9])
          rw [hσ2] at this
          exact (hP2 (σ 3)).mp this
        exfalso
        rcases hm2 with h2 | h2 | h2 | h2 <;> exact absurd (h.symm.trans h2) (by decide)
    have h5 : σ 5 = 5 := by
      have hm : σ 5 = 1 ∨ σ 5 = 3 ∨ σ 5 = 5 := by
        have := (hPpres 0 5 (by decide)).mp (by simp [P12, C9])
        rw [h0] at this
        exact (hP0 (σ 5)).mp this
      rcases hm with h | h | h
      · exact absurd (σ.injective (h.trans h1.symm)) (by decide)
      · exact absurd (σ.injective (h.trans h3.symm)) (by decide)
      · exact h
    have h4 : σ 4 = 4 := by
      rcases h46 with h | h
      · exact h
      · exfalso
        have h16 : P12 (σ 1) (σ 6) := (hPpres 1 6 (by decide)).mp (by simp [P12, C9])
        rw [h1] at h16
        rcases h66 with h6 | h6
        · rw [h6] at h16
          have := (hP1 4).mp h16
          simp at this
        · exact absurd (σ.injective (h.trans h6.symm)) (by decide)
    have h6 : σ 6 = 6 := by
      rcases h66 with h | h
      · exact absurd (σ.injective (h4.trans h.symm)) (by decide)
      · exact h
    left; intro i; fin_cases i <;> simp [h0, h1, hσ2, h3, h4, h5, h6]
  · -- reflection
    have h3 : σ 3 = 1 := by
      have hm : σ 3 = 1 ∨ σ 3 = 3 ∨ σ 3 = 5 := by
        have := (hPpres 0 3 (by decide)).mp (by simp [P12, C9])
        rw [h0] at this
        exact (hP0 (σ 3)).mp this
      rcases hm with h | h | h
      · exact h
      · exact absurd (σ.injective (h.trans h1.symm)) (by decide)
      · have hm2 : σ 3 = 1 ∨ σ 3 = 3 ∨ σ 3 = 4 ∨ σ 3 = 6 := by
          have := (hPpres 2 3 (by decide)).mp (by simp [P12, C9])
          rw [hσ2] at this
          exact (hP2 (σ 3)).mp this
        exfalso
        rcases hm2 with h2 | h2 | h2 | h2 <;> exact absurd (h.symm.trans h2) (by decide)
    have h5 : σ 5 = 5 := by
      have hm : σ 5 = 1 ∨ σ 5 = 3 ∨ σ 5 = 5 := by
        have := (hPpres 0 5 (by decide)).mp (by simp [P12, C9])
        rw [h0] at this
        exact (hP0 (σ 5)).mp this
      rcases hm with h | h | h
      · exact absurd (σ.injective (h.trans h3.symm)) (by decide)
      · exact absurd (σ.injective (h.trans h1.symm)) (by decide)
      · exact h
    have h6 : σ 6 = 4 := by
      have h16 : P12 (σ 1) (σ 6) := (hPpres 1 6 (by decide)).mp (by simp [P12, C9])
      rw [h1] at h16
      have hp := (hP3 (σ 6)).mp h16
      rcases h66 with h | h
      · exact h
      · exfalso; rw [h] at hp; simp at hp
    have h4 : σ 4 = 6 := by
      rcases h46 with h | h
      · exact absurd (σ.injective (h.trans h6.symm)) (by decide)
      · exact h
    right; intro i; fin_cases i <;> simp [swap13_46, h0, h1, hσ2, h3, h4, h5, h6] <;> decide

set_option maxHeartbeats 800000 in
lemma center_C9_iff {M : ℝ} (hbase : codeM < M) (h21 : 0.21 < M) (h211 : M < 0.211)
    (hq : M < 1/4) :
    ∀ i j : Fin 7, i < j → (⟪gapLine M 0 i, gapLine M 0 j⟫ = M ↔ C9 i j) := by
  have hM0 : 0 < M := by linarith
  have hM2 : M^2 ≤ 1 := by nlinarith
  have hup := sectorUp_zero (m := M) hM2
  have hfar := sectorFar_zero (m := M) hM2
  have hlow := sectorLower_zero hM0 hq
  have hnear := sectorNear_zero hM0 hq
  have hdepth := sectorDepth_zero' M
  obtain ⟨hAb1,hAb2⟩ := depth_bounds_center h21 h211
  obtain ⟨hUp1,hUp2⟩ := up_bounds_center h21 h211
  have hFar := far_lt_center h21 h211
  have hLow := low_bounds_center h21 h211
  have hLowLe := low_lt_M (le_of_lt hbase) hq
  obtain ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ :=
    gapPair_data M 0 (by simp)
  have hline := gapLine_zero_eq M
  intro i j hij
  rw [hline]
  change gapPair M 0 i j = M ↔ C9 i j
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [C9, Pi.zero_apply, e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,
      hnear, hup, hfar, hlow, hdepth]
    try linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq]
    try (constructor <;> linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try (intro h; linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try decide

set_option maxHeartbeats 800000 in
lemma center_A3_iff {M : ℝ} (hbase : codeM < M) (h21 : 0.21 < M) (h211 : M < 0.211)
    (hq : M < 1/4) :
    ∀ i j : Fin 7, i < j →
      (⟪gapLine M 0 i, gapLine M 0 j⟫ ∈ Set.Ioo (-0.689) (-0.68) ↔ A3 i j) := by
  have hM0 : 0 < M := by linarith
  have hM2 : M^2 ≤ 1 := by nlinarith
  have hup := sectorUp_zero (m := M) hM2
  have hfar := sectorFar_zero (m := M) hM2
  have hlow := sectorLower_zero hM0 hq
  have hnear := sectorNear_zero hM0 hq
  have hdepth := sectorDepth_zero' M
  obtain ⟨hAb1,hAb2⟩ := depth_bounds_center h21 h211
  obtain ⟨hUp1,hUp2⟩ := up_bounds_center h21 h211
  have hFar := far_lt_center h21 h211
  have hLow := low_bounds_center h21 h211
  have hLowLe := low_lt_M (le_of_lt hbase) hq
  obtain ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ :=
    gapPair_data M 0 (by simp)
  have hline := gapLine_zero_eq M
  intro i j hij
  rw [hline]
  change gapPair M 0 i j ∈ Set.Ioo (-0.689) (-0.68) ↔ A3 i j
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [A3, e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,
      hnear, hup, hfar, hlow, hdepth]
    try linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq]
    try (constructor <;> linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try (intro h; linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try decide

set_option maxHeartbeats 800000 in
lemma center_F3_iff {M : ℝ} (hbase : codeM < M) (h21 : 0.21 < M) (h211 : M < 0.211)
    (hq : M < 1/4) :
    ∀ i j : Fin 7, i < j →
      (⟪gapLine M 0 i, gapLine M 0 j⟫ < -0.8 ↔ F3 i j) := by
  have hM0 : 0 < M := by linarith
  have hM2 : M^2 ≤ 1 := by nlinarith
  have hup := sectorUp_zero (m := M) hM2
  have hfar := sectorFar_zero (m := M) hM2
  have hlow := sectorLower_zero hM0 hq
  have hnear := sectorNear_zero hM0 hq
  have hdepth := sectorDepth_zero' M
  obtain ⟨hAb1,hAb2⟩ := depth_bounds_center h21 h211
  obtain ⟨hUp1,hUp2⟩ := up_bounds_center h21 h211
  have hFar := far_lt_center h21 h211
  have hLow := low_bounds_center h21 h211
  have hLowLe := low_lt_M (le_of_lt hbase) hq
  obtain ⟨e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56⟩ :=
    gapPair_data M 0 (by simp)
  have hline := gapLine_zero_eq M
  intro i j hij
  rw [hline]
  change gapPair M 0 i j < -0.8 ↔ F3 i j
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [F3, e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,
      hnear, hup, hfar, hlow, hdepth]
    try linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq]
    try (constructor <;> linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try (intro h; linarith [hAb1, hAb2, hUp1, hUp2, hFar, hLow, hLowLe, hbase, h21, h211, hq])
    try decide


end

end Sphere.Proofs.M529Work.M2Types

