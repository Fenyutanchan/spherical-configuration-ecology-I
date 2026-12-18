import SphereWork.M529.Branch.Contacts
import SphereWork.M529.Core.Rank
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Numeric
open Sphere.Proofs.M529Work.M1Rigidity

namespace Sphere.Work.M529

lemma relCoeffAll_ne_zero {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    ∀ p : Fin 7 × Fin 7, relCoeffAll b x y p ≠ 0 := by
  intro p
  have hcm : 0 < codeM := codeM_pos_local
  have hα : 0 < 2 * b + codeM * x := by positivity
  have hγ : 0 < (2 * codeM + b * y) / (3 * b) := by positivity
  unfold relCoeffAll
  split_ifs
  · exact hα.ne'
  · exact hγ.ne'
  · norm_num

lemma row_linIndep_S9 : LinearIndependent ℝ (fun p : {p : Fin 7 × Fin 7 // p ∈ S9f} => rowFn p.1) := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  have hb : 0 < b := by linarith [W.bl]
  have hx : 0 < x := by linarith [W.xl]
  have hy : 0 < y := by linarith [W.yl]
  exact row_linearIndependent_subset (S := S9f) S9f_subset_S12f hb H
    (fun p _ => relCoeffAll_ne_zero hb hx hy p) (pdrop := (2,4)) (by decide) (by decide)

lemma row_linIndep_S11 : LinearIndependent ℝ (fun p : {p : Fin 7 × Fin 7 // p ∈ S11f} => rowFn p.1) := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  have hb : 0 < b := by linarith [W.bl]
  have hx : 0 < x := by linarith [W.xl]
  have hy : 0 < y := by linarith [W.yl]
  exact row_linearIndependent_subset (S := S11f) S11f_subset_S12f hb H
    (fun p _ => relCoeffAll_ne_zero hb hx hy p) (pdrop := (4,6)) (by decide) (by decide)

lemma surj_S9_at_optSeven :
    ∀ t : {p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ,
      ∃ v : Points 7, Tangent optSeven v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S9f}, edgeD optSeven v p.1.1 p.1.2 = t p := by
  have hli : LinearIndependent ℝ
      (fun p : {p : Fin 7 × Fin 7 // p ∈ S9f} =>
        fun v : {u : Points 7 // Tangent optSeven u} => edgeD optSeven v.1 p.1.1 p.1.2) := by
    have h0 := row_linIndep_S9
    rw [Fintype.linearIndependent_iff] at h0 ⊢
    intro c hc
    apply h0 c
    apply LinearMap.ext
    intro v
    let v' : {u : Points 7 // Tangent optSeven u} := ⟨v.1, (v.2 : Tangent optSeven v.1)⟩
    have hv := congrFun hc v'
    have hv' : (∑ p : {p : Fin 7 × Fin 7 // p ∈ S9f}, c p * edgeD optSeven v.1 p.1.1 p.1.2) = 0 := by
      simpa [v'] using hv
    calc (∑ p : {p : Fin 7 × Fin 7 // p ∈ S9f}, c p • rowFn p.1) v
        = ∑ p : {p : Fin 7 × Fin 7 // p ∈ S9f}, c p * edgeD optSeven v.1 p.1.1 p.1.2 := by
          simp [Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, rowFn, smul_eq_mul]
      _ = 0 := hv'
  exact rows_surj (X := optSeven) (e := fun p : {p : Fin 7 × Fin 7 // p ∈ S9f} => p.1) hli

lemma surj_S11_at_optSeven :
    ∀ t : {p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ,
      ∃ v : Points 7, Tangent optSeven v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S11f}, edgeD optSeven v p.1.1 p.1.2 = t p := by
  have hli : LinearIndependent ℝ
      (fun p : {p : Fin 7 × Fin 7 // p ∈ S11f} =>
        fun v : {u : Points 7 // Tangent optSeven u} => edgeD optSeven v.1 p.1.1 p.1.2) := by
    have h0 := row_linIndep_S11
    rw [Fintype.linearIndependent_iff] at h0 ⊢
    intro c hc
    apply h0 c
    apply LinearMap.ext
    intro v
    let v' : {u : Points 7 // Tangent optSeven u} := ⟨v.1, (v.2 : Tangent optSeven v.1)⟩
    have hv := congrFun hc v'
    have hv' : (∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f}, c p * edgeD optSeven v.1 p.1.1 p.1.2) = 0 := by
      simpa [v'] using hv
    calc (∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f}, c p • rowFn p.1) v
        = ∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f}, c p * edgeD optSeven v.1 p.1.1 p.1.2 := by
          simp [Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, rowFn, smul_eq_mul]
      _ = 0 := hv'
  exact rows_surj (X := optSeven) (e := fun p : {p : Fin 7 × Fin 7 // p ∈ S11f} => p.1) hli

lemma eventually_surj_S9 :
    ∀ᶠ X in 𝓝 optSeven, UnitPoints X →
      ∀ t : {p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ,
        ∃ v : Points 7, Tangent X v ∧
          ∀ p : {p : Fin 7 × Fin 7 // p ∈ S9f}, edgeD X v p.1.1 p.1.2 = t p :=
  rows_near (X0 := optSeven) (e := fun p : {p : Fin 7 × Fin 7 // p ∈ S9f} => p.1) surj_S9_at_optSeven

lemma eventually_surj_S11 :
    ∀ᶠ X in 𝓝 optSeven, UnitPoints X →
      ∀ t : {p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ,
        ∃ v : Points 7, Tangent X v ∧
          ∀ p : {p : Fin 7 × Fin 7 // p ∈ S11f}, edgeD X v p.1.1 p.1.2 = t p :=
  rows_near (X0 := optSeven) (e := fun p : {p : Fin 7 × Fin 7 // p ∈ S11f} => p.1) surj_S11_at_optSeven

end Sphere.Work.M529
