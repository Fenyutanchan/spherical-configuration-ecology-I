import SphereTasks.Part5
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.Type

/-! ### Orthogonal turns and basic action lemmas -/

theorem inner_xyzT (x y z u v w : ℝ) : ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

def turnLM (a s : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s 1
  map_add' p q := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring

lemma turn_norm (a s : ℝ) (hs : Sign s) (p : E) : ‖turn a s 1 p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖turn a s 1 p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := by
      ext k; fin_cases k <;> rfl
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [inner_xyzT, inner_xyzT]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      (Real.cos a * p 0 - Real.sin a * (s * p 1)) * (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
          (Real.sin a * p 0 + Real.cos a * (s * p 1)) * (Real.sin a * p 0 + Real.cos a * (s * p 1)) +
          1 * p 2 * (1 * p 2) =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * p 0 ^ 2 +
            (Real.cos a ^ 2 + Real.sin a ^ 2) * (s ^ 2 * p 1 ^ 2) + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hcs, hs2]; ring
  nlinarith [norm_nonneg (turn a s 1 p), norm_nonneg p]

def turnO (a s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM a s) (turn_norm a s hs)).toLinearIsometryEquiv rfl

lemma turnO_coe_apply (a s : ℝ) (hs : Sign s) (p : E) :
    (turnO a s hs : E → E) p = turn a s 1 p := rfl

lemma turn_xyz_north (a s : ℝ) : turn a s 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k
  fin_cases k <;> simp [turn, xyz]

lemma turn_polar_pos (a z φ : ℝ) : turn a 1 1 (polar z φ) = polar z (φ + a) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma turn_polar_neg (a z φ : ℝ) : turn a (-1) 1 (polar z φ) = polar z (a - φ) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_sub, Real.sin_sub] <;> ring

lemma polar_add_two_pi (z φ : ℝ) : polar z (φ + 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polar_sub_two_pi (z φ : ℝ) : polar z (φ - 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

lemma turn_add_pos (a b : ℝ) (p : E) :
    turn (a + b) 1 1 p = turn a 1 1 (turn b 1 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma turn_neg_comp (a : ℝ) (p : E) :
    turn a (-1) 1 p = turn a 1 1 (turn 0 (-1) 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz]

lemma turn_zero_pos (p : E) : turn 0 1 1 p = p := by
  ext k
  fin_cases k <;> simp [turn, xyz]

/-! ### Generic permutation and rank lemmas -/

lemma exists_perm_of_preserves {n : ℕ} {X : Points n} (hX : Function.Injective X)
    (U : O) (hU : Preserves X (U : E → E)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, U (X i) = X (σ i) := by
  classical
  have hmem : ∀ i, ∃ j, U (X i) = X j := by
    intro i
    have hx : U (X i) ∈ (U : E → E) '' Set.range X := ⟨X i, ⟨i, rfl⟩, rfl⟩
    rw [hU] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, hj.symm⟩
  let f : Fin n → Fin n := fun i => Classical.choose (hmem i)
  have hf : ∀ i, U (X i) = X (f i) := fun i => Classical.choose_spec (hmem i)
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hX
    apply U.injective
    rw [hf i, hf j, hij]
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  exact hf i

lemma eq_of_agree_range {n : ℕ} {X : Points n} (hfull : FullRank X)
    {U V : E →ₗ[ℝ] E} (h : ∀ i, U (X i) = V (X i)) : U = V := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range X) := by
    rw [hfull]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact h i
  | zero => simp
  | add y z _ _ ihy ihz => simp [ihy, ihz]
  | smul a y _ ihy => simp [ihy]

lemma turnO_eq_of_agree {n : ℕ} {X : Points n} (hfull : FullRank X)
    {a s : ℝ} (hs : Sign s) (U : O)
    (h : ∀ i, (U : E → E) (X i) = turn a s 1 (X i)) :
    (U : E → E) = turn a s 1 := by
  have hlm : (U : E →ₗ[ℝ] E) = turnLM a s :=
    eq_of_agree_range (U := (U : E →ₗ[ℝ] E)) (V := turnLM a s) hfull h
  funext x
  exact congrArg (fun f : E →ₗ[ℝ] E => f x) hlm

lemma preserves_of_action {n : ℕ} {X : Points n} (S : E → E) (f : Equiv.Perm (Fin n))
    (h : ∀ i, S (X i) = X (f i)) : Preserves X S := by
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨f i, (h i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨X (f.symm j), ⟨f.symm j, rfl⟩, ?_⟩
    rw [h (f.symm j), Equiv.apply_symm_apply]

lemma preserves_id (X : Points 7) : Preserves X id := by
  ext y
  simp

lemma turnO_mem_C3v (j : Fin 3) {s : ℝ} (hs : Sign s) :
    ((turnO (((j : Fin 3).val : ℝ) * (2 * Real.pi / 3)) s hs : O) : E → E) ∈ C3v :=
  ⟨j, s, hs, rfl⟩

lemma turnO_mem_Cs {s : ℝ} (hs : Sign s) :
    ((turnO 0 s hs : O) : E → E) ∈ Cs :=
  ⟨s, hs, rfl⟩

lemma Cs_eq_pair : Cs = {id, turn 0 (-1) 1} := by
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with rfl | rfl
    · left
      funext p
      exact turn_zero_pos p
    · right; rfl
  · rintro (rfl | rfl)
    · refine ⟨1, Or.inl rfl, ?_⟩
      funext p
      exact (turn_zero_pos p).symm
    · exact ⟨-1, Or.inr rfl, rfl⟩

end Sphere.Proofs.M529Work.Type

namespace Sphere.Proofs.M529Work.Type

lemma preserves_of_action_inj {n : ℕ} {X : Points n} (S : E → E) (hS : Function.Injective S)
    (f : Fin n → Fin n) (h : ∀ i, S (X i) = X (f i)) : Preserves X S := by
  have hsub : S '' Set.range X ⊆ Set.range X := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨f i, (h i).symm⟩
  have hge : (Set.range X).ncard ≤ (S '' Set.range X).ncard := by
    rw [Set.ncard_image_of_injective _ hS]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range X)

end Sphere.Proofs.M529Work.Type
