import SphereTasks.Part5
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/- The compact cap argument adapts the unit-sphere/closed inequality construction
   in SphereProofs/M569.lean, upstream 4927360, CC BY-NC 4.0, removing centering. -/
lemma configOfCap {X : Points n} {a : ℝ} (hu : ∀ i, ‖X i‖ = 1)
    (hc : MaxLe X a) (ha : a < 1) : Configuration X := by
  have neq (i j : Fin n) (hij : i < j) (e : X i = X j) : False := by
    have h := (hc i j hij).trans_lt ha
    rw [e, real_inner_self_eq_norm_sq, hu j, one_pow] at h
    exact lt_irrefl _ h
  refine ⟨fun i j he => ?_, hu⟩
  exact le_antisymm (le_of_not_gt fun h => neq j i h he.symm)
    (le_of_not_gt fun h => neq i j h he)

lemma capCompact {a : ℝ} (ha : a < 1) :
    IsCompact {X : Points n | Configuration X ∧ MaxLe X a} := by
  have he : {X : Points n | Configuration X ∧ MaxLe X a} =
      {X : Points n | ∀ i, ‖X i‖ = 1} ∩ {X : Points n | MaxLe X a} := by
    ext X
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨configOfCap h.1 h.2 ha, h.2⟩⟩
  rw [he]
  have hu : IsCompact {X : Points n | ∀ i, ‖X i‖ = 1} := by
    have hs : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin n => {x : E | ‖x‖ = 1}) (fun _ => hs)
  apply hu.inter_right
  unfold MaxLe
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply i).inner (continuous_apply j)) continuous_const

lemma energyContinuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Points n => Energy (dot f) X) := by
  unfold Energy dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))

lemma existsCapMin {a : ℝ} (ha : a < 1) {f : ℝ → ℝ} (hf : Continuous f)
    {Y : Points n} (hy : Configuration Y) (hY : MaxLe Y a) :
    ∃ X : Points n, capMin f a X := by
  obtain ⟨X, hX, hm⟩ := (capCompact (n := n) ha).exists_isMinOn
    ⟨Y, hy, hY⟩ (energyContinuous hf).continuousOn
  exact ⟨X, hX.1, hX.2, fun Z hz hZ => hm (show Configuration Z ∧ MaxLe Z a from ⟨hz, hZ⟩)⟩

private lemma twoEnergy (f : ℝ → ℝ) (X : Points n) :
    2 * Energy (dot f) X =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f ⟪X i, X j⟫ := by
  classical
  unfold Energy dot
  simp only [Finset.sum_filter]
  have hs : (∑ i : Fin n, ∑ j : Fin n, if i < j then f ⟪X i,X j⟫ else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f ⟪X i,X j⟫ else 0 := by
    rw [Finset.sum_comm]
    simp_rw [real_inner_comm]
  rw [two_mul]
  conv_lhs => congr; skip; rw [hs]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_lt_of_ge hij.le]
  · simp
  · simp [hji, hji.ne.symm, not_lt_of_ge hji.le]

lemma energy_eq_of_shape {X Y : Points n} (h : shape X = shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  classical
  obtain ⟨U, σ, he⟩ := (shape_eq_iff X Y).mp h
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [twoEnergy, twoEnergy]
  simp_rw [he, LinearIsometryEquiv.inner_map_map]
  have heq : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else f ⟪Y (σ i), Y (σ j)⟫) =
      ∑ i : Fin n, ∑ j : Fin n, if σ i = σ j then (0 : ℝ) else f ⟪Y (σ i), Y (σ j)⟫ := by
    simp
  rw [heq, Equiv.sum_comp σ (fun i => ∑ j : Fin n, if i = σ j then 0 else f ⟪Y i, Y (σ j)⟫)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ
    (fun j => if i = j then 0 else f ⟪Y i, Y j⟫)

lemma configuration_of_shape {X Y : Points n} (h : shape X = shape Y)
    (hy : Configuration Y) : Configuration X := by
  obtain ⟨U, σ, he⟩ := (shape_eq_iff X Y).mp h
  refine ⟨?_, fun i => ?_⟩
  · intro i j hij
    rw [he i, he j] at hij
    exact σ.injective (hy.1 (U.injective hij))
  · rw [he i, U.norm_map, hy.2]

lemma maxLe_of_shape {X Y : Points n} (h : shape X = shape Y) {a : ℝ}
    (hy : MaxLe Y a) : MaxLe X a := by
  obtain ⟨U, σ, he⟩ := (shape_eq_iff X Y).mp h
  intro i j hij
  rw [he i, he j, LinearIsometryEquiv.inner_map_map]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hab | hba
  · exact hy _ _ hab
  · rw [real_inner_comm]
    exact hy _ _ hba

lemma capMin_of_shape {X Y : Points n} (h : shape X = shape Y) {a : ℝ}
    {f : ℝ → ℝ} (hy : capMin f a Y) : capMin f a X := by
  refine ⟨configuration_of_shape h hy.1, maxLe_of_shape h hy.2.1, fun Z hZ hz => ?_⟩
  rw [energy_eq_of_shape h f]
  exact hy.2.2 Z hZ hz

end

end Sphere.Proofs.M529Work.Geo
