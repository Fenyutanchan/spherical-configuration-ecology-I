/- 本文件改编自已合并的 `SphereWork/M564/Move.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Move.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M584/Move.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
/- Adapted from SphereWork/M506/Move.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
import SphereWork.M567.Reach

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X Y : Points n}

lemma doubled (f : ℝ → ℝ) (X : Points n) :
    Energy (dot f) X + Energy (dot f) X =
      ∑ i, ∑ j, if i = j then 0 else f ⟪X i,X j⟫ := by
  let e (i j : Fin n) := if i < j then f ⟪X i,X j⟫ else 0
  have h : Energy (dot f) X = ∑ i, ∑ j, e i j := by
    simp only [Energy,dot,e,Finset.sum_filter]
  have he (i j : Fin n) : (if i = j then 0 else f ⟪X i,X j⟫) = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.ne,h.not_gt]
    · simp [h,e]
    · simp [e,h,h.ne',h.not_gt,real_inner_comm (X i) (X j)]
  simp only [h,he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

lemma energy_move (f : ℝ → ℝ) (Q : O) (σ : Equiv.Perm (Fin n))
    (e : ∀ i, Y i = Q (X (σ i))) : Energy (dot f) Y = Energy (dot f) X := by
  have h : Energy (dot f) Y + Energy (dot f) Y = Energy (dot f) X + Energy (dot f) X := by
    rw [doubled,doubled,← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else f ⟪X i,X j⟫)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else f ⟪X (σ i),X j⟫)]
    simp only [e,Q.inner_map_map,EmbeddingLike.apply_eq_iff_eq]
  linarith

lemma config_move (hc : Configuration X) (Q : O) (σ : Equiv.Perm (Fin n)) :
    Configuration (fun i => Q (X (σ i))) :=
  ⟨Q.injective.comp (hc.1.comp σ.injective),fun _ => (Q.norm_map _).trans (hc.2 _)⟩

lemma align (hc : Configuration X) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ Y : Points n, Configuration Y → dist (shape X) (shape Y) < d →
      ∃ v : sectionSpace X, ‖v‖ < r ∧ shape Y = shape (sliceMap X v) := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (reach hc r hr)
  refine ⟨d,hd,fun Y hY hy => ?_⟩
  obtain ⟨Q,σ,he⟩ := (shape_dist_le_iff X Y dist_nonneg).mp (le_refl _)
  let Z := fun i => Q (Y (σ i))
  have hZ : dist Z X < d := by
    rw [dist_comm]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) hy
    intro i
    rw [dist_eq_norm]
    exact he i
  obtain ⟨v,hv,e⟩ := h hZ (config_move hY Q σ)
  exact ⟨v,hv,((shape_eq_iff Z Y).mpr ⟨Q,σ,fun _ => rfl⟩).symm.trans e⟩

lemma energy_shape (f : ℝ → ℝ) (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,e⟩ := (shape_eq_iff _ _).mp h
  exact energy_move _ Q σ e

end Sphere.Work.M567
