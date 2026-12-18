import SphereTasks.Part5
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Topology BigOperators
open Filter

namespace Sphere.Work.M529

/-- Finite-dimensional Farkas lemma for a single sign condition. -/
lemma exists_nonneg_weights {V : Type} [AddCommGroup V] [Module ℝ V]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (J : V →ₗ[ℝ] (ι → ℝ)) (hJ : Function.Surjective J)
    (g : V →ₗ[ℝ] ℝ) (hsign : ∀ v, (∀ i, J v i < 0) → 0 ≤ g v) :
    ∃ W : ι → ℝ, (∀ i, 0 ≤ W i) ∧ ∀ v, g v = - ∑ i, W i * J v i := by
  classical
  obtain ⟨S, hS⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hJ)
  have hSapp : ∀ y : ι → ℝ, J (S y) = y := by
    intro y
    have := congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => f y) hS
    simpa using this
  let u0 : V := S (fun _ => (-1 : ℝ))
  have hu0 : ∀ i, J u0 i = (-1 : ℝ) := by
    intro i
    have := congrFun (hSapp (fun _ => (-1 : ℝ))) i
    simpa [u0] using this
  -- prove g vanishes on ker J using limits from both v and -v
  have hker : ∀ v : V, J v = 0 → g v = 0 := by
    intro v hv
    have hneg1 : ∀ t : ℝ, 0 < t → 0 ≤ g v + t * g u0 := by
      intro t ht
      have hw : ∀ i, J (v + t • u0) i < 0 := by
        intro i
        have h := congrFun (map_add J v (t • u0)) i
        simp only [Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h
        rw [h, hv, Pi.zero_apply, hu0 i]
        nlinarith
      have hh := hsign (v + t • u0) hw
      simpa [map_add, map_smul, smul_eq_mul] using hh
    have hneg2 : ∀ t : ℝ, 0 < t → 0 ≤ -g v + t * g u0 := by
      intro t ht
      have hw : ∀ i, J (-v + t • u0) i < 0 := by
        intro i
        have h := congrFun (map_add J (-v) (t • u0)) i
        simp only [Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h
        rw [h, map_neg, hv, Pi.neg_apply, Pi.zero_apply, neg_zero, hu0 i]
        nlinarith
      have hh := hsign (-v + t • u0) hw
      simpa [map_add, map_smul, smul_eq_mul] using hh
    -- limits: g v ≥ 0 and -g v ≥ 0
    have hl1 : Tendsto (fun t : ℝ => g v + t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 (g v)) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h1 : Tendsto (fun t : ℝ => t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid.mul_const (g u0)
      simpa using h1.const_add (g v)
    have hl2 : Tendsto (fun t : ℝ => -g v + t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 (-g v)) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h1 : Tendsto (fun t : ℝ => t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid.mul_const (g u0)
      simpa using h1.const_add (-g v)
    have hge : 0 ≤ g v := by
      refine ge_of_tendsto hl1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hneg1 t ht
    have hle : 0 ≤ -g v := by
      refine ge_of_tendsto hl2 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hneg2 t ht
    linarith
  -- factor g through J
  let ψ : (ι → ℝ) →ₗ[ℝ] ℝ := g.comp S
  have hψJ : ∀ v, ψ (J v) = g v := by
    intro v
    change g (S (J v)) = g v
    have hz : g (S (J v) - v) = 0 := hker (S (J v) - v) (by
      rw [map_sub, hSapp, sub_self])
    rw [map_sub] at hz
    linarith
  let W : ι → ℝ := fun i => -ψ (Pi.single i 1)
  have hW_nonneg : ∀ i, 0 ≤ W i := by
    intro i
    let e_i : ι → ℝ := Pi.single i 1
    let v_i : V := S e_i
    have hv_i : J v_i = e_i := hSapp e_i
    have hcond : ∀ t : ℝ, 0 < t → 0 ≤ W i + t * g u0 := by
      intro t ht
      have hw : ∀ j, J (-v_i + t • u0) j < 0 := by
        intro j
        have h := congrFun (map_add J (-v_i) (t • u0)) j
        simp only [Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h
        rw [h, map_neg, hv_i, hu0 j]
        by_cases hji : j = i
        · subst hji
          simp [e_i, Pi.single_eq_same]
          nlinarith
        · simp [e_i, Pi.single_eq_of_ne hji]
          nlinarith
      have hh := hsign (-v_i + t • u0) hw
      have hgval : g (-v_i + t • u0) = W i + t * g u0 := by
        rw [map_add, map_neg, map_smul, smul_eq_mul]
        change -g (S e_i) + t * g u0 = W i + t * g u0
        have hWi : W i = -g (S e_i) := rfl
        rw [hWi]
      rw [hgval] at hh
      exact hh
    have hl : Tendsto (fun t : ℝ => W i + t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 (W i)) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h1 : Tendsto (fun t : ℝ => t * g u0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid.mul_const (g u0)
      simpa using h1.const_add (W i)
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hcond t ht
  refine ⟨W, hW_nonneg, fun v => ?_⟩
  have hsum : ψ (J v) = ∑ i, J v i * ψ (Pi.single i 1) := by
    have h := LinearMap.pi_apply_eq_sum_univ ψ (J v)
    simp only [smul_eq_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (fun j : ι => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [hf]
  rw [← hψJ v, hsum]
  rw [show (∑ i, J v i * ψ (Pi.single i 1)) =
      - ∑ i, W i * J v i by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold W
    ring]

end Sphere.Work.M529
