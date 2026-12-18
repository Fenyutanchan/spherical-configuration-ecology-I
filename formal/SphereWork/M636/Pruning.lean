import SphereWork.M636.CoulombTangent
import SphereWork.M636.TripleCount

namespace Sphere.Work.M636
open scoped RealInnerProductSpace BigOperators

theorem edgeSum_affine (f : Fin 7 → Fin 7 → ℝ) (a b : ℝ) :
    edgeSum (fun i j => a+b*f i j) = 21*a + b*edgeSum f := by
  classical
  simp only [edgeSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

theorem edgeVal_sum (f : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j, edgeVal f i j) = (∑ i, f i i) + 2*edgeSum f := by
  classical
  simp only [edgeSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, edgeVal]
  norm_num
  ring

/-- The total unordered-edge dot product of seven unit vectors is at least
minus 7/2, regardless of pairwise constraints. -/
theorem edgeDotSum_lower (X : Sphere.Points 7) (hX : ∀ i, ‖X i‖ = 1) :
    -(7/2 : ℝ) ≤ edgeSum (fun i j => ⟪X i, X j⟫) := by
  have h := edgeVal_sum (fun i j => ⟪X i, X j⟫)
  have he : ∀ i j, edgeVal (fun i j => ⟪X i, X j⟫) i j = ⟪X i, X j⟫ := by
    intro i j
    unfold edgeVal
    split
    · rfl
    · exact real_inner_comm (X i) (X j)
  simp_rw [he] at h
  have hd : ∀ i, ⟪X i, X i⟫ = (1 : ℝ) := by
    intro i
    rw [real_inner_self_eq_norm_sq, hX i]
    norm_num
  simp_rw [hd] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at h
  have hp : (0 : ℝ) ≤ ⟪∑ i, X i, ∑ i, X i⟫ := real_inner_self_nonneg
  simp only [sum_inner, inner_sum] at hp
  rw [Finset.sum_comm] at hp
  linarith

theorem edgeSum_single_le (f : Fin 7 → Fin 7 → ℝ)
    (ipos : ∀ i j, i < j → 0 ≤ f i j) (i j : Fin 7) (hij : i < j) :
    f i j ≤ edgeSum f := by
  classical
  unfold edgeSum
  have hh : j ∈ Finset.univ.filter (fun k : Fin 7 => i < k) := by simp [hij]
  refine (Finset.single_le_sum (fun k hk => ipos i k (Finset.mem_filter.mp hk).2) hh).trans ?_
  exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg
    (fun b hb => ipos a b (Finset.mem_filter.mp hb).2)) (Finset.mem_univ i)

/-- A cheap pruning bound derived with two rational Coulomb tangents.
It proves directly that an edge of inner product at least .82 costs too
much, rather than forcing the expensive SDP certificate near collisions. -/
theorem longEdge_prune (t : Fin 7 → Fin 7 → ℝ)
    (ht : ∀ i j, i < j → -1 ≤ t i j ∧ t i j < 1)
    (hs : -(7/2 : ℝ) ≤ edgeSum t)
    (i j : Fin 7) (hij : i < j) (hbig : (41/50 : ℝ) ≤ t i j) :
    (1449/100 : ℝ) < edgeSum (fun i j => coulombDot (t i j)) := by
  let m₁ : ℝ := 41/50
  let m₂ : ℝ := -27/125
  let c₁ : ℝ := 5/3
  let c₂ : ℝ := 1603/2500
  let A : ℝ → ℝ := fun u => c₂*(1+(u-m₂)/(2*(1-m₂)))
  have hc₁ : c₁ ≤ coulombDot m₁ := by
    unfold coulombDot
    dsimp [c₁,m₁]
    rw [show (2*(1-41/50) : ℝ) = (3/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3/5)]
    norm_num
  have hc₂ : c₂ ≤ coulombDot m₂ := by
    let r := Real.sqrt (2*(1-m₂))
    have hr : 0 < r := Real.sqrt_pos.2 (by norm_num [m₂])
    have hrr : r^2 = 2*(1-m₂) := Real.sq_sqrt (by norm_num [m₂])
    have hle : r ≤ (2500/1603 : ℝ) := by
      by_contra! hn
      have hpos := mul_pos (sub_pos.mpr hn) (add_pos hr (by norm_num : 0 < (2500/1603 : ℝ)))
      norm_num [m₂] at hrr
      nlinarith
    change c₂ ≤ r⁻¹
    rw [← one_div]
    apply (le_div_iff₀ hr).2
    dsimp [c₂]
    nlinarith
  have hnon : ∀ a b, a < b → 0 ≤ coulombDot (t a b) - A (t a b) := by
    intro a b hab
    apply sub_nonneg.mpr
    apply coulombDot_tangent_rounded _ _ _ (by norm_num [m₂]) (ht a b hab).2 hc₂
    have hp := (ht a b hab).1
    norm_num [m₂]
    linarith
  have hfirst : c₁*(1+(t i j-m₁)/(2*(1-m₁))) ≤ coulombDot (t i j) := by
    apply coulombDot_tangent_rounded _ _ _ (by norm_num [m₁]) (ht i j hij).2 hc₁
    norm_num [m₁]
    linarith
  have hres := edgeSum_single_le _ hnon i j hij
  have hsub : edgeSum (fun i j => coulombDot (t i j) - A (t i j)) =
      edgeSum (fun i j => coulombDot (t i j)) - edgeSum (fun i j => A (t i j)) := by
    unfold edgeSum
    simp only [Finset.sum_sub_distrib]
  rw [hsub] at hres
  have hA : (fun i j => A (t i j)) =
      fun i j => c₂*(1-m₂/(2*(1-m₂))) + (c₂/(2*(1-m₂)))*t i j := by
    funext i j
    simp [A, div_eq_mul_inv]
    ring
  rw [hA, edgeSum_affine] at hres
  norm_num [c₁,c₂,m₁,m₂,A] at hres hfirst hbig hs ⊢
  linarith

end Sphere.Work.M636