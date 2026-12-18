import SphereTasks.Part5
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Numeric
open Sphere.Tasks

namespace M525Work

private noncomputable def cost (K B : ℝ) (x : Vec 3) : ℝ :=
  K / 6 * (∑ i, x i ^ 2) + B / 2 * ∏ i, x i

private lemma indices (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

-- At K = LB, the cost is a positive multiple of a weighted sum of squares.
-- Two vanishing summands already force the centre or a vertex.
private lemma critical {L : ℝ} {x : Vec 3} (hs : (∑ i, x i) = 0) (hb : ∀ i, x i ≤ L) :
    let R := L * (∑ i, x i ^ 2) + 3 * ∏ i, x i
    0 ≤ R ∧ (R = 0 → x = 0 ∨ ∃ i, x i = -2 * L) := by
  rw [Fin.sum_univ_three] at hs
  have e : 3 * (L * (∑ i, x i ^ 2) + 3 * ∏ i, x i) =
      (L - x 0) * (x 1 - x 2) ^ 2 + (L - x 1) * (x 2 - x 0) ^ 2 +
      (L - x 2) * (x 0 - x 1) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.prod_univ_three, show x 2 = -(x 0 + x 1) by linarith]
    ring
  have h₀ := mul_nonneg (sub_nonneg.mpr (hb 0)) (sq_nonneg (x 1 - x 2))
  have h₁ := mul_nonneg (sub_nonneg.mpr (hb 1)) (sq_nonneg (x 2 - x 0))
  have h₂ := mul_nonneg (sub_nonneg.mpr (hb 2)) (sq_nonneg (x 0 - x 1))
  constructor
  · linarith only [e, h₀, h₁, h₂]
  intro hz
  have a : (L - x 0) * (x 1 - x 2) ^ 2 = 0 := by linarith only [e, hz, h₀, h₁, h₂]
  have b : (L - x 1) * (x 2 - x 0) ^ 2 = 0 := by linarith only [e, hz, h₀, h₁, h₂]
  simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at a b
  rcases a with a | a <;> rcases b with b | b
  · exact .inr ⟨2, by linarith⟩
  · exact .inr ⟨1, by linarith⟩
  · exact .inr ⟨0, by linarith⟩
  · left
    funext i
    rcases indices i with rfl | rfl | rfl <;> simp <;> linarith

-- Each coordinate lies in [-2L,L]. Summing (L-xᵢ)(2L+xᵢ) gives the bound.
private lemma radius {L : ℝ} {x : Vec 3} (hs : (∑ i, x i) = 0) (hb : ∀ i, x i ≤ L) :
    (∑ i, x i ^ 2) ≤ 6 * L ^ 2 := by
  rw [Fin.sum_univ_three] at hs ⊢
  have ht (i : Fin 3) : 0 ≤ (L - x i) * (2 * L + x i) := by
    refine mul_nonneg (sub_nonneg.mpr (hb i)) ?_
    rcases indices i with rfl | rfl | rfl <;> linarith [hb 0, hb 1, hb 2]
  linarith only [ht 0, ht 1, ht 2, congrArg (fun t => L * t) hs]

private lemma vertex {L : ℝ} {x : Vec 3} (hs : (∑ i, x i) = 0) (hb : ∀ i, x i ≤ L)
    (hv : ∃ i, x i = -2 * L) (K B : ℝ) :
    cost K B x = (K - L * B) * L ^ 2 := by
  rw [Fin.sum_univ_three] at hs
  unfold cost
  rw [Fin.sum_univ_three, Fin.prod_univ_three]
  obtain ⟨i, hi⟩ := hv
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  rcases indices i with rfl | rfl | rfl
  · rw [hi, show x 1 = L by linarith, show x 2 = L by linarith]
    ring
  · rw [hi, show x 0 = L by linarith, show x 2 = L by linarith]
    ring
  · rw [hi, show x 0 = L by linarith, show x 1 = L by linarith]
    ring

-- Away from the critical parameter, the remaining term is linear in the squared radius.
private lemma bounds {L K B : ℝ} {x : Vec 3} (hB : 0 < B)
    (hs : (∑ i, x i) = 0) (hb : ∀ i, x i ≤ L) :
    (L * B ≤ K → 0 ≤ cost K B x) ∧
    (K ≤ L * B → (K - L * B) * L ^ 2 ≤ cost K B x) ∧
    (cost K B x ≤ 0 → cost K B x ≤ (K - L * B) * L ^ 2 →
      x = 0 ∨ ∃ i, x i = -2 * L) := by
  obtain ⟨hr, he⟩ := critical hs hb
  have hc (h : L * B ≤ K) :=
    mul_nonneg (sub_nonneg.mpr h) (Finset.sum_nonneg
      (s := Finset.univ) (fun i _ => sq_nonneg (x i)))
  have hv (h : K ≤ L * B) := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (radius hs hb))
  unfold cost
  refine ⟨fun h => ?_, fun h => ?_, fun h₀ h₁ => ?_⟩
  · linarith only [hc h, mul_nonneg hB.le hr]
  · linarith only [hv h, mul_nonneg hB.le hr]
  · apply he
    apply le_antisymm _ hr
    by_contra! h
    rcases le_total (L * B) K with hk | hk
    · linarith only [hc hk, mul_pos hB h, h₀]
    · linarith only [hv hk, mul_pos hB h, h₁]

end M525Work
open M525Work

theorem verifiedM525 : M525 := by
  intro L K B z hL hB hs hb
  change (∀ x : Vec 3, (∑ i, x i) = 0 → (∀ i, x i ≤ L) → cost K B z ≤ cost K B x) ↔ _
  have hzero : cost K B 0 = 0 := by simp [cost]
  constructor
  · intro hmin
    have h₀ := hmin 0 (by simp) (fun _ => hL.le)
    rw [hzero] at h₀
    let v : Vec 3 := ![-2 * L, L, L]
    have vs : (∑ i, v i) = 0 := by simp [v, Fin.sum_univ_three]; ring
    have vb : ∀ i, v i ≤ L := by
      intro i
      rcases indices i with rfl | rfl | rfl
      · change -2 * L ≤ L
        linarith
      · exact le_rfl
      · exact le_rfl
    have h₁ := hmin v vs vb
    rw [vertex vs vb ⟨0, rfl⟩ K B] at h₁
    rcases (bounds hB hs hb (K := K)).2.2 h₀ h₁ with hz | hz
    · left
      rw [hz, hzero] at h₁
      refine ⟨hz, ?_⟩
      by_contra! hk
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hk) (pow_pos hL 2)).not_ge h₁
    · right
      rw [vertex hs hb hz K B] at h₀
      refine ⟨?_, hz⟩
      by_contra! hk
      exact (mul_pos (sub_pos.mpr hk) (pow_pos hL 2)).not_ge h₀
  · intro h x hxs hxb
    have hx := bounds hB hxs hxb (K := K)
    rcases h with ⟨hz, hk⟩ | ⟨hk, hz⟩
    · rw [hz, hzero]
      exact hx.1 hk
    · rw [vertex hs hb hz K B]
      exact hx.2.1 hk

end Sphere.Proofs.M529Work.Numeric
