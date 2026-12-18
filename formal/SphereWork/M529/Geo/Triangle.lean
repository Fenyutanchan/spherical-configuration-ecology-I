import SphereWork.M529.Geo.Comparison
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

private lemma deficit_identity (L : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    6*L^2 - gapSquare z =
      2*((L-z 0)*(L-z 1) + (L-z 0)*(L-z 2) + (L-z 1)*(L-z 2)) := by
  have hsum : z 0+z 1+z 2 = 0 := by simpa only [Fin.sum_univ_three] using hz
  rw [gapSquare, Fin.sum_univ_three]
  calc
    _ = 2*((L-z 0)*(L-z 1) + (L-z 0)*(L-z 2) + (L-z 1)*(L-z 2)) +
        (4*L-(z 0+z 1+z 2))*(z 0+z 1+z 2) := by ring
    _ = _ := by rw [hsum] <;> ring

lemma triangle_max_square {L : ℝ} {z : Vec 3}
    (hz : (∑ i, z i) = 0) (hcap : ∀ i, z i ≤ L) :
    gapSquare z ≤ 6*L^2 := by
  have ht (i j : Fin 3) : 0 ≤ (L-z i)*(L-z j) :=
    mul_nonneg (sub_nonneg.mpr (hcap i)) (sub_nonneg.mpr (hcap j))
  linarith only [deficit_identity L z hz, ht 0 1, ht 0 2, ht 1 2]

lemma triangle_eq_square_vertex {L : ℝ} {z : Vec 3}
    (hz : (∑ i, z i) = 0) (hcap : ∀ i, z i ≤ L) (he : gapSquare z = 6*L^2) :
    ∃ i : Fin 3, z i = -2*L ∧ ∀ j, j ≠ i → z j = L := by
  have hsum : z 0+z 1+z 2 = 0 := by simpa only [Fin.sum_univ_three] using hz
  have ht (i j : Fin 3) : 0 ≤ (L-z i)*(L-z j) :=
    mul_nonneg (sub_nonneg.mpr (hcap i)) (sub_nonneg.mpr (hcap j))
  have hd := deficit_identity L z hz
  have h01 : (L-z 0)*(L-z 1) = 0 := by
    linarith only [hd, he, ht 0 1, ht 0 2, ht 1 2]
  have h02 : (L-z 0)*(L-z 2) = 0 := by
    linarith only [hd, he, ht 0 1, ht 0 2, ht 1 2]
  have h12 : (L-z 1)*(L-z 2) = 0 := by
    linarith only [hd, he, ht 0 1, ht 0 2, ht 1 2]
  have last (h0 : z 0 = L) (h1 : z 1 = L) :
      ∃ i : Fin 3, z i = -2*L ∧ ∀ j, j ≠ i → z j = L := by
    refine ⟨2, by linarith only [hsum, h0, h1], ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    · exact (hj rfl).elim
  rcases mul_eq_zero.mp h01 with h0 | h1
  · have e0 : z 0 = L := by linarith only [h0]
    rcases mul_eq_zero.mp h12 with h1 | h2
    · exact last e0 (by linarith only [h1])
    · have e2 : z 2 = L := by linarith only [h2]
      refine ⟨1, by linarith only [hsum, e0, e2], ?_⟩
      intro j hj
      fin_cases j
      · exact e0
      · exact (hj rfl).elim
      · exact e2
  · have e1 : z 1 = L := by linarith only [h1]
    rcases mul_eq_zero.mp h02 with h0 | h2
    · exact last (by linarith only [h0]) e1
    · have e2 : z 2 = L := by linarith only [h2]
      refine ⟨0, by linarith only [hsum, e1, e2], ?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact e1
      · exact e2

def idealVertex (L : ℝ) (i : Fin 3) : Vec 3 := fun j => if j=i then -2*L else L

/-- Quantitative discrete stability of a nearly maximal squared norm. The
    nonnegative deficits of two distinct coordinates cannot both stay large. -/
lemma close_ideal_of_deficit {L U ε : ℝ} {z : Vec 3}
    (hL : 0 < L) (hε : 0 < ε) (hLU : L ≤ U) (hclose : U-L ≤ ε/6)
    (hz : (∑ i, z i) = 0) (hcap : ∀ i, z i ≤ U)
    (hdef : 6*U^2-gapSquare z < L*ε/3) :
    ∃ i, ‖z-idealVertex L i‖ < ε := by
  have hsum : z 0+z 1+z 2 = 0 := by simpa only [Fin.sum_univ_three] using hz
  have a_nonneg (i : Fin 3) : 0 ≤ U-z i := sub_nonneg.mpr (hcap i)
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, z i ≤ 0 := by
    by_contra! hbad
    linarith only [hsum,hbad 0,hbad 1,hbad 2]
  have hi' : L ≤ U-z i := by linarith only [hLU,hi]
  have splitFin (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
    fin_cases j <;> simp
  have hprod (j k : Fin 3) (hjk : j ≠ k) :
      (U-z j)*(U-z k) ≤ ((U-z 0)*(U-z 1)+(U-z 0)*(U-z 2)+(U-z 1)*(U-z 2)) := by
    have h01 := mul_nonneg (a_nonneg 0) (a_nonneg 1)
    have h02 := mul_nonneg (a_nonneg 0) (a_nonneg 2)
    have h12 := mul_nonneg (a_nonneg 1) (a_nonneg 2)
    rcases splitFin j with rfl | rfl | rfl <;> rcases splitFin k with rfl | rfl | rfl
    all_goals first | exact (hjk rfl).elim | nlinarith only [h01,h02,h12]
  have hother (j : Fin 3) (hj : j ≠ i) : |z j-L| ≤ ε/6 := by
    have hd := deficit_identity U z hz
    have ht := (mul_le_mul_of_nonneg_right hi' (a_nonneg j)).trans (hprod i j (Ne.symm hj))
    have he : L*(U-z j) < L*(ε/6) := by nlinarith only [hd,hdef,ht]
    have hh : U-z j < ε/6 := by
      by_contra! hn
      exact he.not_ge (mul_le_mul_of_nonneg_left hn hL.le)
    exact abs_le.mpr ⟨by linarith only [hh,hLU], by linarith only [hcap j,hclose]⟩
  have axis (a b c : ℝ) (h : a+b+c=0) (hb : |b-L| ≤ ε/6) (hc : |c-L| ≤ ε/6) :
      |a+2*L| ≤ ε/3 := by
    rw [show a+2*L = -((b-L)+(c-L)) by linarith only [h],abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [hb,hc])
  have hiD : |z i+2*L| ≤ ε/3 := by
    rcases splitFin i with rfl | rfl | rfl
    · exact axis _ _ _ hsum (hother 1 (by decide)) (hother 2 (by decide))
    · exact axis _ _ _ (by linarith only [hsum]) (hother 0 (by decide)) (hother 2 (by decide))
    · exact axis _ _ _ (by linarith only [hsum]) (hother 0 (by decide)) (hother 1 (by decide))
  refine ⟨i,?_⟩
  have he : 0 ≤ ε/3 := by positivity
  have hnorm : ‖z-idealVertex L i‖ ≤ ε/3 := by
    refine (pi_norm_le_iff_of_nonneg he).mpr fun j => ?_
    by_cases hj : j=i
    · subst j
      change ‖z i-(if i=i then -2*L else L)‖ ≤ ε/3
      rw [Real.norm_eq_abs,if_pos rfl]
      rw [show z i-(-2)*L = z i+2*L by ring]
      exact hiD
    · have hh := (hother j hj).trans (by linarith only [hε] : ε/6 ≤ ε/3)
      change ‖z j-(if j=i then -2*L else L)‖ ≤ ε/3
      rw [Real.norm_eq_abs,if_neg hj]
      exact hh
  exact hnorm.trans_lt (by linarith only [hε])

end

end Sphere.Proofs.M529Work.Geo
