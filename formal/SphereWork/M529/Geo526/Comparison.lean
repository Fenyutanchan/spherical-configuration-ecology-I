import SphereTasks.Part5
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

def gapSquare (z : Vec 3) : ℝ := ∑ i, z i ^ 2
def gapProduct (z : Vec 3) : ℝ := ∏ i, z i

lemma gapSquare_pos {z : Vec 3} (hz : z ≠ 0) : 0 < gapSquare z := by
  have ht : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := ht
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j : Fin 3 => z j ^ 2)
      (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))

lemma cubicFloor (h525 : M525) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    {z : Vec 3} (hz : (∑ i, z i) = 0) (hcap : ∀ i, z i ≤ a) :
    0 ≤ (a * B) / 6 * gapSquare z + B / 2 * gapProduct z := by
  have hmin := (h525 a (a * B) B (0 : Vec 3) ha hB
    (by simp) (fun _ => ha.le)).mpr (Or.inl ⟨rfl, le_rfl⟩)
  simpa [gapSquare, gapProduct, Fin.prod_univ_succ] using hmin z hz hcap

/-- A strict quadratic margin over the exactly tied cubic absorbs a quadratic-normalized
remainder. Unlike a compactness argument, the estimate is strict for arbitrarily small nonzero z. -/
lemma strictCubicGap (h525 : M525) {a A B ε R : ℝ} (ha : 0 < a) (hB : 0 < B)
    {z : Vec 3} (hz : (∑ i, z i) = 0) (hcap : ∀ i, z i ≤ a) (hne : z ≠ 0)
    (hmargin : a * B + 6 * ε < A) (hrem : -ε * gapSquare z ≤ R) :
    0 < A / 6 * gapSquare z + B / 2 * gapProduct z + R := by
  have hcubic := cubicFloor h525 ha hB hz hcap
  have hc : 0 < (A - a * B) / 6 - ε := by linarith
  have hq := mul_pos hc (gapSquare_pos hne)
  nlinarith only [hcubic, hq, hrem]

end

end Sphere.Proofs.M529Work.Geo526
