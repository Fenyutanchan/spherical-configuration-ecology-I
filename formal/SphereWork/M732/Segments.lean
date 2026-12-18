import SphereWork.M732.Fixed
import SphereWork.M732.Boxes

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma between_mul {l x u a b t : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : a ≤ t*l ∧ t*l ≤ b) (hu : a ≤ t*u ∧ t*u ≤ b) :
    a ≤ t*x ∧ t*x ≤ b := by
  rcases le_total 0 t with ht | ht
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hx.1 ht),
      (mul_le_mul_of_nonneg_left hx.2 ht).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hx.2 ht),
      (mul_le_mul_of_nonpos_left hx.1 ht).trans hl.2⟩

namespace Seg

def Has (p : Seg) (x : ℝ) := rv p.l ≤ x ∧ x ≤ rv p.u

lemma point (i : ℤ) : (pt i).Has (rv i) := ⟨le_rfl,le_rfl⟩
lemma num (i : ℕ) : (OfNat.ofNat i : Seg).Has (i : ℝ) := by
  change (pt ((i : ℤ)*scale)).Has _
  simpa using point ((i : ℤ)*scale)

lemma one : (1 : Seg).Has 1 := by simpa using num 1
lemma two : (2 : Seg).Has 2 := by simpa using num 2

variable {p q : Seg} {x y : ℝ}

lemma Has.good (h : p.Has x) : p.good = true := by
  simpa [Seg.good] using (rv_le.mp (h.1.trans h.2))

lemma Has.raise (h : p.Has x) {t : ℤ} (ht : rv t ≤ x) : (p.raise t).Has x :=
  ⟨by simpa [Seg.raise] using And.intro h.1 ht,h.2⟩

lemma Has.lower (h : p.Has x) {t : ℤ} (ht : x ≤ rv t) : (p.lower t).Has x :=
  ⟨h.1,by simpa [Seg.lower] using And.intro h.2 ht⟩

lemma Has.add (h : p.Has x) (k : q.Has y) : (p+q).Has (x+y) := by
  change rv (p.l+q.l) ≤ x+y ∧ x+y ≤ rv (p.u+q.u)
  rw [rv_add,rv_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

lemma Has.sub (h : p.Has x) (k : q.Has y) : (p-q).Has (x-y) := by
  change rv (p.l-q.u) ≤ x-y ∧ x-y ≤ rv (p.u-q.l)
  rw [rv_sub,rv_sub]
  exact ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩

private lemma prod_bounds {l u i j : ℤ} (hl : l ≤ i*j) (hu : i*j ≤ u) :
    rv (l/scale) ≤ rv i * rv j ∧ rv i * rv j ≤ rv (-(-u/scale)) := by
  constructor
  · exact le_trans (rv_le.mpr (Int.ediv_le_ediv scale_pos hl)) (prodLo_le i j)
  · refine (prodHi_ge i j).trans (rv_le.mpr ?_)
    unfold prodHi prodLo
    rw [neg_mul]
    exact neg_le_neg (Int.ediv_le_ediv scale_pos (neg_le_neg hu))

lemma Has.mul (h : p.Has x) (k : q.Has y) : (p*q).Has (x*y) := by
  change (Seg.mul p q).Has _
  unfold Has Seg.mul
  apply between_mul k
  · rw [mul_comm x]
    apply between_mul h
    · apply prod_bounds <;> simp [mul_comm]
    · apply prod_bounds <;> simp [mul_comm]
  · rw [mul_comm x]
    apply between_mul h
    · apply prod_bounds <;> simp [mul_comm]
    · apply prod_bounds <;> simp [mul_comm]

lemma Has.inv (h : p.Has x) (hx : rv 1 ≤ x) : p.inv.Has (1/x) := by
  have hs : 0 < rv 1 := rv_pos.mpr (by decide)
  have hu := hs.trans_le (hx.trans h.2)
  have hl : 0 < rv (max 1 p.l) := by rw [rv_max]; exact lt_max_of_lt_left hs
  constructor
  · refine (down_le scale (rv_pos.mp hu)).trans ?_
    rw [rv_scale]
    exact one_div_le_one_div_of_le (hs.trans_le hx) h.2
  · refine le_trans ?_ (up_ge scale (rv_pos.mp hl))
    rw [rv_scale]
    apply one_div_le_one_div_of_le hl
    rw [rv_max]
    exact max_le hx h.1

lemma Has.div (h : p.Has x) (k : q.Has y) (hy : rv 1 ≤ y) : (p/q).Has (x/y) := by
  rw [show x/y = x*(1/y) by ring]
  exact h.mul (k.inv hy)

lemma Has.root (h : p.Has x) : p.root.Has (Real.sqrt x) :=
  ⟨(rootLo_le _).trans (Real.sqrt_le_sqrt h.1),
   (Real.sqrt_le_sqrt h.2).trans (rootHi_ge _)⟩

lemma Has.root_sq (h : p.Has (x^2)) (hx : 0 ≤ x) : p.root.Has x := by
  simpa [Real.sqrt_sq hx] using h.root

end Seg

end Sphere.Proofs.M732Work
