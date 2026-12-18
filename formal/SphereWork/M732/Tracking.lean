import SphereWork.M732.Fixed

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

structure Coord where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  hx : |x| ≤ 1
  hy : |y| ≤ 1
  hz : |z| ≤ 1
  hw : |w| ≤ 1

lemma abs_sum {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le _ _).trans (add_le_add h k)

lemma abs_prod {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

lemma abs_unit {x y a : ℝ} (h : |x| ≤ a) (k : |y| ≤ 1) : |x*y| ≤ a := by
  simpa only [mul_one] using abs_prod h k

namespace Aff

def eval (a : Aff) (q : Coord) : ℝ :=
  rv a.o + rv a.x*q.x + rv a.y*q.y + rv a.z*q.z + rv a.w*q.w

def Fits (a : Aff) (q : Coord) (t : ℝ) : Prop := |t - a.eval q| ≤ rv a.r

variable {a b : Aff} {q : Coord} {x y : ℝ}

lemma const_fit (q : Coord) (i : ℤ) : (const i).Fits q (rv i) := by
  simp [Fits,eval,const]

lemma num_fit (q : Coord) (i : ℕ) : (OfNat.ofNat i : Aff).Fits q (i : ℝ) := by
  change (const ((i : ℤ)*scale)).Fits _ _
  simpa using const_fit q ((i : ℤ)*scale)

lemma one_fit (q : Coord) : (1 : Aff).Fits q 1 := by simpa using num_fit q 1
lemma zero_fit (q : Coord) : (0 : Aff).Fits q 0 := by simpa using num_fit q 0
lemma two_fit (q : Coord) : (2 : Aff).Fits q 2 := by simpa using num_fit q 2
lemma three_fit (q : Coord) : (3 : Aff).Fits q 3 := by simpa using num_fit q 3

lemma sym_fit {i : ℤ} (h : |x| ≤ rv i) (q : Coord) : (sym i).Fits q x := by
  simpa [Fits,eval,sym] using h

lemma seg_fit {l u : ℤ} (h : rv l ≤ x) (k : x ≤ rv u) (q : Coord) : (seg l u).Fits q x := by
  have h' : (l+u)/2+(l+u)/2 ≤ l+u := by omega
  have hh := rv_le.mpr h'
  rw [rv_add,rv_add l u] at hh
  simp only [Fits,eval,seg,rv_zero,zero_mul,add_zero,rv_sub,abs_le]
  constructor <;> linarith only [h,k,hh]

lemma sqSym_fit {i : ℤ} (h : |x| ≤ rv i) (q : Coord) : (sqSym i).Fits q (x^2) := by
  apply seg_fit (by rw [rv_zero]; exact sq_nonneg _)
  have t := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq, sq_abs] at t
  exact t.trans (prodHi_ge _ _)

lemma Fits.rem (h : a.Fits q x) : 0 ≤ rv a.r :=
  (abs_nonneg _).trans h

lemma Fits.close (h : a.Fits q x) : |x-rv a.o| ≤ rv a.dr := by
  have hx := abs_unit (le_rfl : |rv a.x| ≤ _) q.hx
  have hy := abs_unit (le_rfl : |rv a.y| ≤ _) q.hy
  have hz := abs_unit (le_rfl : |rv a.z| ≤ _) q.hz
  have hw := abs_unit (le_rfl : |rv a.w| ≤ _) q.hw
  have hp := abs_sum (abs_sum (abs_sum (abs_sum hx hy) hz) hw) (show |x-a.eval q| ≤ _ from h)
  rw [show rv a.x*q.x+rv a.y*q.y+rv a.z*q.z+rv a.w*q.w+(x-a.eval q) = x-rv a.o by
    unfold eval; ring] at hp
  simpa only [dr,rv_add,rv_size] using hp

lemma Fits.dr_nonneg (h : a.Fits q x) : 0 ≤ rv a.dr := (abs_nonneg _).trans h.close

lemma Fits.low (h : a.Fits q x) : rv a.lo ≤ x := by
  rw [lo,rv_sub]
  linarith only [(abs_le.mp h.close).1]

lemma Fits.high (h : a.Fits q x) : x ≤ rv a.hi := by
  rw [hi,rv_add]
  linarith only [(abs_le.mp h.close).2]

lemma Fits.bound (h : a.Fits q x) : |x| ≤ rv a.mag := by
  rw [mag,rv_add,rv_size]
  simpa only [add_sub_cancel] using abs_sum (le_rfl : |rv a.o| ≤ _) h.close

lemma Fits.add (h : a.Fits q x) (k : b.Fits q y) : (a+b).Fits q (x+y) := by
  have hh := abs_sum (show |x-a.eval q| ≤ _ from h) (show |y-b.eval q| ≤ _ from k)
  change (Aff.add a b).Fits _ _
  simp only [Fits,eval,Aff.add,rv_add]
  convert hh using 3
  unfold eval
  ring

lemma Fits.neg (h : a.Fits q x) : (-a).Fits q (-x) := by
  change (Aff.neg a).Fits _ _
  simp only [Fits,eval,Aff.neg,rv_neg]
  rw [show -x - (-rv a.o + -rv a.x*q.x + -rv a.y*q.y + -rv a.z*q.z + -rv a.w*q.w) =
    -(x-a.eval q) by unfold eval; ring,abs_neg]
  exact h

lemma Fits.sub (h : a.Fits q x) (k : b.Fits q y) : (a-b).Fits q (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Fits.times (h : a.Fits q x) (i : ℤ) : (a.times i).Fits q (x*i) := by
  have he : (a.times i).eval q = a.eval q*i := by
    simp only [eval,Aff.times,rv_mul_r]
    ring
  rw [Fits,he,← sub_mul,abs_mul]
  change _ ≤ rv (a.r*size i)
  rw [rv_mul_r,size,Int.cast_max,Int.cast_neg,← abs_eq_max_neg]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end Aff

end Sphere.Proofs.M732Work
