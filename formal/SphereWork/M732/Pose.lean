import SphereWork.M732.Fixed

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Independent geometric variables and constraints used by the cover. -/

structure Pose where
  c : ℝ
  a : ℝ
  b : ℝ
  m : ℝ
  h : ℝ
  k : ℝ
  d : ℝ
  s : ℝ
  r : ℝ
  u : ℝ
  e : ℝ
  low : twoLow c a b m h k d
  hs : 0 ≤ s
  hr : 0 ≤ r
  s2 : s^2 = 1-c^2
  r2 : r^2 = 1-a^2-h^2
  u2 : u^2 = 1-b^2-m^2-d^2-k^2-e^2
  ue : u*e = b*d+m*k
  plus : 3/5 ≤ u+e
  minus : 3/5 ≤ u-e
  cap0 : c*a + |s*h| ≤ 7/25
  cap2 : 1-2*(m^2+d^2+e^2) ≤ 7/25
  cap3 : -b*c+m*s+|c*d-s*k| ≤ 7/25
  cap4 : -a*b-h*k+r*u+|a*d+m*h+r*e| ≤ 7/25

namespace Pose

variable (p : Pose)

lemma bc : 7/16 ≤ p.c ∧ p.c ≤ 5/8 := p.low.1
lemma ba : 7/16 ≤ p.a ∧ p.a ≤ 5/8 := p.low.2.1
lemma bb : 46/100 ≤ p.b ∧ p.b ≤ 54/100 := by
  have h := p.low.2.2.1
  norm_num [Set.mem_Icc] at h ⊢
  exact h
lemma bm : 5771875/10000000 ≤ p.m ∧ p.m ≤ 6571875/10000000 := by
  have h := p.low.2.2.2.1
  norm_num [Set.mem_Icc] at h ⊢
  exact h
lemma bh : |p.h| ≤ 3/100 := by
  have h := p.low.2.2.2.2.1
  norm_num at h
  exact h
lemma bk : |p.k| ≤ 3/100 := by
  have h := p.low.2.2.2.2.2.1
  norm_num at h
  exact h
lemma bd : |p.d| ≤ 3/100 := by
  have h := p.low.2.2.2.2.2.2
  norm_num at h
  exact h

lemma pc : 0 < p.c := lt_of_lt_of_le (by norm_num) p.bc.1
lemma pa : 0 < p.a := lt_of_lt_of_le (by norm_num) p.ba.1
lemma pb : 0 < p.b := lt_of_lt_of_le (by norm_num) p.bb.1
lemma pm : 0 < p.m := lt_of_lt_of_le (by norm_num) p.bm.1

lemma bs : 3/5 ≤ p.s ∧ p.s ≤ 1 := by
  have h := pow_le_pow_left₀ p.pc.le p.bc.2 2
  constructor
  · apply le_of_sq_le_sq _ p.hs
    linarith only [h,p.s2]
  · apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
    linarith only [p.s2,sq_nonneg p.c]

lemma br : 3/5 ≤ p.r ∧ p.r ≤ 1 := by
  have h := pow_le_pow_left₀ p.pa.le p.ba.2 2
  have hh := pow_le_pow_left₀ (abs_nonneg _) p.bh 2
  rw [sq_abs] at hh
  constructor
  · apply le_of_sq_le_sq _ p.hr
    linarith only [h,hh,p.r2]
  · apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
    linarith only [p.r2,sq_nonneg p.a,sq_nonneg p.h]

lemma bu : 3/5 ≤ p.u ∧ p.u ≤ 1 := by
  constructor
  · linarith only [p.plus,p.minus]
  · apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
    linarith only [p.u2,sq_nonneg p.b,sq_nonneg p.m,sq_nonneg p.d,sq_nonneg p.k,sq_nonneg p.e]

lemma ps : 0 < p.s := lt_of_lt_of_le (by norm_num) p.bs.1
lemma pr : 0 < p.r := lt_of_lt_of_le (by norm_num) p.br.1
lemma pu : 0 < p.u := lt_of_lt_of_le (by norm_num) p.bu.1

lemma det : 36/100 ≤ p.u^2 - p.e^2 := by
  have h := mul_le_mul p.plus p.minus (by norm_num) ((by norm_num : (0:ℝ) ≤ 3/5).trans p.plus)
  linarith only [h]

lemma pdet : 0 < p.u^2 - p.e^2 := lt_of_lt_of_le (by norm_num) p.det

def wideY : ℝ := 32/100-(p.b*p.b+p.m*p.m)/2
def wideX : ℝ := 7/25+p.b*p.c-p.s*p.m
def wideV : ℝ := 7/25+p.a*p.b+|p.h| * |p.k|-p.r*p.u
def denom : ℝ := p.s*p.b+p.c*p.m

lemma y_bound : |p.b*p.d+p.m*p.k| ≤ p.wideY := by
  have hp := pow_le_pow_left₀ (by norm_num) p.plus 2
  have hn := pow_le_pow_left₀ (by norm_num) p.minus 2
  unfold wideY
  rw [← p.ue]
  apply abs_le.mpr
  constructor <;> nlinarith only [hp,hn,p.u2,sq_nonneg p.d,sq_nonneg p.k]

lemma x_bound : |p.c*p.d-p.s*p.k| ≤ p.wideX := by
  unfold wideX
  linarith only [p.cap3]

lemma v_bound : |p.a*p.d+p.m*p.h+p.r*p.e| ≤ p.wideV := by
  unfold wideV
  rw [← abs_mul]
  linarith only [p.cap4,le_abs_self (p.h*p.k)]

lemma e_bound : |p.e| ≤ p.wideY / (3/5) := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3/5)).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right p.bu.1 (abs_nonneg _)).trans ?_
  rw [← abs_of_pos p.pu, ← abs_mul, p.ue]
  exact p.y_bound

lemma e_small : |p.e| ≤ (p.b*|p.d|+p.m*|p.k|) / (3/5) := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3/5)).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right p.bu.1 (abs_nonneg _)).trans ?_
  rw [← abs_of_pos p.pu, ← abs_mul, p.ue]
  simpa [abs_mul,abs_of_pos p.pb,abs_of_pos p.pm] using abs_add_le (p.b*p.d) (p.m*p.k)

lemma pden : 0 < p.denom :=
  add_pos (mul_pos p.ps p.pb) (mul_pos p.pc p.pm)

lemma d_bound : |p.d| ≤ (p.s*p.wideY+p.m*p.wideX)/p.denom := by
  rw [le_div_iff₀ p.pden, ← abs_of_pos p.pden, ← abs_mul]
  rw [show p.d*p.denom = p.s*(p.b*p.d+p.m*p.k)+p.m*(p.c*p.d-p.s*p.k) by unfold denom; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos p.ps,abs_of_pos p.pm]
  exact add_le_add (mul_le_mul_of_nonneg_left p.y_bound p.hs)
    (mul_le_mul_of_nonneg_left p.x_bound p.pm.le)

lemma k_bound : |p.k| ≤ (p.c*p.wideY+p.b*p.wideX)/p.denom := by
  rw [le_div_iff₀ p.pden, ← abs_of_pos p.pden, ← abs_mul]
  rw [show p.k*p.denom = p.c*(p.b*p.d+p.m*p.k)+(-p.b)*(p.c*p.d-p.s*p.k) by unfold denom; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos p.pc,abs_of_pos p.pb]
  exact add_le_add (mul_le_mul_of_nonneg_left p.y_bound p.pc.le)
    (mul_le_mul_of_nonneg_left p.x_bound p.pb.le)

lemma d_aux : |p.d| ≤ (p.wideV+p.m*|p.h|+|p.e|)/p.a := by
  rw [le_div_iff₀ p.pa, mul_comm, ← abs_of_pos p.pa, ← abs_mul]
  conv_lhs => rw [show p.a*p.d = (p.a*p.d+p.m*p.h+p.r*p.e)+(-(p.m*p.h))+(-(p.r*p.e)) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add p.v_bound ?_)) ?_
  · rw [abs_neg,abs_mul,abs_of_pos p.pm]
  · rw [abs_neg,abs_mul,abs_of_pos p.pr]
    exact mul_le_of_le_one_left (abs_nonneg _) p.br.2

lemma h_bound : |p.h| ≤ (7/25-p.c*p.a)/p.s := by
  rw [le_div_iff₀ p.ps, mul_comm, ← abs_of_pos p.ps, ← abs_mul]
  linarith only [p.cap0]

end Pose

end Sphere.Proofs.M732Work
