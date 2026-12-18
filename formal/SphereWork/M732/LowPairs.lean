import SphereWork.M732.Control

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Trial

def Distant (t : Trial) (p : Pulse) :=
  p.v + |p.w| ≤ 79/100 ∧ |p.L|+|p.D| ≤ 500*t.dir.norm2

lemma main_lower (t : Trial) : 119/100 ≤ t.p0.v := by
  have ha := mul_le_mul t.bc.1 t.ba.1 (by norm_num) t.pc.le
  simp only [p0]
  linarith only [ha]

variable {t : Trial}

lemma Small.low5 (h : t.Small) : t.Distant t.p5 := by
  simp only [Distant,p5,abs_zero,add_zero]
  constructor
  · linarith only [mul_self_le_mul_self t.pc.le t.bc.2]
  · have hp := abs_prod (abs_prod t.ac (le_rfl : |(4:ℝ)| ≤ _)) h.hc
    rw [abs_of_pos (by norm_num : (0:ℝ)<4)] at hp
    linarith only [hp,t.dir.nn]

lemma Small.low6 (h : t.Small) : t.Distant t.p6 := by
  simp only [Distant,p6,abs_zero,add_zero]
  constructor
  · have hh := pow_le_pow_left₀ (abs_nonneg _) t.bh 2
    rw [sq_abs] at hh
    linarith only [mul_self_le_mul_self t.pa.le t.ba.2,hh]
  · have hp := abs_prod (abs_sum (abs_lunit t.aa h.aa) t.hh) (le_rfl : |(4:ℝ)| ≤ _)
    rw [abs_of_pos (by norm_num : (0:ℝ)<4)] at hp
    linarith only [hp,t.dir.nn]

lemma Small.low7 (h : t.Small) : t.Distant t.p7 := by
  simp only [Distant,p7,abs_zero,add_zero]
  constructor
  · have hk := pow_le_pow_left₀ (abs_nonneg _) t.bk 2
    have he := pow_le_pow_left₀ (abs_nonneg _) t.ae 2
    rw [sq_abs] at hk he
    linarith only [mul_self_le_mul_self t.pb.le t.bb.2,hk,he]
  · have hp := abs_prod (abs_sum (abs_sum (abs_sum (abs_lunit t.ab h.hb) t.kk) t.ee)
      (abs_prod t.ae h.vv)) (le_rfl : |(4:ℝ)| ≤ _)
    rw [abs_of_pos (by norm_num : (0:ℝ)<4)] at hp
    linarith only [hp,t.dir.nn]

lemma Small.low8 (h : t.Small) : t.Distant t.p8 := by
  simp only [Distant,p8]
  constructor
  · have ha := mul_le_mul t.bb.1 t.bc.1 (by norm_num) t.pb.le
    have hb := mul_le_mul t.bm.1 t.bs.1 (by norm_num) t.pm.le
    have hw := abs_sum (abs_lunit t.ac t.bd) (abs_lunit t.as' t.bk)
    linarith only [ha,hb,hw]
  · have hl := abs_diff (abs_diff (abs_diff
      (abs_lunit (show |-t.b| ≤ 1 by rw [abs_neg]; exact t.ab) h.hc)
      (abs_lunit t.ac h.hb)) (abs_lunit t.am h.ss)) (abs_lunit t.as' h.hm)
    have hd := abs_sum (abs_prod t.bd h.hc) (abs_prod t.bk h.ss)
    linarith only [hl,hd,t.dir.nn]

lemma Small.low9 (h : t.Small) : t.Distant t.p9 := by
  simp only [Distant,p9]
  constructor
  · have ha := mul_le_mul t.ba.1 t.bb.1 (by norm_num) t.pa.le
    have hb := mul_le_mul t.br.1 t.bu.1 (by norm_num) t.pr.le
    have hc := (neg_le_abs _).trans (abs_prod t.bh t.bk)
    have hw := abs_diff (abs_sum (abs_lunit t.aa t.bd) (abs_lunit t.am t.bh))
      (abs_lunit t.ar t.ae)
    linarith only [ha,hb,hc,hw]
  · have hl := abs_diff (abs_diff (abs_diff (abs_diff
      (abs_lunit (show |-t.b| ≤ 1 by rw [abs_neg]; exact t.ab) h.aa)
      (abs_lunit t.aa h.hb)) t.hk) (abs_lunit t.ar h.uu)) (abs_lunit t.au h.rr)
    have hd := abs_diff (abs_diff (abs_sum (abs_prod t.bd h.aa) (abs_prod t.bh h.hm))
      (abs_lunit t.ar h.vv)) (abs_prod t.ae h.rr)
    linarith only [hl,hd,t.dir.nn]

end Trial

end Sphere.Proofs.M732Work
