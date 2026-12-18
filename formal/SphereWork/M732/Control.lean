import SphereWork.M732.Trial
import SphereWork.M732.Tracking

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Uniform estimates on the five low pairs, used only from degree 32 on. -/

lemma abs_diff {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x-y| ≤ a+b := by
  rw [sub_eq_add_neg]
  exact abs_sum h (by simpa only [abs_neg] using k)

lemma abs_lunit {x y a : ℝ} (k : |x| ≤ 1) (h : |y| ≤ a) : |x*y| ≤ a := by
  simpa only [one_mul] using abs_prod k h

namespace Pose

variable (t : Pose)

lemma ac : |t.c| ≤ 1 := by rw [abs_of_pos t.pc];linarith only [t.bc.2]
lemma aa : |t.a| ≤ 1 := by rw [abs_of_pos t.pa];linarith only [t.ba.2]
lemma ab : |t.b| ≤ 1 := by rw [abs_of_pos t.pb];linarith only [t.bb.2]
lemma am : |t.m| ≤ 1 := by rw [abs_of_pos t.pm];linarith only [t.bm.2]
lemma as' : |t.s| ≤ 1 := by rw [abs_of_pos t.ps];exact t.bs.2
lemma ar : |t.r| ≤ 1 := by rw [abs_of_pos t.pr];exact t.br.2
lemma au : |t.u| ≤ 1 := by rw [abs_of_pos t.pu];exact t.bu.2
lemma ae : |t.e| ≤ 1/10 := by
  apply t.e_small.trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<3/5)]
  have ha := mul_le_of_le_one_left (abs_nonneg t.d) ((le_abs_self _).trans t.ab)
  have hb := mul_le_of_le_one_left (abs_nonneg t.k) ((le_abs_self _).trans t.am)
  linarith only [ha,hb,t.bd,t.bk]

lemma hh : |t.h^2| ≤ t.dir.norm2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  simp only [dir,Dir.norm2]
  linarith only [sq_nonneg t.k,sq_nonneg t.d]

lemma kk : |t.k^2| ≤ t.dir.norm2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  simp only [dir,Dir.norm2]
  linarith only [sq_nonneg t.h,sq_nonneg t.d]

lemma dd : |t.d^2| ≤ t.dir.norm2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  simp only [dir,Dir.norm2]
  linarith only [sq_nonneg t.h,sq_nonneg t.k]

lemma ee : |t.e^2| ≤ 6*t.dir.norm2 := by
  have h := t.e_small.trans (div_le_div_of_nonneg_right
    (add_le_add (mul_le_of_le_one_left (abs_nonneg t.d) ((le_abs_self _).trans t.ab))
      (mul_le_of_le_one_left (abs_nonneg t.k) ((le_abs_self _).trans t.am)))
    (by norm_num : (0:ℝ) ≤ 3/5))
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  rw [abs_of_nonneg (sq_nonneg _)]
  simp only [dir,Dir.norm2]
  have he : (|t.d| + |t.k|)^2 ≤ 2*(t.d^2+t.k^2) := by
    nlinarith only [sq_nonneg (|t.d|-|t.k|),sq_abs t.d,sq_abs t.k]
  linarith only [hs,he,sq_nonneg t.h,sq_nonneg t.d,sq_nonneg t.k]

lemma hk : |2*t.h*t.k| ≤ t.dir.norm2 := by
  simp only [dir,Dir.norm2]
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg (t.h+t.k),sq_nonneg (t.h-t.k),sq_nonneg t.d]

end Pose

namespace Trial
structure Small (t : Trial) : Prop where
  hb : |t.B| ≤ 18*t.dir.norm2
  hc : |t.C| ≤ 18*t.dir.norm2
  hm : |t.M| ≤ 18*t.dir.norm2

variable {t : Trial}

lemma Small.aa (h : t.Small) : |t.A| ≤ 54*t.dir.norm2 := by
  unfold A
  have hp := abs_diff (abs_prod h.hb (le_rfl : |(2:ℝ)| ≤ _)) h.hc
  norm_num at hp
  linarith only [hp]

lemma Small.gg (h : t.Small) : |t.G| ≤ 38*t.dir.norm2 := by
  unfold G
  have hp := abs_sum (abs_sum (abs_sum (abs_lunit t.ab h.hb)
    (abs_lunit t.am h.hm)) t.dd) t.kk
  linarith only [hp]

lemma Small.tt (h : t.Small) : |t.T| ≤ 2*t.dir.norm2 := by
  unfold T
  have hp := abs_sum (abs_prod t.bd h.hb) (abs_prod t.bk h.hm)
  linarith only [hp,t.dir.nn]

lemma abs_iv (t : Trial) : |t.iv| ≤ 3 := by
  unfold iv
  rw [← sq,abs_of_pos (one_div_pos.mpr t.pdet),div_le_iff₀ t.pdet]
  linarith only [t.det]

lemma Small.ss (h : t.Small) : |t.S| ≤ 36*t.dir.norm2 := by
  have hi : |1/t.s| ≤ 2 := by
    rw [abs_of_pos (one_div_pos.mpr t.ps),div_le_iff₀ t.ps]
    linarith only [t.bs.1]
  have hp := abs_prod (abs_lunit t.ac hi) h.hc
  rw [S,neg_mul,abs_neg]
  linarith only [hp]

lemma Small.rr (h : t.Small) : |t.R| ≤ 110*t.dir.norm2 := by
  have hi : |1/t.r| ≤ 2 := by
    rw [abs_of_pos (one_div_pos.mpr t.pr),div_le_iff₀ t.pr]
    linarith only [t.br.1]
  have hp := abs_prod hi (abs_sum (abs_lunit t.aa h.aa) t.hh)
  rw [R,neg_mul,abs_neg]
  linarith only [hp]

lemma Small.uu (h : t.Small) : |t.U| ≤ 135*t.dir.norm2 := by
  have hp := abs_prod t.abs_iv (abs_sum (abs_lunit t.au (abs_sum h.gg t.ee))
    (abs_prod t.ae h.tt))
  rw [U,neg_mul,abs_neg]
  linarith only [hp,t.dir.nn]

lemma Small.vv (h : t.Small) : |t.V| ≤ 21*t.dir.norm2 := by
  have hp := abs_prod t.abs_iv (abs_sum (abs_prod t.ae (abs_sum h.gg t.ee))
    (abs_lunit t.au h.tt))
  unfold V
  linarith only [hp,t.dir.nn]

end Trial

lemma Rates.controls {p : Pose} {v : Rates} (h : v.small = true) : (v.trial p).Small := by
  simp only [small,Bool.and_eq_true] at h
  exact ⟨Mat.raw_bound p.dir h.1.1,Mat.raw_bound p.dir h.1.2,Mat.raw_bound p.dir h.2⟩

end Sphere.Proofs.M732Work
