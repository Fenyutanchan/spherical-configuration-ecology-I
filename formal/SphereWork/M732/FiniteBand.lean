import SphereWork.M732.Scaling
import SphereWork.M732.Minorant

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Jet

structure Fits (p : Jet) (q : Coord) (u : Flow) (t : Pulse) : Prop where
  hv : p.v.Fits q t.v
  hw : p.w.Fits q t.w
  hW : p.W.Fits q u t.w
  hL : p.L.Fits q u t.L
  hD : p.D.Fits q u t.D

variable {p : Jet} {q : Coord} {u : Flow} {t : Pulse}

lemma low0 (p : Jet) : 0 ≤ rv p.low := rv_nonneg.mpr (le_max_left 0 _)
lemma high_top (p : Jet) : rv p.high ≤ Qmax := by rw [← peak_rv];exact rv_le.mpr (min_le_left _ _)

lemma Fits.lower (h : p.Fits q u t) (ht : t.Ok) : rv p.low ≤ t.v := by
  rw [low,rv_max,rv_zero]
  exact max_le ht.1.v0 h.hv.low

lemma Fits.upper (h : p.Fits q u t) (ht : t.Ok) : t.v+|t.w| ≤ rv p.high := by
  rw [high,rv_min,peak_rv,rv_add]
  exact le_min ht.2 (add_le_add h.hv.high h.hw.bound)

lemma Fits.wide (h : p.Fits q u t) (ht : t.Ok) : |t.w| ≤ rv p.width := by
  rw [width,rv_min,rv_sub,peak_rv]
  exact le_min (by unfold Qmax; linarith only [h.lower ht,ht.2]) h.hw.bound

lemma Fits.second (h : p.Fits q u t) (ht : t.Ok) : p.second.Fits q u (t.total 2) := by
  have he : |2*t.v*t.w| ≤ rv (prodHi (2*p.v.hi) p.width) := by
    refine le_trans ?_ (prodHi_ge _ _)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1.v0),rv_mul_l,
      Int.cast_ofNat]
    have ha := mul_le_mul_of_nonneg_left h.hv.high (by norm_num : (0:ℝ) ≤ 2)
    exact mul_le_mul ha (h.wide ht) (abs_nonneg _) (mul_nonneg (by norm_num) (ht.1.v0.trans h.hv.high))
  rw [Pulse.total_two]
  have ha := (h.hv.mul h.hv).add (Aff.sqSym_fit (h.wide ht) q)
  have hr := h.hv.times 2
  rw [Int.cast_ofNat] at hr
  exact ((h.hL.smul ha).add (h.hD.smul (Aff.sym_fit he q))).add (h.hW.square.smul hr)

lemma Fits.odd (h : p.Fits q u t) (ht : t.Ok) {a n b : ℕ} (ha : 1 ≤ a)
    (han : a ≤ n) (hnb : n ≤ b) :
    |t.B n/Qmax^n| ≤
      rv (min ((aHigh p.high a+1)/2) (prodHi (rHigh p.high a b) p.width)) := by
  rw [abs_div,abs_of_pos (pow_pos Qpos n),rv_min]
  have hu := h.upper ht
  refine le_min ((Pulse.highB ht hu p.high_top han).trans ?_) ?_
  · exact (div_le_div_of_nonneg_right (aHigh_ge _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (half_upper _)
  have hR := (Pulse.highR ht hu p.high_top ha han hnb).trans (rHigh_ge _ ha b)
  rw [Pulse.B_eq,abs_mul,abs_of_nonneg (ht.1.rnonneg n),mul_comm,mul_div_right_comm]
  have hr := div_nonneg (ht.1.rnonneg n) (pow_nonneg Qpos.le n)
  exact (mul_le_mul hR (h.wide ht) (abs_nonneg _) (hr.trans hR)).trans (prodHi_ge _ _)

lemma Fits.band (h : p.Fits q u t) (ht : t.Ok) {a n b : ℕ} (ha : 1 ≤ a)
    (han : a ≤ n) (hnb : n ≤ b) : (p.band a b).Under q u (t.total n/Qmax^n) := by
  let s := min (rLow p.low a) (rLow p.low b)
  have hlo := h.lower ht
  have hhi := h.upper ht
  have hA := Aff.seg_fit ((aLow_le _ _).trans (Pulse.lowA ht p.low0 hlo hnb))
    ((Pulse.highA ht hhi p.high_top han).trans (aHigh_ge _ _)) q
  have hB := Aff.sym_fit (h.odd ht ha han hnb) q
  have hs : 0 ≤ rv s := by
    unfold s
    rw [rv_min]
    exact le_min (rLow_nonneg p.low0 _) (rLow_nonneg p.low0 _)
  have hR : rv s ≤ t.R n/Qmax^n := by
    unfold s
    rw [rv_min]
    apply le_trans _ (Pulse.lowR ht p.low0 hlo ha han hnb)
    exact min_le_min (rLow_le _ ha) (rLow_le _ (ha.trans (han.trans hnb)))
  have hm : (p.W.minor 90000000000000 9).Under q u (t.w^2) :=
    h.hW.minor (by decide) (by norm_num [rv,fac,scale])
  have he := hm.smul (Aff.const_fit q s) hs
  have hf := ((h.hL.smul hA).add (h.hD.smul hB)).under.add he
  refine hf.mono ?_
  rw [Pulse.total,add_div,add_div,mul_div_right_comm (t.A n),
    mul_div_right_comm (t.B n),mul_div_right_comm (t.R n)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hR (sq_nonneg _))

end Jet

end Sphere.Proofs.M732Work
