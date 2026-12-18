import SphereWork.M732.FiniteBand
import SphereWork.M732.Ratio

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Pulse

def share (t : Pulse) (n : ℕ) := t.B n / t.A n

variable {t : Pulse}

lemma Sound.share_abs (h : t.Sound) (n : ℕ) : |t.share n| ≤ 1 := by
  unfold share
  by_cases h' : t.A n = 0
  · simp [h']
  · have hA := (h.anonneg n).lt_of_ne (Ne.symm h')
    rw [abs_div,abs_of_pos hA]
    exact (div_le_one hA).mpr (h.babs n)

lemma Sound.share_mul (h : t.Sound) (n : ℕ) : t.A n*t.share n = t.B n := by
  unfold share
  by_cases h' : t.A n = 0
  · have hB := h.babs n
    rw [h'] at hB
    have hz := abs_nonpos_iff.mp hB
    simp [hz]
  · exact mul_div_cancel₀ _ h'

lemma Sound.lower (h : t.Sound) {a : ℝ} {n : ℕ} (ha : a*t.A n ≤ t.R n) :
    t.A n*(t.L+t.share n*t.D+a*t.w^2) ≤ t.total n := by
  have hp := mul_le_mul_of_nonneg_right ha (sq_nonneg t.w)
  unfold total
  rw [mul_add,mul_add,← mul_assoc (t.A n) (t.share n),h.share_mul]
  linarith only [hp]

end Pulse

namespace Jet

def topWidth (p : Jet) := max 1 p.width

lemma width_range (p : Jet) : 0 < p.topWidth ∧ p.topWidth ≤ peak := by
  have ht : 0 ≤ p.low := rv_nonneg.mp p.low0
  refine ⟨lt_max_of_lt_left (by decide),max_le (by decide) ?_⟩
  exact (min_le_left _ _).trans (sub_le_self _ ht)

private lemma rv_power (i : ℤ) : (rv i)^32 = ((i^32 : ℤ) : ℝ)/fac^32 := by
  rw [rv,div_pow,Int.cast_pow]

private lemma slope_seed {i a b r : ℤ} (hi : 0 < i) (hab : 0 < a+b)
    (hr : r = (a-b)*scale^2/((a+b)*i)) :
    rv r * (((a : ℝ)/fac^32+(b : ℝ)/fac^32)/2) * rv i ≤
    ((a : ℝ)/fac^32-(b : ℝ)/fac^32)/2 := by
  have h : r*((a+b)*i) ≤ (a-b)*scale^2 := by
    rw [hr]
    exact Int.ediv_mul_le _ (mul_pos hab hi).ne'
  have h' : (r : ℝ)*((a+b : ℝ)*i) ≤ (a-b : ℝ)*fac^2 := by
    unfold fac
    exact_mod_cast h
  unfold rv
  field_simp [fac_pos]
  linarith only [h']

lemma slope_nonneg (p : Jet) : 0 ≤ rv p.slope := by
  let y := p.topWidth
  have hy : 0 < y := p.width_range.1
  have hl : 0 ≤ peak-y := sub_nonneg.mpr p.width_range.2
  have hs : 0 ≤ peak+y := add_nonneg peak_pos.le hy.le
  have hr : peak-y ≤ peak+y := by omega
  apply rv_nonneg.mpr
  exact Int.ediv_nonneg
    (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl hr 32)) (sq_nonneg _))
    (mul_nonneg (add_nonneg (pow_nonneg hs _) (pow_nonneg hl _)) hy.le)

private def backup (p : Jet) : Pulse := ⟨Qmax,rv p.topWidth,0,0⟩

private lemma seed (p : Jet) : rv p.slope * p.backup.A 32 ≤ p.backup.R 32 := by
  have hy := p.width_range.1
  have hu := p.width_range.2
  have hb : 0 < (peak+p.topWidth)^32 + (peak-p.topWidth)^32 :=
    add_pos_of_pos_of_nonneg (pow_pos (add_pos peak_pos hy) _) (pow_nonneg (sub_nonneg.mpr hu) _)
  apply (mul_le_mul_iff_left₀ (rv_pos.mpr hy)).mp
  rw [mul_comm (p.backup.R 32), show rv p.topWidth * p.backup.R 32 = p.backup.B 32 from
    (Pulse.B_eq p.backup 32).symm]
  simp only [Pulse.A,Pulse.B,backup,← peak_rv,← rv_add,← rv_sub]
  rw [rv_power,rv_power]
  exact slope_seed hy hb rfl

variable {p : Jet} {q : Coord} {u : Flow} {t : Pulse} {n : ℕ}

lemma Fits.slope (h : p.Fits q u t) (ht : t.Ok) (hn : 32 ≤ n) :
    rv p.slope * t.A n ≤ t.R n := by
  have hw : |p.backup.w| = rv p.topWidth := abs_of_pos (rv_pos.mpr p.width_range.1)
  have hs : p.backup.Sound := by
    rw [Pulse.Sound,hw]
    exact (rv_le.mpr p.width_range.2).trans_eq peak_rv
  apply ht.1.ratio hs Qpos ((le_add_of_nonneg_right (abs_nonneg t.w)).trans ht.2) _ hn p.seed
  rw [hw,topWidth,rv_max]
  exact (h.wide ht).trans (le_max_right _ _)

lemma Fits.tail (h : p.Fits q u t) (ht : t.Ok) (n : ℕ) :
    p.tail.Under q u (t.L+t.share n*t.D+rv p.slope*t.w^2) := by
  have hx := Aff.sym_fit ((ht.1.share_abs n).trans_eq rv_scale.symm) q
  have hm : (p.W.minor 80000000000000 4).Under q u (t.w^2) :=
    h.hW.minor (by decide) (by norm_num [rv,fac,scale])
  exact (h.hL.add (h.hD.smul hx)).under.add (hm.smul (Aff.const_fit _ _) p.slope_nonneg)

end Jet

end Sphere.Proofs.M732Work
