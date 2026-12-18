import SphereWork.M732.LowPairs
import SphereWork.M732.TailCheck
import SphereWork.M732.FiniteCheck

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma Pulse.Sound.cost {p : Pulse} (hp : p.Sound) (n : ℕ) :
    -(p.A n*(|p.L|+|p.D|)) ≤ p.total n := by
  have ha := mul_le_mul_of_nonneg_left (neg_le_abs p.L) (hp.anonneg n)
  have hb := (neg_le_abs (p.B n*p.D)).trans
    (abs_prod (hp.babs n) (le_rfl : |p.D| ≤ _))
  have hr := mul_nonneg (hp.rnonneg n) (sq_nonneg p.w)
  unfold total
  linarith only [ha,hb,hr]

namespace Trial

variable {t : Trial} {n : ℕ}

lemma Distant.cost {p : Pulse} (h : t.Distant p) (ht : t.Admissible) (hp : p.Ok) (hn : 32 ≤ n) :
    -(((2/3)^32*t.p0.A n)*(500*t.dir.norm2)) ≤ p.total n := by
  have hh : p.v+|p.w| ≤ (2/3)*t.p0.v := by linarith only [h.1,t.main_lower]
  have hA := hp.1.ahigh hh n
  rw [mul_pow] at hA
  have hs := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hn
  have hB := hA.trans (mul_le_mul hs (ht.h0.1.alow n) (pow_nonneg ht.h0.1.v0 _)
    (by norm_num))
  exact (neg_le_neg (mul_le_mul hB h.2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    ((hp.1.anonneg n).trans hB))).trans (hp.1.cost n)

lemma Small.remainder (h : t.Small) (ht : t.Admissible) (hn : 32 ≤ n) :
    -(4*t.p0.A n*(rv debt*t.dir.norm2)) ≤
      t.p5.total n+t.p6.total n+t.p7.total n*2+t.p8.total n*4+t.p9.total n*4 := by
  have h₅ := h.low5.cost ht ht.h5 hn
  have h₆ := h.low6.cost ht ht.h6 hn
  have h₇ := h.low7.cost ht ht.h7 hn
  have h₈ := h.low8.cost ht ht.h8 hn
  have h₉ := h.low9.cost ht ht.h9 hn
  have he : (12:ℝ)*(2/3)^32*500 ≤ 4*rv debt := by norm_num [rv,fac,debt,scale]
  have hv := mul_le_mul_of_nonneg_right he (mul_nonneg (ht.h0.1.anonneg n) t.dir.nn)
  linarith only [h₅,h₆,h₇,h₈,h₉,hv]

end Trial

lemma high_nonneg {p : Pose} {v : Rates} {g : Geo} {q : Coord}
    (f : g.Matches q p) (h : (v.trial p).Admissible) (hd : p.dir.Active)
    (hv : v.small = true) (hc : g.tailCheck v = true)
    {n : ℕ} (hn : 32 ≤ n) : 0 ≤ (v.trial p).moment n := by
  have h₁ := Geo.tails f h hd hc hn
  have h₂ := (Rates.controls hv).remainder h hn
  dsimp only at h₁
  unfold Trial.moment
  linarith only [h₁,h₂]

end Sphere.Proofs.M732Work
