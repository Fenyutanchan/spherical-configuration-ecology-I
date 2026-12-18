import SphereWork.M732.Opposite
import SphereWork.M732.TailBound

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Jet

lemma tail_pos {p : Jet} {q : Coord} {v : Rates} {d : Dir} {t : Pulse} {n : ℕ}
    (f : p.Fits q (v.flow d) t) (h : t.Ok) (hd : d.Active)
    (hp : p.tail.checkAt v = true) (hn : 32 ≤ n) : 0 ≤ t.total n :=
  (mul_nonneg (h.1.anonneg n) ((f.tail h n).positive hp hd).le).trans
    (h.1.lower (f.slope h hn))

end Jet

namespace Geo

def reserve (g : Geo) (t : Trial) (n : ℕ) :=
  t.p0.L+t.p0.share n*t.p0.D+rv g.j0.slope*t.p0.w^2-rv debt*t.dir.norm2

def transfer (g : Geo) (t : Trial) (n : ℕ) :=
  if g.j2.high ≤ g.j0.low then g.reserve t n else 0

variable {g : Geo} {q : Coord} {t : Trial}

lemma Matches.tail0 (f : g.Matches q t.toPose) (ht : t.Admissible) (n : ℕ) :
    g.tail0.Under q t.flow (g.reserve t n) := by
  let s := max 0 g.s.lo
  let z := prodLo g.j0.slope (prodLo s s)
  have h₁ := (Form.hh_fit q t.flow).smul (Aff.const_fit q z)
  have h₂ := (Form.eye_fit q t.flow).smul (Aff.const_fit q debt)
  have h₃ := f.j0.hD.smul (Aff.sym_fit ((ht.h0.1.share_abs n).trans_eq rv_scale.symm) q)
  refine ⟨_,((f.j0.hL.add h₃).add h₁).sub h₂,?_⟩
  apply sub_le_sub _ le_rfl
  apply add_le_add le_rfl
  have hs : rv s ≤ t.s := by
    unfold s
    rw [rv_max,rv_zero]
    exact max_le t.hs f.s.low
  have hs' : 0 ≤ rv s := rv_nonneg.mpr (le_max_left _ _)
  have hsq := (prodLo_le s s).trans (mul_self_le_mul_self hs' hs)
  have hz := (prodLo_le g.j0.slope (prodLo s s)).trans
    (mul_le_mul_of_nonneg_left hsq g.j0.slope_nonneg)
  have he := mul_le_mul_of_nonneg_right hz (sq_nonneg t.h)
  change rv z*t.h^2 ≤ rv g.j0.slope*(t.s*t.h)^2
  rw [mul_pow,sq t.s,← mul_assoc]
  exact he

lemma Matches.tail2 (f : g.Matches q t.toPose) (ht : t.Admissible) (n : ℕ) :
    ∃ m b : ℤ, (m=g.m.lo ∨ m=g.m.hi) ∧ (b=g.b.lo ∨ b=g.b.hi) ∧
      (g.tail2 m b).Under q t.flow (t.p2.L+g.transfer t n) := by
  obtain ⟨m,b,hm,hb,ha⟩ := f.main2
  refine ⟨m,b,hm,hb,ha.add ?_⟩
  unfold extra transfer
  split
  · exact f.tail0 ht n
  · exact (Form.zero_fit _ _).under

lemma Matches.top (f : g.Matches q t.toPose) (ht : t.Admissible)
    {n : ℕ} (hn : 32 ≤ n) (h0 : 0 < g.reserve t n)
    (h2 : 0 < t.p2.L+g.transfer t n) :
    4*t.p0.A n*(rv debt*t.dir.norm2) ≤ t.p0.total n*4 + t.p2.total n*2 := by
  have ha := ht.h0.1.lower (f.j0.slope ht.h0 hn)
  have hb : t.p0.A n * (g.reserve t n+rv debt*t.dir.norm2) ≤ t.p0.total n := by
    rw [reserve,sub_add_cancel]
    exact ha
  have hc : t.p2.total n = t.p2.A n*t.p2.L := by
    simp [Pulse.total,Trial.p2]
  have hq := mul_nonneg (ht.h0.1.anonneg n) h0.le
  have hr := mul_nonneg (ht.h2.1.anonneg n) h2.le
  rw [hc]
  unfold transfer at hr
  split at hr
  · next he =>
    have hu := (f.j2.upper ht.h2).trans ((rv_le.mpr he).trans (f.j0.lower ht.h0))
    have hv : t.p2.v ≤ t.p0.v := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
    have hA : t.p2.A n ≤ t.p0.A n := by
      have hl := (pow_le_pow_left₀ ht.h2.1.v0 hv n).trans (ht.h0.1.alow n)
      have he : t.p2.A n = t.p2.v^n := by simp [Pulse.A,Trial.p2]
      exact he.trans_le hl
    have hh := mul_le_mul_of_nonneg_right hA h0.le
    linarith only [hb,hq,hr,hh]
  · linarith only [hb,hq,hr]

lemma tails {p : Pose} {v : Rates} (f : g.Matches q p) (h : (v.trial p).Admissible)
    (hd : p.dir.Active) (hc : g.tailCheck v = true) {n : ℕ} (hn : 32 ≤ n) :
    let t := v.trial p
    4*t.p0.A n*(rv debt*t.dir.norm2) ≤
      t.p0.total n*4+t.p1.total n*2+t.p2.total n*2+t.p3.total n*4+t.p4.total n*4 := by
  simp only [tailCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  have ft : g.Matches q (v.trial p).toPose := f
  have z := (ft.tail0 h n).positive (v := v) (d := p.dir) h₀ hd
  obtain ⟨m,b,hm,hb,he⟩ := ft.tail2 h n
  have z₂ := he.positive (v := v) (d := p.dir) (ends_pick (ends_pick h₂ hm) hb) hd
  have ha := ft.top h hn z z₂
  have hb := Jet.tail_pos (v := v) (d := p.dir) ft.j1 h.h1 hd h₁ hn
  have hc := Jet.tail_pos (v := v) (d := p.dir) ft.j3 h.h3 hd h₃ hn
  have hd := Jet.tail_pos (v := v) (d := p.dir) ft.j4 h.h4 hd h₄ hn
  dsimp only
  linarith only [ha,hb,hc,hd]

end Geo

end Sphere.Proofs.M732Work
