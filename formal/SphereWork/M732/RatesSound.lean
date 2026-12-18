import SphereWork.M732.GeoSound
import SphereWork.M732.Enclosure

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Aff.Fits

variable {a : Aff} {q : Coord} {x : ℝ}

lemma twice (h : a.Fits q x) : (a.times 2).Fits q (x*2) := by
  simpa only [Int.cast_ofNat] using h.times 2

lemma four (h : a.Fits q x) : (a.times 4).Fits q (x*4) := by
  simpa only [Int.cast_ofNat] using h.times 4

end Aff.Fits

namespace Form.Fits

variable {a : Form} {q : Coord} {v : Flow} {x : ℝ}

lemma twice (h : a.Fits q v x) : (a.times 2).Fits q v (x*2) := by
  simpa only [Int.cast_ofNat] using h.times 2

lemma four (h : a.Fits q v x) : (a.times 4).Fits q v (x*4) := by
  simpa only [Int.cast_ofNat] using h.times 4

lemma minusFour (h : a.Fits q v x) : (a.times (-4)).Fits q v (x*(-4)) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using h.times (-4)

end Form.Fits

lemma Pose.split_e (p : Pose) : p.e = p.m*(1/p.u)*p.k+p.b*(1/p.u)*p.d := by
  field_simp [p.pu.ne']
  linarith only [p.ue]

namespace Geo

open Form

variable {g : Geo} {q : Coord} {t : Trial}

lemma fit_A (q : Coord) (t : Trial) : ra.Fits q t.flow t.A :=
  (rb_fit q t.flow).twice.sub (rc_fit q t.flow)

lemma Matches.fitS (f : g.Matches q t.toPose) : g.rs.Fits q t.flow t.S :=
  (rc_fit q t.flow).smul (f.c.mul f.sinv).neg

lemma Matches.fitR (f : g.Matches q t.toPose) : g.rr.Fits q t.flow t.R :=
  (((fit_A q t).smul f.a).add (hh_fit q t.flow)).smul f.rinv.neg

lemma Matches.fitG (f : g.Matches q t.toPose) : g.sumG.Fits q t.flow t.G :=
  ((((rb_fit q t.flow).smul f.b).add ((rm_fit q t.flow).smul f.m)).add
    (dd_fit q t.flow)).add (kk_fit q t.flow)

lemma Matches.fitT (f : g.Matches q t.toPose) : g.sumT.Fits q t.flow t.T :=
  ((rb_fit q t.flow).smul f.d).add ((rm_fit q t.flow).smul f.k)

lemma Matches.fitE (f : g.Matches q t.toPose) : g.ef.Fits q t.flow (t.e^2) := by
  have h := square_fit (Aff.zero_fit q) (f.m.mul f.uinv) (f.b.mul f.uinv) t.flow
  change g.ef.Fits q t.flow ((0*t.h+t.m*(1/t.u)*t.k+t.b*(1/t.u)*t.d)^2) at h
  rw [zero_mul,zero_add,← t.split_e] at h
  exact h

lemma Matches.fitU (f : g.Matches q t.toPose) : g.ru.Fits q t.flow t.U :=
  (((f.fitG.add f.fitE).smul f.u).add (f.fitT.smul f.e)).smul f.vinv.neg

lemma Matches.fitV (f : g.Matches q t.toPose) : g.re.Fits q t.flow t.V :=
  (((f.fitG.add f.fitE).smul f.e).add (f.fitT.smul f.u)).smul f.vinv

lemma Matches.fitP (f : g.Matches q t.toPose) : g.pair.Fits q t.P :=
  (f.b.mul f.d).add (f.m.mul f.k)

lemma Matches.fitZ (f : g.Matches q t.toPose) : g.t0.Fits q t.Z :=
  ((((Aff.one_fit q).sub (f.b.mul f.b)).sub (f.m.mul f.m)).sub f.dsq).sub f.ksq

lemma Matches.gramG (f : g.Matches q t.toPose) : g.gramG.Fits q t.gramG :=
  (((((((f.c.mul f.c).add (f.a.mul f.a).twice).add (f.b.mul f.b).four).add
    (f.m.mul f.m).twice).sub (Aff.three_fit q)).add f.hsq).add f.dsq.four).add f.ksq.twice

lemma Matches.gramZ (f : g.Matches q t.toPose) : g.gramZ.Fits q t.gramZ :=
  (((((((f.a.mul f.a).sub (f.c.mul f.c)).add (f.b.mul f.b).twice).add
    (f.m.mul f.m).four).sub (Aff.two_fit q)).add f.hsq.twice).add f.dsq.twice).add f.ksq.four

lemma Matches.gramJ (f : g.Matches q t.toPose) : g.gramJ.Fits q t.gramJ :=
  ((f.a.mul f.h).add (f.b.mul f.k).twice).add (f.m.mul f.d).twice

lemma Matches.first (f : g.Matches q t.toPose) : g.first.Fits q t.flow t.first := by
  have h₀ : (square 1 (-2) 0).Fits q t.flow ((t.h-2*t.k)^2) := by
    convert square_fit (Aff.one_fit q) (Aff.two_fit q).neg (Aff.zero_fit q) t.flow using 1
    simp [Trial.flow,Pose.dir,sub_eq_add_neg]
  have h₁ : (square g.a (g.b.times 2) (g.m.times 2)).Fits q t.flow (t.gramJ^2) := by
    convert square_fit f.a f.b.twice f.m.twice t.flow using 1
    simp only [Trial.flow,Pose.dir,Trial.gramJ]
    ring
  have hg := ((((rc_fit q t.flow).smul (f.c.sub f.a)).add
    ((rb_fit q t.flow).smul (f.a.add f.b).twice)).add (dd_fit q t.flow).twice).smul f.gramG
  have hz := (((((rm_fit q t.flow).smul f.m.twice).sub
    ((rc_fit q t.flow).smul f.c)).add (hh_fit q t.flow)).add (kk_fit q t.flow).twice).smul f.gramZ
  have hj := ((((fit_A q t).smul f.h).add ((rb_fit q t.flow).smul f.k.twice)).add
    ((rm_fit q t.flow).smul f.d.twice)).smul f.gramJ
  exact (((h₀.add h₁).add hg).add hz).add hj

end Geo

end Sphere.Proofs.M732Work
