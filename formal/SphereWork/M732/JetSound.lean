import SphereWork.M732.RatesSound
import SphereWork.M732.FiniteBand

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Geo

open Form

variable {g : Geo} {q : Coord} {t : Trial}

lemma Matches.j0 (f : g.Matches q t.toPose) : g.j0.Fits q t.flow t.p0 := by
  refine ⟨(Aff.one_fit q).add (f.c.mul f.a),
    f.s.mul f.h,?_,
    (((rb_fit q t.flow).smul f.c.twice).add ((rc_fit q t.flow).smul (f.a.sub f.c))),
    f.fitS.smul f.h⟩
  refine ⟨_,_,_,f.s,(Aff.zero_fit q),(Aff.zero_fit q),?_⟩
  simp only [Trial.p0,Trial.flow,Pose.dir]
  ring

lemma Matches.j1 (f : g.Matches q t.toPose) : g.j1.Fits q t.flow t.p1 := by
  refine ⟨(Aff.two_fit q).sub f.fitZ.twice,
    f.fitP.four,?_,
    f.fitG.four,
    f.fitT.four⟩
  refine ⟨_,_,_,(Aff.zero_fit q),f.m.four,f.b.four,?_⟩
  simp only [Trial.p1,Trial.flow,Pose.dir,Trial.P]
  ring

lemma Matches.j2 (f : g.Matches q t.toPose) : g.j2.Fits q t.flow t.p2 := by
  refine ⟨(Aff.two_fit q).sub (((f.m.mul f.m).add f.dsq).add f.esq).twice,
    (Aff.zero_fit q),?_,
    (((((rm_fit q t.flow).smul f.m).add (dd_fit q t.flow)).add f.fitE).add (f.fitV.smul f.e)).minusFour,
    (zero_fit q t.flow)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),(Aff.zero_fit q),(Aff.zero_fit q),?_⟩
  simp only [Trial.p2,Trial.flow,Pose.dir]
  ring

lemma Matches.j3 (f : g.Matches q t.toPose) : g.j3.Fits q t.flow t.p3 := by
  refine ⟨((Aff.one_fit q).sub (f.b.mul f.c)).add (f.m.mul f.s),
    (f.c.mul f.d).sub (f.s.mul f.k),?_,
    (((rc_fit q t.flow).smul (f.b.add ((f.m.mul f.c).mul f.sinv)).neg).sub ((rb_fit q t.flow).smul f.c)).add ((rm_fit q t.flow).smul f.s),
    ((rc_fit q t.flow).smul f.d).sub (f.fitS.smul f.k)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),f.s.neg,f.c,?_⟩
  simp only [Trial.p3,Trial.flow,Pose.dir]
  ring

lemma Matches.j4 (f : g.Matches q t.toPose) : g.j4.Fits q t.flow t.p4 := by
  refine ⟨(((Aff.one_fit q).sub (f.a.mul f.b)).sub (f.h.mul f.k)).add (f.r.mul f.u),
    ((f.a.mul f.d).add (f.m.mul f.h)).add (f.r.mul f.e),?_,
    (((((fit_A q t).smul f.b.neg).sub ((rb_fit q t.flow).smul f.a)).sub (hk_fit q t.flow)).add (f.fitU.smul f.r)).add (f.fitR.smul f.u),
    ((((fit_A q t).smul f.d).add ((rm_fit q t.flow).smul f.h)).add (f.fitV.smul f.r)).add (f.fitR.smul f.e)⟩
  refine ⟨_,_,_,f.m,(f.r.mul f.m).mul f.uinv,f.a.add ((f.r.mul f.b).mul f.uinv),?_⟩
  simp only [Trial.p4,Trial.flow,Pose.dir]
  rw [t.split_e]
  ring

lemma Matches.j5 (f : g.Matches q t.toPose) : g.j5.Fits q t.flow t.p5 := by
  refine ⟨(f.c.mul f.c).twice,
    (Aff.zero_fit q),?_,
    (rc_fit q t.flow).smul f.c.four,
    (zero_fit q t.flow)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),(Aff.zero_fit q),(Aff.zero_fit q),?_⟩
  simp only [Trial.p5,Trial.flow,Pose.dir]
  ring

lemma Matches.j6 (f : g.Matches q t.toPose) : g.j6.Fits q t.flow t.p6 := by
  refine ⟨((f.a.mul f.a).add f.hsq).twice,
    (Aff.zero_fit q),?_,
    (((fit_A q t).smul f.a).add (hh_fit q t.flow)).four,
    (zero_fit q t.flow)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),(Aff.zero_fit q),(Aff.zero_fit q),?_⟩
  simp only [Trial.p6,Trial.flow,Pose.dir]
  ring

lemma Matches.j7 (f : g.Matches q t.toPose) : g.j7.Fits q t.flow t.p7 := by
  refine ⟨(((f.b.mul f.b).add f.ksq).add f.esq).twice,
    (Aff.zero_fit q),?_,
    (((((rb_fit q t.flow).smul f.b).add (kk_fit q t.flow)).add f.fitE).add (f.fitV.smul f.e)).four,
    (zero_fit q t.flow)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),(Aff.zero_fit q),(Aff.zero_fit q),?_⟩
  simp only [Trial.p7,Trial.flow,Pose.dir]
  ring

lemma Matches.j8 (f : g.Matches q t.toPose) : g.j8.Fits q t.flow t.p8 := by
  refine ⟨((Aff.one_fit q).sub (f.b.mul f.c)).sub (f.m.mul f.s),
    (f.c.mul f.d).add (f.s.mul f.k),?_,
    ((((rc_fit q t.flow).smul f.b.neg).sub ((rb_fit q t.flow).smul f.c)).sub (f.fitS.smul f.m)).sub ((rm_fit q t.flow).smul f.s),
    ((rc_fit q t.flow).smul f.d).add (f.fitS.smul f.k)⟩
  refine ⟨_,_,_,(Aff.zero_fit q),f.s,f.c,?_⟩
  simp only [Trial.p8,Trial.flow,Pose.dir]
  ring

lemma Matches.j9 (f : g.Matches q t.toPose) : g.j9.Fits q t.flow t.p9 := by
  refine ⟨(((Aff.one_fit q).sub (f.a.mul f.b)).sub (f.h.mul f.k)).sub (f.r.mul f.u),
    ((f.a.mul f.d).add (f.m.mul f.h)).sub (f.r.mul f.e),?_,
    (((((fit_A q t).smul f.b.neg).sub ((rb_fit q t.flow).smul f.a)).sub (hk_fit q t.flow)).sub (f.fitU.smul f.r)).sub (f.fitR.smul f.u),
    ((((fit_A q t).smul f.d).add ((rm_fit q t.flow).smul f.h)).sub (f.fitV.smul f.r)).sub (f.fitR.smul f.e)⟩
  refine ⟨_,_,_,f.m,((f.r.mul f.m).mul f.uinv).neg,f.a.sub ((f.r.mul f.b).mul f.uinv),?_⟩
  simp only [Trial.p9,Trial.flow,Pose.dir]
  rw [t.split_e]
  ring

end Geo

end Sphere.Proofs.M732Work
