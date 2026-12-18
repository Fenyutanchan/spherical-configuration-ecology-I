import SphereWork.M732.ClipSound
import SphereWork.M732.Geometry
import SphereWork.M732.AffineOps
import SphereWork.M732.Trial

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Seg

lemma Has.coordinate {p : Seg} {x : ℝ} (hx : p.Has x) :
    ∃ t : ℝ, |t| ≤ 1 ∧ x = rv p.mid + rv p.rad * t := by
  have hmid : p.mid+p.mid ≤ p.l+p.u := by unfold mid; omega
  have h := rv_le.mpr hmid
  rw [rv_add,rv_add] at h
  have he : |x-rv p.mid| ≤ rv p.rad := by
    rw [rad,rv_sub,abs_le]
    constructor <;> linarith only [hx.1,hx.2,h]
  rcases ((abs_nonneg _).trans he).eq_or_lt with hz|hp
  · have hh := sub_eq_zero.mp (abs_nonpos_iff.mp (he.trans hz.ge))
    exact ⟨0,by norm_num,by simpa using hh⟩
  · refine ⟨(x-rv p.mid)/rv p.rad,?_,?_⟩
    · rw [abs_div,abs_of_pos hp]
      exact (div_le_one hp).mpr he
    · rw [mul_div_cancel₀ _ hp.ne']
      ring

end Seg

namespace Geo

structure Matches (g : Geo) (q : Coord) (p : Pose) : Prop where
  c : g.c.Fits q p.c
  a : g.a.Fits q p.a
  b : g.b.Fits q p.b
  m : g.m.Fits q p.m
  h : g.h.Fits q p.h
  k : g.k.Fits q p.k
  d : g.d.Fits q p.d
  s : g.s.Fits q p.s
  r : g.r.Fits q p.r
  u : g.u.Fits q p.u
  e : g.e.Fits q p.e
  hcap : |p.h| ≤ rv g.h.r
  kcap : |p.k| ≤ rv g.k.r
  dcap : |p.d| ≤ rv g.d.r
  ecap : |p.e| ≤ rv g.e.r

variable {g : Geo} {q : Coord} {p : Pose}

lemma Matches.hsq (f : g.Matches q p) : g.h2.Fits q (p.h^2) :=
  Aff.sqSym_fit f.hcap q

lemma Matches.ksq (f : g.Matches q p) : g.k2.Fits q (p.k^2) :=
  Aff.sqSym_fit f.kcap q

lemma Matches.dsq (f : g.Matches q p) : g.d2.Fits q (p.d^2) :=
  Aff.sqSym_fit f.dcap q

lemma Matches.esq (f : g.Matches q p) : g.e2.Fits q (p.e^2) :=
  Aff.sqSym_fit f.ecap q

lemma Matches.sinv (f : g.Matches q p) : g.is.Fits q (1/p.s) :=
  f.s.inv (by decide) (le_trans (by norm_num [rv,fac,scale]) p.bs.1)

lemma Matches.rinv (f : g.Matches q p) : g.ir.Fits q (1/p.r) :=
  f.r.inv (by decide) (le_trans (by norm_num [rv,fac,scale]) p.br.1)

lemma Matches.uinv (f : g.Matches q p) : g.iu.Fits q (1/p.u) :=
  f.u.inv (by decide) (le_trans (by norm_num [rv,fac,scale]) p.bu.1)

lemma Matches.vinv (f : g.Matches q p) : g.iv.Fits q (1/(p.u*p.u-p.e^2)) := by
  unfold iv
  apply ((f.u.mul f.u).sub f.esq).inv (by decide)
  rw [← sq]
  exact le_trans (by norm_num [rv,fac,scale]) p.det

lemma matches_box {b : Box} (h : b.Contains p) : ∃ q, (enclose b).Matches q p := by
  obtain ⟨tc,hc,ec⟩ := h.hc.coordinate
  obtain ⟨ta,ha,ea⟩ := h.ha.coordinate
  obtain ⟨tb,hb,eb⟩ := h.hb.coordinate
  obtain ⟨tm,hm,em⟩ := h.hm.coordinate
  let q : Coord := ⟨tc,ta,tb,tm,hc,ha,hb,hm⟩
  have fc : (enclose b).c.Fits q p.c := by
    simp [Aff.Fits,Aff.eval,enclose,q,ec]
  have fa : (enclose b).a.Fits q p.a := by
    simp [Aff.Fits,Aff.eval,enclose,q,ea]
  have fb : (enclose b).b.Fits q p.b := by
    simp [Aff.Fits,Aff.eval,enclose,q,eb]
  have fm : (enclose b).m.Fits q p.m := by
    simp [Aff.Fits,Aff.eval,enclose,q,em]
  have fs := (Aff.one_fit q).sub fc.square
  rw [← p.s2] at fs
  have fr := ((Aff.one_fit q).sub fa.square).sub (Aff.sqSym_fit h.hh q)
  rw [← p.r2] at fr
  have fu := (((((Aff.one_fit q).sub fb.square).sub fm.square).sub (Aff.sqSym_fit h.hd q)).sub
    (Aff.sqSym_fit h.hk q)).sub (Aff.sqSym_fit h.delta q)
  rw [← p.u2] at fu
  exact ⟨q,fc,fa,fb,fm,Aff.sym_fit h.hh _,Aff.sym_fit h.hk _,Aff.sym_fit h.hd _,
    fs.root p.bs.1 p.bs.2,fr.root p.br.1 p.br.2,fu.root p.bu.1 p.bu.2,
    Aff.sym_fit h.delta _,h.hh,h.hk,h.hd,h.delta⟩

end Geo

end Sphere.Proofs.M732Work
