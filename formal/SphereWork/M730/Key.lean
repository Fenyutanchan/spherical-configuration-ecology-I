import SphereWork.M730.Frac
import SphereWork.M730.Estimate

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


open Packed

/-- Data for a local bound. All entries have five decimal places. -/
structure Key where
  tm : ℤ
  tr : ℤ
  ba : ℤ
  bb : ℤ
  ma : ℤ
  mb : ℤ
  sa : ℤ
  sb : ℤ
  R : ℤ
  F : ℤ
  rr : ℤ
  dr : ℤ
  dz : ℤ
  qr : ℤ
  qf : ℤ

namespace Key

variable (k : Key)

def covers (g : Chart) := |g.t - dec 5 k.tm| ≤ dec 5 k.tr

def basic : Bool :=
  let tm := Fr.fixed 5 k.tm
  let tr := Fr.fixed 5 k.tr
  let ba := Fr.fixed 5 k.ba
  let bb := Fr.fixed 5 k.bb
  let ma := Fr.fixed 5 k.ma
  let mb := Fr.fixed 5 k.mb
  let sa := Fr.fixed 5 k.sa
  let sb := Fr.fixed 5 k.sb
  decide (1/100000 ≤ tr ∧ 2/5 ≤ tm ∧ 4/10 ≤ ba ∧ ba ≤ bb ∧
    ba ≤ max (466/1000) (tm-tr-1/80) ∧ min (614/1000) (tm+tr+1/80) ≤ bb ∧
    0 ≤ sa ∧ 0 ≤ sb ∧ sa^2 + (bb+8/100)^2 + 9/10000 ≤ 1 ∧
    1 ≤ sb^2+(ba-8/100)^2 ∧ 0 ≤ ma ∧ 35/1000 ≤ mb ∧
    2*(ma+35/1000)^2 + bb^2 ≤ 1 ∧ 1 ≤ 2*(mb-35/1000)^2 + ba^2)

def radial : Bool :=
  let R := Fr.fixed 5 k.R
  let F := Fr.fixed 5 k.F
  let t := Fr.fixed 5 k.tm + Fr.fixed 5 k.tr + 1/80
  let bb := Fr.fixed 5 k.bb
  decide (7/10 ≤ R ∧ R ≤ F ∧
    R^2+t^2+11474/1000000 ≤ 1 ∧ (F-R)^2+bb^2+10259/1000000 ≤ 1 ∧
    68/1000 ≤ R * Fr.fixed 5 k.rr ∧ 68/1000 ≤ F * Fr.fixed 5 k.dr ∧
    43/1000 ≤ F * Fr.fixed 5 k.dz ∧ 35356/100000 ≤ R^2 * Fr.fixed 5 k.qr ∧
    35356/100000 ≤ F^2 * Fr.fixed 5 k.qf)

structure Fits (g : Chart) : Prop where
  tr : 0 < dec 5 k.tr
  ht : k.covers g
  b : g.b ∈ Icc (dec 5 k.ba) (dec 5 k.bb)
  a : g.a ∈ Icc (dec 5 k.ba - 0.08) (dec 5 k.bb + 0.08)
  c : g.c ∈ Icc (dec 5 k.ba - 0.08) (dec 5 k.bb + 0.08)
  s₀ : 0 ≤ dec 5 k.sa
  s : g.s ∈ Icc (dec 5 k.sa) (dec 5 k.sb)
  r : g.r ∈ Icc (dec 5 k.sa) (dec 5 k.sb)
  m : g.m ∈ Icc (dec 5 k.ma) (dec 5 k.mb)

structure Radius (g : Chart) : Prop where
  rr : 0 < dec 5 k.rr
  dr : 0 < dec 5 k.dr
  dz : 0 < dec 5 k.dz
  ro : 0.068 ≤ g.S * dec 5 k.rr
  dro : 0.068 ≤ (g.S + 2*q*g.M) * dec 5 k.dr
  dze : 0.043 ≤ (g.S + 2*q*g.M) * dec 5 k.dz
  qr : 0.35356 ≤ g.S^2 * dec 5 k.qr
  qf : 0.35356 ≤ (g.S + 2*q*g.M)^2 * dec 5 k.qf

variable {k} {g : Chart}

theorem fit (hg : g.Valid) (h : k.basic = true) (ht : k.covers g) : k.Fits g := by
  norm_num [basic,Fr.le_val] at h
  obtain ⟨tr,_,pa,ab,bl,bu,sa,sb,sl,su,ma,mb,ml,mu⟩ := h
  have ht' := abs_le.mp ht
  have hy := abs_lt.mp hg.y0
  have hb : g.b ∈ Icc (dec 5 k.ba) (dec 5 k.bb) := by
    constructor
    · rcases bl with hl|hl <;> linarith only [hl,Chart.b_eq g,hy.2,ht'.1,hg.blo]
    · rcases bu with hl|hl <;> linarith only [hl,Chart.b_eq g,hy.1,ht'.2,hg.bhi]
  have ha := abs_lt.mp hg.ba
  have hc := abs_lt.mp hg.bc
  have ca : g.a ∈ Icc (dec 5 k.ba - 0.08) (dec 5 k.bb + 0.08) := by
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have cc : g.c ∈ Icc (dec 5 k.ba - 0.08) (dec 5 k.bb + 0.08) := by
    constructor <;> linarith only [hc.1,hc.2,hb.1,hb.2]
  refine ⟨by linarith only [tr],ht,hb,ca,cc,sa,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · by_contra! hh
    nlinarith only [hh,hg.s0,hg.s2,hg.ca_range.1.1,cc.2,sl]
  · by_contra! hh
    nlinarith only [hh,sb,hg.s2,pa,cc.1,su]
  · by_contra! hh
    nlinarith only [hh,hg.r0,hg.r2,hg.ca_range.2.1,ca.2,sl,sq_bound hg.ha]
  · by_contra! hh
    nlinarith only [hh,sb,hg.r2,pa,ca.1,su,sq_nonneg g.h]
  · have hm : g.m₀ ∈ Icc (dec 5 k.ma+0.035) (dec 5 k.mb-0.035) := by
      constructor
      · by_contra! hh
        nlinarith only [hg.m₀sq,hg.m₀range.1,hh,hb.2,hg.blo,ml]
      · by_contra! hh
        nlinarith only [hg.m₀sq,mb,hh,hb.1,pa,mu]
    have hz := abs_lt.mp (show |g.m-g.m₀| < 0.035 from hg.z0)
    constructor <;> linarith only [hm.1,hm.2,hz.1,hz.2]

private theorem raise {x y z c : ℝ} (hc : 0 < c) (hx : 0 < x)
    (h : c ≤ x*z) (hy : x ≤ y) : 0 < z ∧ c ≤ y*z := by
  have hz : 0 < z := pos_of_mul_pos_right (hc.trans_le h) hx.le
  exact ⟨hz,h.trans (mul_le_mul_of_nonneg_right hy hz.le)⟩

theorem radius (hg : g.Valid) (hf : k.Fits g) (h : k.radial = true) : k.Radius g := by
  norm_num [radial,Fr.le_val] at h
  obtain ⟨r,f,rs,fs,rr,dr,dz,qr,qf⟩ := h
  have hr : 0 < dec 5 k.R := by linarith
  have hf' : 0 < dec 5 k.F := hr.trans_le f
  have lR : dec 5 k.R ≤ g.S := by
    have hp : g.p ≤ dec 5 k.tm + dec 5 k.tr + 1/80 := by
      linarith only [Chart.p_eq g, (abs_lt.mp hg.y0).2, (abs_le.mp hf.ht).2]
    by_contra! hh
    nlinarith only [hg.Ssq,hg.Slo,hh,hg.p_range.1,hp,rs,sq_bound hg.x0,
      sq_bound hg.ha,sq_bound hg.ρ0]
  have lF : dec 5 k.F ≤ g.S + 2*q*g.M := by
    have he : (2*q*g.M)^2 = 2*g.M^2 := by linear_combination 4*g.M^2 * qsq
    have hp : 0 ≤ 2*q*g.M := mul_nonneg (by linarith [qlo]) (by linarith [hg.Mlo])
    have hl : dec 5 k.F - dec 5 k.R ≤ 2*q*g.M := by
      by_contra! hh
      nlinarith only [hp,he,hh,fs,hg.Msq,hg.blo,hf.b.2,sq_bound hg.d0.le,
        sq_bound hg.k0.le,sq_bound hg.l0,sq_bound hg.ζ0]
    linarith
  obtain ⟨hrr,h₁⟩ := raise (by norm_num) hr rr lR
  obtain ⟨hdr,h₂⟩ := raise (by norm_num) hf' dr lF
  obtain ⟨hdz,h₃⟩ := raise (by norm_num) hf' dz lF
  have h₄ := (raise (by norm_num) (pow_pos hr 2) qr (pow_le_pow_left₀ hr.le lR 2)).2
  have h₅ := (raise (by norm_num) (pow_pos hf' 2) qf (pow_le_pow_left₀ hf'.le lF 2)).2
  refine ⟨hrr,hdr,hdz,?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅]

end Key

end Sphere.Proofs.M730Work
