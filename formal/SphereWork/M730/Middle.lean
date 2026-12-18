import SphereWork.M730.Checks

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


def boxes : List (Form 40) := [
  (Form.const 4 64 - X.up 4 - (Y.mult 1 54).up 4).up 40,
  (Form.const 6 625 - Y.up 6).up 40,
  (Form.const 4 9 - H.up 4).up 40,
  (Form.const 4 9 - K.up 4).up 40,
  (Form.const 4 9 - D.up 4).up 40,
  (Form.const 6 4761 - L.up 6).up 40,
  (Form.const 4 25 - G.up 4).up 40]

def outside : List (Form 40) := [
  (mid - (Form.const 0 1).up 12).up 40,
  ((Form.const 6 4096).up 18 + other.mult 6 2304 - X.up 18).up 40,
  (mid.mult 4 64 - (Y.mult 0 9).up 16 - X.up 16).up 40]

def constraints (k : Key) (useMid : Bool) :=
  basics k ++ boxes ++ if useMid then outside else []

def outsideMass (g : Chart) := 2500*g.h^2 + 7014.0625*g.l^2 +
  8000*((g.m+g.m₀)*g.z)^2

def NotMid (g : Chart) := ¬ twoMid g.c g.a g.b g.m g.h g.k g.d

variable {k : Key} {g : Chart} {v : ℝ}

theorem boxes_ok (hg : g.Valid) : Holds (point g k) boxes := by
  simp only [boxes,cons_iff,nil_holds,and_true,Form.vup,Form.vsub,Form.vmult,Form.vconst,
    X,G,Y,H,K,D,L,Lin.vesq,Lin.vosq,on_xx,on_jj,on_yy,on_hh,on_kk,on_dd,on_ll]
  norm_num [dec]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hg.xy2,sq_bound hg.ha,sq_bound hg.k0.le,sq_bound hg.d0.le,
      sq_bound hg.l0,sq_bound hg.j0,sq_bound hg.y0.le]

theorem other_eq (hg : g.Valid) :
    other.val (point g k) = outsideMass g := by
  simp [other,H,L,value_zeta hg]
  norm_num [dec,outsideMass]

private theorem mass_if (hg : g.Valid) (hn : NotMid g)
    (ht : g.t ∈ Icc 0.511 0.55) (hy : |g.y| ≤ 0.016) : 1 ≤ outsideMass g := by
  have hb : g.b ∈ Icc 0.500 0.564 := by
    constructor <;> linarith only [Chart.b_eq g,ht.1,ht.2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  by_contra! h
  unfold outsideMass at h
  have hh : |g.h| ≤ 0.02 := by
    apply abs_term (by norm_num)
    linarith only [h,sq_nonneg g.l,sq_nonneg ((g.m+g.m₀)*g.z)]
  have hz : |g.z| ≤ 0.01 := by
    have h₀ : 0.583 ≤ g.m₀ := by
      by_contra! hm
      nlinarith only [hg.m₀sq,hg.m₀range.1,hb.1,hb.2,hm]
    have hz' := abs_lt.mp (show |g.m-g.m₀| < 0.035 from hg.z0)
    apply solve_abs (s := 1.13) (y := g.m+g.m₀) (by norm_num) (by linarith)
    apply abs_term (by norm_num)
    linarith only [h,sq_nonneg g.h,sq_nonneg g.l]
  have hZ : |g.Z| ≤ 0.008 := by
    rw [← hg.ul]
    apply abs_term (by norm_num)
    have hu : g.u^2 ≤ 0.67^2 :=
      pow_le_pow_left₀ (by linarith [hg.urange.1]) hg.urange.2 2
    linarith only [h,mul_le_mul_of_nonneg_right hu (sq_nonneg g.l),
      sq_nonneg g.h,sq_nonneg ((g.m+g.m₀)*g.z)]
  exact hn (.inr ⟨hb,hg.x0.trans (by norm_num),hy,hz.trans (by norm_num),
    hh.trans (by norm_num),hg.k0.le.trans (by norm_num),hg.d0.le.trans (by norm_num),hZ⟩)

theorem outside_ok (hg : g.Valid) (hn : NotMid g) (ht : g.t ∈ Icc 0.511 0.55) :
    Holds (point g k) outside := by
  have h0 : 0 ≤ outsideMass g := by unfold outsideMass; positivity
  simp only [outside,cons_iff,nil_holds,and_true,Form.vup,Form.vsub,Form.vmult,Form.vconst,
    Form.vadd,mid,other_eq hg,X,Y,Lin.vesq,on_xx,on_yy]
  norm_num [dec]
  rcases le_total |g.y| 0.016 with h|h
  · have hm := mass_if hg hn ht h
    refine ⟨?_,?_,?_⟩ <;> linarith only [hm,sq_bound hg.x0,sq_nonneg g.y]
  · have hx := sq_bound (show |g.x| ≤ 0.064 by linarith [hg.xy])
    have hy := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at hy
    refine ⟨?_,?_,?_⟩ <;> linarith only [h0,hx,hy]

theorem coreMid (hg : g.Valid) (hv : Band v) (hc : g.InZone v .core) (hw : v ≤ 0.298) :
    g.t ∈ Icc 0.511 0.55 := by
  obtain ⟨hl,hh⟩ := hg.core_t hc
  constructor <;> by_contra! h <;> nlinarith only [hg.t_range.1,hl,hh,hw,hv.lo,h]

theorem constraints_ok (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g)
    (hn : NotMid g) {m : Bool} (ht : m = true → g.t ∈ Icc 0.511 0.55) :
    Holds (point g k) (constraints k m) := by
  refine append_holds (append_holds (basics_ok hg hf hr) (boxes_ok hg)) ?_
  cases m with
  | false => exact nil_holds _
  | true => exact outside_ok hg hn (ht rfl)

end MatrixBound

end Sphere.Proofs.M730Work
