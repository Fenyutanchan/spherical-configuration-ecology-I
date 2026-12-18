import SphereWork.M730.Coordinates

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound

variable (k : Key)

def tx : Lin 16 5 := xx.mult 5 k.tm + etx.mult 5 k.tr

def ty : Lin 16 5 := yy.mult 5 k.tm + ety.mult 5 k.tr

def rr : Lin 16 5 := er2.mult 5 k.rr

def dr : Lin 16 5 := edr.mult 5 k.dr

def dz : Lin 16 5 := edz.mult 5 k.dz

def px : Lin 16 5 := tx k + exy.mult 5 4000

def srho : Lin 16 5 := px k - ehh.mult 5 750

def mz : Lin 16 5 := jj.up 5 - edd.mult 5 1500

def sm : Lin 16 5 := (ty k).mult 0 2 + exx.mult 5 8000 + ehh.mult 5 1500 + rr k -
    edd.mult 5 3000 - ekk.mult 5 3000 - ell.mult 5 6900 - ezz.mult 5 8000

def be : Lin 16 5 := -(px k) + jj.up 5 + ehh.mult 5 750 - edd.mult 5 1500 - dr k

def bp : Lin 16 10 := (-(tx k) + exy.mult 5 4000 + ehk.mult 5 1500 - dz k).up 10 +
    (be k).mult 5 70711

def qp : Lin 16 10 := (srho k + mz).up 10 - (dz k).mult 5 141421

def ay : Lin 16 5 := ty k - exx.mult 5 4000 - ekk.mult 5 1500 + ell.mult 5 3450

def dc : Lin 16 5 := (px k).mult 0 2 - ehh.mult 5 1500

def dy : Lin 16 5 := (ty k).mult 0 2 + exx.mult 5 8000 + ehh.mult 5 1500 -
    ekk.mult 5 3000 - ell.mult 5 6900

def wi : Lin 16 5 := (px k).mult 0 (-2) + jj.mult 5 200000 - edd.mult 5 3000 +
    ehh.mult 5 3000 + ekk.mult 5 3000 - ell.mult 5 6900

def zeta : Lin 16 5 := jj.up 5 - edd.mult 5 3000 - ekk.mult 5 1500 - ell.mult 5 3450

variable {g : Chart} {k : Key}

theorem value_tx (hf : k.Fits g) :
    (tx k).val (point g k).even = g.t*g.x := by
  simp [tx]
  have ht := hf.tr.ne'
  field_simp
  ring

theorem value_ty (hf : k.Fits g) :
    (ty k).val (point g k).even = g.t*g.y := by
  simp [ty]
  have ht := hf.tr.ne'
  field_simp
  ring

theorem value_rr (hr : k.Radius g) :
    (rr k).val (point g k).even = g.ρ^2 := by
  simp [rr]
  have ht := hr.rr.ne'
  field_simp

theorem value_dr (hr : k.Radius g) :
    (dr k).val (point g k).even = g.diff*g.ρ := by
  simp [dr]
  have ht := hr.dr.ne'
  field_simp

theorem value_dz (hr : k.Radius g) :
    (dz k).val (point g k).even = g.diff*g.ζ := by
  simp [dz]
  have ht := hr.dz.ne'
  field_simp

theorem value_px (hf : k.Fits g) :
    (px k).val (point g k).even = g.p*g.x := by
  simp [px,value_tx hf,Chart.p_eq g]
  norm_num [dec]
  ring

theorem value_srho (hg : g.Valid) (hf : k.Fits g) :
    (srho k).val (point g k).even = g.S*g.ρ := by
  simp [srho,value_px hf,hg.Sρ]
  norm_num [dec]
  ring

theorem value_mz :
    mz.val (point g k).even = 2*g.M*g.ζ := by
  simp [mz,Chart.splitζ g]
  norm_num [dec]
  ring

theorem value_sm (hf : k.Fits g) (hr : k.Radius g) :
    (sm k).val (point g k).even = g.sm := by
  simp [sm,value_ty hf,value_rr hr,Chart.sm]
  norm_num [dec]
  ring

theorem value_be (hf : k.Fits g) (hr : k.Radius g) :
    (be k).val (point g k).even = -g.t*g.x - g.x*g.y/2 + g.j + g.h^2/4 - g.d^2/2 - g.diff*g.ρ := by
  simp [be,value_px hf,value_dr hr,Chart.p_eq g]
  norm_num [dec]
  ring

theorem value_bp (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    (bp k).val (point g k).even = g.db + (0.70711-q) * (be k).val (point g k).even := by
  simp [bp,value_tx hf,value_dz hr,value_be hf hr,Chart.db_eq hg]
  norm_num [dec]
  ring

theorem value_qp (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    (qp k).val (point g k).even = g.S*(g.ρ + 2*q*g.ζ) + (2*q-1.41421)*g.diff*g.ζ := by
  simp [qp,value_srho hg hf,value_mz,value_dz hr,hg.Sρ,Chart.splitζ g,Chart.sumρ hg]
  norm_num [dec]
  ring

theorem value_ay (hf : k.Fits g) :
    (ay k).val (point g k).even = g.Y := by
  simp [ay,value_ty hf,Chart.Y]
  norm_num [dec]
  ring

theorem value_dc (hf : k.Fits g) :
    (dc k).val (point g k).even = g.dc := by
  simp [dc,value_px hf,Chart.dc]
  norm_num [dec]
  ring

theorem value_dy (hf : k.Fits g) :
    (dy k).val (point g k).even = g.dy := by
  simp [dy,value_ty hf,Chart.dy]
  norm_num [dec]
  ring

theorem value_wi (hf : k.Fits g) :
    (wi k).val (point g k).even = g.W := by
  simp [wi,value_px hf,Chart.W]
  norm_num [dec]
  ring

theorem value_zeta (hg : g.Valid) :
    zeta.val (point g k).even = (g.m+g.m₀)*g.z := by
  simp [zeta,hg.jsplit.symm]
  norm_num [dec]
  ring

end MatrixBound

end Sphere.Proofs.M730Work
