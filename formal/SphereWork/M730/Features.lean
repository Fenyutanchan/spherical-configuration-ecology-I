import SphereWork.M730.Even
import SphereWork.M730.Curvature

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound

/-!
The comparison is linear in these features. Two of the coefficients are
irrational. In qUp and bLo they are enclosed by rational quadratic forms.
The signs are chosen for a lower bound on the comparison.
-/

def X := xx.esq
def Y := yy.esq
def G := jj.esq
def H := hh.osq
def K := kk.osq
def D := dd.osq
def L := ll.osq

def loss := (X.up 1 + (D-K+L).mult 1 5).up 40
def offset := ((X+Y+D).mult 1 5).up 40 -
  (((hh+kk).osq - (hh-kk).osq).mult 3 125).up 40
def cplus := (H.mult 1 5 + (K+L).up 1).up 40
def cutSq := (xx.up 2 - jj.mult 2 208).esq.up 40

variable (k : Key)

def qUp : Form 40 :=
  ((H + K.mult 0 2 + L.mult 0 2).mult 5 17678).up 40 +
  ((((qp k).esq.mult 5 100001 + ((dz k).esq.mult 5 1).up 25).mult 5 k.qr).up 40) +
  ((sm k).esq.mult 5 k.qf).up 40

def bLo : Form 40 :=
  ((bp k).esq.mult 5 99999).up 40 - ((be k).esq.mult 5 1).up 40

def aH := ((hh.mult 5 k.sa).osq.mult 1 5).up 40
def aZ := ((ll.mult 3 561).osq.mult 0 4).up 40
def aJ := (G.mult 0 2).up 40
def aY := (ay k).esq.up 40
def bV := (((cd k - sk k).osq + (ad k + mh k + rl k).osq).mult 1 5).up 40
def cV := ((dc k).esq.mult 0 2).up 40
def cY := (dy k).esq.up 40

def pi24 : Form 40 :=
  (Y.mult 0 4 + (hh-kk.mult 0 2).osq).up 40 +
    (((wi k).esq.up 12 + (ah k + (bk k).mult 0 2 + (md k).mult 0 2).osq).mult 0 2).up 40

def other : Form 12 :=
  (H.mult 0 2500).up 12 + (L.mult 4 70140625).up 12 + (zeta.esq.mult 0 8000).up 12
def mid : Form 12 := (Y.mult 2 390625).up 12 + other

variable {k} {g : Chart}

theorem value_loss : loss.val (point g k) = g.L := by
  norm_num [loss,X,D,K,L,dec,Chart.L]
  ring

theorem value_offset : offset.val (point g k) = g.B0 := by
  norm_num [offset,X,Y,D,dec,Chart.B0]
  ring

theorem value_cplus : cplus.val (point g k) = g.h^2/2 + g.k^2 + g.l^2 := by
  norm_num [cplus,H,K,L,dec]
  ring

theorem value_cutSq : cutSq.val (point g k) = (g.x - 2.08*g.j)^2 := by
  norm_num [cutSq,dec]

theorem bound_aH (hf : k.Fits g) : (aH k).val (point g k) ≤ (g.s*g.h)^2/2 := by
  simp [aH,show dec 1 5 = 1/2 by norm_num [dec]]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.s₀ hf.s.1 2) (sq_nonneg g.h)
  linarith only [h]

theorem bound_aZ (hg : g.Valid) : aZ.val (point g k) ≤ 4*g.Z^2 := by
  norm_num [aZ,dec]
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hg.urange.1 2) (sq_nonneg g.l)
  rw [← hg.ul]
  linarith only [h]

theorem value_aJ : aJ.val (point g k) = 2*g.j^2 := by norm_num [aJ,G,dec]
theorem value_aY (hf : k.Fits g) : (aY k).val (point g k) = g.Y^2 := by
  simp [aY,value_ay hf]

theorem value_bV (hf : k.Fits g) : (bV k).val (point g k) = g.VB := by
  simp [bV,value_cd hf,value_sk hf,value_ad hf,value_mh hf,value_rl hf,
    Chart.VB,Chart.wB1,Chart.wB2]
  norm_num [dec]
  ring

theorem value_cV (hf : k.Fits g) : (cV k).val (point g k) = 2*g.dc^2 := by
  simp [cV,value_dc hf]
  norm_num [dec]

theorem value_cY (hf : k.Fits g) : (cY k).val (point g k) = g.dy^2 := by
  simp [cY,value_dy hf]

theorem value_pi (hf : k.Fits g) : (pi24 k).val (point g k) = 24*g.piErr := by
  simp [pi24,Y,value_wi hf,value_ah hf,value_bk hf,value_md hf]
  norm_num [Chart.piErr,Chart.J,dec]
  ring

end MatrixBound

end Sphere.Proofs.M730Work
