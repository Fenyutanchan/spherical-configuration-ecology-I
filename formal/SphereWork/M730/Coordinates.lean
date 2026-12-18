import SphereWork.M730.Key

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound

/-!
Coordinates of the two matrices. Each parameter multiplying a variable in
the second matrix is written as a midpoint plus a scaled uncertainty. Its
new coordinate has absolute value at most that of the original variable.
-/

def err (x y : ℝ) (a b : ℤ) :=
  (2*x-dec 5 a-dec 5 b)/(dec 5 b-dec 5 a)*y

def point (g : Chart) (k : Key) : Vec where
  even := fun i => match i with
    | 0 => g.x
    | 1 => g.j
    | 2 => g.y
    | 3 => g.x^2 / 0.08
    | 4 => g.x*g.y / 0.08
    | 5 => g.h^2 / 0.03
    | 6 => g.k^2 / 0.03
    | 7 => g.d^2 / 0.03
    | 8 => g.l^2 / 0.069
    | 9 => g.h*g.k / 0.03
    | 10 => (g.t - dec 5 k.tm)*g.x / dec 5 k.tr
    | 11 => (g.t - dec 5 k.tm)*g.y / dec 5 k.tr
    | 12 => g.ρ^2 / dec 5 k.rr
    | 13 => g.ζ^2 / 0.04
    | 14 => g.diff*g.ρ / dec 5 k.dr
    | 15 => g.diff*g.ζ / dec 5 k.dz
    | _ => 0
  odd := fun i => match i with
    | 0 => g.h
    | 1 => g.k
    | 2 => g.d
    | 3 => g.l
    | 4 => err g.b g.d k.ba k.bb
    | 5 => err g.m g.d k.ma k.mb
    | 6 => err g.s g.k k.sa k.sb
    | 7 => err g.r g.l k.sa k.sb
    | 8 => err g.a g.d (k.ba-8000) (k.bb+8000)
    | 9 => err g.c g.d (k.ba-8000) (k.bb+8000)
    | 10 => err g.m g.h k.ma k.mb
    | 11 => err g.a g.h (k.ba-8000) (k.bb+8000)
    | 12 => err g.b g.k k.ba k.bb
    | 13 => err g.m g.k k.ma k.mb
    | _ => 0

def xx := Lin.var 16 0
def jj := Lin.var 16 1
def yy := Lin.var 16 2
def exx := Lin.var 16 3
def exy := Lin.var 16 4
def ehh := Lin.var 16 5
def ekk := Lin.var 16 6
def edd := Lin.var 16 7
def ell := Lin.var 16 8
def ehk := Lin.var 16 9
def etx := Lin.var 16 10
def ety := Lin.var 16 11
def er2 := Lin.var 16 12
def ezz := Lin.var 16 13
def edr := Lin.var 16 14
def edz := Lin.var 16 15

def hh := Lin.var 14 0
def kk := Lin.var 14 1
def dd := Lin.var 14 2
def ll := Lin.var 14 3
def ebd := Lin.var 14 4
def emd := Lin.var 14 5
def esk := Lin.var 14 6
def erl := Lin.var 14 7
def ead := Lin.var 14 8
def ecd := Lin.var 14 9
def emh := Lin.var 14 10
def eah := Lin.var 14 11
def ebk := Lin.var 14 12
def emk := Lin.var 14 13

variable (g : Chart) (k : Key)

@[simp] theorem on_xx : xx.val (point g k).even =
    g.x := rfl
@[simp] theorem on_jj : jj.val (point g k).even =
    g.j := rfl
@[simp] theorem on_yy : yy.val (point g k).even =
    g.y := rfl
@[simp] theorem on_exx : exx.val (point g k).even =
    g.x^2 / 0.08 := rfl
@[simp] theorem on_exy : exy.val (point g k).even =
    g.x*g.y / 0.08 := rfl
@[simp] theorem on_ehh : ehh.val (point g k).even =
    g.h^2 / 0.03 := rfl
@[simp] theorem on_ekk : ekk.val (point g k).even =
    g.k^2 / 0.03 := rfl
@[simp] theorem on_edd : edd.val (point g k).even =
    g.d^2 / 0.03 := rfl
@[simp] theorem on_ell : ell.val (point g k).even =
    g.l^2 / 0.069 := rfl
@[simp] theorem on_ehk : ehk.val (point g k).even =
    g.h*g.k / 0.03 := rfl
@[simp] theorem on_etx : etx.val (point g k).even =
    (g.t - dec 5 k.tm)*g.x / dec 5 k.tr := rfl
@[simp] theorem on_ety : ety.val (point g k).even =
    (g.t - dec 5 k.tm)*g.y / dec 5 k.tr := rfl
@[simp] theorem on_er2 : er2.val (point g k).even =
    g.ρ^2 / dec 5 k.rr := rfl
@[simp] theorem on_ezz : ezz.val (point g k).even =
    g.ζ^2 / 0.04 := rfl
@[simp] theorem on_edr : edr.val (point g k).even =
    g.diff*g.ρ / dec 5 k.dr := rfl
@[simp] theorem on_edz : edz.val (point g k).even =
    g.diff*g.ζ / dec 5 k.dz := rfl

@[simp] theorem on_hh : hh.val (point g k).odd =
    g.h := rfl
@[simp] theorem on_kk : kk.val (point g k).odd =
    g.k := rfl
@[simp] theorem on_dd : dd.val (point g k).odd =
    g.d := rfl
@[simp] theorem on_ll : ll.val (point g k).odd =
    g.l := rfl
@[simp] theorem on_ebd : ebd.val (point g k).odd =
    err g.b g.d k.ba k.bb := rfl
@[simp] theorem on_emd : emd.val (point g k).odd =
    err g.m g.d k.ma k.mb := rfl
@[simp] theorem on_esk : esk.val (point g k).odd =
    err g.s g.k k.sa k.sb := rfl
@[simp] theorem on_erl : erl.val (point g k).odd =
    err g.r g.l k.sa k.sb := rfl
@[simp] theorem on_ead : ead.val (point g k).odd =
    err g.a g.d (k.ba-8000) (k.bb+8000) := rfl
@[simp] theorem on_ecd : ecd.val (point g k).odd =
    err g.c g.d (k.ba-8000) (k.bb+8000) := rfl
@[simp] theorem on_emh : emh.val (point g k).odd =
    err g.m g.h k.ma k.mb := rfl
@[simp] theorem on_eah : eah.val (point g k).odd =
    err g.a g.h (k.ba-8000) (k.bb+8000) := rfl
@[simp] theorem on_ebk : ebk.val (point g k).odd =
    err g.b g.k k.ba k.bb := rfl
@[simp] theorem on_emk : emk.val (point g k).odd =
    err g.m g.k k.ma k.mb := rfl

def rad (y w : Lin 14 0) (a b : ℤ) : Lin 14 6 :=
  (y.mult 5 (a+b) + w.mult 5 (b-a)).mult 1 5

def bd := rad dd ebd k.ba k.bb
def md := rad dd emd k.ma k.mb
def sk := rad kk esk k.sa k.sb
def rl := rad ll erl k.sa k.sb
def ad := rad dd ead (k.ba-8000) (k.bb+8000)
def cd := rad dd ecd (k.ba-8000) (k.bb+8000)
def mh := rad hh emh k.ma k.mb
def ah := rad hh eah (k.ba-8000) (k.bb+8000)
def bk := rad kk ebk k.ba k.bb
def mk := rad kk emk k.ma k.mb

variable {g k}

theorem err_bound {x : ℝ} {a b : ℤ} (h : x ∈ Icc (dec 5 a) (dec 5 b)) (y : ℝ) :
    (err x y a b)^2 ≤ y^2 := by
  rcases eq_or_lt_of_le (h.1.trans h.2) with he|he
  · simp [err,he,sq_nonneg]
  have hd := sub_pos.mpr he
  have h' : |(2*x-dec 5 a-dec 5 b)/(dec 5 b-dec 5 a)| ≤ 1 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
    constructor <;> linarith only [h.1,h.2]
  unfold err
  rw [mul_pow]
  simpa using mul_le_mul_of_nonneg_right (sq_bound h') (sq_nonneg y)

private theorem interp {x : ℝ} {a b : ℤ} (h : x ∈ Icc (dec 5 a) (dec 5 b)) (y : ℝ) :
    dec 1 5 * (dec 5 (a+b) * y + dec 5 (b-a) * err x y a b) = x*y := by
  have h₀ : dec 1 5 = 1/2 := by norm_num [dec]
  have h₁ : dec 5 (a+b) = dec 5 a + dec 5 b := by simp [dec,add_div]
  have h₂ : dec 5 (b-a) = dec 5 b - dec 5 a := by simp [dec,sub_div]
  rw [h₀,h₁,h₂]
  rcases eq_or_lt_of_le (h.1.trans h.2) with he|he
  · rw [he,sub_self,zero_mul]
    have hx : x = dec 5 b := by linarith only [he,h.1,h.2]
    rw [hx]
    ring
  · have ht := (sub_pos.mpr he).ne'
    unfold err
    field_simp
    ring

theorem from_a (h : k.Fits g) :
    g.a ∈ Icc (dec 5 (k.ba-8000)) (dec 5 (k.bb+8000)) := by
  convert h.a using 2 <;> norm_num [dec] <;> ring

theorem from_c (h : k.Fits g) :
    g.c ∈ Icc (dec 5 (k.ba-8000)) (dec 5 (k.bb+8000)) := by
  convert h.c using 2 <;> norm_num [dec] <;> ring

theorem value_bd (h : k.Fits g) : (bd k).val (point g k).odd = g.b*g.d := by
  simp only [bd,rad,Lin.vmult,Lin.vadd,on_dd,on_ebd]
  exact interp h.b _

theorem value_md (h : k.Fits g) : (md k).val (point g k).odd = g.m*g.d := by
  simp only [md,rad,Lin.vmult,Lin.vadd,on_dd,on_emd]
  exact interp h.m _

theorem value_sk (h : k.Fits g) : (sk k).val (point g k).odd = g.s*g.k := by
  simp only [sk,rad,Lin.vmult,Lin.vadd,on_kk,on_esk]
  exact interp h.s _

theorem value_rl (h : k.Fits g) : (rl k).val (point g k).odd = g.r*g.l := by
  simp only [rl,rad,Lin.vmult,Lin.vadd,on_ll,on_erl]
  exact interp h.r _

theorem value_ad (h : k.Fits g) : (ad k).val (point g k).odd = g.a*g.d := by
  simp only [ad,rad,Lin.vmult,Lin.vadd,on_dd,on_ead]
  exact interp (from_a h) _

theorem value_cd (h : k.Fits g) : (cd k).val (point g k).odd = g.c*g.d := by
  simp only [cd,rad,Lin.vmult,Lin.vadd,on_dd,on_ecd]
  exact interp (from_c h) _

theorem value_mh (h : k.Fits g) : (mh k).val (point g k).odd = g.m*g.h := by
  simp only [mh,rad,Lin.vmult,Lin.vadd,on_hh,on_emh]
  exact interp h.m _

theorem value_ah (h : k.Fits g) : (ah k).val (point g k).odd = g.a*g.h := by
  simp only [ah,rad,Lin.vmult,Lin.vadd,on_hh,on_eah]
  exact interp (from_a h) _

theorem value_bk (h : k.Fits g) : (bk k).val (point g k).odd = g.b*g.k := by
  simp only [bk,rad,Lin.vmult,Lin.vadd,on_kk,on_ebk]
  exact interp h.b _

theorem value_mk (h : k.Fits g) : (mk k).val (point g k).odd = g.m*g.k := by
  simp only [mk,rad,Lin.vmult,Lin.vadd,on_kk,on_emk]
  exact interp h.m _

end MatrixBound

end Sphere.Proofs.M730Work
