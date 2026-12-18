import SphereWork.M730.Features

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


def Holds (v : Vec) (cs : List (Form 40)) := ∀ f ∈ cs, 0 ≤ f.val v

theorem cons_iff {v : Vec} {f : Form 40} {cs} :
    Holds v (f::cs) ↔ 0 ≤ f.val v ∧ Holds v cs := by simp [Holds]

theorem nil_holds (v : Vec) : Holds v [] := by simp [Holds]

theorem append_holds {v : Vec} {x y : List (Form 40)}
    (hx : Holds v x) (hy : Holds v y) : Holds v (x++y) := by
  intro f h
  exact (List.mem_append.mp h).elim (hx f) (hy f)

def scaled : List (Form 40) := [
  (X - exx.esq).up 40, (Y - exy.esq).up 40, (H - ehh.esq).up 40,
  (K - ekk.esq).up 40, (D - edd.esq).up 40, (L - ell.esq).up 40,
  (H - ehk.esq).up 40, (X - etx.esq).up 40, (Y - ety.esq).up 40,
  (X.mult 6 625 - exy.esq.mult 6 6400).up 40, (K - ehk.esq).up 40]

def radii (k : Key) : List (Form 40) := [
  ((srho k).esq - er2.esq.up 10).up 40, (mz.esq - ezz.esq.up 10).up 40,
  ((sm k).esq - edr.esq.up 10).up 40, ((sm k).esq - edz.esq.up 10).up 40]

def varied : List (Form 40) := [
  (D - ebd.osq).up 40,
  (D - emd.osq).up 40,
  (K - esk.osq).up 40,
  (L - erl.osq).up 40,
  (D - ead.osq).up 40,
  (D - ecd.osq).up 40,
  (H - emh.osq).up 40,
  (H - eah.osq).up 40,
  (K - ebk.osq).up 40,
  (K - emk.osq).up 40]

/-- The common variable bd+mk equals ul. -/
def sameZ (k : Key) : Form 40 :=
  (L.mult 12 2970250000 - (bd k + mk k - ll.mult 6 615500).osq).up 40

def basics (k : Key) := scaled ++ radii k ++ varied ++ [sameZ k]

variable {k : Key} {g : Chart}

private theorem clip {x m a : ℝ} (y : ℝ) (ha : 0 < a) (hx : |x| ≤ m*a) :
    (x*y/a)^2 ≤ (m*y)^2 := by
  have h := sq_bound ((show |x/a| = |x|/a by rw [abs_div,abs_of_pos ha]).trans_le
    ((div_le_iff₀ ha).mpr hx))
  rw [mul_div_right_comm,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem clip_one {x a : ℝ} (y : ℝ) (ha : 0 < a) (hx : |x| ≤ a) :
    (x*y/a)^2 ≤ y^2 := by
  simpa using clip (m := 1) y ha (by simpa using hx)

theorem scaled_ok (hg : g.Valid) (hf : k.Fits g) :
    Holds (point g k) scaled := by
  simp only [scaled,cons_iff,nil_holds,and_true,Form.vup,Form.vsub,Form.vmult,
    X,Y,H,K,D,L,Lin.vesq,Lin.vosq,on_xx,on_yy,on_hh,on_kk,on_dd,on_ll,
    on_exx,on_exy,on_ehh,on_ekk,on_edd,on_ell,on_ehk,on_etx,on_ety,sub_nonneg]
  refine ⟨?_,clip_one _ (by norm_num) hg.x0,?_,?_,?_,?_,?_,
    clip_one _ hf.tr hf.ht,clip_one _ hf.tr hf.ht,?_,clip_one _ (by norm_num) hg.ha⟩
  · simpa [sq] using clip_one g.x (by norm_num) hg.x0
  · simpa [sq] using clip_one g.h (by norm_num) hg.ha
  · simpa [sq] using clip_one g.k (by norm_num) hg.k0.le
  · simpa [sq] using clip_one g.d (by norm_num) hg.d0.le
  · simpa [sq] using clip_one g.l (by norm_num) hg.l0
  · rw [mul_comm g.h g.k]
    exact clip_one _ (by norm_num) hg.k0.le
  · have h := mul_le_mul_of_nonneg_left (sq_bound hg.y0.le) (sq_nonneg g.x)
    norm_num [dec]
    linarith only [h]

theorem radii_ok (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    Holds (point g k) (radii k) := by
  simp only [radii,cons_iff,nil_holds,and_true,Form.vup,Form.vsub,sub_nonneg,
    Lin.vesq,value_srho hg hf,value_mz,value_sm hf hr,on_er2,on_ezz,on_edr,on_edz]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [sq] using clip g.ρ hr.rr (hg.ρ0.trans hr.ro)
  · have h : |g.ζ| ≤ 2*g.M*0.04 := by linarith [hg.ζ0,hg.Mlo]
    simpa [sq] using clip g.ζ (by norm_num) h
  · rw [← hg.sm_eq,mul_comm g.diff g.ρ]
    exact clip _ hr.dr (hg.ρ0.trans hr.dro)
  · rw [← hg.sm_eq,mul_comm g.diff g.ζ]
    exact clip _ hr.dz (hg.ζ0.trans hr.dze)

theorem varied_ok (hf : k.Fits g) : Holds (point g k) varied := by
  simp [varied, cons_iff, nil_holds, H, K, D, L, sub_nonneg]
  exact ⟨err_bound hf.b _,
    err_bound hf.m _,
    err_bound hf.s _,
    err_bound hf.r _,
    err_bound (from_a hf) _,
    err_bound (from_c hf) _,
    err_bound hf.m _,
    err_bound (from_a hf) _,
    err_bound hf.b _,
    err_bound hf.m _⟩

theorem same_ok (hg : g.Valid) (hf : k.Fits g) :
    0 ≤ (sameZ k).val (point g k) := by
  have hu : |g.u-0.6155| ≤ 0.0545 := by
    rw [abs_le]
    constructor <;> linarith [hg.urange.1,hg.urange.2]
  have h := mul_le_mul_of_nonneg_right (sq_bound hu) (sq_nonneg g.l)
  have hz : g.b*g.d + g.m*g.k = g.u*g.l := hg.ul.symm
  simp [sameZ,L,value_bd hf,value_mk hf,hz,dec]
  linarith only [h]

theorem basics_ok (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    Holds (point g k) (basics k) := by
  refine append_holds (append_holds (append_holds (scaled_ok hg hf) (radii_ok hg hf hr))
    (varied_ok hf)) ?_
  exact cons_iff.mpr ⟨same_ok hg hf,nil_holds _⟩

end MatrixBound

end Sphere.Proofs.M730Work
