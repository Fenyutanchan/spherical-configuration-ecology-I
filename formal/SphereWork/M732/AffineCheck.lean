import SphereWork.M732.Robust

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! For the first moment, the four common affine parameters are
    extremised after applying the quadratic form. -/

namespace Aff

def drift (q : Coord) (i j k l : ℤ) (a : Aff) :=
    rv a.x*(i-q.x)+rv a.y*(j-q.y)+rv a.z*(k-q.z)+rv a.w*(l-q.w)

lemma Fits.freeze {q : Coord} {a : Aff} {x : ℝ} (h : a.Fits q x) (i j k l : ℤ) :
    (Aff.mk (a.o+a.x*i+a.y*j+a.z*k+a.w*l) 0 0 0 0 a.r).Fits q
      (x + drift q i j k l a) := by
  simp only [Fits,eval,drift,rv_add,rv_mul_r,rv_zero,zero_mul,add_zero]
  unfold Fits at h
  convert h using 2
  unfold eval
  ring

end Aff

namespace Form

def applyTo (p : Form) (v : Flow) (f : Aff → ℝ) :=
  v.eval (f p.a) (f p.b) (f p.c) (f p.x) (f p.y) (f p.z) (f p.i) (f p.j) (f p.k)

lemma Fits.freeze {p : Form} {q : Coord} {v : Flow} {t : ℝ} (h : p.Fits q v t) (i j k l : ℤ) :
    (p.freeze i j k l).Fits q v (t + p.applyTo v (Aff.drift q i j k l)) := by
  obtain ⟨a,b,c,x,y,z,m,n,s,ha,hb,hc,hx,hy,hz,hm,hn,hs,rfl⟩ := h
  refine ⟨_,_,_,_,_,_,_,_,_,ha.freeze i j k l,hb.freeze i j k l,hc.freeze i j k l,
    hx.freeze i j k l,hy.freeze i j k l,hz.freeze i j k l,
    hm.freeze i j k l,hn.freeze i j k l,hs.freeze i j k l,?_⟩
  unfold applyTo Flow.eval
  ring

private lemma choose (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i : ℤ, (i = -1 ∨ i = 1) ∧ t*(i-x) ≤ 0 := by
  rcases le_total 0 t with ht|ht
  · refine ⟨-1,Or.inl rfl,mul_nonpos_of_nonneg_of_nonpos ht ?_⟩
    simpa only [Int.cast_neg,Int.cast_one] using sub_nonpos.mpr (abs_le.mp hx).1
  · refine ⟨1,Or.inr rfl,mul_nonpos_of_nonpos_of_nonneg ht ?_⟩
    simpa only [Int.cast_one] using sub_nonneg.mpr (abs_le.mp hx).2

set_option maxHeartbeats 2000000 in
private lemma choose_all (p : Form) (v : Flow) (q : Coord) :
    ∃ i j k l : ℤ, (i = -1 ∨ i = 1) ∧ (j = -1 ∨ j = 1) ∧
      (k = -1 ∨ k = 1) ∧ (l = -1 ∨ l = 1) ∧
      p.applyTo v (Aff.drift q i j k l) ≤ 0 := by
  obtain ⟨i,hi,ri⟩ := choose (p.applyTo v (rv ∘ Aff.x)) q.hx
  obtain ⟨j,hj,rj⟩ := choose (p.applyTo v (rv ∘ Aff.y)) q.hy
  obtain ⟨k,hk,rk⟩ := choose (p.applyTo v (rv ∘ Aff.z)) q.hz
  obtain ⟨l,hl,rl⟩ := choose (p.applyTo v (rv ∘ Aff.w)) q.hw
  refine ⟨i,j,k,l,hi,hj,hk,hl,?_⟩
  refine le_trans (le_of_eq ?_) (add_nonpos (add_nonpos ri rj) (add_nonpos rk rl))
  simp only [applyTo,Flow.eval,Aff.drift,Function.comp_apply]
  ring

lemma Fits.full_pos {p : Form} {q : Coord} {v : Rates} {d : Dir} {t : ℝ}
    (h : p.Fits q (v.flow d) t) (hp : p.checkFull v = true) (hd : d.Active) : 0 < t := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ht⟩ := choose_all p (v.flow d) q
  unfold checkFull at hp
  have he := ends_pick (ends_pick (ends_pick (ends_pick hp hi) hj) hk) hl
  have hpos := (h.freeze i j k l).positive he hd
  linarith only [ht,hpos]

end Form

end Sphere.Proofs.M732Work
