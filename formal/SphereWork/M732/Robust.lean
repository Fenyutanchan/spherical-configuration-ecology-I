import SphereWork.M732.Enclosure

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma ends_left {x y : ℤ} {f : ℤ → Bool} (h : ends x y f = true) : f x = true :=
  (Bool.and_eq_true_iff.mp h).1
lemma ends_right {x y : ℤ} {f : ℤ → Bool} (h : ends x y f = true) : f y = true :=
  (Bool.and_eq_true_iff.mp h).2
lemma ends_pick {x y z : ℤ} {f : ℤ → Bool} (h : ends x y f = true) (hz : z = x ∨ z = y) :
    f z = true := by
  rcases hz with rfl|rfl
  · exact ends_left h
  · exact ends_right h

namespace Aff

def edge (a : Aff) (x : ℝ) : ℤ := if 0 ≤ x then a.lo else a.hi
def cross (a : Aff) (x y : ℝ) : ℤ :=
  if (0 ≤ x) ↔ (0 ≤ y) then a.lo else a.hi

lemma edge_mem (a : Aff) (x : ℝ) : a.edge x = a.lo ∨ a.edge x = a.hi := by
  unfold edge
  split <;> simp

lemma Fits.edge_le {a : Aff} {q : Coord} {s : ℝ} (h : a.Fits q s) (x : ℝ) :
    rv (a.edge x)*x ≤ s*x := by
  unfold edge
  split
  · exact mul_le_mul_of_nonneg_right h.low ‹_›
  · exact mul_le_mul_of_nonpos_right h.high (le_of_not_ge ‹_›)

lemma Fits.cross_le {a : Aff} {q : Coord} {s : ℝ} (h : a.Fits q s) (x y : ℝ) :
    rv (a.cross x y)*(2*x*y) ≤ s*(2*x*y) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [cross,hx,hy] <;>
    norm_num
  · exact mul_le_mul_of_nonneg_right h.low (by positivity)
  · exact mul_le_mul_of_nonpos_right h.high
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hy))
  · exact mul_le_mul_of_nonpos_right h.high
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (le_of_not_ge hx)) hy)
  · exact mul_le_mul_of_nonneg_right h.low
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (le_of_not_ge hx)) (le_of_not_ge hy))

end Aff

namespace Form

def bound (p : Form) (v : Flow) : ℝ :=
  v.eval (rv p.a.lo) (rv p.b.lo) (rv p.c.lo)
    (rv (p.x.cross v.h v.k)) (rv (p.y.cross v.h v.d)) (rv (p.z.cross v.k v.d))
    (rv (p.i.edge v.B)) (rv (p.j.edge v.C)) (rv (p.k.edge v.M))

lemma Fits.bound_le {p : Form} {q : Coord} {v : Flow} {t : ℝ} (h : p.Fits q v t) :
    p.bound v ≤ t := by
  obtain ⟨a,b,c,x,y,z,i,j,k,ha,hb,hc,hx,hy,hz,hi,hj,hk,rfl⟩ := h
  unfold bound Flow.eval
  apply add_le_add _ (hk.edge_le _)
  apply add_le_add _ (hj.edge_le _)
  apply add_le_add _ (hi.edge_le _)
  apply add_le_add _ (hz.cross_le _ _)
  apply add_le_add _ (hy.cross_le _ _)
  apply add_le_add _ (hx.cross_le _ _)
  apply add_le_add _ (mul_le_mul_of_nonneg_right hc.low (sq_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_right ha.low (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb.low (sq_nonneg _))

private lemma matrix_pos {p : Mat} {v : Rates} {d : Dir} {i j k : ℤ} (hd : d.Active)
    (h : ((p.times scale).add
      (((v.b.times i).add (v.c.times j)).add (v.m.times k))).positive = true) :
    0 < (v.flow d).eval (rv p.a) (rv p.b) (rv p.c) (rv p.x) (rv p.y) (rv p.z)
      (rv i) (rv j) (rv k) := by
  have hp := Mat.raw_pos h hd
  simp only [Mat.raw_add,Mat.raw_times] at hp
  have hid : (v.flow d).eval (rv p.a) (rv p.b) (rv p.c) (rv p.x) (rv p.y) (rv p.z)
      (rv i) (rv j) (rv k) =
      (fac*p.raw d + (i*v.b.raw d+j*v.c.raw d+k*v.m.raw d)) / fac^2 := by
    simp only [Rates.flow,Flow.eval,Mat.raw,rv]
    field_simp [fac_ne]
    ring
  rw [hid]
  exact div_pos hp (sq_pos_of_ne_zero fac_ne)

lemma bound_pos {p : Form} {v : Rates} {d : Dir} (h : p.checkAt v = true)
    (hd : d.Active) : 0 < p.bound (v.flow d) := by
  let w := v.flow d
  simp only [checkAt] at h
  have h₁ := ends_pick h (p.i.edge_mem w.B)
  have h₂ := ends_pick h₁ (p.j.edge_mem w.C)
  have h₃ := ends_pick h₂ (p.k.edge_mem w.M)
  simp only [Bool.and_eq_true] at h₃
  let P := Mat.mk p.a.lo p.b.lo p.c.lo (p.x.cross w.h w.k)
    (p.y.cross w.h w.d) (p.z.cross w.k w.d)
  apply matrix_pos (p := P) (v := v) (i := p.i.edge w.B) (j := p.j.edge w.C)
    (k := p.k.edge w.M) hd
  by_cases hh : 0 ≤ w.h <;> by_cases hk : 0 ≤ w.k <;> by_cases hd' : 0 ≤ w.d <;>
    simp only [P,Aff.cross,hh,hk,hd'] <;> norm_num <;>
    first | exact h₃.1.1.1 | exact h₃.1.1.2 | exact h₃.1.2 | exact h₃.2

lemma Fits.positive {p : Form} {q : Coord} {v : Rates} {d : Dir} {t : ℝ}
    (h : p.Fits q (v.flow d) t) (hp : p.checkAt v = true) (hd : d.Active) : 0 < t :=
  (bound_pos hp hd).trans_le h.bound_le

lemma Under.positive {p : Form} {q : Coord} {v : Rates} {d : Dir} {t : ℝ}
    (h : p.Under q (v.flow d) t) (hp : p.checkAt v = true) (hd : d.Active) : 0 < t := by
  obtain ⟨l,hl,hlt⟩ := h
  exact (hl.positive hp hd).trans_le hlt

end Form

end Sphere.Proofs.M732Work
