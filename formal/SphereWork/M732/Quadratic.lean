import SphereWork.M732.Matrices
import SphereWork.M732.Fixed

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

structure Dir where
  h : ℝ
  k : ℝ
  d : ℝ

def Dir.norm2 (v : Dir) := v.h^2 + v.k^2 + v.d^2
def Dir.Active (v : Dir) := ¬(v.h = 0 ∧ v.k = 0 ∧ v.d = 0)
lemma Dir.nn (v : Dir) : 0 ≤ v.norm2 := by unfold norm2; positivity

structure Flow extends Dir where
  B : ℝ
  C : ℝ
  M : ℝ

def Flow.eval (v : Flow) (a b c x y z i j k : ℝ) :=
  a*v.h^2 + b*v.k^2 + c*v.d^2 +
  x*(2*v.h*v.k) + y*(2*v.h*v.d) + z*(2*v.k*v.d) + i*v.B + j*v.C + k*v.M

namespace Mat

def raw (p : Mat) (v : Dir) : ℝ :=
  (p.a : ℝ)*v.h^2 + (p.b : ℝ)*v.k^2 + (p.c : ℝ)*v.d^2 +
  (p.x : ℝ)*(2*v.h*v.k) + (p.y : ℝ)*(2*v.h*v.d) + (p.z : ℝ)*(2*v.k*v.d)

lemma raw_add (p q : Mat) (v : Dir) : (p.add q).raw v = p.raw v + q.raw v := by
  simp only [raw,add,Int.cast_add]
  ring

lemma raw_times (p : Mat) (j : ℤ) (v : Dir) : (p.times j).raw v = j * p.raw v := by
  simp only [raw,times,Int.cast_mul]
  ring

private lemma pos_real {a b c x y z : ℝ} {v : Dir}
    (ha : 0 < a) (ht : 0 < a*b-x*x)
    (hu : (a*z-x*y)*(a*z-x*y) < (a*b-x*x)*(a*c-y*y)) (hv : v.Active) :
    0 < a*v.h^2+b*v.k^2+c*v.d^2+x*(2*v.h*v.k)+y*(2*v.h*v.d)+z*(2*v.k*v.d) := by
  let t := a*b-x*x
  let u := a*z-x*y
  let f := t*(a*c-y*y)-u*u
  let T := a*v.h+x*v.k+y*v.d
  let U := t*v.k+u*v.d
  have hf : 0 < f := sub_pos.mpr hu
  have ht' : 0 < t := ht
  have hid : t*a*(a*v.h^2+b*v.k^2+c*v.d^2+x*(2*v.h*v.k)+y*(2*v.h*v.d)+z*(2*v.k*v.d)) =
      t*T^2+U^2+f*v.d^2 := by
    unfold f T U u t
    ring
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos (mul_pos ht' ha).le h
  rw [hid] at hn
  have hn₁ := mul_nonneg ht'.le (sq_nonneg T)
  have hn₂ := sq_nonneg U
  have hn₃ := mul_nonneg hf.le (sq_nonneg v.d)
  have hd : v.d = 0 := by
    by_contra hd
    linarith only [hn,hn₁,hn₂,mul_pos hf (sq_pos_of_ne_zero hd)]
  have hu₀ : U = 0 := by
    by_contra h'
    linarith only [hn,hn₁,hn₃,sq_pos_of_ne_zero h']
  have ht₀ : T = 0 := by
    by_contra h'
    linarith only [hn,hn₂,hn₃,mul_pos ht' (sq_pos_of_ne_zero h')]
  have hk : v.k = 0 := by
    simpa [U,hd,ht'.ne'] using hu₀
  have hh : v.h = 0 := by
    simpa [T,hd,hk,ha.ne'] using ht₀
  exact hv ⟨hh,hk,hd⟩

lemma raw_pos {p : Mat} {v : Dir} (hp : p.positive = true) (hv : v.Active) :
    0 < p.raw v := by
  simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine pos_real ?_ ?_ ?_ hv
  · exact_mod_cast hp.1.1
  · exact_mod_cast hp.1.2
  · exact_mod_cast hp.2

private lemma coef_bound {i : ℤ} (h : size i ≤ 6*scale) : |rv i| ≤ 6 := by
  rw [← rv_size]
  simpa using rv_le.mpr h

lemma raw_bound {p : Mat} (v : Dir) (h : p.small = true) :
    |p.raw v / fac| ≤ 18*v.norm2 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hx⟩,hy⟩,hz⟩ := h
  have diag (i : ℤ) (q : ℝ) (hi : size i ≤ 6*scale) : |rv i * q^2| ≤ 6*q^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul_of_nonneg_right (coef_bound hi) (sq_nonneg _)
  have off (i : ℤ) (q r : ℝ) (hi : size i ≤ 6*scale) : |rv i * (2*q*r)| ≤ 6*(q^2+r^2) := by
    rw [abs_mul]
    apply mul_le_mul (coef_bound hi) _ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6)
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (q+r)],by nlinarith only [sq_nonneg (q-r)]⟩
  have he : p.raw v / fac =
      rv p.a*v.h^2 + rv p.b*v.k^2 + rv p.c*v.d^2 +
      rv p.x*(2*v.h*v.k) + rv p.y*(2*v.h*v.d) + rv p.z*(2*v.k*v.d) := by
    unfold raw rv
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have s := (abs_add_le (rv p.a*v.h^2) (rv p.b*v.k^2)).trans
    (add_le_add (diag _ _ ha) (diag _ _ hb))
  have t := (abs_add_le _ _).trans (add_le_add s (diag _ v.d hc))
  have u := (abs_add_le _ _).trans (add_le_add t (off _ v.h v.k hx))
  have w := (abs_add_le _ _).trans (add_le_add u (off _ v.h v.d hy))
  refine (add_le_add w (off _ v.k v.d hz)).trans ?_
  unfold Dir.norm2
  exact le_of_eq (by ring)

end Mat

def Rates.flow (p : Rates) (v : Dir) : Flow :=
  ⟨v,p.b.raw v/fac,p.c.raw v/fac,p.m.raw v/fac⟩

end Sphere.Proofs.M732Work
