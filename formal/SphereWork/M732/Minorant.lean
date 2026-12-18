import SphereWork.M732.Enclosure

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Lin

def Fits (p : Lin) (q : Coord) (v : Flow) (w : ℝ) : Prop :=
  ∃ a b c, p.x.Fits q a ∧ p.y.Fits q b ∧ p.z.Fits q c ∧ w = a*v.h+b*v.k+c*v.d

variable {p : Lin} {q : Coord} {v : Flow} {w : ℝ}

lemma Fits.square (h : p.Fits q v w) : p.square.Fits q v (w^2) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  exact Form.square_fit ha hb hc _

private lemma lagrange (x y z h k d : ℝ) :
    (x*h+y*k+z*d)^2 ≤ (x^2+y^2+z^2)*(h^2+k^2+d^2) := by
  have he : (x^2+y^2+z^2)*(h^2+k^2+d^2) - (x*h+y*k+z*d)^2 =
      (x*k-y*h)^2 + (x*d-z*h)^2 + (y*d-z*k)^2 := by ring
  exact sub_nonneg.mp (he ▸ by positivity)

private def uncertainty (p : Lin) : ℤ :=
  prodHi p.x.dr p.x.dr + prodHi p.y.dr p.y.dr + prodHi p.z.dr p.z.dr

private def center (p : Lin) (v : Flow) :=
  rv p.x.o*v.h + rv p.y.o*v.k + rv p.z.o*v.d

private lemma errBound {a : Aff} {x : ℝ} (h : a.Fits q x) :
    (x-rv a.o)^2 ≤ rv (prodHi a.dr a.dr) := by
  have he := mul_self_le_mul_self (abs_nonneg _) h.close
  rw [← sq, sq_abs] at he
  exact he.trans (prodHi_ge _ _)

private lemma residual (h : p.Fits q v w) :
    (w-p.center v)^2 ≤ rv p.uncertainty * v.norm2 := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  rw [show a*v.h+b*v.k+c*v.d-p.center v =
    (a-rv p.x.o)*v.h+(b-rv p.y.o)*v.k+(c-rv p.z.o)*v.d by unfold center; ring]
  apply (lagrange _ _ _ _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ v.nn
  rw [uncertainty,rv_add,rv_add]
  exact add_le_add (add_le_add (errBound ha) (errBound hb)) (errBound hc)

private lemma young {r f x y z : ℝ} (hr : 0 ≤ r) (hf : f*(r+1) = r)
    (he : (x-y)^2 ≤ z) : f*y^2-r*z ≤ x^2 := by
  have ha : (r+1)*(x^2-(f*y^2-r*(x-y)^2)) = ((r+1)*x-r*y)^2 := by
    linear_combination -y^2*hf
  have hb : 0 ≤ x^2-(f*y^2-r*(x-y)^2) := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < r+1)
    rw [ha]
    positivity
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left he hr) _) (sub_nonneg.mp hb)

lemma Fits.minor (h : p.Fits q v w) {f r : ℤ} (hr : 0 ≤ r) (hf : rv f*(r+1) = r) :
    (p.minor f r).Under q v (w^2) := by
  have hc := Form.square_fit (Aff.const_fit q p.x.o)
    (Aff.const_fit q p.y.o) (Aff.const_fit q p.z.o) v
  have hn := (Form.eye_fit q v).smul (Aff.const_fit q (r*p.uncertainty))
  refine ⟨_,(hc.smul (Aff.const_fit q f)).sub hn,?_⟩
  rw [rv_mul_l,mul_assoc (r : ℝ)]
  exact young (by exact_mod_cast hr : 0 ≤ (r : ℝ)) hf (residual h)

end Lin

end Sphere.Proofs.M732Work
