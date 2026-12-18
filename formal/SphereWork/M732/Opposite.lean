import SphereWork.M732.JetSound
import SphereWork.M732.Robust

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Controlling the negative square in the second opposite pair. -/

lemma Aff.Fits.extreme {a : Aff} {q : Coord} {x : ℝ} (h : a.Fits q x) (y z : ℝ) :
    ∃ i : ℤ, (i=a.lo ∨ i=a.hi) ∧ |x*y+z| ≤ |rv i*y+z| := by
  have hu : |x*y+z| ≤ |rv a.lo*y+z| ∨ |x*y+z| ≤ |rv a.hi*y+z| := by
    by_cases hs : 0 ≤ x*y+z
    · rw [abs_of_nonneg hs]
      rcases le_total 0 y with hy|hy
      · exact Or.inr ((add_le_add_left (mul_le_mul_of_nonneg_right h.high hy) _).trans
          (le_abs_self _))
      · exact Or.inl ((add_le_add_left (mul_le_mul_of_nonpos_right h.low hy) _).trans
          (le_abs_self _))
    · rw [abs_of_neg (lt_of_not_ge hs)]
      rcases le_total 0 y with hy|hy
      · exact Or.inl ((neg_le_neg (add_le_add_left (mul_le_mul_of_nonneg_right h.low hy) _)).trans
          (neg_le_abs _))
      · exact Or.inr ((neg_le_neg (add_le_add_left (mul_le_mul_of_nonpos_right h.high hy) _)).trans
          (neg_le_abs _))
  rcases hu with hu|hu
  · exact ⟨_,Or.inl rfl,hu⟩
  · exact ⟨_,Or.inr rfl,hu⟩

namespace Geo

def floorU (g : Geo) := max 60000000000000 g.u.lo
def multE (g : Geo) := up (scale+prodHi (prodHi g.e.r g.e.r) g.iv.hi)
  (prodLo g.floorU g.floorU)

lemma floorU_pos (g : Geo) : (60000000000000 : ℤ) ≤ g.floorU := le_max_left _ _
lemma denom_pos (g : Geo) : 0 < prodLo g.floorU g.floorU := by
  have he : 0 < prodLo 60000000000000 60000000000000 := by decide
  exact he.trans_le (Int.ediv_le_ediv scale_pos
    (mul_self_le_mul_self (by decide) g.floorU_pos))

variable {g : Geo} {q : Coord} {t : Trial}

lemma Matches.multE (f : g.Matches q t.toPose) :
    1+t.e^2*t.iv ≤ rv g.multE * t.u^2 := by
  have hu : rv g.floorU ≤ t.u := by
    rw [floorU,rv_max]
    exact max_le ((by norm_num [rv,fac,scale] : rv 60000000000000 ≤ 3/5).trans t.bu.1)
      f.u.low
  have hv : 0 ≤ t.iv := by
    unfold Trial.iv
    rw [← sq]
    exact (one_div_pos.mpr t.pdet).le
  have he := (mul_self_le_mul_self (abs_nonneg _) f.ecap).trans (prodHi_ge _ _)
  rw [← sq,sq_abs] at he
  have hn := (mul_le_mul he f.vinv.high hv ((sq_nonneg _).trans he)).trans (prodHi_ge _ _)
  have hx : 1+t.e^2*t.iv ≤ rv (scale+prodHi (prodHi g.e.r g.e.r) g.iv.hi) := by
    rw [rv_add,rv_scale]
    exact add_le_add le_rfl hn
  have hd := rv_pos.mpr g.denom_pos
  have hs := (div_le_iff₀ hd).mp (up_ge (scale+prodHi (prodHi g.e.r g.e.r) g.iv.hi)
    g.denom_pos)
  have hm : 0 ≤ rv g.multE :=
    nonneg_of_mul_nonneg_left ((add_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hv)).trans
      (hx.trans hs)) hd
  refine (hx.trans hs).trans (mul_le_mul_of_nonneg_left ?_ hm)
  rw [sq]
  exact (prodLo_le _ _).trans (mul_self_le_mul_self
    (rv_nonneg.mpr (le_trans (by decide) g.floorU_pos)) hu)

lemma Matches.extreme (f : g.Matches q t.toPose) :
    ∃ m b : ℤ, (m=g.m.lo ∨ m=g.m.hi) ∧ (b=g.b.lo ∨ b=g.b.hi) ∧
      (1+t.e^2*t.iv)*t.e^2 ≤ rv g.multE*(rv m*t.k+rv b*t.d)^2 := by
  obtain ⟨m,hm,em⟩ := f.m.extreme t.k (t.b*t.d)
  obtain ⟨b,hb,eb⟩ := f.b.extreme t.d (rv m*t.k)
  rw [add_comm (t.b*t.d),add_comm (rv b*t.d)] at eb
  have h₁ : (t.u*t.e)^2 ≤ (rv m*t.k+rv b*t.d)^2 := by
    rw [t.ue,add_comm]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (em.trans eb) 2
  have hv : 0 ≤ t.iv := by
    unfold Trial.iv
    rw [← sq]
    exact (one_div_pos.mpr t.pdet).le
  have hh := f.multE
  have hm' : 0 ≤ rv g.multE :=
    nonneg_of_mul_nonneg_left ((add_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hv)).trans hh)
      (pow_pos t.pu _)
  refine ⟨m,b,hm,hb,(mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left h₁ hm'

def main2 (g : Geo) (m b : ℤ) : Form :=
  let rem := g.iv * (g.e * g.sumG + g.u * g.sumT)
  (g.m * Form.rm + Form.dd + g.e * rem +
    Aff.const g.multE * Form.square 0 (Aff.const m) (Aff.const b)).times (-4)

lemma Matches.main2 (f : g.Matches q t.toPose) :
    ∃ m b : ℤ, (m=g.m.lo ∨ m=g.m.hi) ∧ (b=g.b.lo ∨ b=g.b.hi) ∧
      (g.main2 m b).Under q t.flow t.p2.L := by
  obtain ⟨m,b,hm,hb,he⟩ := f.extreme
  have hrem := ((f.fitG.smul f.e).add (f.fitT.smul f.u)).smul f.vinv
  have hf := (Form.square_fit (Aff.zero_fit q) (Aff.const_fit q m)
    (Aff.const_fit q b) t.flow).smul (Aff.const_fit q g.multE)
  have hp := (((((Form.rm_fit q t.flow).smul f.m).add (Form.dd_fit q t.flow)).add
    (hrem.smul f.e)).add hf).minusFour
  refine ⟨m,b,hm,hb,_,hp,?_⟩
  simp only [Trial.flow,Pose.dir,Trial.p2,Trial.V,Trial.iv,zero_mul,zero_add] at *
  linarith only [he]

end Geo

end Sphere.Proofs.M732Work
