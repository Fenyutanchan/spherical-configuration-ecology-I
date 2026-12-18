import SphereWork.M732.Pose
import SphereWork.M732.Segments

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Pose

variable (p : Pose)

lemma unit_a : rv 1 ≤ p.a := by
  refine le_trans ?_ p.ba.1
  norm_num [rv,fac,scale]

lemma unit_b : rv 1 ≤ p.b := by
  refine le_trans ?_ p.bb.1
  norm_num [rv,fac,scale]

lemma unit_c : rv 1 ≤ p.c := by
  refine le_trans ?_ p.bc.1
  norm_num [rv,fac,scale]

lemma unit_s : rv 1 ≤ p.s := by
  refine le_trans ?_ p.bs.1
  norm_num [rv,fac,scale]

lemma unit_den : rv 1 ≤ p.denom := by
  have h := mul_le_mul p.bs.1 p.bb.1 (by norm_num) p.hs
  unfold denom
  refine le_trans ?_ (le_add_of_le_of_nonneg h (mul_nonneg p.pc.le p.pm.le))
  norm_num [rv,fac,scale]

lemma c_lower : (p.s*p.m-7/25)/p.b ≤ p.c := by
  rw [div_le_iff₀ p.pb]
  have h := p.x_bound
  unfold wideX at h
  linarith only [h,abs_nonneg (p.c*p.d-p.s*p.k)]

lemma a_lower : (p.r*p.u-7/25-|p.h| * |p.k|)/p.b ≤ p.a := by
  rw [div_le_iff₀ p.pb]
  have h := p.v_bound
  unfold wideV at h
  linarith only [h,abs_nonneg (p.a*p.d+p.m*p.h+p.r*p.e)]

lemma c_upper : p.c ≤ (7/25)/p.a := by
  rw [le_div_iff₀ p.pa]
  linarith only [p.cap0,abs_nonneg (p.s*p.h)]

lemma a_upper : p.a ≤ (7/25)/p.c := by
  rw [le_div_iff₀ p.pc]
  linarith only [p.cap0,abs_nonneg (p.s*p.h)]

lemma b_aux₁ : (p.s*p.m-7/25)/p.c ≤ p.b := by
  rw [div_le_iff₀ p.pc]
  have h := p.x_bound
  unfold wideX at h
  linarith only [h,abs_nonneg (p.c*p.d-p.s*p.k)]

lemma b_aux₂ : (p.r*p.u-7/25-|p.h| * |p.k|)/p.a ≤ p.b := by
  rw [div_le_iff₀ p.pa]
  have h := p.v_bound
  unfold wideV at h
  linarith only [h,abs_nonneg (p.a*p.d+p.m*p.h+p.r*p.e)]

lemma m_lower : Real.sqrt (36/100-|p.d| * |p.d|-|p.e| * |p.e|) ≤ p.m := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨p.pm.le,?_⟩
  rw [← sq,← sq, sq_abs, sq_abs]
  linarith only [p.cap2]

lemma b_upper : p.b ≤ Real.sqrt (64/100-p.m*p.m) := by
  have h := (abs_nonneg _).trans p.y_bound
  unfold wideY at h
  have h' : p.b^2 ≤ 64/100 - p.m*p.m := by linarith only [h]
  exact (Real.le_sqrt p.pb.le ((sq_nonneg _).trans h')).mpr h'

lemma m_aux₁ : p.m ≤ Real.sqrt (64/100-p.b*p.b) := by
  have h := (abs_nonneg _).trans p.y_bound
  unfold wideY at h
  have h' : p.m^2 ≤ 64/100 - p.b*p.b := by linarith only [h]
  exact (Real.le_sqrt p.pm.le ((sq_nonneg _).trans h')).mpr h'

lemma m_aux₂ : p.m ≤ (7/25+p.b*p.c)/p.s := by
  rw [le_div_iff₀ p.ps]
  have h := (abs_nonneg _).trans p.x_bound
  unfold wideX at h
  linarith only [h]

lemma s_rep : p.s = Real.sqrt (1-p.c*p.c) := by
  rw [← sq,← p.s2,Real.sqrt_sq p.hs]

lemma r_rep : p.r = Real.sqrt (1-p.a*p.a-|p.h| * |p.h|) := by
  rw [← sq,← sq,sq_abs,← p.r2,Real.sqrt_sq p.hr]

lemma u_rep : p.u = Real.sqrt (1-p.b*p.b-p.m*p.m-|p.d| * |p.d|-|p.k| * |p.k|-|p.e| * |p.e|) := by
  rw [← sq,← sq,← sq,← sq,← sq,sq_abs,sq_abs,sq_abs,← p.u2,Real.sqrt_sq p.pu.le]

end Pose

end Sphere.Proofs.M732Work
