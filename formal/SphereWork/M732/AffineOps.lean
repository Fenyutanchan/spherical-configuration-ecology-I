import SphereWork.M732.Tracking

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Aff

variable {a b : Aff} {q : Coord} {x y : ℝ}

lemma Fits.shrink (h : a.Fits q x) {k : ℤ} (hk : 0 < k) :
    (a.shrink k).Fits q (x/k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₀ := shrink_err a.o hk
  have h₁ := abs_unit (shrink_err a.x hk) q.hx
  have h₂ := abs_unit (shrink_err a.y hk) q.hy
  have h₃ := abs_unit (shrink_err a.z hk) q.hz
  have h₄ := abs_unit (shrink_err a.w hk) q.hw
  have hr : |(x - a.eval q) / k| ≤ rv a.r / k := by
    rw [abs_div,abs_of_pos hk']
    exact div_le_div_of_nonneg_right h hk'.le
  have hp := abs_sum (abs_sum (abs_sum (abs_sum (abs_sum h₀ h₁) h₂) h₃) h₄) hr
  have he : x / k - (a.shrink k).eval q =
      rv a.o / k - rv (a.o / k) +
      (rv a.x / k - rv (a.x / k))*q.x +
      (rv a.y / k - rv (a.y / k))*q.y +
      (rv a.z / k - rv (a.z / k))*q.z +
      (rv a.w / k - rv (a.w / k))*q.w + (x-a.eval q)/k := by
    simp only [eval,Aff.shrink]
    ring
  rw [Fits,he]
  refine hp.trans ?_
  change _ ≤ rv (a.r/k + 6)
  have h6 : rv 6 = 6*rv 1 := by norm_num [rv,fac,scale]
  rw [rv_add,h6]
  linarith only [shrink_ge a.r hk]

lemma Fits.mul (h : a.Fits q x) (k : b.Fits q y) : (a*b).Fits q (x*y) := by
  let raw : Aff :=
    ⟨a.o*b.o, a.x*b.o+a.o*b.x, a.y*b.o+a.o*b.y, a.z*b.o+a.o*b.z, a.w*b.o+a.o*b.w,
     a.dr*b.dr+size a.o*b.r+size b.o*a.r⟩
  have ht : raw.Fits q (x*y*fac) := by
    have he : x*y*fac - raw.eval q =
        ((x-rv a.o)*(y-rv b.o)+rv a.o*(y-b.eval q)+rv b.o*(x-a.eval q))*fac := by
      simp only [raw,eval,rv_add,rv_mul]
      ring
    rw [Fits,he,abs_mul,abs_of_pos fac_pos]
    have hr := abs_prod h.close k.close
    have hu := abs_prod (le_rfl : |rv a.o| ≤ _) (show |y-b.eval q| ≤ _ from k)
    have hv := abs_prod (le_rfl : |rv b.o| ≤ _) (show |x-a.eval q| ≤ _ from h)
    have hp := mul_le_mul_of_nonneg_right (abs_sum (abs_sum hr hu) hv) fac_pos.le
    simp only [raw,rv_add,rv_mul,rv_size]
    rw [← add_mul,← add_mul]
    exact hp
  change (raw.shrink scale).Fits q (x*y)
  have hv := ht.shrink scale_pos
  rw [show (scale : ℝ) = fac from rfl, mul_div_cancel_right₀ _ fac_ne] at hv
  exact hv

lemma Fits.square (h : a.Fits q x) : (a*a).Fits q (x^2) := by
  rw [sq]
  exact h.mul h

lemma Fits.inv (h : a.Fits q x) {i : ℤ} (hi : 0 < i) (hx : rv i ≤ x) :
    (a.inv i).Fits q (1/x) := by
  let t := down scale a.o
  let f := fun u => -(u*t/a.o)
  let b : Aff := ⟨t,f a.x,f a.y,f a.z,f a.w,0⟩
  have hb : b.Fits q (b.eval q) := by simp [Fits,b]
  have ha := ((one_fit q).sub (h.mul hb)).bound
  have hp := (rv_pos.mpr hi).trans_le hx
  change |1/x - b.eval q| ≤ rv (up ((1 : Aff)-a*b).mag i)
  refine le_trans ?_ (up_ge _ hi)
  apply (le_div_iff₀ (rv_pos.mpr hi)).2
  refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,one_div_mul_cancel hp.ne',
    mul_comm (b.eval q)]
  exact ha

lemma Fits.root (h : a.Fits q (x^2)) (hx : 3/5 ≤ x) (hu : x ≤ 1) :
    a.root.Fits q x := by
  let t := rootLo a.o
  let b : Aff := ⟨t,down a.x (2*t),down a.y (2*t),down a.z (2*t),down a.w (2*t),0⟩
  have hb : b.Fits q (b.eval q) := by simp [Fits,b]
  unfold Aff.root
  dsimp only
  split
  · next hc =>
    change 0 ≤ b.lo at hc
    have hpos : 0 < scale*3/5 + b.lo :=
      add_pos_of_pos_of_nonneg (by decide) hc
    have hp := ((h.sub hb.square).bound)
    change |x - b.eval q| ≤ rv (up (a-b*b).mag (scale*3/5+b.lo))
    refine le_trans ?_ (up_ge _ hpos)
    apply (le_div_iff₀ (rv_pos.mpr hpos)).2
    have hl : rv (scale*3/5+b.lo) ≤ x+b.eval q := by
      rw [rv_add, show rv (scale*3/5) = 3/5 by norm_num [rv,fac,scale]]
      exact add_le_add hx hb.low
    refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
    rw [← abs_of_pos ((rv_pos.mpr hpos).trans_le hl), ← abs_mul,mul_comm,← sq_sub_sq]
    exact hp
  · apply sym_fit
    rw [rv_scale,abs_of_pos ((by norm_num : (0:ℝ) < 3/5).trans_le hx)]
    exact hu

end Aff

end Sphere.Proofs.M732Work
