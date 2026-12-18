import SphereWork.M636.DistinctReplay
import SphereWork.M636.BernsteinLeaf

namespace Sphere.Work.M636

noncomputable def physical (b : QInterval) (t : ℝ) : ℝ :=
  (b.1 : ℝ) + ((b.2 : ℝ) - (b.1 : ℝ))*t

def AxisValid (b : QInterval) : Prop :=
  (-9/10 : ℚ) ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ (41/50 : ℚ)

theorem physical_bounds (b : QInterval) (h : AxisValid b) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (b.1 : ℝ) ≤ physical b t ∧ physical b t ≤ (b.2 : ℝ) := by
  have hb : (b.1 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast h.2.1
  unfold physical
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hb) h0]
  · linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h1)]

noncomputable def tangentA0 (b : QInterval) : ℝ :=
  (alphaRat : ℝ)*(opt b : ℝ)*(1+((b.1 : ℝ)-(qMid b : ℝ))/(2*(1-(qMid b : ℝ))))

noncomputable def tangentA1 (b : QInterval) : ℝ :=
  (alphaRat : ℝ)*(opt b : ℝ)*(((b.2 : ℝ)-(b.1 : ℝ))/(2*(1-(qMid b : ℝ))))

theorem tangentCoeff_cast (b : QInterval) (i : ℕ) :
    (tangentCoeff b i : ℝ) = tangentA0 b+tangentA1 b*((i:ℝ)/7) := by
  unfold tangentCoeff tangentA0 tangentA1
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem tangentAffine_upper (b : QInterval) (h : AxisValid b) (ht : optSound b = true)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tangentA0 b+tangentA1 b*x ≤
      (alphaRat : ℝ)*(fixedScale : ℝ)*coulombDot (physical b x) := by
  let m : ℝ := qMid b
  let c : ℝ := opt b
  let S : ℝ := fixedScale
  let y := Real.sqrt (2*(1-m))
  have hS : 0 < S := by norm_num [S,fixedScale]
  have hc : 0 ≤ c := by positivity
  have hmR : m ≤ (41/50 : ℝ) := by
    have h1 : (b.1 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast h.2.1
    have h2 : (b.2 : ℝ) ≤ (41/50:ℝ) := by
      have hv := Rat.cast_le (K := ℝ).mpr h.2.2
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hv
    dsimp [m,qMid]
    push_cast
    linarith
  have hm : m < 1 := by linarith
  have hxR : physical b x < 1 := by
    have h2 : (b.2 : ℝ) ≤ (41/50:ℝ) := by
      have hv := Rat.cast_le (K := ℝ).mpr h.2.2
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hv
    linarith [(physical_bounds b h x hx0 hx1).2]
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hysq : y^2 = 2*(1-m) := Real.sq_sqrt (by linarith)
  have hsRat : (opt b : ℚ)^2*(2*(1-qMid b)) ≤ (fixedScale : ℚ)^2 :=
    of_decide_eq_true ht
  have hs : c^2*(2*(1-m)) ≤ S^2 := by
    dsimp [c,m,S]
    exact_mod_cast hsRat
  have hcy : c*y ≤ S := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < c*y+S by positivity)
    rw [← hysq] at hs
    nlinarith
  have hscaled : c/S ≤ coulombDot m := by
    change c/S ≤ y⁻¹
    rw [← one_div, div_le_div_iff₀ hS hy]
    simpa using hcy
  have hf : 0 ≤ 1+(physical b x-m)/(2*(1-m)) := by
    have lb := (physical_bounds b h x hx0 hx1).1
    have bd : (-9/10:ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast h.1
    -- A crude global comparison can be negative at high m. Use the fact
    -- that x is in *this* interval: m is its midpoint and the lower endpoint
    -- cannot lie more than half of the width below m.
    have bm : m = ((b.1 : ℝ)+(b.2 : ℝ))/2 := by
      dsimp [m,qMid]
      push_cast
      rfl
    have bu : (b.2 : ℝ) ≤ (41/50 : ℝ) := by
      have hv := Rat.cast_le (K := ℝ).mpr h.2.2
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hv
    have hden : 0 < 2*(1-m) := by linarith
    rw [show 1+(physical b x-m)/(2*(1-m)) =
        (2*(1-m)+(physical b x-m))/(2*(1-m)) by
      field_simp [ne_of_gt hden]
      <;> ring]
    have blo : (b.1 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast h.2.1
    exact div_nonneg (by linarith) hden.le
  have hh := coulombDot_tangent_rounded m (physical b x) (c/S) hm hxR hscaled hf
  have hp := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (alphaRat : ℝ)*S by
      apply mul_nonneg _ hS.le
      norm_num [alphaRat])
  have hr : tangentA0 b+tangentA1 b*x =
      ((alphaRat : ℝ)*S)*((c/S)*(1+(physical b x-m)/(2*(1-m)))) := by
    unfold tangentA0 tangentA1 physical
    dsimp [m,c,S]
    field_simp [show (fixedScale : ℝ) ≠ 0 by exact ne_of_gt hS, show 1-(qMid b : ℝ) ≠ 0 by exact ne_of_gt (by linarith)]
    <;> ring
  rw [hr]
  exact hp

theorem leaf_check_sound (b : QBox) (A : T8) (ht : tangentCut b A = true)
    (hx : AxisValid b.x) (hy : AxisValid b.y) (hz : AxisValid b.z)
    (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    dcTensor x y z 7 7 7 (castTensor A.tensor) ≤
      (alphaRat : ℝ)*(fixedScale : ℝ)*
        (coulombDot (physical b.x x)+coulombDot (physical b.y y)+coulombDot (physical b.z z)) := by
  have all : optSound b.x = true ∧ optSound b.y = true ∧ optSound b.z = true ∧
      ∀ i j k : Fin 8, (A.coeff i j k : ℚ) ≤
        tangentCoeff b.x i.val+tangentCoeff b.y j.val+tangentCoeff b.z k.val := by
    simpa [tangentCut,tangentTable,Vector.get,Fin.cast,and_assoc] using ht
  have hcoeff : ∀ i ≤ 7, ∀ j ≤ 7, ∀ k ≤ 7,
      castTensor A.tensor i j k ≤
      (tangentA0 b.x+tangentA1 b.x*((i:ℝ)/7))+
      (tangentA0 b.y+tangentA1 b.y*((j:ℝ)/7))+
      (tangentA0 b.z+tangentA1 b.z*((k:ℝ)/7)) := by
    intro i hi j hj k hk
    rw [← tangentCoeff_cast, ← tangentCoeff_cast, ← tangentCoeff_cast]
    simp only [castTensor,T8.tensor, show i < 8 by omega, show j < 8 by omega,
      show k < 8 by omega, ↓reduceDIte]
    exact_mod_cast all.2.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  have h1 := tensorLeaf_upper x y z
    (tangentA0 b.x) (tangentA1 b.x) (tangentA0 b.y) (tangentA1 b.y)
    (tangentA0 b.z) (tangentA1 b.z) (castTensor A.tensor)
    hx0 hx1 hy0 hy1 hz0 hz1 hcoeff
  linarith [tangentAffine_upper b.x hx all.1 x hx0 hx1,
    tangentAffine_upper b.y hy all.2.1 y hy0 hy1,
    tangentAffine_upper b.z hz all.2.2.1 z hz0 hz1]

end Sphere.Work.M636