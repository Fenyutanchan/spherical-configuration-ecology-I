import SphereWork.M730.Features

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


private theorem young (x y : ℝ) {e : ℝ} (h : |e| ≤ 0.000005) :
    (x+e*y)^2 ≤ 1.00001*x^2 + 0.00001*y^2 := by
  have h₁ : 2*e*(x*y) ≤ 0.000005*(x^2+y^2) := by
    have ht : 2*|x*y| ≤ x^2+y^2 := by
      rw [abs_mul]
      linarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    have hp := mul_le_mul_of_nonneg_right h (abs_nonneg (x*y))
    rw [← abs_mul] at hp
    linarith only [ht,(abs_le.mp hp).2]
  have h₂ := mul_le_mul_of_nonneg_right (sq_bound h) (sq_nonneg y)
  linarith only [h₁,h₂,sq_nonneg x,sq_nonneg y]

variable {k : Key} {g : Chart}

theorem bound_bLo (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    (bLo k).val (point g k) ≤ g.db^2 := by
  have h : |0.70711-q| ≤ 0.000005 := by
    rw [abs_le]
    constructor <;> linarith [qrange.1,qrange.2]
  let y := (be k).val (point g k).even
  have ht := young g.db y h
  simp only [bLo, Form.vup, Form.vsub, Form.vmult, Lin.vesq, value_bp hg hf hr]
  norm_num [dec]
  dsimp only [y] at ht
  linarith only [ht,sq_nonneg g.db,sq_nonneg ((be k).val (point g k).even)]

private theorem spread {x y s a : ℝ} (h : 0.35356 ≤ s^2*a)
    (hy : (s*x)^2 ≤ y) : q/2*x^2 ≤ a*y := by
  have ha : 0 ≤ a := by
    by_contra! ha
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) ha.le
    linarith
  calc
    _ ≤ s^2*a*x^2 := mul_le_mul_of_nonneg_right (by linarith [qhi]) (sq_nonneg x)
    _ = a*(s*x)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy ha

theorem bound_qUp (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) :
    g.Q ≤ (qUp k).val (point g k) := by
  have h : |1.41421-2*q| ≤ 0.000005 := by
    rw [abs_le]
    constructor <;> linarith [qrange.1,qrange.2]
  have hp := young ((qp k).val (point g k).even) (g.diff*g.ζ) h
  rw [show (qp k).val (point g k).even + (1.41421-2*q)*(g.diff*g.ζ) =
      g.S*(g.ρ+2*q*g.ζ) by rw [value_qp hg hf hr]; ring] at hp
  have h₁ := spread hr.qr hp
  have h₂ := spread hr.qf (le_of_eq (congrArg (fun x : ℝ => x^2) hg.sm_eq))
  have h₃ := mul_le_mul_of_nonneg_right (show q/4 ≤ 0.17678 by linarith [qhi])
    (show 0 ≤ g.h^2 + 2*g.k^2 + 2*g.l^2 by positivity)
  simp only [qUp,Form.vup,Form.vadd,Form.vmult,H,K,L,Lin.vosq,Lin.vesq,
    on_hh,on_kk,on_ll,value_dz hr,value_sm hf hr]
  unfold Chart.Q
  rw [show g.S-2*q*g.M = -g.diff by unfold Chart.diff; ring,neg_sq]
  norm_num [dec] at h₁ h₂ ⊢
  linear_combination h₁ + h₂ + h₃

end MatrixBound

end Sphere.Proofs.M730Work
