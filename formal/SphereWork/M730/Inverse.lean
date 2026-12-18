import SphereWork.M730.Gains
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
An inverse estimate for the error above a tangent to a power. It works
uniformly up to arbitrarily large degrees. The derivative test reduces to
pairing opposite terms of a geometric progression.
-/

open Finset

private theorem geo_bound {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (hr : 1 ≤ r) :
    4*r*((r:ℝ)+1)*x^r ≤ (r+5+4*(r:ℝ)*x^(r+1)) * ∑ i ∈ range r, x^i := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let n := (r : ℝ)+1
  have hp (i : ℕ) (hi : i ∈ range r) :
      4*r*n*x^r ≤ n^2*x^i + 4*(r:ℝ)^2*x^(r+1)*x^(r-1-i) := by
    have he : x^i * x^(r-i) = x^r := by
      rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]
    have hf : x^i * (x^(r-i))^2 = x^(r+1)*x^(r-1-i) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have := mem_range.mp hi
      omega
    have h : 0 ≤ x^i * (n-2*r*x^(r-i))^2 := by positivity
    linear_combination h + 4*(r:ℝ)^2 * hf - 4*r*n * he
  have h := sum_le_sum hp
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_range_reflect (fun i => x^i) r] at h
  have hn : n^2 ≤ r*((r:ℝ)+5) := by
    unfold n
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  apply le_of_mul_le_mul_left _ hr'
  have hs : 0 ≤ ∑ i ∈ range r, x^i := sum_nonneg fun i _ => pow_nonneg hx _
  unfold n at hn h
  linear_combination h + (∑ i ∈ range r, x^i) * hn

private def aux (r : ℕ) (x : ℝ) :=
  let d := ((r:ℝ)+1)*(x-1)
  let w := x^(r+1)-1-d
  2*r*w^2 + 5*((r:ℝ)+1)*w - 2*r*d^2

private def slope (r : ℕ) (x : ℝ) :=
  ((r:ℝ)+1) * ((r+5+4*(r:ℝ)*x^(r+1)) * (∑ i ∈ range r, x^i) -
    4*r*((r:ℝ)+1)*x^r)

private theorem deriv_aux (r : ℕ) (x : ℝ) :
    HasDerivAt (aux r) ((x-1)*slope r x) x := by
  have hd := ((hasDerivAt_id' x).sub_const 1).const_mul ((r:ℝ)+1)
  have hw := (((hasDerivAt_id' x).pow (r+1)).sub_const 1).sub hd
  have hh := ((((hw.pow 2).const_mul (2*(r:ℝ))).add
    (hw.const_mul (5*((r:ℝ)+1)))).sub ((hd.pow 2).const_mul (2*(r:ℝ))))
  convert hh using 1
  · funext u
    simp [aux]
  simp only [slope, Nat.cast_succ, Pi.sub_apply, Nat.succ_sub_one, Pi.pow_apply,
    show 2-1=1 from rfl, pow_one, mul_one]
  linear_combination (((r:ℝ)+1)*(r+5+4*(r:ℝ)*x^(r+1))) * geom_sum_mul x r

private theorem aux_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (hr : 1 ≤ r) :
    0 ≤ aux r x := by
  have h1 : aux r 1 = 0 := by simp [aux]
  have hf : Differentiable ℝ (aux r) := fun t => (deriv_aux r t).differentiableAt
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ slope r t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (geo_bound ht r hr))
  rw [← h1]
  rcases le_total x 1 with h|h
  · have hm : AntitoneOn (aux r) (Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn
        hf.differentiableOn
      intro t ht
      have ht' := interior_subset ht
      rw [(deriv_aux r t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht'.2) (hs t ht'.1)
    exact hm ⟨hx,h⟩ ⟨zero_le_one,le_rfl⟩ h
  · have hm : MonotoneOn (aux r) (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuous.continuousOn
        hf.differentiableOn
      intro t ht
      have ht' : 1 ≤ t := interior_subset ht
      rw [(deriv_aux r t).deriv]
      exact mul_nonneg (sub_nonneg.mpr ht') (hs t (zero_le_one.trans ht'))
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

def excess (n : ℕ) (b x : ℝ) := gain n b x - (x-b)

theorem excess_nonneg {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ excess n b x :=
  sub_nonneg.mpr (gain_tangent hb hx hn)

theorem square_le_excess {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    {n : ℕ} (hn : 2 ≤ n) :
    (x - b)^2 ≤ excess n b x ^ 2 + 5*b/(2*((n:ℝ)-1))*excess n b x := by
  cases n with
  | zero => omega
  | succ r =>
    have hr : 1 ≤ r := by omega
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    let d := ((r:ℝ)+1)*(x/b-1)
    let w := (x/b)^(r+1)-1-d
    have h : 0 ≤ 2*r*w^2+5*((r:ℝ)+1)*w-2*r*d^2 :=
      aux_nonneg (div_nonneg hx hb.le) r hr
    have hw : excess (r+1) b x = b/((r:ℝ)+1)*w := by
      unfold excess gain w d
      rw [Nat.succ_sub_one, Nat.cast_succ, div_pow, pow_succ b]
      field_simp
    have hd : x-b = b/((r:ℝ)+1)*d := by
      unfold d
      field_simp
    rw [hw, hd, Nat.cast_succ, add_sub_cancel_right]
    field_simp
    linear_combination h

end Sphere.Proofs.M730Work
