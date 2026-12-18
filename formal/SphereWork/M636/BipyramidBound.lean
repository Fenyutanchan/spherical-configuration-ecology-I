import SphereTasks.Part6B
import SphereWork.M636.CoulombTangent
import SphereWork.M636.TripleCount
import Mathlib.Tactic.FinCases

namespace Sphere.Work.M636
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

theorem riesz_one_eq_coulombDot (t : ℝ) (ht : t < 1) :
    rieszFamily 1 t = coulombDot t := by
  let r := Real.sqrt (2*(1-t))
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r^2 = 2*(1-t) := Real.sq_sqrt (by linarith)
  change Real.exp ((-1/2)*(Real.log (2-2*t))) = r⁻¹
  rw [show (2-2*t : ℝ) = r^2 by linarith, Real.log_pow]
  rw [show (-1/2:ℝ) * ((2:ℕ) * Real.log r) = -Real.log r by ring,
    Real.exp_neg, Real.exp_log hr]

theorem coulombDot_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    coulombDot a ≤ coulombDot b := by
  exact inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))

private theorem xyz_inner (a b c d e f : ℝ) :
    ⟪Sphere.xyz a b c,Sphere.xyz d e f⟫ = a*d + b*e + c*f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [Sphere.xyz, mul_comm]

noncomputable def theta : ℝ := 2*Real.pi/5

theorem cos_theta_exact : Real.cos theta = (Real.sqrt 5-1)/4 := by
  unfold theta
  rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem cos_two_theta_exact : Real.cos (2*theta) = -(Real.sqrt 5+1)/4 := by
  unfold theta
  rw [show (2*(2*Real.pi/5)) = Real.pi - Real.pi/5 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

theorem cos_three_theta : Real.cos (3*theta) = Real.cos (2*theta) := by
  rw [show 3*theta = -(2*theta) + 2*Real.pi by unfold theta; ring,
    Real.cos_add_two_pi, Real.cos_neg]

theorem cos_four_theta : Real.cos (4*theta) = Real.cos theta := by
  rw [show 4*theta = -theta + 2*Real.pi by unfold theta; ring,
    Real.cos_add_two_pi, Real.cos_neg]

noncomputable def bpDotTable (i j : Fin 7) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then -1 else
  if i.val < 2 then 0 else Real.cos ((j.val-i.val : ℕ)*theta)

theorem dot_bipyramid_table (i j : Fin 7) (hij : i < j) :
    ⟪bipyramid i, bipyramid j⟫ = bpDotTable i j := by
  fin_cases i <;> fin_cases j <;> (norm_num [Fin.lt_def] at hij) <;>
    norm_num [bipyramid, polar, xyz_inner, bpDotTable, theta]
  all_goals rw [← Real.cos_sub]
  all_goals first | (congr 1; ring; done) | (nth_rw 1 [← Real.cos_neg]; congr 1; ring)


private theorem coulombDot_le_of_sq (x B : ℝ) (hx : x < 1) (hB : 0 ≤ B)
    (hs : 1 ≤ B^2*(2*(1-x))) : coulombDot x ≤ B := by
  let r := Real.sqrt (2*(1-x))
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r^2 = 2*(1-x) := Real.sq_sqrt (by linarith)
  have hsq : 1 ≤ (B*r)^2 := by
    rw [mul_pow, hr2]
    exact hs
  have hrhs : 1 ≤ B*r := by
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh) (show 0 < 1+B*r by positivity)
    nlinarith
  change r⁻¹ ≤ B
  rw [← one_div]
  exact (div_le_iff₀ hr).2 hrhs

private theorem sqrt5_bounds : (2236067/1000000 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < (2236068/1000000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

private theorem coulomb_adjacent_upper :
    coulombDot (Real.cos theta) ≤ (212663/250000 : ℝ) := by
  rw [cos_theta_exact]
  apply coulombDot_le_of_sq
  · linarith [sqrt5_bounds.2]
  · norm_num
  · linarith [sqrt5_bounds.2]

private theorem coulomb_diagonal_upper :
    coulombDot (Real.cos (2*theta)) ≤ (131433/250000 : ℝ) := by
  rw [cos_two_theta_exact]
  apply coulombDot_le_of_sq
  · linarith [sqrt5_bounds.1]
  · norm_num
  · linarith [sqrt5_bounds.1]

private noncomputable def bpUpper (i j : Fin 7) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then 1/2 else
  if i.val < 2 then 707107/1000000 else
  if j.val-i.val = 1 ∨ j.val-i.val = 4 then 212663/250000 else 131433/250000

private theorem bpDotTable_lt_one (i j : Fin 7) (h : i < j) : bpDotTable i j < 1 := by
  rw [Fin.lt_def] at h
  unfold bpDotTable
  split
  · norm_num
  split
  · norm_num
  rename_i hi hij
  have h₁ : 1 ≤ j.val-i.val := by omega
  have h₂ : j.val-i.val ≤ 4 := by omega
  generalize j.val-i.val = k at h₁ h₂ ⊢
  interval_cases k <;>
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, cos_four_theta,
      cos_three_theta, cos_theta_exact, cos_two_theta_exact] <;>
    linarith [sqrt5_bounds.1, sqrt5_bounds.2]

private theorem bp_pair_bound (i j : Fin 7) (h : i < j) :
    rieszFamily 1 ⟪bipyramid i,bipyramid j⟫ ≤ bpUpper i j := by
  rw [dot_bipyramid_table i j h, riesz_one_eq_coulombDot _ (bpDotTable_lt_one i j h)]
  rw [Fin.lt_def] at h
  unfold bpDotTable bpUpper
  split
  · apply coulombDot_le_of_sq <;> norm_num
  split
  · apply coulombDot_le_of_sq <;> norm_num
  rename_i hi hij
  have h₁ : 1 ≤ j.val-i.val := by omega
  have h₂ : j.val-i.val ≤ 4 := by omega
  generalize j.val-i.val = k at h₁ h₂ ⊢
  interval_cases k <;> norm_num [cos_three_theta, cos_four_theta]
  · exact coulomb_adjacent_upper
  · exact coulomb_diagonal_upper
  · exact coulomb_diagonal_upper
  · exact coulomb_adjacent_upper

/-- Certified comparison value, with exact rational upper bounds on the
four orbit classes of bipyramid edges. -/
theorem bipyramid_energy_upper :
    Sphere.Energy (Sphere.dot (rieszFamily 1)) bipyramid < (14453/1000 : ℝ) := by
  have ht : Sphere.Energy (Sphere.dot (rieszFamily 1)) bipyramid ≤ edgeSum bpUpper := by
    unfold Sphere.Energy edgeSum Sphere.dot
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j hj => bp_pair_bound i j (Finset.mem_filter.mp hj).2))
  apply ht.trans_lt
  classical
  norm_num [edgeSum, bpUpper, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]


end Sphere.Work.M636