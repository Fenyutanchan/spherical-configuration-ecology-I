import SphereWork.M730.Chart
import SphereWork.M730.Expand

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- The corner of a rotated unit square. -/
def q : ℝ := Real.sqrt 2 / 2

theorem qsq : q^2 = 1/2 := by
  unfold q
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem qrange : q ∈ Icc (0.70710678 : ℝ) 0.70710679 := by
  have h : 0 ≤ q := by unfold q; positivity
  constructor
  · by_contra! hu
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hu) (by linarith : 0 < q + 0.70710678)
    linarith [qsq]
  · by_contra! hl
    have := mul_pos (sub_pos.mpr hl) (by linarith : 0 < q + 0.70710679)
    linarith [qsq]

def baseA (v : ℝ) := 1+v
def baseB (v : ℝ) := (1+q)*(1-v)
def baseC (v : ℝ) := 2*v
def baseD (v : ℝ) := (1-q)*(1-v)

structure Band (v : ℝ) : Prop where
  lo : 0.265 ≤ v
  hi : v ≤ 1/3

namespace Band
variable {v : ℝ} (hv : Band v)
include hv

theorem pos : 0 < v := by linarith [hv.lo]
theorem a : 0 < baseA v := by unfold baseA; linarith [hv.lo]
theorem b : 0 < baseB v :=
  mul_pos (by linarith [qrange.1]) (by linarith [hv.hi])
theorem c : 0 < baseC v := mul_pos (by norm_num) hv.pos
theorem d : 0 < baseD v :=
  mul_pos (by linarith [qrange.2]) (by linarith [hv.hi])

end Band

def prism (w s : ℝ) : Points 8 :=
  ![xyz s 0 w, xyz 0 s w, xyz (-s) 0 w, xyz 0 (-s) w,
    xyz (s*q) (s*q) (-w), xyz (-(s*q)) (s*q) (-w),
    xyz (-(s*q)) (-(s*q)) (-w), xyz (s*q) (-(s*q)) (-w)]

theorem antiprism_eq {v : ℝ} (hv : Band v) :
    antiprism v = prism (Real.sqrt v) (Real.sqrt (1-v)) := by
  have h := Real.sq_sqrt hv.pos.le
  have ht : 3*(Real.pi/2) = Real.pi + Real.pi/2 := by ring
  have ht' : 2*(Real.pi/2) = Real.pi := by ring
  funext i
  fin_cases i <;>
    norm_num [antiprism, polar, prism, q, h, ht, ht', Real.cos_add, Real.sin_add,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem anti_grouped {v : ℝ} (hv : Band v) (f : ℝ → ℝ) :
    Energy (dot (fun x => f (1+x))) (antiprism v) =
      8*f (baseA v) + 8*f (baseB v) + 4*f (baseC v) + 8*f (baseD v) := by
  rw [antiprism_eq hv]
  have hs := Real.sq_sqrt (by linarith [hv.hi] : 0 ≤ 1-v)
  have hw := Real.sq_sqrt hv.pos.le
  generalize Real.sqrt (1-v) = s at hs ⊢
  generalize Real.sqrt v = w at hw ⊢
  have h01 : 1 + ⟪prism w s 0,prism w s 1⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h02 : 1 + ⟪prism w s 0,prism w s 2⟫ = baseC v := by
    simp [prism, Chart.inner_xyz, baseC]
    ring_nf
    simp only [hs, hw]
    ring
  have h03 : 1 + ⟪prism w s 0,prism w s 3⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h04 : 1 + ⟪prism w s 0,prism w s 4⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h05 : 1 + ⟪prism w s 0,prism w s 5⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h06 : 1 + ⟪prism w s 0,prism w s 6⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h07 : 1 + ⟪prism w s 0,prism w s 7⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h12 : 1 + ⟪prism w s 1,prism w s 2⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h13 : 1 + ⟪prism w s 1,prism w s 3⟫ = baseC v := by
    simp [prism, Chart.inner_xyz, baseC]
    ring_nf
    simp only [hs, hw]
    ring
  have h14 : 1 + ⟪prism w s 1,prism w s 4⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h15 : 1 + ⟪prism w s 1,prism w s 5⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h16 : 1 + ⟪prism w s 1,prism w s 6⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h17 : 1 + ⟪prism w s 1,prism w s 7⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h23 : 1 + ⟪prism w s 2,prism w s 3⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h24 : 1 + ⟪prism w s 2,prism w s 4⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h25 : 1 + ⟪prism w s 2,prism w s 5⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h26 : 1 + ⟪prism w s 2,prism w s 6⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h27 : 1 + ⟪prism w s 2,prism w s 7⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h34 : 1 + ⟪prism w s 3,prism w s 4⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h35 : 1 + ⟪prism w s 3,prism w s 5⟫ = baseD v := by
    simp [prism, Chart.inner_xyz, baseD]
    ring_nf
    simp only [hs, hw]
    ring
  have h36 : 1 + ⟪prism w s 3,prism w s 6⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h37 : 1 + ⟪prism w s 3,prism w s 7⟫ = baseB v := by
    simp [prism, Chart.inner_xyz, baseB]
    ring_nf
    simp only [hs, hw]
    ring
  have h45 : 1 + ⟪prism w s 4,prism w s 5⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h46 : 1 + ⟪prism w s 4,prism w s 6⟫ = baseC v := by
    simp [prism, Chart.inner_xyz, baseC]
    ring_nf
    simp only [hs, hw, qsq]
    ring
  have h47 : 1 + ⟪prism w s 4,prism w s 7⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h56 : 1 + ⟪prism w s 5,prism w s 6⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]
  have h57 : 1 + ⟪prism w s 5,prism w s 7⟫ = baseC v := by
    simp [prism, Chart.inner_xyz, baseC]
    ring_nf
    simp only [hs, hw, qsq]
    ring
  have h67 : 1 + ⟪prism w s 6,prism w s 7⟫ = baseA v := by
    simp [prism, Chart.inner_xyz, baseA]
    ring_nf
    simp only [hw]

  rw [expand8, h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67]
  ring

end Sphere.Proofs.M730Work
