import SphereWork.M730.Chart

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Chart

open Finset
variable {g : Chart}

theorem centroid (g : Chart) :
    ‖∑ i, g.pts i‖^2 = 16 * g.y^2 + 4 * (g.h - 2*g.k)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, pts, xyz, y, p, Real.norm_eq_abs]
  ring

def prodSum (g : Chart) (a b : Fin 3) : ℝ := ∑ i, g.pts i a * g.pts i b

theorem prod_comm (g : Chart) (a b : Fin 3) :
    g.prodSum a b = g.prodSum b a := by
  simp only [prodSum, mul_comm]

theorem prod00 (g : Chart) : g.prodSum 0 0 = 8*g.H := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ, H, p, x]
  ring

theorem prod11 (q : g.Valid) :
    g.prodSum 1 1 = 8/3 + 2*g.W - 4*(g.H-1/3) := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ, H, p, x, W, j]
  linear_combination 2 * q.s2 + 2 * q.u2

theorem prod22 (q : g.Valid) :
    g.prodSum 2 2 = 8/3 - 2*g.W - 4*(g.H-1/3) := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ, H, p, x, W, j]
  linear_combination 2 * q.r2 + 2 * q.u2

theorem prod01 (g : Chart) : g.prodSum 0 1 = 2 * g.J := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ, J]
  ring

theorem prod02 (g : Chart) : g.prodSum 0 2 = 0 := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ]
  ring

theorem prod12 (g : Chart) : g.prodSum 1 2 = 0 := by
  simp [prodSum, pts, xyz, Fin.sum_univ_succ]
  ring

theorem gram_err (q : g.Valid) :
    frameError g.pts = 96*(g.H-1/3)^2 + 8*(g.W^2 + g.J^2) := by
  unfold frameError
  change (∑ a : Fin 3, ∑ b : Fin 3,
    (g.prodSum a b - if a = b then (8 : ℝ)/3 else 0)^2) = _
  simp only [Fin.sum_univ_three]
  rw [prod_comm _ 1 0, prod_comm _ 2 0, prod_comm _ 2 1,
    prod00, prod01, prod02, prod11 q, prod22 q, prod12]
  norm_num
  ring

theorem height (q : g.Valid) :
    hStar g.pts = 1/3 - Real.sqrt ((g.H-1/3)^2 + g.piErr) := by
  rw [hStar, centroid, gram_err q, piErr]
  congr 2
  ring

end Chart

end Sphere.Proofs.M730Work
