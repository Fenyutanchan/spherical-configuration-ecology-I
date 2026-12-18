import SphereWork.M529.M3.CenterTable
import SphereWork.M529.M3.CenterCoeff

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity

lemma deriveSoftExp {s : ℝ} (hs : 0 < s) (t : ℝ) :
    deriv (softExp s) t = Real.exp (s * t) := by
  have h := ((((hasDerivAt_id' t).const_mul s).exp).sub_const 1).div_const s
  unfold softExp
  simpa only [mul_one, mul_div_cancel_right₀ _ hs.ne'] using h.deriv

abbrev northRowC (X v : Points 7) : ℝ := northRow X v
abbrev poleRowC (X v : Points 7) : ℝ := poleRow X v
abbrev upperRowC (X v : Points 7) : ℝ := upperRow X v
abbrev lowerRowC (X v : Points 7) : ℝ := lowerRow X v
abbrev crossRowC (X v : Points 7) : ℝ := crossRow X v
abbrev farRowC (X v : Points 7) : ℝ := farRow X v

lemma firstVar_center_expand {X : Points 7} {M b r R : ℝ}
    (T : CenterTable X M b r R) {s : ℝ} (hs : 0 < s) (v : Points 7) :
    firstVar (softExp s) X v =
      Real.exp (s * M) * (northRowC X v + crossRowC X v) +
      Real.exp (s * (-1 / 2) + s * M ^ 2 * (3 / 2)) * upperRowC X v +
      Real.exp (-(s * b)) * poleRowC X v +
      Real.exp (-(s * M * b) - s * r * R) * farRowC X v +
      Real.exp (s * (-1 / 2) + s * b ^ 2 * (3 / 2)) * lowerRowC X v := by
  simp only [northRowC, crossRowC, upperRowC, poleRowC, farRowC, lowerRowC]
  norm_num [firstVar, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ, deriveSoftExp hs]
  simp only [T.h01, T.h02, T.h03, T.h04, T.h05, T.h06, T.h12, T.h13, T.h14, T.h15,
    T.h16, T.h23, T.h24, T.h25, T.h26, T.h34, T.h35, T.h36, T.h45, T.h46, T.h56]
  simp only [northRow, crossRow, upperRow, poleRow, farRow, lowerRow]
  ring


def upC (s M b x r R : ℝ) : ℝ :=
  Real.exp (s * M) * (1 - (2 * b + M * x)) +
    3 * M * Real.exp (s * (-1 / 2) + s * M ^ 2 * (3 / 2)) +
    (M * x - b) * Real.exp (-(s * M * b) - s * r * R)

def downC (s M b y r R : ℝ) : ℝ :=
  Real.exp (-(s * b)) +
    Real.exp (s * M) * (2 * M + b * y) +
    (M - b * y) * Real.exp (-(s * M * b) - s * r * R) -
    3 * b * Real.exp (s * (-1 / 2) + s * b ^ 2 * (3 / 2))

lemma firstVar_center_ring {X : Points 7} {M b r R : ℝ}
    (T : CenterTable X M b r R) (Hr : Rings X M b (R / r) (r / R))
    {s : ℝ} (hs : 0 < s) {v : Points 7} (hv : Tangent X v) :
    firstVar (softExp s) X v =
      upC s M b (R / r) r R * northRow X v + downC s M b (r / R) r R * poleRow X v := by
  have h0 := firstVar_center_expand T hs v
  simp only [northRowC, crossRowC, upperRowC, poleRowC, farRowC, lowerRowC] at h0
  rw [h0, Hr.upperD hv, Hr.lowerD hv, Hr.farD hv, Hr.crossD hv]
  simp only [upC, downC, northRow, poleRow]
  ring

end Sphere.Proofs.M529Work.M3
