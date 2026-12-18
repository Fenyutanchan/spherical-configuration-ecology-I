import SphereWork.M732.Velocity
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! The chart is linear in its eleven entries, so the same chart also
    describes the velocity. -/

def chart (c a b m h k d s r u e : ℝ) : Points 8 :=
  ![xyz c s 0,xyz c (-s) 0,xyz a h r,xyz a h (-r),
    xyz (-b+d) (m-k) (u+e),xyz (-b+d) (m-k) (-(u+e)),
    xyz (-b-d) (-m-k) (u-e),xyz (-b-d) (-m-k) (-(u-e))]

def Pose.cloud (p : Pose) : Points 8 :=
  chart p.c p.a p.b p.m p.h p.k p.d p.s p.r p.u p.e

def Trial.velocity (t : Trial) : Points 8 :=
  chart t.C t.A t.B t.M t.h t.k t.d t.S t.R t.U (t.e+t.V)

lemma inner3 (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,xyz]
  ring

lemma reflect3 (a b c : ℝ) :
    reflection mirrorNormal (xyz a b c) = xyz a b (-c) := by
  rw [reflection,mirrorNormal,inner3]
  ext i
  fin_cases i <;> simp [xyz]
  ring

def swap (i : Fin 8) : Fin 8 := ![0,1,3,2,5,4,7,6] i

lemma chart_reflect (c a b m h k d s r u e : ℝ) (i : Fin 8) :
    reflection mirrorNormal (chart c a b m h k d s r u e i) =
      chart c a b m h k d s r u e (swap i) := by
  fin_cases i <;> simp [swap,chart,reflect3]

namespace Trial

variable (t : Trial)

lemma paired (hc : Configuration t.cloud) (i j : Fin 8)
    (h : reflection mirrorNormal (t.cloud i) = t.cloud j) :
    reflection mirrorNormal (t.velocity i) = t.velocity j := by
  rw [Pose.cloud,chart_reflect] at h
  have he : swap i = j := hc.1 h
  rw [← he,velocity,chart_reflect]

lemma tangent : Tangent t.cloud t.velocity := by
  have hu := t.uv
  have hv := t.ev
  unfold G at hu
  unfold T at hv
  intro i
  fin_cases i <;> simp [Pose.cloud,velocity,chart,inner3] <;>
    linarith only [t.sS,t.rR,t.ue,hu,hv]

end Trial

end Sphere.Proofs.M732Work
