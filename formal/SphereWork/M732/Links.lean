import SphereWork.M732.Coordinates

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Explicit bookkeeping of the 28 edges, with repetition retained. -/

namespace Trial

structure Link (t : Trial) (i j : Fin 8) (p : Pulse) (upper : Bool) : Prop where
  arg : 1+⟪t.cloud i,t.cloud j⟫ = if upper then p.v+p.w else p.v-p.w
  val : edgeD t.cloud t.velocity i j = if upper then p.L+(p.w+p.D) else p.L-(p.w+p.D)

variable (t : Trial)

lemma edge02 : t.Link 0 2 t.p0 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge03 : t.Link 0 3 t.p0 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge12 : t.Link 1 2 t.p0 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge13 : t.Link 1 3 t.p0 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge67 : t.Link 6 7 t.p1 true := by
  have hu := t.uv
  unfold G at hu
  have hv := t.ev
  unfold T at hv
  constructor
  · simp [Pose.cloud,chart,inner3,p1,Z,P]
    linarith only [t.u2,t.ue]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p1,G,T,P]
    linarith only [hu,hv,t.ue]

lemma edge45 : t.Link 4 5 t.p1 false := by
  have hu := t.uv
  unfold G at hu
  have hv := t.ev
  unfold T at hv
  constructor
  · simp [Pose.cloud,chart,inner3,p1,Z,P]
    linarith only [t.u2,t.ue]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p1,G,T,P]
    linarith only [hu,hv,t.ue]

lemma edge46 : t.Link 4 6 t.p2 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p2]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p2]
    linarith only [hu]

lemma edge57 : t.Link 5 7 t.p2 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p2]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p2]
    linarith only [hu]

lemma edge04 : t.Link 0 4 t.p3 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge05 : t.Link 0 5 t.p3 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge16 : t.Link 1 6 t.p3 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge17 : t.Link 1 7 t.p3 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge24 : t.Link 2 4 t.p4 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge35 : t.Link 3 5 t.p4 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge26 : t.Link 2 6 t.p4 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge37 : t.Link 3 7 t.p4 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge01 : t.Link 0 1 t.p5 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p5]
    linarith only [t.s2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p5]
    linarith only [t.sS]

lemma edge23 : t.Link 2 3 t.p6 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p6]
    linarith only [t.r2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p6]
    linarith only [t.rR]

lemma edge47 : t.Link 4 7 t.p7 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p7]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p7]
    linarith only [hu]

lemma edge56 : t.Link 5 6 t.p7 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p7]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p7]
    linarith only [hu]

lemma edge14 : t.Link 1 4 t.p8 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge15 : t.Link 1 5 t.p8 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge06 : t.Link 0 6 t.p8 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge07 : t.Link 0 7 t.p8 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge25 : t.Link 2 5 t.p9 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge34 : t.Link 3 4 t.p9 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge27 : t.Link 2 7 t.p9 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge36 : t.Link 3 6 t.p9 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

end Trial

end Sphere.Proofs.M732Work
