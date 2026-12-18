import SphereWork.M732.Pose
import SphereWork.M732.Quadratic
import SphereWork.M732.Powers

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! The same infinitesimal motion is used in every degree. The rates of
    h, k and d are h, k and d themselves. -/

def Pose.dir (p : Pose) : Dir := ⟨p.h,p.k,p.d⟩
structure Trial extends Pose where
  B : ℝ
  C : ℝ
  M : ℝ

namespace Trial

variable (t : Trial)

def flow : Flow := ⟨t.dir,t.B,t.C,t.M⟩
def A := t.B*2-t.C
def G := t.b*t.B+t.m*t.M+t.d^2+t.k^2
def T := t.d*t.B+t.k*t.M
def iv := 1/(t.u*t.u-t.e^2)
def S := -(t.c*(1/t.s))*t.C
def R := -(1/t.r)*(t.a*t.A+t.h^2)
def U := -t.iv*(t.u*(t.G+t.e^2)+t.e*t.T)
def V := t.iv*(t.e*(t.G+t.e^2)+t.u*t.T)
def P := t.b*t.d+t.m*t.k
def Z := 1-t.b*t.b-t.m*t.m-t.d^2-t.k^2

def gramG := t.c*t.c+t.a*t.a*2+t.b*t.b*4+t.m*t.m*2-3+t.h^2+t.d^2*4+t.k^2*2
def gramZ := t.a*t.a-t.c*t.c+t.b*t.b*2+t.m*t.m*4-2+t.h^2*2+t.d^2*2+t.k^2*4
def gramJ := t.a*t.h+t.b*t.k*2+t.m*t.d*2

def first :=
  (t.h-2*t.k)^2+t.gramJ^2+
  t.gramG*((t.c-t.a)*t.C+(t.a+t.b)*2*t.B+t.d^2*2)+
  t.gramZ*(t.m*2*t.M-t.c*t.C+t.h^2+t.k^2*2)+
  t.gramJ*(t.h*t.A+t.k*2*t.B+t.d*2*t.M)

def p0 : Pulse :=
  ⟨1+t.c*t.a,t.s*t.h,t.c*2*t.B+(t.a-t.c)*t.C,t.h*t.S⟩

def p1 : Pulse :=
  ⟨2-t.Z*2,t.P*4,t.G*4,t.T*4⟩

def p2 : Pulse :=
  ⟨2-(t.m*t.m+t.d^2+t.e^2)*2,0,(t.m*t.M+t.d^2+t.e^2+t.e*t.V)*(-4),0⟩

def p3 : Pulse :=
  ⟨1-t.b*t.c+t.m*t.s,t.c*t.d-t.s*t.k,
   -(t.b+t.m*t.c*(1/t.s))*t.C-t.c*t.B+t.s*t.M,t.d*t.C-t.k*t.S⟩

def p4 : Pulse :=
  ⟨1-t.a*t.b-t.h*t.k+t.r*t.u,t.a*t.d+t.m*t.h+t.r*t.e,
   -t.b*t.A-t.a*t.B-2*t.h*t.k+t.r*t.U+t.u*t.R,
   t.d*t.A+t.h*t.M+t.r*t.V+t.e*t.R⟩

def p5 : Pulse :=
  ⟨t.c*t.c*2,0,t.c*4*t.C,0⟩

def p6 : Pulse :=
  ⟨(t.a*t.a+t.h^2)*2,0,(t.a*t.A+t.h^2)*4,0⟩

def p7 : Pulse :=
  ⟨(t.b*t.b+t.k^2+t.e^2)*2,0,(t.b*t.B+t.k^2+t.e^2+t.e*t.V)*4,0⟩

def p8 : Pulse :=
  ⟨1-t.b*t.c-t.m*t.s,t.c*t.d+t.s*t.k,
   -t.b*t.C-t.c*t.B-t.m*t.S-t.s*t.M,t.d*t.C+t.k*t.S⟩

def p9 : Pulse :=
  ⟨1-t.a*t.b-t.h*t.k-t.r*t.u,t.a*t.d+t.m*t.h-t.r*t.e,
   -t.b*t.A-t.a*t.B-2*t.h*t.k-t.r*t.U-t.u*t.R,
   t.d*t.A+t.h*t.M-t.r*t.V-t.e*t.R⟩

def moment (n : ℕ) :=
  t.p0.total n*4 + t.p1.total n*2 + t.p2.total n*2 +
  t.p3.total n*4 + t.p4.total n*4 + t.p5.total n + t.p6.total n +
  t.p7.total n*2 + t.p8.total n*4 + t.p9.total n*4

structure Admissible : Prop where
  h0 : t.p0.Ok
  h1 : t.p1.Ok
  h2 : t.p2.Ok
  h3 : t.p3.Ok
  h4 : t.p4.Ok
  h5 : t.p5.Ok
  h6 : t.p6.Ok
  h7 : t.p7.Ok
  h8 : t.p8.Ok
  h9 : t.p9.Ok

end Trial

def Rates.trial (v : Rates) (p : Pose) : Trial :=
  ⟨p,v.b.raw p.dir/fac,v.c.raw p.dir/fac,v.m.raw p.dir/fac⟩

end Sphere.Proofs.M732Work
