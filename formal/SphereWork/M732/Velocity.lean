import SphereWork.M732.Trial

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Trial

variable (t : Trial)

lemma sS : t.s*t.S = -(t.c*t.C) := by
  unfold S
  field_simp [t.ps.ne']

lemma rR : t.r*t.R = -(t.a*t.A+t.h^2) := by
  unfold R
  field_simp [t.pr.ne']

lemma detpos : 0 < t.u*t.u-t.e^2 := by rw [← sq];exact t.pdet

lemma uv : t.u*t.U+t.e*t.V = -(t.G+t.e^2) := by
  unfold U V iv
  field_simp [t.detpos.ne', t.pdet.ne']
  ring

lemma ev : t.e*t.U+t.u*t.V = t.T := by
  unfold U V iv
  field_simp [t.detpos.ne', t.pdet.ne']
  ring

lemma eV : (t.u*t.u-t.e^2)*t.V = t.e*(t.G+t.e^2)+t.u*t.T := by
  unfold V iv
  field_simp [t.detpos.ne', t.pdet.ne']

lemma z_eq : t.Z = t.u^2+t.e^2 := by
  unfold Z
  linarith only [t.u2]

lemma p_eq : t.P = t.u*t.e := t.ue.symm

lemma p3_L : t.p3.L = -t.b*t.C-t.c*t.B+t.m*t.S+t.s*t.M := by
  simp only [p3,S]
  ring

lemma moment_zero : t.moment 0 = 4*(t.h-2*t.k)^2 := by
  simp only [moment,Pulse.total_zero,p3_L,p0,p1,p2,p4,p5,p6,p7,p8,p9,G,A]
  ring

lemma m0 : t.p0.total 1 =
    (1+t.c*t.a)*(t.c*2*t.B+(t.a-t.c)*t.C)-t.h^2*(t.c*t.C)+(1-t.c^2)*t.h^2 := by
  simp only [Pulse.total_one,p0]
  linear_combination t.h^2*t.sS + t.h^2*t.s2

lemma m38 : t.p3.total 1 + t.p8.total 1 =
    -2*(1-t.b*t.c)*(t.b*t.C+t.c*t.B)-2*(t.m^2+t.k^2)*(t.c*t.C)+
    2*(1-t.c^2)*(t.m*t.M+t.k^2)+2*t.c*t.d^2*t.C+2*t.c^2*t.d^2 := by
  rw [Pulse.total_one,Pulse.total_one,p3_L]
  simp only [p3,p8]
  linear_combination 2*(t.m^2+t.k^2)*t.sS + 2*(t.m*t.M+t.k^2)*t.s2

lemma m49 : t.p4.total 1 + t.p9.total 1 =
    2*(1-t.a*t.b-t.h*t.k)*(-t.b*t.A-t.a*t.B-2*t.h*t.k)+
    2*(t.a*t.d+t.m*t.h)*(t.d*t.A+t.h*t.M+(t.a*t.d+t.m*t.h))-
    2*(1-t.a^2-t.h^2)*t.G-2*(t.a*t.A+t.h^2)*t.Z := by
  simp only [Pulse.total_one,p4,p9]
  linear_combination 2*t.r^2*t.uv + 2*(t.u^2+t.e^2)*t.rR - 2*t.G*t.r2 +
    2*(t.a*t.A+t.h^2)*t.z_eq

lemma m127 : t.p1.total 1 + t.p2.total 1 + t.p7.total 1 =
    4*(2-t.Z*2)*t.G+8*t.P*(t.P+t.T)-
    8*(1-t.m^2-t.d^2)*(t.m*t.M+t.d^2)+8*(t.b^2+t.k^2)*(t.b*t.B+t.k^2) := by
  simp only [Pulse.total_one,p1,p2,p7]
  have g : t.G = t.m*t.M+t.d^2+(t.b*t.B+t.k^2) := by unfold G; ring
  have p := t.p_eq
  rw [p]
  linear_combination -8*t.e*t.eV + 8*(t.e^2+t.e*t.V)*t.u2 - 8*t.e^2*g

end Trial

namespace Trial

set_option maxHeartbeats 3000000 in
lemma moment_one (t : Trial) : t.moment 1 = 4*t.first := by
  have hm : t.moment 1 = t.p0.total 1*4 +
      (t.p1.total 1+t.p2.total 1+t.p7.total 1)*2+
      (t.p3.total 1+t.p8.total 1)*4+(t.p4.total 1+t.p9.total 1)*4+
      t.p5.total 1+t.p6.total 1 := by unfold moment;ring
  rw [hm,t.m0,t.m127,t.m38,t.m49,Pulse.total_one,Pulse.total_one]
  simp only [p5,p6,first,gramG,gramZ,gramJ,G,P,T,Z,A]
  ring

end Trial

end Sphere.Proofs.M732Work
