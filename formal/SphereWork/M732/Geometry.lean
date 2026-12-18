import SphereWork.M732.Matrices
import SphereWork.M732.Boxes

namespace Sphere.Proofs.M732Work

/-! Geometric enclosures for the paired edge variations.
    The ordering and the common tangent direction follow §10.4.4
    and cert/mirror/stationary/variation.hpp (Phat-137, CC BY-NC 4.0).
    Here the three free rates are quadratic forms on all of ℝ³. -/

structure Geo where
  c : Aff
  a : Aff
  b : Aff
  m : Aff
  h : Aff
  k : Aff
  d : Aff
  s : Aff
  r : Aff
  u : Aff
  e : Aff

namespace Geo

def enclose (p : Box) : Geo :=
  let c : Aff := ⟨p.c.mid,p.c.rad,0,0,0,0⟩
  let a : Aff := ⟨p.a.mid,0,p.a.rad,0,0,0⟩
  let b : Aff := ⟨p.b.mid,0,0,p.b.rad,0,0⟩
  let m : Aff := ⟨p.m.mid,0,0,0,p.m.rad,0⟩
  let e := p.delta
  ⟨c,a,b,m,.sym p.h,.sym p.k,.sym p.d,
   ((1 : Aff)-c*c).root,
   ((1 : Aff)-a*a-Aff.sqSym p.h).root,
   ((1 : Aff)-b*b-m*m-Aff.sqSym p.d-Aff.sqSym p.k-Aff.sqSym e).root,.sym e⟩

open Form

def h2 (g : Geo) := Aff.sqSym g.h.r
def k2 (g : Geo) := Aff.sqSym g.k.r
def d2 (g : Geo) := Aff.sqSym g.d.r
def e2 (g : Geo) := Aff.sqSym g.e.r
def is (g : Geo) := g.s.inv 60000000000000
def ir (g : Geo) := g.r.inv 60000000000000
def iu (g : Geo) := g.u.inv 60000000000000
def iv (g : Geo) := (g.u*g.u-g.e2).inv 36000000000000

def ra := rb.times 2 - rc
def rs (g : Geo) := -(g.c*g.is) * rc
def rr (g : Geo) := -g.ir * (g.a * ra + hh)
def ef (g : Geo) := Form.square 0 (g.m*g.iu) (g.b*g.iu)
def sumG (g : Geo) := g.b * rb + g.m * rm + dd + kk
def sumT (g : Geo) := g.d * rb + g.k * rm
def ru (g : Geo) := -g.iv * (g.u * (g.sumG + g.ef) + g.e * g.sumT)
def re (g : Geo) := g.iv * (g.e * (g.sumG + g.ef) + g.u * g.sumT)
def pair (g : Geo) := g.b*g.d+g.m*g.k
def t0 (g : Geo) := (1 : Aff)-g.b*g.b-g.m*g.m-g.d2-g.k2

def gramG (g : Geo) :=
  g.c*g.c+(g.a*g.a).times 2+(g.b*g.b).times 4+(g.m*g.m).times 2-3+
  g.h2+g.d2.times 4+g.k2.times 2

def gramZ (g : Geo) :=
  g.a*g.a-g.c*g.c+(g.b*g.b).times 2+(g.m*g.m).times 4-2+
  g.h2.times 2+g.d2.times 2+g.k2.times 4

def gramJ (g : Geo) := g.a*g.h+(g.b*g.k).times 2+(g.m*g.d).times 2

def first (g : Geo) : Form :=
  Form.square 1 (-2) 0 + Form.square g.a (g.b.times 2) (g.m.times 2) +
  g.gramG * ((g.c-g.a) * rc + (g.a+g.b).times 2 * rb + dd.times 2) +
  g.gramZ * (g.m.times 2 * rm - g.c * rc + hh + kk.times 2) +
  g.gramJ * (g.h * ra + g.k.times 2 * rb + g.d.times 2 * rm)

end Geo

/-- The pair of shifted arguments is v ± w. Their derivatives are
    L ± (w + D). The linear form W evaluates to the actual value of w. -/
structure Jet where
  v : Aff
  w : Aff
  W : Lin
  L : Form
  D : Form

namespace Geo
open Form

def j0 (g : Geo) : Jet :=
  ⟨1+g.c*g.a, g.s*g.h, ⟨g.s,0,0⟩,
   g.c.times 2 * rb + (g.a-g.c) * rc, g.h * g.rs⟩

def j1 (g : Geo) : Jet :=
  ⟨2-g.t0.times 2, g.pair.times 4, ⟨0,g.m.times 4,g.b.times 4⟩,
   g.sumG.times 4, g.sumT.times 4⟩

def j2 (g : Geo) : Jet :=
  ⟨2-(g.m*g.m+g.d2+g.e2).times 2, 0, ⟨0,0,0⟩,
   (g.m * rm + dd + g.ef + g.e * g.re).times (-4), zero⟩

def j3 (g : Geo) : Jet :=
  ⟨1-g.b*g.c+g.m*g.s, g.c*g.d-g.s*g.k, ⟨0,-g.s,g.c⟩,
   -(g.b+g.m*g.c*g.is) * rc - g.c * rb + g.s * rm, g.d * rc - g.k * g.rs⟩

def j4 (g : Geo) : Jet :=
  ⟨1-g.a*g.b-g.h*g.k+g.r*g.u, g.a*g.d+g.m*g.h+g.r*g.e,
   ⟨g.m,g.r*g.m*g.iu,g.a+g.r*g.b*g.iu⟩,
   -g.b * ra - g.a * rb - hk + g.r * g.ru + g.u * g.rr,
   g.d * ra + g.h * rm + g.r * g.re + g.e * g.rr⟩

def j5 (g : Geo) : Jet :=
  ⟨(g.c*g.c).times 2, 0, ⟨0,0,0⟩, g.c.times 4 * rc, zero⟩

def j6 (g : Geo) : Jet :=
  ⟨(g.a*g.a+g.h2).times 2, 0, ⟨0,0,0⟩, (g.a * ra + hh).times 4, zero⟩

def j7 (g : Geo) : Jet :=
  ⟨(g.b*g.b+g.k2+g.e2).times 2, 0, ⟨0,0,0⟩,
   (g.b * rb + kk + g.ef + g.e * g.re).times 4, zero⟩

def j8 (g : Geo) : Jet :=
  ⟨1-g.b*g.c-g.m*g.s, g.c*g.d+g.s*g.k, ⟨0,g.s,g.c⟩,
   -g.b * rc - g.c * rb - g.m * g.rs - g.s * rm, g.d * rc + g.k * g.rs⟩

def j9 (g : Geo) : Jet :=
  ⟨1-g.a*g.b-g.h*g.k-g.r*g.u, g.a*g.d+g.m*g.h-g.r*g.e,
   ⟨g.m,-(g.r*g.m*g.iu),g.a-g.r*g.b*g.iu⟩,
   -g.b * ra - g.a * rb - hk - g.r * g.ru - g.u * g.rr,
   g.d * ra + g.h * rm - g.r * g.re - g.e * g.rr⟩

def combine (g : Geo) (f : Jet → Form) : Form :=
  (f g.j0).times 4 + (f g.j1).times 2 + (f g.j2).times 2 +
  (f g.j3).times 4 + (f g.j4).times 4 + f g.j5 + f g.j6 +
  (f g.j7).times 2 + (f g.j8).times 4 + (f g.j9).times 4

end Geo

end Sphere.Proofs.M732Work
