import SphereWork.M732.Geometry

namespace Sphere.Proofs.M732Work

/-! The verifier for one leaf. The finite part ends at degree 31.
    At degree 32 a monotone lower bound for the ratio of odd and even
    moments takes over. The second opposite pair can borrow half of
    the first pair's contribution when their shifted means are ordered. -/

def peak : Int := 128000000000000
def debt : Int := 400000000000

namespace Jet

def low (p : Jet) := max 0 p.v.lo
def high (p : Jet) := min peak (p.v.hi + p.w.mag)
def width (p : Jet) := min (peak-p.low) p.w.mag

def second (p : Jet) : Form :=
  (p.v*p.v+Aff.sqSym p.width) * p.L +
  Aff.sym (prodHi (2*p.v.hi) p.width) * p.D + p.v.times 2 * p.W.square

def aLow (x : Int) (n : Nat) := x^n*scale / peak^n
def aHigh (x : Int) (n : Nat) := - ((-(x^n*scale)) / peak^n)
def rLow (x : Int) (n : Nat) := (n : Int)*x^(n-1)*scale^2 / peak^n
def rHigh (x : Int) (n m : Nat) := - ((-((m : Int)*x^(n-1)*scale^2)) / peak^n)

def band (n m : Nat) (p : Jet) : Form :=
  let u := aHigh p.high n
  let z := Aff.seg (aLow p.low m) u
  let b := min ((u+1)/2) (prodHi (rHigh p.high n m) p.width)
  let r := min (rLow p.low n) (rLow p.low m)
  z * p.L + Aff.sym b * p.D + Aff.const r * p.W.minor 90000000000000 9

def slope (p : Jet) : Int :=
  let y := max 1 p.width
  let a := (peak+y)^32
  let b := (peak-y)^32
  (a-b)*scale^2 / ((a+b)*y)

def tail (p : Jet) : Form :=
  p.L + Aff.sym scale * p.D + Aff.const p.slope * p.W.minor 80000000000000 4

end Jet

namespace Geo

open Form

def tail0 (g : Geo) : Form :=
  let s := max 0 g.s.lo
  g.j0.L + Aff.sym scale * g.j0.D +
    Aff.const (prodLo g.j0.slope (prodLo s s)) * hh - Aff.const debt * eye

def extra (g : Geo) : Form :=
  if g.j2.high ≤ g.j0.low then g.tail0 else zero

/-- In the only negative square of the top groups use the extremal
    values of m and b, preserving the common denominator. -/
def tail2 (g : Geo) (m b : Int) : Form :=
  let u := max 60000000000000 g.u.lo
  let k := up (scale + prodHi (prodHi g.e.r g.e.r) g.iv.hi) (prodLo u u)
  let rem := g.iv * (g.e * g.sumG + g.u * g.sumT)
  (g.m * rm + dd + g.e * rem +
    Aff.const k * Form.square 0 (Aff.const m) (Aff.const b)).times (-4) + g.extra

def tailCheck (g : Geo) (v : Rates) : Bool :=
  g.tail0.checkAt v && g.j1.tail.checkAt v &&
  (ends g.m.lo g.m.hi fun m => ends g.b.lo g.b.hi fun b => (g.tail2 m b).checkAt v) &&
  g.j3.tail.checkAt v && g.j4.tail.checkAt v

def finiteCheck (g : Geo) (v : Rates) : Bool :=
  g.first.checkFull v && (g.combine Jet.second).checkAt v &&
  (g.combine (Jet.band 3 3)).checkAt v &&
  (g.combine (Jet.band 4 4)).checkAt v &&
  (g.combine (Jet.band 5 5)).checkAt v &&
  (g.combine (Jet.band 6 7)).checkAt v &&
  (g.combine (Jet.band 8 11)).checkAt v &&
  (g.combine (Jet.band 12 16)).checkAt v &&
  (g.combine (Jet.band 17 21)).checkAt v &&
  (g.combine (Jet.band 22 31)).checkAt v

end Geo

def check (p : Box) (v : Rates) : Bool :=
  let g := Geo.enclose p
  v.small && g.tailCheck v && g.finiteCheck v

end Sphere.Proofs.M732Work
