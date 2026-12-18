import SphereWork.M732.Numbers

namespace Sphere.Proofs.M732Work

/-! Symmetric matrices of order three. Entries are ordered as
    hh, kk, dd, hk, hd, kd. In a form, the three extra entries are
    multipliers of the three (quadratic) velocities B, C and M. -/

structure Mat where
  a : Int
  b : Int
  c : Int
  x : Int
  y : Int
  z : Int

namespace Mat

def add (p q : Mat) : Mat :=
  ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.x+q.x, p.y+q.y, p.z+q.z⟩
def times (p : Mat) (u : Int) : Mat := ⟨p.a*u, p.b*u, p.c*u, p.x*u, p.y*u, p.z*u⟩
def small (p : Mat) : Bool :=
  size p.a ≤ 6*scale && size p.b ≤ 6*scale && size p.c ≤ 6*scale &&
  size p.x ≤ 6*scale && size p.y ≤ 6*scale && size p.z ≤ 6*scale

def positive (p : Mat) : Bool :=
  let t := p.a*p.b-p.x*p.x
  let u := p.a*p.c-p.y*p.y
  let v := p.a*p.z-p.x*p.y
  0 < p.a && 0 < t && v*v < t*u

end Mat

structure Rates where
  b : Mat
  c : Mat
  m : Mat

def Rates.small (p : Rates) : Bool := p.b.small && p.c.small && p.m.small

structure Form where
  a : Aff
  b : Aff
  c : Aff
  x : Aff
  y : Aff
  z : Aff
  i : Aff
  j : Aff
  k : Aff

def ends (x y : Int) (f : Int → Bool) : Bool := f x && f y

namespace Form

def map (f : Aff → Aff) (p : Form) : Form :=
  ⟨f p.a, f p.b, f p.c, f p.x, f p.y, f p.z, f p.i, f p.j, f p.k⟩
def add (p q : Form) : Form :=
  ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.x+q.x, p.y+q.y, p.z+q.z, p.i+q.i, p.j+q.j, p.k+q.k⟩
def neg (p : Form) : Form := p.map (fun u => -u)
def mul (u : Aff) (p : Form) : Form := p.map (fun v => u*v)
def times (p : Form) (k : Int) : Form := p.map (fun u => u.times k)

instance : Add Form := ⟨add⟩
instance : Neg Form := ⟨neg⟩
instance : Sub Form := ⟨fun p q => add p (neg q)⟩
instance : HMul Aff Form Form := ⟨mul⟩

def zero : Form := ⟨0,0,0,0,0,0,0,0,0⟩
def hh : Form := ⟨1,0,0,0,0,0,0,0,0⟩
def kk : Form := ⟨0,1,0,0,0,0,0,0,0⟩
def dd : Form := ⟨0,0,1,0,0,0,0,0,0⟩
def hk : Form := ⟨0,0,0,1,0,0,0,0,0⟩
def rb : Form := ⟨0,0,0,0,0,0,1,0,0⟩
def rc : Form := ⟨0,0,0,0,0,0,0,1,0⟩
def rm : Form := ⟨0,0,0,0,0,0,0,0,1⟩
def eye : Form := hh + kk + dd
def square (x y z : Aff) : Form := ⟨x*x,y*y,z*z,x*y,x*z,y*z,0,0,0⟩

/-- Robust test of an interval of quadratic forms. The signs of the
    three cross terms need only four cases, even on the coordinate planes. -/
def checkAt (p : Form) (v : Rates) : Bool :=
  let f := fun i j k =>
    let t := ((v.b.times i).add (v.c.times j)).add (v.m.times k)
    let g := fun x y z =>
      ((Mat.mk p.a.lo p.b.lo p.c.lo x y z).times scale |>.add t).positive
    g p.x.lo p.y.lo p.z.lo && g p.x.lo p.y.hi p.z.hi &&
    g p.x.hi p.y.lo p.z.hi && g p.x.hi p.y.hi p.z.lo
  ends p.i.lo p.i.hi fun i => ends p.j.lo p.j.hi fun j => ends p.k.lo p.k.hi (f i j)

def freeze (p : Form) (a b c d : Int) : Form :=
  p.map fun t => ⟨t.o+t.x*a+t.y*b+t.z*c+t.w*d, 0, 0, 0, 0, t.r⟩

def checkFull (p : Form) (v : Rates) : Bool :=
  ends (-1) 1 fun a => ends (-1) 1 fun b => ends (-1) 1 fun c => ends (-1) 1 fun d =>
    (p.freeze a b c d).checkAt v

end Form

structure Lin where
  x : Aff
  y : Aff
  z : Aff

namespace Lin

def square (v : Lin) : Form := Form.square v.x v.y v.z

/-- A quadratic minorant of a square with uncertain coefficients,
    using a fraction f of the nominal square and a penalty f/(1-f)
    times the squared Euclidean norm of the coefficient uncertainty. -/
def minor (v : Lin) (f r : Int) : Form :=
  let nom := Form.square (Aff.const v.x.o) (Aff.const v.y.o) (Aff.const v.z.o)
  let e := prodHi v.x.dr v.x.dr + prodHi v.y.dr v.y.dr + prodHi v.z.dr v.z.dr
  Aff.const f * nom - Aff.const (r*e) * Form.eye

end Lin

end Sphere.Proofs.M732Work
