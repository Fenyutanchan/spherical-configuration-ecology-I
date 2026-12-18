import Init

namespace Sphere.Proofs.M732Work

/-! Fixed-point arithmetic. Every scalar is measured in units of 10⁻¹⁴.
The four linear coefficients keep track of the same four normalised
coordinates throughout a closed box. The last field bounds all remainders. -/

def scale : Int := 100000000000000

def size (a : Int) : Int := max a (-a)

def down (x y : Int) : Int := x * scale / y
def up (x y : Int) : Int := -down (-x) y
def prodLo (x y : Int) : Int := x * y / scale
def prodHi (x y : Int) : Int := -prodLo (-x) y
def rootLo (x : Int) : Int := (x * scale).toNat.sqrt
def rootHi (x : Int) : Int := rootLo x + 1

structure Aff where
  o : Int
  x : Int
  y : Int
  z : Int
  w : Int
  r : Int

namespace Aff

def const (x : Int) : Aff := ⟨x, 0, 0, 0, 0, 0⟩
def sym (x : Int) : Aff := ⟨0, 0, 0, 0, 0, x⟩
def seg (l u : Int) : Aff :=
  let o := (l + u) / 2
  ⟨o, 0, 0, 0, 0, u-o⟩
def dr (a : Aff) : Int := size a.x + size a.y + size a.z + size a.w + a.r
def lo (a : Aff) : Int := a.o - a.dr
def hi (a : Aff) : Int := a.o + a.dr
def mag (a : Aff) : Int := size a.o + a.dr
def add (a b : Aff) : Aff :=
  ⟨a.o+b.o, a.x+b.x, a.y+b.y, a.z+b.z, a.w+b.w, a.r+b.r⟩
def neg (a : Aff) : Aff := ⟨-a.o, -a.x, -a.y, -a.z, -a.w, a.r⟩
def times (a : Aff) (k : Int) : Aff :=
  ⟨a.o*k, a.x*k, a.y*k, a.z*k, a.w*k, a.r*size k⟩
def shrink (a : Aff) (k : Int) : Aff :=
  ⟨a.o/k, a.x/k, a.y/k, a.z/k, a.w/k, a.r/k + 6⟩
def mul (a b : Aff) : Aff :=
  shrink ⟨a.o*b.o, a.x*b.o+a.o*b.x, a.y*b.o+a.o*b.y,
    a.z*b.o+a.o*b.z, a.w*b.o+a.o*b.w,
    a.dr*b.dr+size a.o*b.r+size b.o*a.r⟩ scale

instance : Add Aff := ⟨add⟩
instance : Neg Aff := ⟨neg⟩
instance : Sub Aff := ⟨fun a b => add a (neg b)⟩
instance : Mul Aff := ⟨mul⟩
instance (n : Nat) : OfNat Aff n := ⟨const (n*scale)⟩

/-- Approximate the square root by an affine function, then bound its error
    by the residual divided by a lower bound on the sum of the roots. -/
def root (a : Aff) : Aff :=
  let t := rootLo a.o
  let b : Aff := ⟨t, down a.x (2*t), down a.y (2*t), down a.z (2*t), down a.w (2*t), 0⟩
  if 0 ≤ b.lo then { b with r := up (a - b*b).mag (scale*3/5 + b.lo) }
  else sym scale

/-- The reciprocal is used only with a known strictly positive lower bound. -/
def inv (a : Aff) (l : Int) : Aff :=
  let t := down scale a.o
  let f := fun u => -(u*t/a.o)
  let b : Aff := ⟨t, f a.x, f a.y, f a.z, f a.w, 0⟩
  { b with r := up ((1 : Aff) - a*b).mag l }

def sqSym (u : Int) : Aff := seg 0 (prodHi u u)
end Aff

end Sphere.Proofs.M732Work
