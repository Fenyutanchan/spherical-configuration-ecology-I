import SphereWork.M732.Numbers

namespace Sphere.Proofs.M732Work

/-! Covering of the geometric domain. Endpoints are included on both
    sides of each split. Only c, a, b, m need to be split. -/

structure Seg where
  l : Int
  u : Int

namespace Seg

def pt (x : Int) : Seg := ⟨x,x⟩
def add (p q : Seg) : Seg := ⟨p.l+q.l,p.u+q.u⟩
def sub (p q : Seg) : Seg := ⟨p.l-q.u,p.u-q.l⟩
def mul (p q : Seg) : Seg :=
  let a := p.l*q.l
  let b := p.l*q.u
  let c := p.u*q.l
  let d := p.u*q.u
  ⟨min (min a b) (min c d) / scale, - (-(max (max a b) (max c d)) / scale)⟩
def inv (p : Seg) : Seg := ⟨down scale p.u,up scale (max 1 p.l)⟩
def root (p : Seg) : Seg := ⟨rootLo p.l,rootHi p.u⟩
def raise (p : Seg) (l : Int) : Seg := ⟨max p.l l,p.u⟩
def lower (p : Seg) (u : Int) : Seg := ⟨p.l,min p.u u⟩
def mid (p : Seg) : Int := (p.l+p.u)/2
def rad (p : Seg) : Int := p.u-p.mid
def good (p : Seg) : Bool := p.l ≤ p.u

instance : Add Seg := ⟨add⟩
instance : Sub Seg := ⟨sub⟩
instance : Mul Seg := ⟨mul⟩
instance : Div Seg := ⟨fun x y => mul x y.inv⟩
instance (n : Nat) : OfNat Seg n := ⟨pt (n*scale)⟩

end Seg

structure Box where
  c : Seg
  a : Seg
  b : Seg
  m : Seg
  h : Int
  k : Int
  d : Int

namespace Box

def start : Box :=
  ⟨⟨43750000000000,62500000000000⟩, ⟨43750000000000,62500000000000⟩,
   ⟨46000000000000,54000000000000⟩, ⟨57718750000000,65718750000000⟩,
   3000000000000, 3000000000000, 3000000000000⟩

def valid (p : Box) : Bool :=
  p.c.good && p.a.good && p.b.good && p.m.good && 0 ≤ p.h && 0 ≤ p.k && 0 ≤ p.d

def tau : Seg := .pt 28000000000000
def base : Seg := .pt 60000000000000
def zone (x : Int) : Seg := ⟨0,x⟩

/-- Upper bound for the modulus of the half-difference of heights. -/
def delta (p : Box) : Int :=
  let y := (Seg.pt 32000000000000) - (p.b*p.b+p.m*p.m)/2
  min (y/base).u ((p.b*zone p.d+p.m*zone p.k)/base).u

def clip (p : Box) : Box :=
  let c := p.c
  let a := p.a
  let b := p.b
  let m := p.m
  let h := zone p.h
  let k := zone p.k
  let d := zone p.d
  let e := zone p.delta
  let s := ((1 : Seg)-c*c).root
  let r := ((1 : Seg)-a*a-h*h).root
  let u := (((1 : Seg)-b*b-m*m-d*d-k*k-e*e).root).raise base.l
  let y := (Seg.pt 32000000000000) - (b*b+m*m)/2
  let x := tau+b*c-s*m
  let v := tau+a*b+h*k-r*u
  let den := s*b+c*m
  let d1 := ((s*y+m*x)/den).u
  let d2 := ((v+m*h+e)/a).u
  let k1 := ((c*y+b*x)/den).u
  let h1 := ((tau-c*a)/s).u
  let cr := ((s*m-tau)/b).l
  let ar := ((r*u-tau-h*k)/b).l
  let br := max ((s*m-tau)/c).l ((r*u-tau-h*k)/a).l
  let mr := ((Seg.pt 36000000000000)-d*d-e*e).root.l
  let bu := ((Seg.pt 64000000000000)-m*m).root.u
  let mu := min ((Seg.pt 64000000000000)-b*b).root.u ((tau+b*c)/s).u
  ⟨(c.raise cr).lower (tau/a).u, (a.raise ar).lower (tau/c).u,
   (b.raise br).lower bu, (m.raise mr).lower mu,
   min p.h h1, min p.k k1, min p.d (min d1 d2)⟩

def trim (p : Box) : Box := p.clip.clip.clip.clip

def left (p : Box) (i : Nat) (t : Int) : Box :=
  match i with
  | 0 => { p with c := p.c.lower t }
  | 1 => { p with a := p.a.lower t }
  | 2 => { p with b := p.b.lower t }
  | _ => { p with m := p.m.lower t }

def right (p : Box) (i : Nat) (t : Int) : Box :=
  match i with
  | 0 => { p with c := p.c.raise t }
  | 1 => { p with a := p.a.raise t }
  | 2 => { p with b := p.b.raise t }
  | _ => { p with m := p.m.raise t }

end Box

end Sphere.Proofs.M732Work
