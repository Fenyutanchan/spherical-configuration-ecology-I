import SphereWork.M730.Squares

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
Homogeneous coordinates for the two quadratic forms. The parameter p is the
number of decimal places. The proof fields connect all operations on the
packed coefficients to evaluation over ℝ.
-/

namespace Packed

def dec (s : ℕ) (k : ℤ) : ℝ := (k : ℝ) / 10^s

structure Lin (n p : ℕ) where
  row : Row
  val : (ℕ → ℝ) → ℝ
  valid : ∀ v, Linear n v row (10^p * val v)

structure Vec where
  even : ℕ → ℝ
  odd : ℕ → ℝ

structure Form (p : ℕ) where
  even : Quad
  odd : Quad
  scalar : ℤ
  val : Vec → ℝ
  valid : ∀ v, ∃ x y, Quadratic 16 v.even even x ∧ Quadratic 14 v.odd odd y ∧
    x + y + scalar = 10^p * val v

private theorem mul_dec (p d : ℕ) (x : ℝ) (k : ℤ) :
    k*(10^p*x) = 10^(p+d)*(dec d k*x) := by
  unfold dec
  rw [pow_add]
  field_simp

private theorem lift_dec (p t : ℕ) (h : p ≤ t) (x : ℝ) :
    ((10^(t-p) : ℤ) : ℝ)*(10^p*x) = 10^t*x := by
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

variable {n p s : ℕ}

def Lin.var (n i : ℕ) (hi : i < n := by decide) : Lin n 0 where
  row := axis n i
  val := fun v => v i
  valid := fun v => by simpa using linear_axis (n := n) v hi

def Lin.add (a b : Lin n p) : Lin n p where
  row := a.row.add b.row
  val := fun v => a.val v + b.val v
  valid := fun v => by rw [mul_add]; exact (a.valid v).add (b.valid v)

def Lin.mult (a : Lin n p) (d : ℕ) (k : ℤ) : Lin n (p+d) where
  row := a.row.scale k
  val := fun v => dec d k * a.val v
  valid := fun v => by rw [← mul_dec]; exact (a.valid v).scale k

def Lin.up (a : Lin n p) (t : ℕ) (h : p ≤ t := by decide) : Lin n t where
  row := a.row.scale (10^(t-p))
  val := a.val
  valid := fun v => by rw [← lift_dec p t h]; exact (a.valid v).scale _

instance : Add (Lin n p) := ⟨Lin.add⟩
instance : Sub (Lin n p) := ⟨fun a b => a.add (b.mult 0 (-1))⟩
instance : Neg (Lin n p) := ⟨fun a => a.mult 0 (-1)⟩

def Lin.esq (a : Lin 16 p) : Form (p+p) where
  even := a.row.times a.row
  odd := ⟨0,0⟩
  scalar := 0
  val := fun v => (a.val v.even)^2
  valid := fun v => by
    refine ⟨_,_,(a.valid v.even).times (a.valid v.even),quadZero,?_⟩
    rw [pow_add]
    push_cast
    ring

def Lin.osq (a : Lin 14 p) : Form (p+p) where
  even := ⟨0,0⟩
  odd := a.row.times a.row
  scalar := 0
  val := fun v => (a.val v.odd)^2
  valid := fun v => by
    refine ⟨_,_,quadZero,(a.valid v.odd).times (a.valid v.odd),?_⟩
    rw [pow_add]
    push_cast
    ring

def Form.const (d : ℕ) (k : ℤ) : Form d where
  even := ⟨0,0⟩
  odd := ⟨0,0⟩
  scalar := k
  val := fun _ => dec d k
  valid := fun _ => by
    refine ⟨_,_,quadZero,quadZero,?_⟩
    unfold dec
    field_simp
    ring

def Form.add (a b : Form p) : Form p where
  even := a.even.add b.even
  odd := a.odd.add b.odd
  scalar := a.scalar+b.scalar
  val := fun v => a.val v + b.val v
  valid := fun v => by
    obtain ⟨_,_,he,ho,h⟩ := a.valid v
    obtain ⟨_,_,he',ho',h'⟩ := b.valid v
    refine ⟨_,_,he.add he',ho.add ho',?_⟩
    rw [Int.cast_add]
    linear_combination h+h'

def Form.mult (a : Form p) (d : ℕ) (k : ℤ) : Form (p+d) where
  even := a.even.scale k
  odd := a.odd.scale k
  scalar := k*a.scalar
  val := fun v => dec d k * a.val v
  valid := fun v => by
    obtain ⟨_,_,he,ho,h⟩ := a.valid v
    refine ⟨_,_,he.scale k,ho.scale k,?_⟩
    rw [Int.cast_mul, ← mul_dec]
    linear_combination (k:ℝ)*h

def Form.up (a : Form p) (t : ℕ) (h : p ≤ t := by decide) : Form t where
  even := a.even.scale (10^(t-p))
  odd := a.odd.scale (10^(t-p))
  scalar := (10^(t-p))*a.scalar
  val := a.val
  valid := fun v => by
    obtain ⟨_,_,he,ho,hv⟩ := a.valid v
    refine ⟨_,_,he.scale _,ho.scale _,?_⟩
    rw [Int.cast_mul, ← lift_dec p t h]
    linear_combination ((10^(t-p):ℤ):ℝ)*hv

instance : Add (Form p) := ⟨Form.add⟩
instance : Sub (Form p) := ⟨fun a b => a.add (b.mult 0 (-1))⟩
instance : Neg (Form p) := ⟨fun a => a.mult 0 (-1)⟩

def Form.check (a : Form p) : Bool :=
  decide (0 ≤ a.scalar) && test 16 a.even && test 14 a.odd

theorem Form.sound {a : Form p} (h : a.check = true) (v : Vec) : 0 ≤ a.val v := by
  obtain ⟨_,_,he,ho,hv⟩ := a.valid v
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 : 0 ≤ (a.scalar : ℝ) := by exact_mod_cast h.1.1
  have hh := add_nonneg (add_nonneg (test_sound he h.1.2) (test_sound ho h.2)) h0
  rw [hv] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity : (0:ℝ) < 10^p)

@[simp] theorem Lin.vvar (v : ℕ → ℝ) (i : ℕ) (hi : i < n) :
    (Lin.var n i hi).val v = v i := rfl
@[simp] theorem Lin.vesq (v : Vec) (a : Lin 16 p) :
    a.esq.val v = (a.val v.even)^2 := rfl
@[simp] theorem Lin.vosq (v : Vec) (a : Lin 14 p) :
    a.osq.val v = (a.val v.odd)^2 := rfl
@[simp] theorem Form.vconst (v : Vec) (d : ℕ) (k : ℤ) :
    (Form.const d k).val v = dec d k := rfl

namespace Lin
variable (v : ℕ → ℝ) (a b : Lin n p)
@[simp] theorem vadd : (a+b).val v = a.val v + b.val v := rfl
@[simp] theorem vsub : (a-b).val v = a.val v - b.val v := by
  change a.val v + dec 0 (-1) * b.val v = _
  simp [dec, sub_eq_add_neg]
@[simp] theorem vneg : (-a).val v = -a.val v := by
  change dec 0 (-1) * a.val v = _
  simp [dec]
@[simp] theorem vmult (d : ℕ) (k : ℤ) :
    (a.mult d k).val v = dec d k * a.val v := rfl
@[simp] theorem vup (t : ℕ) (h : p ≤ t) : (a.up t h).val v = a.val v := rfl
end Lin

namespace Form
variable (v : Vec) (a b : Form p)
@[simp] theorem vadd : (a+b).val v = a.val v + b.val v := rfl
@[simp] theorem vsub : (a-b).val v = a.val v - b.val v := by
  change a.val v + dec 0 (-1) * b.val v = _
  simp [dec, sub_eq_add_neg]
@[simp] theorem vneg : (-a).val v = -a.val v := by
  change dec 0 (-1) * a.val v = _
  simp [dec]
@[simp] theorem vmult (d : ℕ) (k : ℤ) :
    (a.mult d k).val v = dec d k * a.val v := rfl
@[simp] theorem vup (t : ℕ) (h : p ≤ t) : (a.up t h).val v = a.val v := rfl
end Form

end Packed

end Sphere.Proofs.M730Work
