import SphereWork.M730.Forms

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


/-!
For the scalar computations the sizes are moderate and we can use
unreduced fractions. Downward rounding is used for coefficients of
nonnegative quantities only.
-/

open Packed

structure Fr where
  num : ℤ
  den : ℤ
  pos : 0 < den

namespace Fr

def val (a : Fr) := (a.num:ℝ) / a.den
def int (z : ℤ) : Fr := ⟨z,1,by decide⟩
def fixed (p : ℕ) (z : ℤ) : Fr := ⟨z,10^p,by positivity⟩
def add (a b : Fr) : Fr :=
  ⟨a.num*b.den + b.num*a.den,a.den*b.den,mul_pos a.pos b.pos⟩
def neg (a : Fr) : Fr := ⟨-a.num,a.den,a.pos⟩
def mul (a b : Fr) : Fr := ⟨a.num*b.num,a.den*b.den,mul_pos a.pos b.pos⟩
def pow (a : Fr) (n : ℕ) : Fr := ⟨a.num^n,a.den^n,pow_pos a.pos n⟩
def inv (a : Fr) : Fr :=
  if h : 0 < a.num then ⟨a.den,a.num,h⟩
  else if h : a.num < 0 then ⟨-a.den,-a.num,neg_pos.mpr h⟩
  else int 0

instance (n : ℕ) : OfNat Fr n := ⟨int n⟩
instance : Add Fr := ⟨add⟩
instance : Neg Fr := ⟨neg⟩
instance : Sub Fr := ⟨fun x y => add x (neg y)⟩
instance : Mul Fr := ⟨mul⟩
instance : Div Fr := ⟨fun x y => mul x (inv y)⟩
instance : Pow Fr ℕ := ⟨pow⟩
instance : LE Fr := ⟨fun x y => x.num*y.den ≤ y.num*x.den⟩
instance (a b : Fr) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num*b.den ≤ b.num*a.den))
instance : Max Fr := ⟨fun a b => if a ≤ b then b else a⟩
instance : Min Fr := ⟨fun a b => if a ≤ b then a else b⟩

variable (a b : Fr) (n p : ℕ) (z : ℤ)

theorem den_pos : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
@[simp] theorem vint : (int z).val = z := by simp [val,int]
@[simp] theorem vnat : (ofNat(n) : Fr).val = (n : ℝ) := by
  change (int n).val = _
  simp
@[simp] theorem vfixed : (fixed p z).val = dec p z := by simp [val,fixed,dec]
@[simp] theorem vadd : (a+b).val = a.val+b.val := by
  change (add a b).val = _
  have ha := a.den_pos
  have hb := b.den_pos
  simp only [add,val,Int.cast_mul,Int.cast_add]
  field_simp
@[simp] theorem vneg : (-a).val = -a.val := by
  change (neg a).val = _
  simp [neg,val,neg_div]
@[simp] theorem vsub : (a-b).val = a.val-b.val := by
  change (a + -b).val = _
  rw [vadd,vneg,sub_eq_add_neg]
@[simp] theorem vmul : (a*b).val = a.val*b.val := by
  change (mul a b).val = _
  simp [mul,val,div_mul_div_comm]
@[simp] theorem vpow : (a^n).val = a.val^n := by
  change (pow a n).val = _
  simp [pow,val,div_pow]
@[simp] theorem vinv : (inv a).val = (a.val)⁻¹ := by
  unfold inv
  split_ifs with h k
  · simp [val]
  · simp [val]
  · simp [val,int,show a.num = 0 by omega]
@[simp] theorem vdiv : (a/b).val = a.val/b.val := by
  change (a * inv b).val = _
  rw [vmul,vinv,div_eq_mul_inv]

theorem le_val : a ≤ b ↔ a.val ≤ b.val := by
  rw [val,val,div_le_div_iff₀ a.den_pos b.den_pos]
  change a.num*b.den ≤ b.num*a.den ↔ _
  norm_cast

@[simp] theorem vmax : (max a b).val = max a.val b.val := by
  change (if a ≤ b then b else a).val = _
  split_ifs with h
  · exact (max_eq_right ((le_val a b).mp h)).symm
  · exact (max_eq_left (le_of_not_ge (mt (le_val a b).mpr h))).symm
@[simp] theorem vmin : (min a b).val = min a.val b.val := by
  change (if a ≤ b then a else b).val = _
  split_ifs with h
  · exact (min_eq_left ((le_val a b).mp h)).symm
  · exact (min_eq_right (le_of_not_ge (mt (le_val a b).mpr h))).symm

def down (a : Fr) (p : ℕ) := a.num*10^p/a.den
def up (a : Fr) (p : ℕ) := -(-a).down p

theorem down_le : dec p (a.down p) ≤ a.val := by
  rw [dec,val,div_le_div_iff₀ (by positivity) a.den_pos]
  unfold down
  exact_mod_cast Int.ediv_mul_le (a.num*10^p) a.pos.ne'

theorem le_up : a.val ≤ dec p (a.up p) := by
  have h := (-a).down_le p
  rw [vneg] at h
  simpa [up,dec,neg_div] using neg_le_neg h

theorem down_nonneg {a : Fr} (ha : 0 ≤ a.val) (p : ℕ) : 0 ≤ a.down p := by
  have h₀ := (le_div_iff₀ a.den_pos).mp ha
  rw [zero_mul] at h₀
  have h₁ : 0 ≤ a.num := by exact_mod_cast h₀
  exact Int.ediv_nonneg (by positivity) a.pos.le

end Fr

end Sphere.Proofs.M730Work
