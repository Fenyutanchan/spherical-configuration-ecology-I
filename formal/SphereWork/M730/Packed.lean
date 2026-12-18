import SphereWork.M730.Digits

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
The integer representing a quadratic form uses a full square array. Products
of two packed rows are placed at exponents i+n*j. Only the integer pair and
the mass bound are evaluated when checking a certificate.
-/

namespace Packed
open Coeffs

def R : ℤ := Coeffs.radix

structure Row where
  fst : ℤ
  snd : ℤ
  size : ℕ

structure Quad where
  code : ℤ
  size : ℕ

def Row.add (a b : Row) : Row :=
  ⟨a.fst+b.fst, a.snd+b.snd, a.size+b.size⟩
def Row.scale (k : ℤ) (a : Row) : Row :=
  ⟨k*a.fst, k*a.snd, k.natAbs*a.size⟩
def Quad.add (a b : Quad) : Quad := ⟨a.code+b.code,a.size+b.size⟩
def Quad.scale (k : ℤ) (a : Quad) : Quad := ⟨k * a.code, k.natAbs * a.size⟩
def Row.times (a b : Row) : Quad := ⟨a.fst * b.snd, a.size * b.size⟩

def stride (n : ℕ) (p : Coeffs) : ℤ :=
  (p.map fun a => a.2 * R ^ (n * a.1)).sum

def cell (n : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  if i/n < n then v (i%n)*v (i/n) else 0

def Linear (n : ℕ) (v : ℕ → ℝ) (a : Row) (x : ℝ) : Prop :=
  ∃ p : Coeffs, (∀ z ∈ p, z.1 < n) ∧ pack p = a.fst ∧ stride n p = a.snd ∧
    mass p ≤ a.size ∧ Coeffs.apply v p = x

def Quadratic (n : ℕ) (v : ℕ → ℝ) (a : Quad) (x : ℝ) : Prop :=
  ∃ p : Coeffs, pack p = a.code ∧ mass p ≤ a.size ∧ Coeffs.apply (cell n v) p = x

variable {n : ℕ} {v : ℕ → ℝ} {a b : Row} {x y : ℝ} {u w : Quad}

theorem linZero : Linear n v ⟨0,0,0⟩ 0 := by
  exact ⟨[], by simp, rfl, rfl, by simp [mass], by simp [Coeffs.apply]⟩

theorem quadZero : Quadratic n v ⟨0,0⟩ 0 :=
  ⟨[], rfl, by simp [mass], by simp [Coeffs.apply]⟩

theorem Linear.add (ha : Linear n v a x) (hb : Linear n v b y) :
    Linear n v (a.add b) (x+y) := by
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := ha
  obtain ⟨r,hr,k₁,k₂,k₃,k₄⟩ := hb
  refine ⟨p++r, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (hp z) (hr z)
  · simp [pack, Row.add, ← h₁, ← k₁]
  · simp [stride, Row.add, ← h₂, ← k₂]
  · simpa [mass, Row.add] using Nat.add_le_add h₃ k₃
  · simp [Coeffs.apply, ← h₄, ← k₄]

theorem Quadratic.add (hu : Quadratic n v u x) (hw : Quadratic n v w y) :
    Quadratic n v (u.add w) (x+y) := by
  obtain ⟨p,h₁,h₂,h₃⟩ := hu
  obtain ⟨r,k₁,k₂,k₃⟩ := hw
  refine ⟨p++r, ?_, ?_, ?_⟩
  · simp [pack, Quad.add, ← h₁, ← k₁]
  · simpa [mass, Quad.add] using Nat.add_le_add h₂ k₂
  · simp [Coeffs.apply, ← h₃, ← k₃]

private def sm (k : ℤ) (p : Coeffs) : Coeffs :=
  p.map fun a => (a.1,k*a.2)

private theorem sm_pack (k : ℤ) (p : Coeffs) : pack (sm k p) = k * pack p := by
  simp [pack, sm, Function.comp_def, mul_assoc, List.sum_map_mul_left]

private theorem sm_mass (k : ℤ) (p : Coeffs) : mass (sm k p) = k.natAbs * mass p := by
  simp [mass, sm, Function.comp_def, Int.natAbs_mul, List.sum_map_mul_left]

private theorem sm_value (k : ℤ) (p : Coeffs) (f : ℕ → ℝ) :
    Coeffs.apply f (sm k p) = k * Coeffs.apply f p := by
  simp [Coeffs.apply, sm, Function.comp_def, mul_assoc, List.sum_map_mul_left]

theorem Linear.scale (ha : Linear n v a x) (k : ℤ) :
    Linear n v (a.scale k) (k*x) := by
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := ha
  refine ⟨sm k p, ?_, by rw [sm_pack, h₁]; rfl, ?_, ?_, by rw [sm_value,h₄]⟩
  · intro z h
    obtain ⟨z',hz',rfl⟩ := List.mem_map.mp h
    exact hp z' hz'
  · simp [stride, sm, Function.comp_def, Row.scale, ← h₂, mul_assoc, List.sum_map_mul_left]
  · rw [sm_mass]
    exact Nat.mul_le_mul_left _ h₃

theorem Quadratic.scale (hu : Quadratic n v u x) (k : ℤ) :
    Quadratic n v (u.scale k) (k*x) := by
  obtain ⟨p,h₁,h₂,h₃⟩ := hu
  refine ⟨sm k p, by rw [sm_pack,h₁]; rfl, ?_, by rw [sm_value,h₃]⟩
  rw [sm_mass]
  exact Nat.mul_le_mul_left _ h₂

theorem cell_pair {i j : ℕ} (hi : i < n) (hj : j < n) :
    cell n v (i+n*j) = v i * v j := by
  have hn : 0 < n := by omega
  simp [cell, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, hj]

/- The flatMap identity is as in M324/Cubic.lean, @inertia42,
   PR #858, da29dff0921b35b962a6d451850412da08b4311a, CC BY-NC 4.0. -/
private lemma flatSum {A B C : Type} [AddMonoid C] (l : List A) (f : A → List B) (g : B → C) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem Linear.times (ha : Linear n v a x) (hb : Linear n v b y) :
    Quadratic n v (a.times b) (x*y) := by
  obtain ⟨p,hp,h₁,_,h₃,h₄⟩ := ha
  obtain ⟨r,hr,_,k₂,k₃,k₄⟩ := hb
  refine ⟨p.flatMap (fun z => r.map fun t => (z.1+n*t.1,z.2*t.2)), ?_, ?_, ?_⟩
  · simp only [Row.times, ← h₁, ← k₂, pack, stride, flatSum, List.map_map,
      Function.comp_def, Nat.cast_pow, pow_add, R]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro z _
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    ring
  · apply le_trans _ (Nat.mul_le_mul h₃ k₃)
    simp only [mass, flatSum, List.map_map, Function.comp_def, Int.natAbs_mul,
      List.sum_map_mul_left, List.sum_map_mul_right, le_refl]
  · simp only [← h₄, ← k₄, Coeffs.apply, flatSum, List.map_map, Function.comp_def]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [cell_pair (hp z hz) (hr t ht), Int.cast_mul]
    ring

end Packed

end Sphere.Proofs.M730Work
