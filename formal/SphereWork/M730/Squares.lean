import SphereWork.M730.Packed

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
Subtract integer multiples of exact squares and bound the remaining signed
coefficients. Choosing the squares by rounded elimination only affects
whether the test succeeds. No property of the rounding is assumed.
-/
namespace Packed
open Coeffs Finset

def axis (n i : ℕ) : Row := ⟨R^i, R^(n*i), 1⟩

theorem linear_axis {n i : ℕ} (v : ℕ → ℝ) (hi : i < n) :
    Linear n v (axis n i) (v i) := by
  refine ⟨[(i,1)], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [axis, pack, stride, mass, Coeffs.apply, hi, R]

def diag (n : ℕ) : ℕ → Quad
  | 0 => ⟨0,0⟩
  | i+1 => (diag n i).add ((axis n i).times (axis n i))

def energy (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (v i)^2

theorem diag_ok (v : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    Quadratic n v (diag n i) (energy v i) := by
  induction i with
  | zero => simpa [diag, energy] using (quadZero (v := v) (n := n))
  | succ i ih =>
    have h := linear_axis (i := i) v hi
    rw [diag, energy, sum_range_succ, sq]
    exact (ih (by omega)).add (h.times h)

theorem energy_nonneg (v : ℕ → ℝ) (n : ℕ) : 0 ≤ energy v n :=
  sum_nonneg (fun i _ => sq_nonneg (v i))

theorem cell_le (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : |cell n v i| ≤ energy v n := by
  have h (j : ℕ) (hj : j < n) : v j ^ 2 ≤ energy v n :=
    single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _) (mem_range.mpr hj)
  unfold cell
  split_ifs with hn
  · have h₁ := h _ (Nat.mod_lt i (Nat.zero_lt_of_lt hn))
    have h₂ := h _ hn
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (v (i%n) + v (i/n))]
    · nlinarith [sq_nonneg (v (i%n) - v (i/n))]
  · rw [abs_zero]
    exact energy_nonneg _ _

def digit (z : ℤ) := (z+R/2)%R - R/2
def tail (z : ℤ) := (z+R/2)/R

def cost : ℕ → ℤ → ℕ
  | 0,z => z.natAbs
  | k+1,z => (digit z).natAbs + cost k (tail z)

private theorem rep (k : ℕ) (z : ℤ) :
    ∃ p : Coeffs, pack p = z ∧ mass p = cost k z := by
  induction k generalizing z with
  | zero =>
    exact ⟨[(0,z)], by simp [pack], by simp [mass,cost]⟩
  | succ k ih =>
    obtain ⟨p,hp,hm⟩ := ih (tail z)
    refine ⟨(0,digit z) :: p.map (fun t => (t.1+1,t.2)), ?_, ?_⟩
    · have he : digit z + tail z * R = z := by
        unfold digit tail
        linarith [Int.emod_add_mul_ediv (z+R/2) R]
      simp only [pack, Nat.cast_pow] at hp ⊢
      simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
        pow_zero, mul_one, pow_succ, ← mul_assoc, List.sum_map_mul_right]
      rw [hp]
      exact he
    · simp [mass, Function.comp_def, cost] at hm ⊢
      exact hm

def unitScale : ℤ := 10^22
def tolerance : ℕ := 10^56

def build (n : ℕ) : ℕ → ℕ → ℤ → ℤ → Row
  | 0, _, _, _ => ⟨0,0,0⟩
  | k+1, i, z, d =>
    let t := (unitScale * digit z + d/2)/d
    ((axis n i).scale t).add (build n k (i+1) (tail z) d)

theorem build_ok (n k i : ℕ) (hi : k+i ≤ n) (z d : ℤ) (v : ℕ → ℝ) :
    ∃ x, Linear n v (build n k i z d) x := by
  induction k generalizing i z with
  | zero => exact ⟨_, linZero⟩
  | succ k ih =>
    obtain ⟨x,h⟩ := ih (i+1) (by omega) (tail z)
    rw [build]
    exact ⟨_, ((linear_axis (i := i) (n := n) v (by omega)).scale _).add h⟩

def reduceForm (n : ℕ) : ℕ → ℕ → Quad → Quad
  | 0, _, w => w
  | k+1, i, w =>
    let p := R^((n+1)*i)
    let z := (w.code + p/2)/p
    let c := (digit z / (unitScale*unitScale)).toNat
    let a := build n (k+1) i z (digit z)
    reduceForm n k (i+1) (w.add ((a.times a).scale (-(c:ℤ))))

theorem reduce_ok {n : ℕ} {v : ℕ → ℝ} {w : Quad} {x : ℝ} (hw : Quadratic n v w x)
    (k i : ℕ) (hi : k+i ≤ n) :
    ∃ y, Quadratic n v (reduceForm n k i w) y ∧ y ≤ x := by
  induction k generalizing i w x with
  | zero => exact ⟨x,hw,le_rfl⟩
  | succ k ih =>
    let p := R^((n+1)*i)
    let z := (w.code + p/2)/p
    let c := (digit z / (unitScale*unitScale)).toNat
    obtain ⟨y,hy⟩ := build_ok n (k+1) i hi z (digit z) v
    obtain ⟨t,ht,hle⟩ := ih (hw.add ((hy.times hy).scale (-(c:ℤ)))) (i+1) (by omega)
    refine ⟨t,ht,hle.trans (add_le_of_nonpos_right ?_)⟩
    rw [Int.cast_neg, Int.cast_natCast]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) (mul_self_nonneg _)

def test (n : ℕ) (a : Quad) : Bool :=
  let w := reduceForm n n 0 (a.add ((diag n n).scale (-(tolerance:ℤ))))
  decide (w.size + tolerance < radix ∧ cost (n*n) w.code ≤ tolerance)

theorem test_sound {n : ℕ} {v : ℕ → ℝ} {w : Quad} {x : ℝ} (hw : Quadratic n v w x)
    (ht : test n w = true) : 0 ≤ x := by
  let a := reduceForm n n 0 (w.add ((diag n n).scale (-(tolerance:ℤ))))
  have hh : a.size+tolerance < radix ∧ cost (n*n) a.code ≤ tolerance :=
    of_decide_eq_true ht
  obtain ⟨y,hy,hle⟩ := reduce_ok (hw.add
    ((diag_ok v (le_refl n)).scale (-(tolerance:ℤ)))) n 0 (le_refl n)
  obtain ⟨p,hp,hm,hv⟩ := hy
  obtain ⟨r,hr,hs⟩ := rep (n*n) a.code
  have h₁ : mass r ≤ tolerance := hs.trans_le hh.2
  have h₂ : mass p + mass r < radix :=
    lt_of_le_of_lt (Nat.add_le_add hm h₁) hh.1
  have h₃ := cancel p r h₂ (hp.trans hr.symm) (cell n v)
  have hb := (bound _ (cell_le n v) r).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (energy_nonneg _ _))
  rw [← h₃,hv] at hb
  rw [Int.cast_neg, Int.cast_natCast] at hle
  linarith [(abs_le.mp hb).1]

end Packed

end Sphere.Proofs.M730Work
