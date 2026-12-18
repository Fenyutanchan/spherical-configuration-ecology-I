import SphereWork.M730.Top
import SphereWork.M730.Step

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


theorem sum_delta (xs : List ℝ) (b : ℝ) (n : ℕ) :
    sumOn xs (delta n b) = n*sumOn xs (moment (n+1)) -
      ((n:ℝ)+1)*b*sumOn xs (moment n) + xs.length*b^(n+1) := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]
    simp only [delta,moment,pow_succ]
    ring

namespace Bottom
open ChartData

variable {g : Chart}

private theorem start_delta (hp : g.Pos) (hm : ∃ x ∈ topRows g, 1.28 ≤ x) :
    0.000225 ≤ sumOn (rowA g) (delta 49 a) + sumOn (rowB g) (delta 49 b) := by
  have hx := posRows hp
  have ha (x : ℝ) (he : x ∈ rowA g) := hx x (List.mem_append_left _ he)
  have hb (x : ℝ) (he : x ∈ rowB g) := hx x (List.mem_append_right _ he)
  have h₁ (x : ℝ) (he : x ∈ rowA g) :=
    delta_nonneg (ha x he) a1 (by decide : 1 ≤ 49)
  have h₂ (x : ℝ) (he : x ∈ rowB g) :=
    delta_nonneg (hb x he) b1 (by decide : 1 ≤ 49)
  obtain ⟨x,h,hbig⟩ := hm
  rcases List.mem_append.mp h with h|h
  · have hd := (delta_ge (ha x h) a1 48).trans (one_sum h₁ h)
    have hq := pow_le_pow_left₀ (by norm_num) (show 0.015 ≤ x-a by linarith [aval]) 2
    exact le_trans (by norm_num) ((hq.trans hd).trans (le_add_of_nonneg_right (all_sum h₂)))
  · have hd := (delta_ge (hb x h) b1 48).trans (one_sum h₂ h)
    have hq := pow_le_pow_left₀ (by norm_num) (show 0.015 ≤ x-b by linarith [bval.2]) 2
    exact le_trans (by norm_num) ((hq.trans hd).trans (le_add_of_nonneg_left (all_sum h₁)))

private theorem starting_gains {m : Mode} (hm : m.short = true) (hs : 0 ≤ score g m 0.265 50) :
    0 ≤ a*(g.blockA (moment 49)-a^49) + b*(g.blockB (moment 49)-b^49) := by
  have he : a*multiplier a 49*weightB 0.265 50 = b*multiplier b 49 := by
    change a*multiplier a 49*(b/a)^49 = _
    have ha := apos
    norm_num [multiplier,div_pow]
    field_simp
  simp only [score,Mode.degree,weightC,weightD,hm,ite_true,zero_mul,add_zero] at hs
  have hx := mul_nonneg (mul_nonneg apos.le
    (mult_pos (by decide : 1 ≤ 49) apos).le) hs
  rw [mul_add,← mul_assoc _ (weightB _ _),he,mul_assoc,mul_assoc b] at hx
  have ha := Model.a_exact (g := g) (by decide : 1 ≤ 49) band
  have hb := Model.b_exact (g := g) (by decide : 1 ≤ 49) band
  unfold a b at hx ⊢
  rw [ha,hb] at hx
  exact hx

def claim (g : Chart) (n : ℕ) := 8*a^n + 8*b^n + 0.000001 ≤ total g n

theorem initial (hp : g.Pos) (hx : ∃ x ∈ topRows g, 1.28 ≤ x)
    {m : Mode} (hm : m.short = true) (hs : 0 ≤ score g m 0.265 50) :
    claim g 50 := by
  have hd := start_delta hp hx
  rw [sum_delta,sum_delta] at hd
  have hw := starting_gains hm hs
  rw [show (rowA g).length = 8 from rfl, show (rowB g).length = 8 from rfl,
    sumA,sumA,sumB,sumB] at hd
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hd
  unfold claim total
  rw [sumBoth]
  linear_combination (norm := ring_nf) hd/49 + 400/49*hw
  norm_num

end Bottom

end MatrixBound

end Sphere.Proofs.M730Work
