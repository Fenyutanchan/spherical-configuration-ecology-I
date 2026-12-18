import SphereWork.M730.Begin
import SphereWork.M730.Anchor

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


namespace Bottom

open ChartData

variable {g : Chart} {n : ℕ}

theorem advance (hp : g.Pos) (hx : ∃ x ∈ topRows g, 1.28 ≤ x)
    (hn : 50 ≤ n) (hi : claim g n) : claim g (n+1) := by
  have h₁ : ∀ x ∈ topRows g, 0 ≤ delta n b x :=
    fun x he => delta_nonneg (posRows hp x he) b1 (by omega)
  obtain ⟨x,hx,hb⟩ := hx
  have h₂ := one_sum h₁ hx
  have h₃ : ((n:ℝ)*1.28-(n+1:ℝ)*b)*1.28^n + b^(n+1) ≤ delta n b x := by
    unfold delta
    have h : (n:ℝ)*1.28-(n+1:ℝ)*b ≤ n*x-(n+1:ℝ)*b :=
      sub_le_sub (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl
    exact add_le_add_left (mul_le_mul h (pow_le_pow_left₀ (by norm_num) hb n)
      (by positivity) ((factor_pos hn).trans h)) _
  have hd := h₃.trans h₂
  rw [sum_delta, show (topRows g).length = 16 from rfl,Nat.cast_ofNat] at hd
  have hm : (n:ℝ) ≤ (n+1:ℝ)*b := by
    nlinarith only [b1, Nat.cast_nonneg (α := ℝ) n]
  unfold claim at hi ⊢
  have hu := mul_le_mul_of_nonneg_left hi (show 0 ≤ (n+1:ℝ)*b by
    have := bpos
    positivity)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  apply (mul_le_mul_iff_right₀ hn').mp
  change _ ≤ _ * total g (n+1)
  unfold total at hu ⊢
  rw [pow_succ a,pow_succ b]
  rw [pow_succ b] at hd
  have hgap := gap hn
  rw [pow_succ b] at hgap
  linear_combination hd + hu + hgap + 0.000001*hm

theorem small_top (hn : 50 ≤ n) :
    shiftSum (antiprism 0.265) n ≤ 8*a^n+8*b^n+0.000001 := by
  have hc : baseC 0.265 ≤ 0.53 := by norm_num [baseC]
  have hd : baseD 0.265 ≤ 0.53 := by unfold baseD; linarith [qlo]
  have hj : (0.53:ℝ)^n ≤ 0.53^50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hu : 12*(0.53:ℝ)^50 ≤ 0.000001 := by norm_num
  have h₁ := (pow_le_pow_left₀ band.c.le hc n).trans hj
  have h₂ := (pow_le_pow_left₀ band.d.le hd n).trans hj
  rw [anti_shift band]
  unfold moment a b
  linarith only [hu,h₁,h₂]

theorem all (hg : g.Valid) (hp : g.Pos) (hm : 0.280 < maxDot g.pts)
    {m : Mode} (hs : m.short = true) (hi : 0 ≤ score g m 0.265 50) (hn : 50 ≤ n) :
    shiftSum (antiprism 0.265) n ≤ shiftSum g.pts n := by
  have hx := exists_big hg hm
  have hb : claim g n := by
    induction n, hn using Nat.le_induction with
    | base => exact initial hp hx hs hi
    | succ k h ih => exact advance hp hx h ih
  exact (small_top hn).trans (hb.trans (total_le hg hp n))

end Bottom

end MatrixBound

end Sphere.Proofs.M730Work
