import SphereWork.M730.Estimate

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


/-- Lower bounds on the ratios of the pair centres to their reference
lengths, in thousandths. For the B row the first bound is on the four
individual lengths. -/
structure Levels where
  a₁ : ℕ
  a₂ : ℕ
  a₂₃ : ℕ
  a : ℕ
  b₀ : ℕ
  b₁ : ℕ
  b : ℕ
  c₁ : ℕ
  c : ℕ

inductive Zone
  | core
  | low
  | near
  | high
  | far
  deriving DecidableEq

def Zone.levels : Zone → Levels
  | .core => ⟨978,890,980,992,720,860,982,948,997⟩
  | .low => ⟨934,840,939,940,720,860,990,690,765⟩
  | .near => ⟨962,890,960,974,720,860,990,896,925⟩
  | .high => ⟨978,890,980,992,720,850,970,948,997⟩
  | .far => ⟨978,890,980,992,650,760,888,948,997⟩

def mill (k : ℕ) := (k:ℝ)/1000

namespace Chart

def InZone (g : Chart) (v : ℝ) : Zone → Prop
  | .core => 0 ≤ g.H-v ∧ g.H-v ≤ g.cut₀
  | .low => v = 0.265 ∧ g.H ≤ v
  | .near => v = 0.265 ∧ g.H ≤ v ∧ 0.50 ≤ g.t
  | .high => v = 1/3 ∧ g.cut₀ ≤ g.H-v ∧ g.H-v ≤ 0.015
  | .far => v = 1/3 ∧ 2*g.cut₀ ≤ g.H-v

structure ACRatios (g : Chart) (v : ℝ) (z : Levels) : Prop where
  a₁ : mill z.a₁ * baseA v ≤ g.A1
  a₂ : mill z.a₂ * baseA v ≤ g.A2
  a₂₃ : mill z.a₂₃ * baseA v ≤ (g.A2+g.A3)/2
  a : mill z.a * baseA v ≤ g.aMean
  c₁ : mill z.c₁ * baseC v ≤ (g.C1+g.C2)/2
  c : mill z.c * baseC v ≤ g.cMean

structure BRatios (g : Chart) (v : ℝ) (z : Levels) : Prop where
  e₁ : mill z.b₀ * baseB v ≤ g.B1+g.wB1
  e₂ : mill z.b₀ * baseB v ≤ g.B1-g.wB1
  e₃ : mill z.b₀ * baseB v ≤ g.B2+g.wB2
  e₄ : mill z.b₀ * baseB v ≤ g.B2-g.wB2
  b₁ : mill z.b₁ * baseB v ≤ g.B1
  b₂ : mill z.b₁ * baseB v ≤ g.B2
  b : mill z.b * baseB v ≤ g.bMean

variable {g : Chart} {v : ℝ}

theorem A1_eq (g : Chart) : g.A1 = 1 + g.p^2 - g.x^2 := by
  unfold A1 p x
  ring

theorem A23_eq (hg : g.Valid) : (g.A2+g.A3)/2 = 1+g.b^2+g.k^2-g.l^2 := by
  unfold A2 A3
  linear_combination -hg.u2

theorem C12_eq (g : Chart) : (g.C1+g.C2)/2 = 2*(g.p^2 + g.x^2) + g.h^2 := by
  unfold C1 C2 x p
  ring

theorem Valid.H_lo (_hg : g.Valid) : g.t^2 ≤ g.H := by
  rw [H_eq]
  linarith only [sq_nonneg g.y,sq_nonneg g.x,sq_nonneg g.d]

theorem Valid.H_gap (hg : g.Valid) : g.H ≤ g.t^2 + 0.00382 := by
  rw [H_eq]
  linarith only [sq_bound hg.y0.le,sq_bound hg.x0,sq_bound hg.d0.le]

theorem Valid.core_t (hg : g.Valid) (hc : g.InZone v .core) :
    v - 0.00382 ≤ g.t^2 ∧ g.t^2 ≤ v + 0.0035 := by
  obtain ⟨hl,hh⟩ := hc
  constructor
  · linarith only [hl,hg.H_gap]
  · rw [H_eq] at hh
    unfold cut₀ at hh
    linarith only [hh,sq_bound hg.x0,sq_nonneg g.y,sq_nonneg g.d]

private theorem flat_ac (hg : g.Valid) (hv : Band v) (h0 : 0 ≤ g.H-v)
    (ht : g.t^2 ≤ v + 0.0035 ∨ v = 1/3) :
    g.ACRatios v Zone.core.levels := by
  have hy := abs_le.mp (mul_bound (show |g.t| ≤ 0.6265 by
    rw [abs_le]; constructor <;> linarith [hg.t_range.1,hg.t_range.2]) hg.y0.le)
  have hp : g.p^2 = g.H + g.t*g.y - (g.x^2+g.d^2)/2 := by
    unfold H t y
    ring
  have hb : g.b^2 = g.H - g.t*g.y - (g.x^2+g.d^2)/2 := by
    unfold H t y
    ring
  have h₂ : 0.98 * baseA v ≤ (g.A2+g.A3)/2 := by
    rw [A23_eq hg, hb, baseA]
    linarith only [hy.2,hv.lo,h0,sq_bound hg.x0,sq_bound hg.d0.le,
      sq_bound hg.l0,sq_nonneg g.k]
  constructor
  · rw [A1_eq, hp]
    norm_num [mill, Zone.levels, baseA]
    linarith only [hy.1,hv.lo,h0,sq_bound hg.x0,sq_bound hg.d0.le]
  · norm_num [mill, Zone.levels]
    unfold baseA at *
    linarith only [h₂,splitA' g,(abs_le.mp hg.j0).1,hv.lo]
  · norm_num [mill,Zone.levels]; linarith only [h₂]
  · rw [meanA hg]
    norm_num [mill, Zone.levels, baseA]
    linarith only [hv.lo,h0,hg.L_hi]
  · rw [C12_eq, hp]
    norm_num [mill, Zone.levels, baseC]
    have hty : -(0.025*g.t) ≤ g.t*g.y := by
      nlinarith only [hg.t_range.1,(abs_lt.mp hg.y0).1]
    have hm : 0.025*g.t + 0.03^2/2 ≤ 0.052*v := by
      rcases ht with ht|ht
      · nlinarith only [hv.lo,ht,sq_nonneg (g.t - 0.5)]
      · linarith only [ht,hg.t_range.2]
    linarith only [h0,hty,hm,sq_nonneg g.x,sq_nonneg g.h,sq_bound hg.d0.le]
  · rw [meanC]
    norm_num [mill, Zone.levels, baseC, C0]
    linarith only [hv.lo,h0,sq_bound hg.d0.le,sq_nonneg g.h,sq_nonneg g.k,sq_nonneg g.l]

private theorem low_ac (hg : g.Valid) : g.ACRatios 0.265 Zone.low.levels := by
  have hh : 0.4535^2 ≤ g.H := (pow_le_pow_left₀ (by norm_num) hg.t_range.1 2).trans hg.H_lo
  have hp := pow_le_pow_left₀ (by norm_num) hg.p_range.1 2
  have hb := pow_le_pow_left₀ (by norm_num) hg.blo.le 2
  have ha := A23_eq hg
  have hj := (abs_le.mp hg.j0).1
  have h₁ := splitA' g
  constructor <;> norm_num [mill, Zone.levels, baseA,baseC, A1_eq g, C12_eq g, meanA hg, meanC,C0] <;>
    linarith only [hh,hp,hb,ha,hj,h₁,sq_bound hg.x0,sq_bound hg.l0,sq_bound hg.d0.le,
      hg.L_hi,sq_nonneg g.x,sq_nonneg g.k,sq_nonneg g.h,sq_nonneg g.l]

private theorem near_ac (hg : g.Valid) (ht : 0.50 ≤ g.t) :
    g.ACRatios 0.265 Zone.near.levels := by
  have hh : 0.50^2 ≤ g.H := (pow_le_pow_left₀ (by norm_num) ht 2).trans hg.H_lo
  have hp : 0.4875^2 ≤ g.p^2 := pow_le_pow_left₀ (by norm_num)
    (by linarith [p_eq g,(abs_lt.mp hg.y0).1]) _
  have hb : 0.4875^2 ≤ g.b^2 := pow_le_pow_left₀ (by norm_num)
    (by linarith [b_eq g,(abs_lt.mp hg.y0).2]) _
  have ha := A23_eq hg
  have hj := (abs_le.mp hg.j0).1
  have h₁ := splitA' g
  constructor <;> norm_num [mill, Zone.levels, baseA,baseC, A1_eq g, C12_eq g, meanA hg, meanC,C0] <;>
    linarith only [hh,hp,hb,ha,hj,h₁,sq_bound hg.x0,sq_bound hg.l0,sq_bound hg.d0.le,
      hg.L_hi,sq_nonneg g.x,sq_nonneg g.k,sq_nonneg g.h,sq_nonneg g.l]

theorem ac_ratios (hg : g.Valid) (hv : Band v) {z : Zone} (hz : g.InZone v z) :
    g.ACRatios v z.levels := by
  have h₀ : 0 ≤ g.cut₀ := by unfold cut₀; positivity
  cases z with
  | core => exact flat_ac hg hv hz.1 (.inl (hg.core_t hz).2)
  | low => obtain ⟨rfl,_⟩ := hz; exact low_ac hg
  | near => obtain ⟨rfl,_,ht⟩ := hz; exact near_ac hg ht
  | high =>
    obtain ⟨he,h,_⟩ := hz
    obtain ⟨a,b,c,d,e,f⟩ := flat_ac hg hv (h₀.trans h) (.inr he)
    exact ⟨a,b,c,d,e,f⟩
  | far =>
    obtain ⟨he,h⟩ := hz
    obtain ⟨a,b,c,d,e,f⟩ := flat_ac hg hv (by linarith) (.inr he)
    exact ⟨a,b,c,d,e,f⟩

end Chart

end Sphere.Proofs.M730Work
