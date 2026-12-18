import SphereWork.M730.Domain
import SphereWork.M730.Aggregate

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


theorem qlo : 0.70710 ≤ q := by linarith [qrange.1]
theorem qhi : q ≤ 0.70711 := by linarith [qrange.2]
theorem qpos : 0 < q := by linarith [qlo]

theorem Band.blo {v : ℝ} (h : Band v) : 1.138 ≤ baseB v := by
  unfold baseB
  nlinarith only [h.hi,qlo]

namespace Chart
variable {g : Chart}

theorem splitζ (g : Chart) : 2*g.M*g.ζ = g.j - g.d^2/2 := by
  unfold M ζ j
  ring

theorem db_eq (hg : g.Valid) :
    g.db = -g.t*g.x + g.x*g.y/2 + g.h*g.k/2 - g.diff*g.ζ +
      q * (-g.t*g.x - g.x*g.y/2 + g.j + g.h^2/4 - g.d^2/2 - g.diff*g.ρ) := by
  have h : g.db = -g.b*g.x + g.h*g.k/2 + g.S*g.ζ - g.M*g.ρ := by
    unfold db S ζ M ρ
    ring
  rw [h, diff]
  linear_combination -g.x * (b_eq g) - q * hg.Sρ - q * g.x * (p_eq g) +
    q * (splitζ g) + 2*g.M*g.ρ * qsq

theorem sumρ (hg : g.Valid) :
    g.S*(g.ρ + 2*q*g.ζ) =
      g.p*g.x - g.h^2/4 + g.j - g.d^2/2 - 2*q*g.diff*g.ζ := by
  unfold diff
  linear_combination hg.Sρ + splitζ g + 4*g.M*g.ζ * qsq

theorem Q_lower (g : Chart) : 0 ≤ g.B0 + g.Q := by
  have hq := qpos
  have hp : 0 ≤ q/2*((g.ρ + 2*q*g.ζ)^2 + (g.S - 2*q*g.M)^2) := by positivity
  unfold B0 Q
  linear_combination hp + sq_nonneg g.x/2 + sq_nonneg g.y/2 +
    sq_nonneg g.d/2 + q/2 * sq_nonneg g.l + q/4 * sq_nonneg (g.h-2*q*g.k)
    - (g.h*g.k-q*g.k^2)*qsq

namespace Valid
variable (hg : g.Valid)
include hg

theorem L_hi : g.L ≤ 0.00924 := by
  unfold L
  linarith only [sq_bound hg.x0,sq_bound hg.d0.le,sq_bound hg.l0,sq_nonneg g.k]

theorem cut_hi : g.cut₀ ≤ 0.007 := by
  unfold cut₀
  linarith only [sq_bound hg.x0,sq_bound hg.d0.le]

theorem H_hi : g.H ≤ 0.3964 := by
  rw [H_eq]
  nlinarith only [hg.t_range.1,hg.t_range.2,sq_bound hg.x0,
    sq_bound hg.d0.le,sq_bound hg.y0.le]

private theorem q_upper {r : ℝ} (hρ : |g.ρ| ≤ r) :
    g.Q - g.B0 + g.x^2/2 ≤ 0.17678*(0.03^2 + 2*0.03^2 + 2*0.069^2) +
      0.35356*((r + 1.41422*0.043)^2 + 0.03^2) + 0.00045 := by
  have hq : |2*q| ≤ 1.41422 := by
    rw [abs_of_pos (mul_pos (by norm_num) qpos)]
    linarith [qhi]
  have he := (abs_add_le _ _).trans (add_le_add hρ (mul_bound hq hg.ζ0))
  have hd : (g.S - 2*q*g.M)^2 ≤ 0.03^2 := by
    rw [← neg_sq,neg_sub]
    exact sq_bound hg.diff0
  have hk := (abs_le.mp (mul_bound hg.ha hg.k0.le)).2
  have h₁ : q/4 * (g.h^2 + 2*g.k^2 + 2*g.l^2) ≤
      0.17678*(0.03^2 + 2*0.03^2 + 2*0.069^2) :=
    mul_le_mul (by linarith [qhi])
      (by linarith only [sq_bound hg.ha,sq_bound hg.k0.le,sq_bound hg.l0])
      (by positivity) (by norm_num)
  have h₂ : q/2*((g.ρ + 2*q*g.ζ)^2 + (g.S - 2*q*g.M)^2) ≤
      0.35356*((r + 1.41422*0.043)^2 + 0.03^2) :=
    mul_le_mul (by linarith [qhi]) (add_le_add (sq_bound he) hd)
      (by positivity) (by norm_num)
  unfold Q B0
  linarith only [h₁,h₂,hk,sq_nonneg g.y,sq_nonneg g.d]

theorem bLoss : g.Q - g.B0 ≤ 0.0078 := by
  rcases le_total |g.x| 0.05 with hx|hx
  · have hp : |g.p| ≤ 0.639 := by rw [abs_le]; constructor <;> linarith [hg.p_range.1,hg.p_range.2]
    have hρ : |g.ρ| ≤ 0.043 := by
      apply solve_abs (by norm_num) hg.Slo
      rw [hg.Sρ,abs_le]
      have h := abs_le.mp (mul_bound hp hx)
      constructor <;> linarith only [h.1,h.2,sq_nonneg g.h,sq_bound hg.ha]
    linarith only [hg.q_upper hρ,sq_nonneg g.x]
  · have hs := pow_le_pow_left₀ (by norm_num) hx 2
    rw [sq_abs] at hs
    linarith only [hg.q_upper hg.ρ0,hs]

theorem db_hi : |g.db| ≤ 0.135 := by
  have hb : |g.b| ≤ 0.614 := by rw [abs_le]; constructor <;> linarith [hg.blo,hg.bhi]
  have hs : |g.S| ≤ 0.924 := by
    unfold S
    rw [abs_le]
    constructor <;> linarith [hg.s_range.1,hg.s_range.2,hg.r_range.1,hg.r_range.2]
  have hm : |g.M| ≤ 0.666 := by
    unfold M
    rw [abs_le]
    constructor <;> linarith [hg.mrange.1,hg.mrange.2,hg.urange.1,hg.urange.2]
  have h : g.db = -(g.b*g.x) + g.h*g.k/2 + g.S*g.ζ - g.M*g.ρ := by
    unfold db S ζ M ρ
    ring
  have h₁ := abs_le.mp (mul_bound hb hg.x0)
  have h₂ := abs_le.mp (mul_bound hg.ha hg.k0.le)
  have h₃ := abs_le.mp (mul_bound hs hg.ζ0)
  have h₄ := abs_le.mp (mul_bound hm hg.ρ0)
  rw [h,abs_le]
  constructor <;> linarith

theorem wB_hi : |g.wB1| ≤ 0.106 ∧ |g.wB2| ≤ 0.106 := by
  have hc : |g.c| ≤ 0.694 := by rw [abs_le]; constructor <;> linarith [hg.ca_range.1.1,hg.ca_range.1.2]
  have ha : |g.a| ≤ 0.694 := by rw [abs_le]; constructor <;> linarith [hg.ca_range.2.1,hg.ca_range.2.2]
  have hs : |g.s| ≤ 0.924 := by rw [abs_of_nonneg hg.s0]; exact hg.s_range.2
  have hr : |g.r| ≤ 0.924 := by rw [abs_of_nonneg hg.r0]; exact hg.r_range.2
  have hm : |g.m| ≤ 0.661 := by rw [abs_le]; constructor <;> linarith [hg.mrange.1,hg.mrange.2]
  constructor
  · exact (abs_sub _ _).trans ((add_le_add (mul_bound hc hg.d0.le)
      (mul_bound hs hg.k0.le)).trans (by norm_num))
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (mul_bound ha hg.d0.le) (mul_bound hm hg.ha)))
      (mul_bound hr hg.l0)).trans (by norm_num))

end Valid
end Chart

end Sphere.Proofs.M730Work
