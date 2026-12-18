import SphereWork.M730.Select

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
Uniform estimates used before subdividing by height. Keeping the half
differences ρ, ζ as small quantities avoids estimating two nearby square
roots separately.
-/

theorem sq_bound {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem mul_bound {x y u v : ℝ} (h : |x| ≤ u) (k : |y| ≤ v) :
    |x*y| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem solve_abs {x y s b : ℝ} (hs : 0 < s) (hy : s ≤ y)
    (h : |y*x| ≤ s*b) : |x| ≤ b := by
  rw [abs_mul, abs_of_pos (hs.trans_le hy)] at h
  exact (mul_le_mul_iff_right₀ hs).mp
    ((mul_le_mul_of_nonneg_right hy (abs_nonneg x)).trans h)

theorem abs_term {x a : ℝ} (ha : 0 ≤ a) (hx : x^2 ≤ a^2) : |x| ≤ a := by
  by_contra! h
  rw [← sq_abs x] at hx
  nlinarith only [ha,h,hx]

namespace Chart

def m₀ (g : Chart) := Real.sqrt ((1-g.b^2)/2)
def diff (g : Chart) := 2*q*g.M - g.S
def sm (g : Chart) := 2*g.t*g.y + g.x^2 + g.h^2/2 + g.ρ^2 -
  g.d^2 - g.k^2 - g.l^2 - 2*g.ζ^2

theorem p_eq (g : Chart) : g.p = g.t + g.y/2 := by unfold t y; ring
theorem b_eq (g : Chart) : g.b = g.t - g.y/2 := by unfold t y; ring
theorem H_eq (g : Chart) : g.H = g.t^2 + g.y^2/4 + (g.x^2 + g.d^2)/2 := by
  unfold t y H
  ring

namespace Valid
variable {g : Chart} (hg : g.Valid)
include hg

theorem xy : |g.x| + |g.y| ≤ 0.08 := by
  have ha := abs_lt.mp hg.ba
  have hc := abs_lt.mp hg.bc
  unfold x y p
  rcases le_total 0 ((g.c-g.a)/2) with h|h
  · rw [abs_of_nonneg h, ← le_sub_iff_add_le', abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos h, ← le_sub_iff_add_le', abs_le]
    constructor <;> linarith

theorem x0 : |g.x| ≤ 0.08 := by linarith [hg.xy, abs_nonneg g.y]

theorem xy2 : g.x^2 + 5.4*g.y^2 ≤ 0.0064 := by
  have hx := sq_bound (show |g.x| ≤ 0.08 - |g.y| by linarith [hg.xy])
  have hy := mul_nonneg (abs_nonneg g.y) (sub_nonneg.mpr hg.y0.le)
  rw [← sq_abs g.y]
  nlinarith only [hx,hy]

theorem ha : |g.h| ≤ 0.03 := by rw [abs_of_nonneg hg.hlo]; exact hg.hhi.le

theorem p_range : 0.441 ≤ g.p ∧ g.p ≤ 0.639 := by
  have h := abs_lt.mp hg.y0
  unfold y at h
  constructor <;> linarith [hg.blo, hg.bhi]

theorem t_range : 0.4535 ≤ g.t ∧ g.t ≤ 0.6265 := by
  unfold t
  constructor <;> linarith [hg.blo, hg.bhi, hg.p_range.1, hg.p_range.2]

theorem m₀sq : g.m₀^2 = (1-g.b^2)/2 := by
  apply Real.sq_sqrt
  nlinarith only [hg.blo, hg.bhi]

theorem m₀range : 0.558 ≤ g.m₀ ∧ g.m₀ ≤ 0.626 := by
  have h0 : 0 ≤ g.m₀ := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    nlinarith only [hg.blo,hg.bhi,hg.m₀sq,h0,h]
  · by_contra! h
    nlinarith only [hg.blo,hg.m₀sq,h]

theorem mrange : 0.523 ≤ g.m ∧ g.m ≤ 0.661 := by
  have h : |g.m - g.m₀| ≤ 0.035 := hg.z0.le
  constructor <;> linarith [hg.m₀range.1,hg.m₀range.2,(abs_le.mp h).1,(abs_le.mp h).2]

theorem urange : 0.561 ≤ g.u ∧ g.u ≤ 0.67 := by
  have h : |g.m - g.m₀| ≤ 0.035 := hg.z0.le
  have hm : (g.m₀ - 0.035)^2 ≤ g.m^2 := pow_le_pow_left₀
    (by linarith [hg.m₀range.1]) (by linarith [(abs_le.mp h).1]) 2
  constructor
  · linarith [hg.u₁,hg.u₂]
  · by_contra! hu
    nlinarith only [hu,hg.u2,hg.m₀sq,hm,hg.m₀range.1,hg.m₀range.2,
      sq_nonneg g.d,sq_nonneg g.k,sq_nonneg g.l]

theorem l0 : |g.l| ≤ 0.069 := by
  have hb : |g.b| ≤ 0.614 := by rw [abs_of_pos (by linarith [hg.blo] : 0 < g.b)]; exact hg.bhi.le
  have hm : |g.m| ≤ 0.661 := by rw [abs_of_pos (by linarith [hg.mrange.1] : 0 < g.m)]; exact hg.mrange.2
  apply solve_abs (by norm_num) hg.urange.1
  rw [hg.ul,Z]
  exact (abs_add_le _ _).trans ((add_le_add (mul_bound hb hg.d0.le)
    (mul_bound hm hg.k0.le)).trans (by norm_num))

theorem jsplit : g.j - g.d^2 - (g.k^2 + g.l^2)/2 = (g.m+g.m₀)*g.z := by
  change _ = (g.m+g.m₀)*(g.m-g.m₀)
  unfold j
  linear_combination -hg.u2/2 + hg.m₀sq

theorem j0 : |g.j| ≤ 0.05 := by
  have h : |g.m+g.m₀| ≤ 1.287 := by
    rw [abs_le]
    constructor <;> linarith [hg.mrange.1,hg.mrange.2,hg.m₀range.1,hg.m₀range.2]
  have ha := abs_le.mp (mul_bound h hg.z0.le)
  rw [abs_le]
  constructor <;> linarith only [hg.jsplit,ha.1,ha.2,sq_bound hg.d0.le,sq_bound hg.k0.le,
    sq_bound hg.l0,sq_nonneg g.d,sq_nonneg g.k,sq_nonneg g.l]

theorem Ssq : g.S^2 = 1 - g.p^2 - g.x^2 - g.h^2/2 - g.ρ^2 := by
  unfold S p x ρ
  linear_combination hg.s2/2 + hg.r2/2

theorem Msq : 2*g.M^2 = 1 - g.b^2 - g.d^2 - g.k^2 - g.l^2 - 2*g.ζ^2 := by
  unfold M ζ
  linear_combination hg.u2

theorem Sρ : g.S*g.ρ = g.p*g.x - g.h^2/4 := by
  unfold S ρ p x
  linear_combination hg.r2/4 - hg.s2/4

theorem sm_eq : (g.S+2*q*g.M)*g.diff = g.sm := by
  unfold diff sm
  have h : g.p^2 - g.b^2 = 2*g.t*g.y := by unfold t y; ring
  linear_combination (4*g.M^2)*qsq - hg.Ssq + hg.Msq + h

theorem Mlo : 0.542 ≤ g.M := by
  unfold M
  linarith [hg.mrange.1,hg.urange.1]

theorem ζ0 : |g.ζ| ≤ 0.043 := by
  have h : |g.ζ| ≤ 0.074 := by
    unfold ζ
    rw [abs_le]
    constructor <;> linarith [hg.mrange.1,hg.mrange.2,hg.urange.1,hg.urange.2]
  have hm : |g.m₀ - g.M| ≤ 0.008 := by
    apply solve_abs (y := g.m₀+g.M) (s := 1.10) (by norm_num)
      (by linarith [hg.Mlo,hg.m₀range.1])
    rw [abs_le]
    constructor <;> linarith only [hg.m₀sq, hg.Msq, sq_bound hg.d0.le, sq_bound hg.k0.le,
      sq_bound hg.l0, sq_bound h, sq_nonneg g.d, sq_nonneg g.k, sq_nonneg g.l, sq_nonneg g.ζ]
  have he : g.ζ = g.z + (g.m₀-g.M) := by unfold ζ z m₀ M; ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hg.z0.le hm).trans (by norm_num))

theorem ca_range : (0.386 ≤ g.c ∧ g.c ≤ 0.694) ∧ (0.386 ≤ g.a ∧ g.a ≤ 0.694) := by
  have ha := abs_lt.mp hg.ba
  have hc := abs_lt.mp hg.bc
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hg.blo,hg.bhi]

theorem s_range : 0.716 ≤ g.s ∧ g.s ≤ 0.924 := by
  obtain ⟨lo,hi⟩ := hg.ca_range.1
  constructor <;> by_contra! h <;> nlinarith only [hg.s0,hg.s2,lo,hi,h]

theorem r_range : 0.716 ≤ g.r ∧ g.r ≤ 0.924 := by
  obtain ⟨lo,hi⟩ := hg.ca_range.2
  constructor <;> by_contra! h <;>
    nlinarith only [hg.r0,hg.r2,lo,hi,h,sq_bound hg.ha,sq_nonneg g.h]

theorem Sρ0 : |g.S*g.ρ| ≤ 0.051345 := by
  have hp : |g.p| ≤ 0.639 := by rw [abs_le]; constructor <;> linarith [hg.p_range.1,hg.p_range.2]
  rw [hg.Sρ, abs_le]
  have h := abs_le.mp (mul_bound hp hg.x0)
  constructor <;> linarith only [h.1,h.2,sq_nonneg g.h,sq_bound hg.ha]

theorem Slo : 0.761 ≤ g.S := by
  have hs : 0.716 ≤ g.S := by unfold S; linarith [hg.s_range.1,hg.r_range.1]
  have hr : |g.ρ| ≤ 0.072 := solve_abs (by norm_num) hs (hg.Sρ0.trans (by norm_num))
  by_contra! h
  nlinarith only [hg.Ssq,hg.p_range.1,hg.p_range.2,hs,h,sq_bound hg.x0,
    sq_bound hg.ha,sq_bound hr]

theorem ρ0 : |g.ρ| ≤ 0.068 :=
  solve_abs (by norm_num) hg.Slo (hg.Sρ0.trans (by norm_num))

theorem diff0 : |g.diff| ≤ 0.03 := by
  have h : 1.52 ≤ g.S+2*q*g.M := by
    nlinarith only [qrange.1,hg.Slo,hg.Mlo]
  have ht : |g.t| ≤ 0.6265 := by
    rw [abs_le]; constructor <;> linarith [hg.t_range.1,hg.t_range.2]
  apply solve_abs (by norm_num) h
  rw [hg.sm_eq,sm,abs_le]
  have hs := abs_le.mp (mul_bound ht hg.y0.le)
  constructor <;> linarith only [hs.1,hs.2,sq_bound hg.x0,sq_bound hg.ha,
    sq_bound hg.ρ0,sq_bound hg.d0.le,sq_bound hg.k0.le,sq_bound hg.l0,sq_bound hg.ζ0,
    sq_nonneg g.x,sq_nonneg g.h,sq_nonneg g.ρ,sq_nonneg g.d,sq_nonneg g.k,
    sq_nonneg g.l,sq_nonneg g.ζ]

end Valid
end Chart

end Sphere.Proofs.M730Work
