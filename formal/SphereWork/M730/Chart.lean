import SphereWork.M730.Gains
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- Coordinates of §10.4.3, including the average and half difference of the
two outer radii. We use l for the half difference. -/
structure Chart where
  c : ℝ
  a : ℝ
  b : ℝ
  m : ℝ
  h : ℝ
  k : ℝ
  d : ℝ
  s : ℝ
  r : ℝ
  u : ℝ
  l : ℝ

namespace Chart
variable (g : Chart)

def pts : Points 8 :=
  ![xyz g.c g.s 0, xyz g.c (-g.s) 0, xyz g.a g.h g.r, xyz g.a g.h (-g.r),
    xyz (-g.b+g.d) (g.m-g.k) (g.u+g.l), xyz (-g.b+g.d) (g.m-g.k) (-(g.u+g.l)),
    xyz (-g.b-g.d) (-g.m-g.k) (g.u-g.l), xyz (-g.b-g.d) (-g.m-g.k) (-(g.u-g.l))]

def p := (g.c + g.a) / 2
def x := (g.c - g.a) / 2
def y := g.p - g.b
def z := g.m - Real.sqrt ((1-g.b^2)/2)
def Z := g.b*g.d + g.m*g.k
def t := (g.p + g.b) / 2
def S := (g.s + g.r) / 2
def M := (g.m + g.u) / 2
def ρ := (g.r - g.s) / 2
def ζ := (g.m - g.u) / 2
def j := (g.m^2 - g.u^2 + g.d^2) / 2
def H := (g.p^2 + g.x^2 + g.b^2 + g.d^2) / 2
def W := -2*g.p*g.x + 2*g.j - g.d^2 + g.h^2 + g.k^2 - g.l^2
def J := g.a*g.h + 2*g.b*g.k + 2*g.m*g.d
def piErr := g.y^2/6 + (g.h-2*g.k)^2/24 + (g.W^2 + g.J^2)/12

def read (c a b m h k d : ℝ) : Chart :=
  let u₁ := Real.sqrt (1 - (-b+d)^2 - (m-k)^2)
  let u₂ := Real.sqrt (1 - (-b-d)^2 - (-m-k)^2)
  ⟨c,a,b,m,h,k,d,rimRadius c,Real.sqrt (1-a^2-h^2),(u₁+u₂)/2,(u₁-u₂)/2⟩

theorem read_pts (c a b m h k d : ℝ) :
    (read c a b m h k d).pts = twoFixed c a b m h k d := by
  simp only [pts, read, twoFixed, pairPoint, pairBack]
  rw [show ∀ x y : ℝ, (x+y)/2 + (x-y)/2 = x by intros; ring,
    show ∀ x y : ℝ, (x+y)/2 - (x-y)/2 = y by intros; ring]

theorem inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x*u + y*v + z*w := by
  simp [xyz, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem unit_xyz {x y z : ℝ} (h : ‖xyz x y z‖ = 1) :
    x^2 + y^2 + z^2 = 1 := by
  have hu := real_inner_self_eq_norm_sq (xyz x y z)
  rw [inner_xyz, h] at hu
  linarith

structure Valid : Prop where
  s2 : g.c^2 + g.s^2 = 1
  r2 : g.a^2 + g.h^2 + g.r^2 = 1
  u2 : g.b^2 + g.m^2 + g.d^2 + g.k^2 + g.u^2 + g.l^2 = 1
  ul : g.u*g.l = g.Z
  s0 : 0 ≤ g.s
  r0 : 0 ≤ g.r
  u₁ : 0.561 < g.u + g.l
  u₂ : 0.561 < g.u - g.l
  blo : 0.466 < g.b
  bhi : g.b < 0.614
  hlo : 0 ≤ g.h
  hhi : g.h < 0.03
  d0 : |g.d| < 0.03
  k0 : |g.k| < 0.03
  bc : |g.b-g.c| < 0.08
  ba : |g.b-g.a| < 0.08
  y0 : |g.y| < 0.025
  z0 : |g.z| < 0.035

private theorem radius_lt {x y z : ℝ} (hn : x^2 + y^2 + z^2 = 1) (hz : 0 ≤ z)
    (hm : ⟪xyz x y z, xyz x y (-z)⟫ < 0.370) : 0.561 < z := by
  rw [inner_xyz] at hm
  by_contra! hc
  have := mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ 0.561 + z)
  linarith

private theorem chart_rad (hc : Configuration g.pts) (hm : MaxLt g.pts 0.370)
    (hs : 0 ≤ g.s) (hr : 0 ≤ g.r) (hp : 0 ≤ g.u + g.l) (hn : 0 ≤ g.u - g.l)
    (h₀ : 0.466 < g.b) (h₁ : g.b < 0.614) (h₂ : 0 ≤ g.h) (h₃ : g.h < 0.03)
    (hd : |g.d| < 0.03) (hk : |g.k| < 0.03) (hbc : |g.b-g.c| < 0.08)
    (hba : |g.b-g.a| < 0.08) (hy : |g.c+g.a-2*g.b| < 0.05)
    (hz : |g.z| < 0.035) : g.Valid := by
  have fs := unit_xyz (x := g.c) (y := g.s) (z := 0) (hc.2 0)
  have fr := unit_xyz (x := g.a) (y := g.h) (z := g.r) (hc.2 2)
  have fp := unit_xyz (x := -g.b+g.d) (y := g.m-g.k) (z := g.u+g.l) (hc.2 4)
  have fn := unit_xyz (x := -g.b-g.d) (y := -g.m-g.k) (z := g.u-g.l) (hc.2 6)
  refine ⟨?_,fr,?_,?_,hs,hr,radius_lt fp hp (hm 4 5 (by decide)),
    radius_lt fn hn (hm 6 7 (by decide)),h₀,h₁,h₂,h₃,hd,hk,hbc,hba,?_,hz⟩
  · simpa using fs
  · linear_combination fp / 2 + fn / 2
  · unfold Z
    linear_combination fp / 4 - fn / 4
  · unfold y p
    rw [abs_lt] at hy ⊢
    constructor <;> linarith only [hy.1,hy.2]

theorem read_valid (c a b m h k d : ℝ) (hc : Configuration (twoFixed c a b m h k d))
    (hn : twoNarrow c a b m h k d) : (read c a b m h k d).Valid := by
  obtain ⟨hm,h₀,h₁,h₂,h₃,hd,hk,hbc,hba,hy,hz⟩ := hn
  rw [← read_pts] at hc hm
  refine chart_rad _ hc hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
    h₀ h₁ h₂ h₃ hd hk hbc hba hy hz
  · simp only [read]
    rw [show ∀ x y : ℝ, (x+y)/2 + (x-y)/2 = x by intros; ring]
    exact Real.sqrt_nonneg _
  · simp only [read]
    rw [show ∀ x y : ℝ, (x+y)/2 - (x-y)/2 = y by intros; ring]
    exact Real.sqrt_nonneg _

end Chart

end Sphere.Proofs.M730Work
