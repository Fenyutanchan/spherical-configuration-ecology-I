import SphereWork.M730.Expand

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Chart
variable (g : Chart)

def A1 := 1 + g.c*g.a
def wA1 := g.s*g.h
def A2 := 2 - 2*(g.u^2+g.l^2)
def wA2 := 4*g.Z
def A3 := 2 - 2*(g.m^2+g.d^2+g.l^2)
def B1 := 1 - g.b*g.c + g.m*g.s
def wB1 := g.c*g.d - g.s*g.k
def B2 := 1 - g.a*g.b - g.h*g.k + g.r*g.u
def wB2 := g.a*g.d + g.m*g.h + g.r*g.l
def C1 := 2*g.c^2
def C2 := 2*(g.a^2 + g.h^2)
def C3 := 2*(g.b^2 + g.k^2 + g.l^2)
def D1 := 1 - g.b*g.c - g.m*g.s
def wD1 := g.c*g.d + g.s*g.k
def D2 := 1 - g.a*g.b - g.h*g.k - g.r*g.u
def wD2 := g.a*g.d + g.m*g.h - g.r*g.l

def avg (f : ℝ → ℝ) (c t : ℝ) := (f (c+t) + f (c-t)) / 2

def blockA (f : ℝ → ℝ) :=
  (avg f g.A1 g.wA1 + (avg f g.A2 g.wA2 + f g.A3) / 2) / 2
def blockB (f : ℝ → ℝ) :=
  (avg f g.B1 g.wB1 + avg f g.B2 g.wB2) / 2
def blockC (f : ℝ → ℝ) :=
  ((f g.C1 + f g.C2) / 2 + f g.C3) / 2
def blockD (f : ℝ → ℝ) :=
  (avg f g.D1 g.wD1 + avg f g.D2 g.wD2) / 2

variable {g}

theorem edge01 (q : g.Valid) : 1 + ⟪g.pts 0,g.pts 1⟫ = g.C1 := by
  simp [pts, inner_xyz, C1]
  linear_combination -q.s2

theorem edge02 {g : Chart} : 1 + ⟪g.pts 0,g.pts 2⟫ = g.A1 + g.wA1 := by
  simp [pts, inner_xyz, A1, wA1]
  ring

theorem edge03 {g : Chart} : 1 + ⟪g.pts 0,g.pts 3⟫ = g.A1 + g.wA1 := by
  simp [pts, inner_xyz, A1, wA1]
  ring

theorem edge04 {g : Chart} : 1 + ⟪g.pts 0,g.pts 4⟫ = g.B1 + g.wB1 := by
  simp [pts, inner_xyz, B1, wB1]
  ring

theorem edge05 {g : Chart} : 1 + ⟪g.pts 0,g.pts 5⟫ = g.B1 + g.wB1 := by
  simp [pts, inner_xyz, B1, wB1]
  ring

theorem edge06 {g : Chart} : 1 + ⟪g.pts 0,g.pts 6⟫ = g.D1 - g.wD1 := by
  simp [pts, inner_xyz, D1, wD1]
  ring

theorem edge07 {g : Chart} : 1 + ⟪g.pts 0,g.pts 7⟫ = g.D1 - g.wD1 := by
  simp [pts, inner_xyz, D1, wD1]
  ring

theorem edge12 {g : Chart} : 1 + ⟪g.pts 1,g.pts 2⟫ = g.A1 - g.wA1 := by
  simp [pts, inner_xyz, A1, wA1]
  ring

theorem edge13 {g : Chart} : 1 + ⟪g.pts 1,g.pts 3⟫ = g.A1 - g.wA1 := by
  simp [pts, inner_xyz, A1, wA1]
  ring

theorem edge14 {g : Chart} : 1 + ⟪g.pts 1,g.pts 4⟫ = g.D1 + g.wD1 := by
  simp [pts, inner_xyz, D1, wD1]
  ring

theorem edge15 {g : Chart} : 1 + ⟪g.pts 1,g.pts 5⟫ = g.D1 + g.wD1 := by
  simp [pts, inner_xyz, D1, wD1]
  ring

theorem edge16 {g : Chart} : 1 + ⟪g.pts 1,g.pts 6⟫ = g.B1 - g.wB1 := by
  simp [pts, inner_xyz, B1, wB1]
  ring

theorem edge17 {g : Chart} : 1 + ⟪g.pts 1,g.pts 7⟫ = g.B1 - g.wB1 := by
  simp [pts, inner_xyz, B1, wB1]
  ring

theorem edge23 (q : g.Valid) : 1 + ⟪g.pts 2,g.pts 3⟫ = g.C2 := by
  simp [pts, inner_xyz, C2]
  linear_combination -q.r2

theorem edge24 {g : Chart} : 1 + ⟪g.pts 2,g.pts 4⟫ = g.B2 + g.wB2 := by
  simp [pts, inner_xyz, B2, wB2]
  ring

theorem edge25 {g : Chart} : 1 + ⟪g.pts 2,g.pts 5⟫ = g.D2 + g.wD2 := by
  simp [pts, inner_xyz, D2, wD2]
  ring

theorem edge26 {g : Chart} : 1 + ⟪g.pts 2,g.pts 6⟫ = g.B2 - g.wB2 := by
  simp [pts, inner_xyz, B2, wB2]
  ring

theorem edge27 {g : Chart} : 1 + ⟪g.pts 2,g.pts 7⟫ = g.D2 - g.wD2 := by
  simp [pts, inner_xyz, D2, wD2]
  ring

theorem edge34 {g : Chart} : 1 + ⟪g.pts 3,g.pts 4⟫ = g.D2 + g.wD2 := by
  simp [pts, inner_xyz, D2, wD2]
  ring

theorem edge35 {g : Chart} : 1 + ⟪g.pts 3,g.pts 5⟫ = g.B2 + g.wB2 := by
  simp [pts, inner_xyz, B2, wB2]
  ring

theorem edge36 {g : Chart} : 1 + ⟪g.pts 3,g.pts 6⟫ = g.D2 - g.wD2 := by
  simp [pts, inner_xyz, D2, wD2]
  ring

theorem edge37 {g : Chart} : 1 + ⟪g.pts 3,g.pts 7⟫ = g.B2 - g.wB2 := by
  simp [pts, inner_xyz, B2, wB2]
  ring

theorem edge45 (q : g.Valid) : 1 + ⟪g.pts 4,g.pts 5⟫ = g.A2 - g.wA2 := by
  have hz := q.ul
  unfold Z at hz
  simp [pts, inner_xyz, A2, wA2, Z]
  linear_combination q.u2 - 2 * hz

theorem edge46 (q : g.Valid) : 1 + ⟪g.pts 4,g.pts 6⟫ = g.A3 := by
  simp [pts, inner_xyz, A3]
  linear_combination q.u2

theorem edge47 (q : g.Valid) : 1 + ⟪g.pts 4,g.pts 7⟫ = g.C3 := by
  simp [pts, inner_xyz, C3]
  linear_combination -q.u2

theorem edge56 (q : g.Valid) : 1 + ⟪g.pts 5,g.pts 6⟫ = g.C3 := by
  simp [pts, inner_xyz, C3]
  linear_combination -q.u2

theorem edge57 (q : g.Valid) : 1 + ⟪g.pts 5,g.pts 7⟫ = g.A3 := by
  simp [pts, inner_xyz, A3]
  linear_combination q.u2

theorem edge67 (q : g.Valid) : 1 + ⟪g.pts 6,g.pts 7⟫ = g.A2 + g.wA2 := by
  have hz := q.ul
  unfold Z at hz
  simp [pts, inner_xyz, A2, wA2, Z]
  linear_combination q.u2 + 2 * hz

theorem grouped (q : g.Valid) (f : ℝ → ℝ) :
    Energy (dot (fun x => f (1+x))) g.pts =
      8*g.blockA f + 8*g.blockB f + 4*g.blockC f + 8*g.blockD f := by
  rw [expand8, edge01 q, edge02, edge03, edge04, edge05,
    edge06, edge07, edge12, edge13, edge14, edge15,
    edge16, edge17, edge23 q, edge24, edge25, edge26,
    edge27, edge34, edge35, edge36, edge37, edge45 q,
    edge46 q, edge47 q, edge56 q, edge57 q, edge67 q]
  unfold blockA blockB blockC blockD avg
  ring

end Chart

end Sphere.Proofs.M730Work
