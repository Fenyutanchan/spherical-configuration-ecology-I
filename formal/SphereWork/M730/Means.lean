import SphereWork.M730.Edges
import SphereWork.M730.Prism

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Chart
variable (g : Chart)

/- The four rows correspond to the four reference inner products. In the
first row there are two more levels of averaging, reflecting the exact
multiplicities of the two outer pairs. -/
def L := g.x^2 + (g.d^2 - g.k^2 + g.l^2)/2
def Y := g.t*g.y + (-g.x^2 - g.k^2 + g.l^2)/2
def B0 := (g.x^2 + g.y^2 + g.d^2 - g.h*g.k)/2
def C0 := g.h^2/2 + g.k^2 + g.l^2 - g.d^2
def Q := q/4 * (g.h^2 + 2*g.k^2 + 2*g.l^2) +
  q/2 * ((g.ρ + 2*q*g.ζ)^2 + (g.S - 2*q*g.M)^2)

def db := -g.b*g.x + g.h*g.k/2 + (g.m*g.s - g.r*g.u)/2
def dc := 2*g.p*g.x - g.h^2/2
def dy := 2*g.t*g.y + g.x^2 + g.h^2/2 - g.k^2 - g.l^2

def VA := (g.s*g.h)^2/2 + 4*g.Z^2 + 2*g.j^2 + g.Y^2
def VB := (g.wB1^2 + g.wB2^2)/2
def aMean := (g.A1 + (g.A2 + g.A3)/2)/2
def bMean := (g.B1 + g.B2)/2
def cMean := ((g.C1 + g.C2)/2 + g.C3)/2
def dMean := (g.D1 + g.D2)/2

variable {g}

theorem meanA (hg : g.Valid) : g.aMean = 1 + g.H - g.L := by
  unfold aMean A1 A2 A3 H L p x
  linear_combination - hg.u2 / 2

theorem splitA (hg : g.Valid) : (g.A1 - (g.A2 + g.A3)/2)/2 = g.Y := by
  unfold A1 A2 A3 Y t y p x
  linear_combination hg.u2 / 2

theorem splitA' (g : Chart) : (g.A2 - g.A3)/2 = 2*g.j := by
  unfold A2 A3 j
  ring

theorem meanC (g : Chart) : g.cMean = 2*g.H + g.C0 := by
  unfold cMean C1 C2 C3 H C0 p x
  ring

theorem splitC (g : Chart) : (g.C1 - g.C2)/2 = 2*g.dc := by
  unfold C1 C2 dc p x
  ring

theorem splitC' (g : Chart) : ((g.C1 + g.C2)/2 - g.C3)/2 = g.dy := by
  unfold C1 C2 C3 dy t y p x
  ring

theorem splitB (g : Chart) : (g.B1 - g.B2)/2 = g.db := by
  unfold B1 B2 db x
  ring

theorem q_balance (hg : g.Valid) :
    g.Q = q*(1-g.H) - (g.m*g.s + g.r*g.u)/2 := by
  unfold Q ρ S ζ M H p x
  linear_combination (q/4) * hg.s2 + (q/4) * hg.r2 + (q/2) * hg.u2 +
    (q * (g.m^2 + g.u^2) - (g.m*g.s + g.r*g.u)) * qsq

theorem meanB (hg : g.Valid) :
    g.bMean = baseB g.H + g.B0 - g.Q := by
  rw [q_balance hg]
  unfold bMean B1 B2 baseB B0 H y p x
  ring

theorem meanD (hg : g.Valid) :
    g.dMean = baseD g.H + g.B0 + g.Q := by
  rw [q_balance hg]
  unfold dMean D1 D2 baseD B0 H y p x
  ring

theorem squaresA (hg : g.Valid) (v : ℝ) :
    g.blockA (fun z => (z-v)^2) = (g.aMean-v)^2 + g.VA := by
  unfold blockA avg VA aMean
  rw [← splitA hg, show g.j = ((g.A2 - g.A3)/2)/2 by rw [splitA']; ring]
  unfold wA1 wA2
  ring

theorem linearA (g : Chart) : g.blockA id = g.aMean := by
  unfold blockA avg aMean
  simp only [id]
  ring

end Chart

end Sphere.Proofs.M730Work
