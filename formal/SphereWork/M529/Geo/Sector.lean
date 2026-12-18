import SphereWork.M529.Geo.GapEdges

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def sectorAngle (x : ℝ) : ℝ := 2*Real.pi/3+x
def sectorDepth (m x : ℝ) : ℝ := gapDepth m (sectorAngle x)
def sectorRadius (m x : ℝ) : ℝ := Real.sqrt (1-sectorDepth m x^2)
def upperRadius (m : ℝ) : ℝ := Real.sqrt (1-m^2)

def sectorUp (m x : ℝ) : ℝ :=
  upperRadius m * upperRadius m * Real.cos (sectorAngle x) + m*m

def sectorNear (m x : ℝ) : ℝ :=
  upperRadius m * sectorRadius m x * Real.cos (sectorAngle x/2) - m*sectorDepth m x

def sectorLower (m x y z : ℝ) : ℝ :=
  sectorDepth m y * sectorDepth m z -
    sectorRadius m y * sectorRadius m z * Real.cos (sectorAngle x/2)

def sectorFar (m x y z : ℝ) : ℝ :=
  -(upperRadius m * sectorRadius m x * Real.cos ((sectorAngle y-sectorAngle z)/2)) -
    m*sectorDepth m x

def sector (f : ℝ → ℝ) (m x y z : ℝ) : ℝ :=
    f (-sectorDepth m x) + f (sectorUp m x) + 2*f (sectorNear m x) +
    f (sectorLower m x y z) + f (sectorFar m x y z)

def gapEnergySym (f : ℝ → ℝ) (m x y z : ℝ) : ℝ :=
  3*f m + sector f m x y z + sector f m y z x + sector f m z x y

lemma sector_comm (f : ℝ → ℝ) (m x y z : ℝ) : sector f m x y z = sector f m x z y := by
  have hcos : Real.cos ((sectorAngle y-sectorAngle z)/2) =
      Real.cos ((sectorAngle z-sectorAngle y)/2) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  have hfar : sectorFar m x y z = sectorFar m x z y := by
    unfold sectorFar
    rw [hcos]
  have hlow : sectorLower m x y z = sectorLower m x z y := by
    unfold sectorLower
    ring
  unfold sector
  rw [hfar, hlow]

lemma gapEnergySym_swap01 (f : ℝ → ℝ) (m x y z : ℝ) :
    gapEnergySym f m x y z = gapEnergySym f m y x z := by
  unfold gapEnergySym
  rw [sector_comm f m y z x, sector_comm f m x y z, sector_comm f m z x y]
  ring

lemma gapEnergySym_swap12 (f : ℝ → ℝ) (m x y z : ℝ) :
    gapEnergySym f m x y z = gapEnergySym f m x z y := by
  unfold gapEnergySym
  rw [sector_comm f m x y z, sector_comm f m y z x, sector_comm f m z x y]
  ring

end

end Sphere.Proofs.M529Work.Geo
