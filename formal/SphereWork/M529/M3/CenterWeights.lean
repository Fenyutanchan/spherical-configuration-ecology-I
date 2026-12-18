import SphereWork.M529.M3.CenterOpt

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity
open Sphere.Proofs.M529Work.Numeric

def cC (s M b y r R : ℝ) : ℝ := -downC s M b y r R / (2 * M + b * y)
def aC (s M b x y r R : ℝ) : ℝ := cC s M b y r R * (2 * b + M * x) - upC s M b x r R

lemma center_weights_pos_at_optSeven (hM521 : M521) {s : ℝ} (hs : 0 < s) :
    ∃ b x y r R, 0 < b ∧ b < 1 ∧ 0 < r ∧ 0 < R ∧
      r ^ 2 = 1 - codeM ^ 2 ∧ R ^ 2 = 1 - b ^ 2 ∧ r * R = 2 * codeM * (1 + b) ∧
      Frame optSeven codeM b r R ∧ x = R / r ∧ y = r / R ∧
      0 < cC s codeM b y r R ∧ 0 < aC s codeM b x y r R := by
  obtain ⟨b, x, y, r, R, hb, hb1, hr, hR, hr2, hR2, hcros, F, Hring, T, hx, hy⟩ := optSeven_data
  have Hring' : Rings optSeven codeM b (R / r) (r / R) := by
    simpa [hx, hy] using Hring
  obtain ⟨a0, b0, ha0, hb0, hforce⟩ := hM521 s hs
  have hc0 : 0 < codeM := by
    have := M517_proved.1.1; linarith
  let u := R / r
  let v := r / R
  have hu : 0 < u := div_pos hR hr
  have hv : 0 < v := div_pos hr hR
  let α := upC s codeM b u r R + a0 - b0 * (2 * b + codeM * u)
  let β := downC s codeM b v r R + b0 * (2 * codeM + b * v)
  have hlin : ∀ w : Points 7, Tangent optSeven w →
      α * northRow optSeven w + β * poleRow optSeven w = 0 := by
    intro w hw
    have hseven := hforce w hw
    unfold sevenForce at hseven
    have hrow := sevenForce_eq_rows optSeven w a0 b0
    have hseven2 : firstVar (softExp s) optSeven w +
        (a0 * northRow optSeven w + b0 * crossRow optSeven w) = 0 := by
      linarith [hseven, hrow]
    have hexp := firstVar_center_ring T Hring' hs hw
    have hcross := Hring'.crossD hw
    rw [hexp, hcross] at hseven2
    dsimp [α, β]
    linear_combination hseven2
  have hind := northRow_poleRow_indep F T hr2 hR2 hr hR hlin
  have hα : α = 0 := hind.1
  have hβ : β = 0 := hind.2
  have hdenpos : 0 < 2 * codeM + b * v := by nlinarith [hc0, hb, hv]
  have hden : 2 * codeM + b * v ≠ 0 := ne_of_gt hdenpos
  have hdown : downC s codeM b v r R = -b0 * (2 * codeM + b * v) := by
    dsimp [β] at hβ
    linarith
  have hup : upC s codeM b u r R = b0 * (2 * b + codeM * u) - a0 := by
    dsimp [α] at hα
    linarith
  have hcpos : 0 < cC s codeM b v r R := by
    unfold cC
    rw [hdown]
    apply div_pos
    · have hpos : 0 < b0 * (2 * codeM + b * v) := mul_pos hb0 hdenpos
      linarith
    · exact hdenpos
  have hapos : 0 < aC s codeM b u v r R := by
    unfold aC
    rw [show cC s codeM b v r R = b0 by
      unfold cC; rw [hdown]; field_simp [hdenpos.ne']]
    rw [hup]
    linarith
  refine ⟨b, u, v, r, R, hb, hb1, hr, hR, hr2, hR2, hcros, F, ?_, ?_, hcpos, hapos⟩
  · simp [u, hx]
  · simp [v, hy]

end Sphere.Proofs.M529Work.M3
