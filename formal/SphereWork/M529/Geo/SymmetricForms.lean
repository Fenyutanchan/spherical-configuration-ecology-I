import SphereTasks.Part5
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks

noncomputable section

/-- On (x,y,-x-y), permutation-symmetric linear terms vanish. -/
lemma symmetricLinear {P : ℝ → ℝ → ℝ} {a b : ℝ}
    (hpoly : ∀ x y, P x y = a*x+b*y)
    (h01 : ∀ x y, P x y = P y x)
    (h12 : ∀ x y, P x y = P x (-x-y)) :
    ∀ x y, P x y = 0 := by
  have hAB := h01 1 0
  have hB := h12 1 0
  simp only [hpoly] at hAB hB
  norm_num at hAB hB
  have ha : a = 0 := by linarith only [hAB,hB]
  have hb : b = 0 := by linarith only [hAB,hB]
  intro x y
  simp [hpoly,ha,hb]

/-- Only the square-sum survives in degree two; its value on (2,-1,-1) is six. -/
lemma symmetricQuadratic {P : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hpoly : ∀ x y, P x y = a*x^2+b*x*y+c*y^2)
    (h01 : ∀ x y, P x y = P y x)
    (h12 : ∀ x y, P x y = P x (-x-y)) :
    ∀ x y, P x y = P 2 (-1)/6*(x^2+y^2+(-x-y)^2) := by
  have hAC := h01 1 0
  have hBC := h12 1 0
  simp only [hpoly] at hAC hBC
  norm_num at hAC hBC
  have hac : a = c := by linarith only [hAC]
  have hbc : b = c := by linarith only [hBC]
  intro x y
  simp only [hpoly, hac, hbc]
  ring

/-- Only the product survives in degree three; its value on (2,-1,-1) is two. -/
lemma symmetricCubic {P : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hpoly : ∀ x y, P x y = a*x^3+b*x^2*y+c*x*y^2+d*y^3)
    (h01 : ∀ x y, P x y = P y x)
    (h12 : ∀ x y, P x y = P x (-x-y)) :
    ∀ x y, P x y = P 2 (-1)/2*(x*y*(-x-y)) := by
  have hAD := h01 1 0
  have hBC := h01 1 2
  have hA := h12 1 0
  simp only [hpoly] at hAD hBC hA
  norm_num at hAD hBC hA
  have had : a = d := by linarith only [hAD]
  have hbc : b = c := by linarith only [hAD, hBC]
  have ha : a = 0 := by linarith only [hAD,hA,hbc]
  have hd : d = 0 := by linarith only [had,ha]
  intro x y
  simp only [hpoly,ha,hd,hbc]
  ring

end

end Sphere.Proofs.M529Work.Geo
