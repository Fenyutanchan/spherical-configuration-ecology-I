import SphereWork.M529.Branch.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Work.M529

private lemma xyz_coord (x y z : ℝ) (k : Fin 3) :
    xyz x y z k = ![x, y, z] k := by
  fin_cases k <;> rfl

private lemma inner_xyz3 (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

lemma optSeven_0_eq : optSeven 0 = xyz 0 0 1 := rfl

lemma optSeven_1_eq : optSeven 1 = polar codeM 0 := rfl

lemma optSeven_3_eq : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  change gapPoints codeM 0 3 = _
  rw [Sphere.Proofs.M529Work.Geo.gapU1]
  simp [Sphere.Proofs.M529Work.Geo.gapAngle]

lemma optSeven_1_coord (k : Fin 3) :
    optSeven 1 k = ![Real.sqrt (1 - codeM ^ 2), 0, codeM] k := by
  rw [optSeven_1_eq]
  unfold polar
  rw [xyz_coord]
  fin_cases k <;> simp [Real.cos_zero, Real.sin_zero]

lemma optSeven_3_coord (k : Fin 3) :
    optSeven 3 k = ![-(Real.sqrt (1 - codeM ^ 2) / 2),
      Real.sqrt (1 - codeM ^ 2) * (Real.sqrt 3 / 2), codeM] k := by
  rw [optSeven_3_eq]
  unfold polar
  rw [xyz_coord]
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  fin_cases k <;> simp [hc, hs] <;> ring

lemma optSeven_coord (k : Fin 3) :
    optSeven 0 k = ![0, 0, 1] k := by
  rw [optSeven_0_eq, xyz_coord]

private lemma linIndep_013 : LinearIndependent ℝ (fun i : Fin 3 => optSeven (![0, 1, 3] i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let r := Real.sqrt (1 - codeM ^ 2)
  have h1m : 0 < 1 - codeM ^ 2 := by
    nlinarith [codeM_pos_local, codeM_quarter_local, sq_nonneg codeM]
  have hr2 : r ^ 2 = 1 - codeM ^ 2 := Real.sq_sqrt h1m.le
  have hrpos : 0 < r := Real.sqrt_pos.mpr h1m
  have hx : optSeven 0 0 = 0 := by rw [optSeven_coord]; rfl
  have hy : optSeven 0 1 = 0 := by rw [optSeven_coord]; rfl
  have hz : optSeven 0 2 = 1 := by rw [optSeven_coord]; rfl
  have h1x : optSeven 1 0 = r := by rw [optSeven_1_coord]; rfl
  have h1y : optSeven 1 1 = 0 := by rw [optSeven_1_coord]; rfl
  have h1z : optSeven 1 2 = codeM := by rw [optSeven_1_coord]; rfl
  have h3x : optSeven 3 0 = -(r / 2) := by
    rw [optSeven_3_coord]; simp [r]
  have h3y : optSeven 3 1 = r * (Real.sqrt 3 / 2) := by
    rw [optSeven_3_coord]; simp [r]
  have h3z : optSeven 3 2 = codeM := by rw [optSeven_3_coord]; simp [r]
  have comp (k : Fin 3) : ∑ i : Fin 3, g i * optSeven (![0, 1, 3] i) k = 0 := by
    have hk := congrArg (fun v : E => v k) hg
    simpa [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hk
  have hz0 := comp 2
  have hx0 := comp 0
  have hy0 := comp 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz0 hx0 hy0
  simp only [hx, hy, hz, h1x, h1y, h1z, h3x, h3y, h3z] at hz0 hx0 hy0
  have hc : g 2 = 0 := by
    have : g 2 * (r * (Real.sqrt 3 / 2)) = 0 := by linarith
    have hpos : r * (Real.sqrt 3 / 2) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right hpos
  have hb : g 1 = 0 := by
    rw [hc] at hx0
    have : g 1 * r = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hrpos.ne'
  have ha : g 0 = 0 := by
    rw [hb, hc] at hz0
    simpa using hz0
  intro i
  fin_cases i <;> simp [ha, hb, hc]

/-- A seven-point configuration is full rank if three of its points are linearly independent. -/
lemma fullRank_of_three {X : Points 7} {b : Fin 3 → Fin 7}
    (h : LinearIndependent ℝ (fun i : Fin 3 => X (b i))) : FullRank X := by
  have htop : Submodule.span ℝ (Set.range (fun i : Fin 3 => X (b i))) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp [E])
  unfold FullRank
  apply top_unique
  rw [← htop]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)

lemma optSeven_fullRank : FullRank optSeven :=
  fullRank_of_three linIndep_013

private lemma continuous_coords (b : Fin 3 → Fin 7) :
    Continuous (fun X : Points 7 => fun i : Fin 3 => X (b i)) := by
  fun_prop

lemma fullRank_eventually_near : ∀ᶠ X in 𝓝 optSeven, FullRank X := by
  have hli : ∀ᶠ Y in 𝓝 (fun i : Fin 3 => optSeven (![0, 1, 3] i)),
      LinearIndependent ℝ Y :=
    LinearIndependent.eventually linIndep_013
  have hcont : Continuous (fun X : Points 7 => fun i : Fin 3 => X (![0, 1, 3] i)) :=
    continuous_coords ![0, 1, 3]
  filter_upwards [hcont.continuousAt.tendsto.eventually hli] with X hX
  exact fullRank_of_three hX

lemma centerZ_fullRank :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), FullRank (centerZ δ) :=
  centerZ_tendsto.eventually fullRank_eventually_near

lemma vertexZ_fullRank :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), FullRank (vertexZ δ) :=
  vertexZ_tendsto.eventually fullRank_eventually_near

end Sphere.Work.M529
