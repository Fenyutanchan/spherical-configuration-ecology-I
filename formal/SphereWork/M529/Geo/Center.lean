import SphereTasks.Part5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

/- The root isolation, polar coordinate identities, and six center angles adapt the
   upstream M517 geometry at 4927360 (SphereProofs/M517.lean, CC BY-NC 4.0).
   Here the cap and chord bounds are proved for the moving parameter M. -/

private def codePoly (m : ℝ) : ℝ := 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1

private lemma codeRoot_exists : ∃ m : ℝ, isCodeRoot m := by
  let a : ℝ := 0.21013831273060308
  let b : ℝ := 0.21013831273060309
  have hab : a ≤ b := by dsimp [a, b]; norm_num
  have hfa : -codePoly a < 0 := by dsimp [codePoly, a]; norm_num
  have hfb : 0 < -codePoly b := by dsimp [codePoly, b]; norm_num
  have hcont : Continuous (fun m : ℝ => -codePoly m) := by
    dsimp [codePoly]
    fun_prop
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    intermediate_value_Icc hab hcont.continuousOn ⟨hfa.le, hfb.le⟩
  have hpoly : codePoly m = 0 := by linarith
  have hne_a : m ≠ a := by
    intro heq
    rw [heq] at hpoly
    dsimp [codePoly, a] at hpoly
    norm_num at hpoly
  have hne_b : m ≠ b := by
    intro heq
    rw [heq] at hpoly
    dsimp [codePoly, b] at hpoly
    norm_num at hpoly
  exact ⟨m, lt_of_le_of_ne hm_mem.1 hne_a.symm, lt_of_le_of_ne hm_mem.2 hne_b, hpoly⟩

private lemma codeRoot_unique {m₁ m₂ : ℝ} (h₁ : isCodeRoot m₁) (h₂ : isCodeRoot m₂) :
    m₁ = m₂ := by
  have hdiff : (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) = 0 := by
    calc
      (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) =
          (3 * m₁ ^ 3 - 9 * m₁ ^ 2 - 3 * m₁ + 1) -
            (3 * m₂ ^ 3 - 9 * m₂ ^ 2 - 3 * m₂ + 1) := by ring
      _ = 0 := by rw [h₁.2.2, h₂.2.2, sub_self]
  have hneg : 3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3 < 0 := by
    nlinarith [h₁.1, h₁.2.1, h₂.1, h₂.2.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hneg.ne)

private lemma codeM_spec : isCodeRoot codeM ∧ ∀ m, isCodeRoot m → m = codeM := by
  obtain ⟨m₀, hm₀⟩ := codeRoot_exists
  have hset : {m : ℝ | isCodeRoot m} = {m₀} := by
    ext m
    exact ⟨fun hm => codeRoot_unique hm hm₀, fun hm => hm ▸ hm₀⟩
  have hcm : codeM = m₀ := by
    unfold codeM
    rw [hset, csInf_singleton]
  refine ⟨hcm ▸ hm₀, fun m hm => (codeRoot_unique hm hm₀).trans hcm.symm⟩

lemma codeM_isRoot : isCodeRoot codeM := codeM_spec.1

lemma codeM_pos : 0 < codeM := by linarith [codeM_isRoot.1]

lemma codeM_quarter : codeM < 1/4 := by linarith [codeM_isRoot.2.1]

def center (m : ℝ) : Points 7 := gapLine m 0

def depth (m : ℝ) : ℝ := gapDepth m (2 * Real.pi / 3)

lemma depth_formula (m : ℝ) : depth m = (1-5*m^2)/(1+3*m^2) := by
  unfold depth gapDepth
  rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hd : 1 + 3*m^2 ≠ 0 := by positivity
  have he : (1-m^2) * (1/2 : ℝ)^2 + m^2 ≠ 0 := by nlinarith [sq_nonneg m]
  apply (div_eq_div_iff he hd).2
  ring

lemma depth_pos {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) : 0 < depth m := by
  rw [depth_formula]
  have hs := pow_lt_pow_left₀ hm' hm.le (show (2 : ℕ) ≠ 0 by decide)
  exact div_pos (by nlinarith only [hs]) (by positivity)

lemma depth_lt_one {m : ℝ} (hm : 0 < m) : depth m < 1 := by
  rw [depth_formula]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [sq_pos_of_pos hm]

lemma depthRadius {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    Real.sqrt (1-depth m^2) = 4*m*Real.sqrt (1-m^2)/(1+3*m^2) := by
  have hden : 1+3*m^2 ≠ 0 := by positivity
  have hcomp : 1-depth m^2 = 16*m^2*(1-m^2)/(1+3*m^2)^2 := by
    rw [depth_formula]
    field_simp [hden]
    <;> ring
  have hm2 : 0 ≤ 1-m^2 := by nlinarith [hm, hm']
  have hdp := depth_pos hm hm'
  have hds := pow_le_pow_left₀ hdp.le (depth_lt_one hm).le 2
  have hb2 : 0 ≤ 1-depth m^2 := by simpa using sub_nonneg.mpr hds
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hb2, hcomp, div_pow, mul_pow, Real.sq_sqrt hm2]
  ring

lemma centerLower_code : (3*depth codeM^2 - 1)/2 = codeM := by
  have hn : 1+3*codeM^2 ≠ 0 := by positivity
  have e : (3*depth codeM^2-(1+2*codeM))*(1+3*codeM^2)^2 = 0 := by
    calc
      _ = (3*codeM^3-9*codeM^2-3*codeM+1)*(2+4*codeM-6*codeM^2) := by
        rw [depth_formula]
        field_simp [hn]
        <;> ring
      _ = 0 := by rw [codeM_isRoot.2.2, zero_mul]
  have e' := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hn)
  linarith


end

end Sphere.Proofs.M529Work.Geo
