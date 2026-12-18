import SphereWork.M529.Geo526.Cap
import SphereWork.M529.Geo526.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Geo526

open Sphere Sphere.Tasks
open scoped BigOperators

noncomputable section

lemma center_eq_gap_zero (m : ℝ) : center m = gapPoints m 0 := by
  unfold center gapLine
  have hz : (![2*(0 : ℝ), -(0 : ℝ), -(0 : ℝ)] : Vec 3) = 0 := by
    funext i
    fin_cases i <;> norm_num
  rw [hz]

lemma continuous_softExp (s : ℝ) : Continuous (softExp s) := by
  unfold softExp
  exact (((continuous_const.mul continuous_id).rexp).sub continuous_const).div_const s

lemma positive_exponent (h523 : M523) {s : ℝ} (hs : sevenThreshold ≤ s) : 0 < s :=
  (lt_trans (by norm_num : 0 < (3.6015637 : ℝ)) h523.1).trans_le hs

lemma above_threshold_coeff_pos (h523 : M523) {s : ℝ} (hs : sevenThreshold < s) :
    0 < sevenCoef 2 s codeM ∧ 0 < sevenCoef 3 s codeM := by
  have hspec := h523.2.2.2 s (positive_exponent h523 hs.le)
  have hn : 0 ≤ sevenCoef 2 s codeM := by
    apply le_of_not_gt
    exact fun hh => hs.not_gt (hspec.1.mp hh)
  have he : (0 : ℝ) ≠ sevenCoef 2 s codeM := by
    intro hh
    exact (ne_of_gt hs) (hspec.2.1.mp hh.symm)
  have hA := lt_of_le_of_ne hn he
  exact ⟨hA, by linarith only [hA, hspec.2.2]⟩

lemma threshold_coeff_margin (h523 : M523) (h524 : M524) :
    sevenCoef 2 sevenThreshold codeM = 0 ∧
    0 < sevenCoef 3 sevenThreshold codeM ∧
    sevenL * sevenCoef 3 sevenThreshold codeM <
      deriv (sevenCoef 2 sevenThreshold) codeM := by
  have hspec := h523.2.2.2 sevenThreshold (positive_exponent h523 le_rfl)
  have hz := hspec.2.1.mpr rfl
  refine ⟨hz, by linarith only [hz, hspec.2.2], ?_⟩
  have hp : 0 < sevenXi sevenThreshold := by
    by_contra! hn
    have hx := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-codeM*sevenThreshold)).le hn
    linarith only [hx, h524.1]
  unfold sevenXi at hp
  linarith only [hp]

/-- Once strict comparison is available on the thin gap charts containing all
minimizers, existence and shape-invariance give both directions of the result. -/
lemma center_characterization {m s bound : ℝ} (hm : codeM ≤ m) (hq : m < 1/4)
    (hrep : ∀ X : Points 7, capMin (softExp s) m X →
      ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ bound ∧ shape X = shape (gapPoints m z))
    (hstrict : ∀ z : Vec 3, (∑ i, z i) = 0 → ‖z‖ ≤ bound →
      MaxLe (gapPoints m z) m → z ≠ 0 →
      Energy (dot (softExp s)) (center m) < Energy (dot (softExp s)) (gapPoints m z)) :
    ∀ X : Points 7, capMin (softExp s) m X ↔ shape X = shape (center m) := by
  have hu := center_units (codeM_pos.trans_le hm) hq
  have hcap := center_cap hm hq
  have hm1 : m < 1 := hq.trans (by norm_num)
  have hconfig := configOfCap hu hcap hm1
  have forward (X : Points 7) (hX : capMin (softExp s) m X) :
      shape X = shape (center m) := by
    obtain ⟨z, hsum, hnorm, hshape⟩ := hrep X hX
    by_cases hz : z = 0
    · rwa [hz, ← center_eq_gap_zero] at hshape
    · have hzc : MaxLe (gapPoints m z) m := maxLe_of_shape hshape.symm hX.2.1
      have hle := hX.2.2 (center m) hconfig hcap
      rw [energy_eq_of_shape hshape (softExp s)] at hle
      exact False.elim ((hstrict z hsum hnorm hzc hz).not_ge hle)
  obtain ⟨Z, hZ⟩ := existsCapMin hm1 (continuous_softExp s) hconfig hcap
  intro X
  exact ⟨forward X, fun h => capMin_of_shape (h.trans (forward Z hZ).symm) hZ⟩

end

end Sphere.Proofs.M529Work.Geo526
