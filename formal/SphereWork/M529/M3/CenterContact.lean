import SphereWork.M529.M3.CenterWeights2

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

/-- Contact weights for the center branch: `a` on the three north-ring contacts,
`c` on the six adjacent ring contacts, and zero elsewhere. -/
def wCenter (s M b x y r R : ℝ) (i j : Fin 7) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) then aC s M b x y r R
  else if (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) then cC s M b y r R
  else 0

lemma sum_wCenter {X : Points 7} {s M b x y r R : ℝ} (v : Points 7) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), wCenter s M b x y r R i j * edgeD X v i j) =
      aC s M b x y r R * northRow X v + cC s M b y r R * crossRow X v := by
  unfold northRow crossRow
  simp only [wCenter, Finset.sum_filter]
  norm_num [Finset.sum_insert, Finset.mem_filter, Fin.sum_univ_succ, Fin.succ]
  ring


lemma centerB_pos {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / 4) : 0 < centerB M := by
  have h := Geo526.depth_pos (m := M) hM0 hM1
  simpa [centerB, Geo526.depth] using h

lemma centerB_lt_one {M : ℝ} (hM0 : 0 < M) : centerB M < 1 := by
  have h := Geo526.depth_lt_one (m := M) hM0
  simpa [centerB, Geo526.depth] using h

lemma centerB_lower_le {M : ℝ} (hbase : codeM ≤ M) (hM0 : 0 < M) (hM1 : M < 1 / 4) :
    (3 * (centerB M) ^ 2 - 1) / 2 ≤ codeM := by
  have hbb : centerB M ≤ Geo526.depth codeM := by
    have h := Geo526.depth_decrease (a := codeM) (m := M) codeM_pos.le hbase
    simpa [centerB, Geo526.depth] using h
  have hpos : 0 < centerB M := centerB_pos hM0 hM1
  have hpos0 : 0 < Geo526.depth codeM := Geo526.depth_pos codeM_pos codeM_quarter
  have hsq : (centerB M) ^ 2 ≤ (Geo526.depth codeM) ^ 2 :=
    pow_le_pow_left₀ hpos.le hbb 2
  have hcode : (3 * (Geo526.depth codeM) ^ 2 - 1) / 2 = codeM := Geo526.centerLower_code
  nlinarith

lemma fin7_cases_local (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

/-- The nine active contacts of the center configuration are exactly the north-ring
and adjacent ring pairs. -/
lemma center_active_iff {δ : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4)
    (i j : Fin 7) (hij : i < j) :
    ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ ↔
      ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
       (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
       (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) := by
  let M := codeM + δ
  let b := centerB M
  let r := Real.sqrt (1 - M ^ 2)
  let R := Real.sqrt (1 - b ^ 2)
  have hM0 : 0 < M := add_pos codeM_pos hδ
  have hM0c : 0 < codeM := codeM_pos
  have hMbase : codeM ≤ M := le_add_of_nonneg_right hδ.le
  have hb0 : 0 < b := centerB_pos hM0 hM1
  have hb1 : b < 1 := centerB_lt_one hM0
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have T := center_table_centerZ (δ := δ) hM0 hM1
  have hUp : (3 * M ^ 2 - 1) / 2 < M := by nlinarith
  have hLow : (3 * b ^ 2 - 1) / 2 < M := by
    have hle := centerB_lower_le (M := M) hMbase hM0 hM1
    have : codeM < M := by simp [M]; linarith
    linarith
  have hFar : -M * b - r * R < M := by nlinarith [mul_pos hM0 hb0, mul_pos hr0 hR0]
  have hPole : -b < M := by linarith
  have hUpperNe : (3 * M ^ 2 - 1) / 2 ≠ M := by linarith
  have hLowerNe : (3 * b ^ 2 - 1) / 2 ≠ M := by linarith
  have hFarNe : -M * b - r * R ≠ M := by linarith
  have hPoleNe : -b ≠ M := by linarith
  simp only [centerZ_eq_gapPoints] at T ⊢
  rcases fin7_cases_local i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases fin7_cases_local j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try contradiction
  · simp [centerZ_eq_gapPoints, T.h01]
  · simp only [centerZ_eq_gapPoints, T.h02]
    have hne : ¬ (-b = M) := hPoleNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h03]
  · simp only [centerZ_eq_gapPoints, T.h04]
    have hne : ¬ (-b = M) := hPoleNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h05]
  · simp only [centerZ_eq_gapPoints, T.h06]
    have hne : ¬ (-b = M) := hPoleNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h12]
  · simp only [centerZ_eq_gapPoints, T.h13]
    have hne : ¬ ((3 * M ^ 2 - 1) / 2 = M) := hUpperNe
    simpa [M, b] using hne
  · simp only [centerZ_eq_gapPoints, T.h14]
    have hne : ¬ (-M * b - r * R = M) := hFarNe
    simpa [M, b, r, R] using hne
  · simp only [centerZ_eq_gapPoints, T.h15]
    have hne : ¬ ((3 * M ^ 2 - 1) / 2 = M) := hUpperNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h16]
  · simp [centerZ_eq_gapPoints, T.h23]
  · simp only [centerZ_eq_gapPoints, T.h24]
    have hne : ¬ ((3 * b ^ 2 - 1) / 2 = M) := hLowerNe
    simpa [M, b] using hne
  · simp only [centerZ_eq_gapPoints, T.h25]
    have hne : ¬ (-M * b - r * R = M) := hFarNe
    simpa [M, b, r, R] using hne
  · simp only [centerZ_eq_gapPoints, T.h26]
    have hne : ¬ ((3 * b ^ 2 - 1) / 2 = M) := hLowerNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h34]
  · simp only [centerZ_eq_gapPoints, T.h35]
    have hne : ¬ ((3 * M ^ 2 - 1) / 2 = M) := hUpperNe
    simpa [M, b] using hne
  · simp only [centerZ_eq_gapPoints, T.h36]
    have hne : ¬ (-M * b - r * R = M) := hFarNe
    simpa [M, b, r, R] using hne
  · simp [centerZ_eq_gapPoints, T.h45]
  · simp only [centerZ_eq_gapPoints, T.h46]
    have hne : ¬ ((3 * b ^ 2 - 1) / 2 = M) := hLowerNe
    simpa [M, b] using hne
  · simp [centerZ_eq_gapPoints, T.h56]

end Sphere.Proofs.M529Work.M3
