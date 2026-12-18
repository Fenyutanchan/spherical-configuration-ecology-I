import SphereWork.M542.EvenKer

/-!
# M542：乘子矩阵与点 0、1 处的合力

乘子矩阵 `wmat` 在八条步距二边上取四个值（按半转配对），在三对近端边 `(1,2)~(5,6)`,
`(2,3)~(6,7)`, `(3,4)~(7,0)` 上取 `m₁₂, m₂₃, m₃₄`，其余为零；它对称且在下标平移 4 下不变。
点 0 的合力是两条步距二边的贡献加上其余五条边的贡献 `rest0`。取
`A₀ + A₁ = -2f'(M) - ⟪zv₀, rest0⟫/⟪zv₀, Z₂⟫`、`A₀ - A₁ = -⟪fv₀, rest0⟫/⟪fv₀, Z₂⟫`，
则合力在点 0 的竖直与方位分量都为零；点 1 同理。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 乘子矩阵。 -/
def wmat (A0 A1 B0 B1 m12 m23 m34 : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, A0, 0, 0, 0, A1, m34], ![0, 0, m12, B0, 0, 0, 0, B1],
    ![A0, m12, 0, m23, A1, 0, 0, 0], ![0, B0, m23, 0, m34, B1, 0, 0],
    ![0, 0, A1, m34, 0, 0, A0, 0], ![0, 0, 0, B1, 0, 0, m12, B0],
    ![A1, 0, 0, 0, A0, m12, 0, m23], ![m34, B1, 0, 0, 0, B0, m23, 0]]

section wmat
variable (A0 A1 B0 B1 m12 m23 m34 : ℝ)

theorem wmat_symm (i j : Fin 8) :
    wmat A0 A1 B0 B1 m12 m23 m34 i j = wmat A0 A1 B0 B1 m12 m23 m34 j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem wmat_shift (i j : Fin 8) :
    wmat A0 A1 B0 B1 m12 m23 m34 (i + 4) (j + 4) = wmat A0 A1 B0 B1 m12 m23 m34 i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- 无序边上的加权和。 -/
theorem wmat_sum (X : Fin 8 → Fin 8 → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), wmat A0 A1 B0 B1 m12 m23 m34 i j * X i j =
      A0 * (X 0 2 + X 4 6) + A1 * (X 0 6 + X 2 4) + B0 * (X 1 3 + X 5 7) +
        B1 * (X 1 7 + X 3 5) + m12 * (X 1 2 + X 5 6) + m23 * (X 2 3 + X 6 7) +
          m34 * (X 3 4 + X 0 7) := by
  simp only [sum_filter, Fin.sum_univ_eight]
  simp (config := { decide := true }) [wmat]
  ring

end wmat

/-! ## 点 0、1 处的合力 -/

section force
variable (f : ℝ → ℝ) (Z : Points 8)

/-- 点 0 处步距二以外的合力。 -/
def rest0 (m34 : ℝ) : E :=
  deriv f ⟪Z 0, Z 1⟫ • Z 1 + deriv f ⟪Z 0, Z 3⟫ • Z 3 + deriv f ⟪Z 0, Z 4⟫ • Z 4 +
    deriv f ⟪Z 0, Z 5⟫ • Z 5 + (deriv f ⟪Z 0, Z 7⟫ + m34) • Z 7

/-- 点 1 处步距二以外的合力。 -/
def rest1 (m12 : ℝ) : E :=
  deriv f ⟪Z 1, Z 0⟫ • Z 0 + (deriv f ⟪Z 1, Z 2⟫ + m12) • Z 2 + deriv f ⟪Z 1, Z 4⟫ • Z 4 +
    deriv f ⟪Z 1, Z 5⟫ • Z 5 + deriv f ⟪Z 1, Z 6⟫ • Z 6

def S0 (m34 : ℝ) : ℝ := -⟪zv (Z 0), rest0 f Z m34⟫ / ⟪zv (Z 0), Z 2⟫
def D0 (m34 : ℝ) : ℝ := -⟪fv (Z 0), rest0 f Z m34⟫ / ⟪fv (Z 0), Z 2⟫
def S1 (m12 : ℝ) : ℝ := -⟪zv (Z 1), rest1 f Z m12⟫ / ⟪zv (Z 1), Z 3⟫
def D1 (m12 : ℝ) : ℝ := -⟪fv (Z 1), rest1 f Z m12⟫ / ⟪fv (Z 1), Z 3⟫

/-- 步距二乘子。 -/
def wA0 (M m34 : ℝ) : ℝ := (S0 f Z m34 + D0 f Z m34) / 2 - deriv f M
def wA1 (M m34 : ℝ) : ℝ := (S0 f Z m34 - D0 f Z m34) / 2 - deriv f M
def wB0 (M m12 : ℝ) : ℝ := (S1 f Z m12 + D1 f Z m12) / 2 - deriv f M
def wB1 (M m12 : ℝ) : ℝ := (S1 f Z m12 - D1 f Z m12) / 2 - deriv f M

/-- 由近端乘子确定的乘子矩阵。 -/
def wfull (M m12 m23 m34 : ℝ) : Fin 8 → Fin 8 → ℝ :=
  wmat (wA0 f Z M m34) (wA1 f Z M m34) (wB0 f Z M m12) (wB1 f Z M m12) m12 m23 m34

theorem wfull_symm (M m12 m23 m34 : ℝ) (i j : Fin 8) :
    wfull f Z M m12 m23 m34 i j = wfull f Z M m12 m23 m34 j i := wmat_symm _ _ _ _ _ _ _ i j

theorem wfull_shift (M m12 m23 m34 : ℝ) (i j : Fin 8) :
    wfull f Z M m12 m23 m34 (i + 4) (j + 4) = wfull f Z M m12 m23 m34 i j :=
  wmat_shift _ _ _ _ _ _ _ i j

theorem force0_split (W : Fin 8 → Fin 8 → ℝ) :
    force Z (cc f Z W) 0 = cc f Z W 0 2 • Z 2 + cc f Z W 0 6 • Z 6 +
      (cc f Z W 0 1 • Z 1 + cc f Z W 0 3 • Z 3 + cc f Z W 0 4 • Z 4 + cc f Z W 0 5 • Z 5 +
        cc f Z W 0 7 • Z 7) := by
  unfold force
  simp only [sum_filter, Fin.sum_univ_eight]
  simp (config := { decide := true })
  abel

theorem force1_split (W : Fin 8 → Fin 8 → ℝ) :
    force Z (cc f Z W) 1 = cc f Z W 1 3 • Z 3 + cc f Z W 1 7 • Z 7 +
      (cc f Z W 1 0 • Z 0 + cc f Z W 1 2 • Z 2 + cc f Z W 1 4 • Z 4 + cc f Z W 1 5 • Z 5 +
        cc f Z W 1 6 • Z 6) := by
  unfold force
  simp only [sum_filter, Fin.sum_univ_eight]
  simp (config := { decide := true })
  abel

variable {f Z} {M m12 m23 m34 : ℝ}

/-- 点 0 处合力的两个切向分量为零。 -/
theorem force0_tangential (h02 : ⟪Z 0, Z 2⟫ = M) (h06 : ⟪Z 0, Z 6⟫ = M)
    (hz6 : ⟪zv (Z 0), Z 6⟫ = ⟪zv (Z 0), Z 2⟫) (hf6 : ⟪fv (Z 0), Z 6⟫ = -⟪fv (Z 0), Z 2⟫)
    (hz : ⟪zv (Z 0), Z 2⟫ ≠ 0) (hf : ⟪fv (Z 0), Z 2⟫ ≠ 0) :
    ⟪zv (Z 0), force Z (cc f Z (wfull f Z M m12 m23 m34)) 0⟫ = 0 ∧
      ⟪fv (Z 0), force Z (cc f Z (wfull f Z M m12 m23 m34)) 0⟫ = 0 := by
  have hr : cc f Z (wfull f Z M m12 m23 m34) 0 1 • Z 1 +
      cc f Z (wfull f Z M m12 m23 m34) 0 3 • Z 3 +
      cc f Z (wfull f Z M m12 m23 m34) 0 4 • Z 4 + cc f Z (wfull f Z M m12 m23 m34) 0 5 • Z 5 +
      cc f Z (wfull f Z M m12 m23 m34) 0 7 • Z 7 = rest0 f Z m34 := by
    simp [cc, wfull, wmat, rest0]
  have c2 : cc f Z (wfull f Z M m12 m23 m34) 0 2 = (S0 f Z m34 + D0 f Z m34) / 2 := by
    simp only [cc, wfull, wmat, h02, wA0]
    simp
  have c6 : cc f Z (wfull f Z M m12 m23 m34) 0 6 = (S0 f Z m34 - D0 f Z m34) / 2 := by
    simp only [cc, wfull, wmat, h06, wA1]
    simp
  rw [force0_split, hr, c2, c6]
  simp only [inner_add_right, real_inner_smul_right, hz6, hf6]
  constructor
  · unfold S0; field_simp; ring
  · unfold D0; field_simp; ring

/-- 点 1 处合力的两个切向分量为零。 -/
theorem force1_tangential (h13 : ⟪Z 1, Z 3⟫ = M) (h17 : ⟪Z 1, Z 7⟫ = M)
    (hz7 : ⟪zv (Z 1), Z 7⟫ = ⟪zv (Z 1), Z 3⟫) (hf7 : ⟪fv (Z 1), Z 7⟫ = -⟪fv (Z 1), Z 3⟫)
    (hz : ⟪zv (Z 1), Z 3⟫ ≠ 0) (hf : ⟪fv (Z 1), Z 3⟫ ≠ 0) :
    ⟪zv (Z 1), force Z (cc f Z (wfull f Z M m12 m23 m34)) 1⟫ = 0 ∧
      ⟪fv (Z 1), force Z (cc f Z (wfull f Z M m12 m23 m34)) 1⟫ = 0 := by
  have hr : cc f Z (wfull f Z M m12 m23 m34) 1 0 • Z 0 +
      cc f Z (wfull f Z M m12 m23 m34) 1 2 • Z 2 +
      cc f Z (wfull f Z M m12 m23 m34) 1 4 • Z 4 + cc f Z (wfull f Z M m12 m23 m34) 1 5 • Z 5 +
      cc f Z (wfull f Z M m12 m23 m34) 1 6 • Z 6 = rest1 f Z m12 := by
    simp [cc, wfull, wmat, rest1]
  have c3 : cc f Z (wfull f Z M m12 m23 m34) 1 3 = (S1 f Z m12 + D1 f Z m12) / 2 := by
    simp only [cc, wfull, wmat, h13, wB0]
    simp
  have c7 : cc f Z (wfull f Z M m12 m23 m34) 1 7 = (S1 f Z m12 - D1 f Z m12) / 2 := by
    simp only [cc, wfull, wmat, h17, wB1]
    simp
  rw [force1_split, hr, c3, c7]
  simp only [inner_add_right, real_inner_smul_right, hz7, hf7]
  constructor
  · unfold S1; field_simp; ring
  · unfold D1; field_simp; ring

end force

end Sphere.Work.M542
