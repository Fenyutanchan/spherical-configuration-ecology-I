import SphereWork.M529.Core.Deriv

/-!
# M529：罚项数据与基点的大圆

把二十八条边编号为 `Fin 49` 中 `i < j` 的有序对，其余编号取常数约束 `-1`，
罚项和 `highPenalty` 与带罚项势的能量只差一个常数。
截面坐标图沿过原点的直线是各点自己的大圆，由此计算一阶与二阶导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-! ## 边的编号 -/

/-- `Fin 49` 与有序对的对应。 -/
def pairIdx : Fin 49 ≃ Fin 7 × Fin 7 := (finProdFinEquiv (m := 7) (n := 7)).symm

theorem sum_pairIdx (G : Fin 7 → Fin 7 → ℝ) :
    ∑ m : Fin 49, G (pairIdx m).1 (pairIdx m).2 = ∑ i, ∑ j, G i j := by
  rw [Equiv.sum_comp pairIdx (fun p => G p.1 p.2), Fintype.sum_prod_type]

theorem sum_split (G : Fin 7 → Fin 7 → ℝ) (K : ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then G i j else K) =
      (∑ i : Fin 7, ∑ j ∈ univ.filter (fun j : Fin 7 => i < j), G i j) +
        ∑ i : Fin 7, ∑ _j ∈ univ.filter (fun j : Fin 7 => ¬ i < j), K := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite]

/-- 约束函数：`i < j` 时为内积减 `M`，否则为常数 `-1`。 -/
def aOf {α : Type} (P : α → Points 7) (M : ℝ) (m : Fin 49) (x : α) : ℝ :=
  if (pairIdx m).1 < (pairIdx m).2 then ⟪P x (pairIdx m).1, P x (pairIdx m).2⟫ - M else -1

/-- 非边编号的常数。 -/
def offK (H : ℝ) : ℝ := ∑ i : Fin 7, ∑ _j ∈ univ.filter (fun j => ¬ i < j), Real.exp (H * -1)

/-- 罚项和等于带罚项势的能量加常数。 -/
theorem highPenalty_eq {α : Type} (P : α → Points 7) (f : ℝ → ℝ) (M c H : ℝ) (x : α) :
    highPenalty (fun y => Energy (dot f) (P y)) (aOf P M) c H x =
      Energy (dot (cappedPot f M c H)) (P x) + c / H * offK H := by
  unfold highPenalty
  have h1 : ∑ m, Real.exp (H * aOf P M m x) = ∑ i, ∑ j,
      (if i < j then Real.exp (H * (⟪P x i, P x j⟫ - M)) else Real.exp (H * -1)) := by
    rw [← sum_pairIdx (fun i j => if i < j then Real.exp (H * (⟪P x i, P x j⟫ - M))
      else Real.exp (H * -1))]
    refine sum_congr rfl fun m _ => ?_
    unfold aOf
    split_ifs <;> rfl
  rw [h1, sum_split]
  simp only [Energy, dot, cappedPot, sum_add_distrib, mul_add, mul_sum, offK]
  ring

/-! ## 大圆 -/

variable {n : ℕ}

/-- 大圆的第二个系数。 -/
def gcS (ρ s : ℝ) : ℝ := if ρ = 0 then s else Real.sin (s * ρ) / ρ

/-- 各点沿自己大圆的运动。 -/
def gc (X V : Points n) (s : ℝ) : Points n := fun i =>
  Real.cos (s * ‖V i‖) • X i + gcS ‖V i‖ s • V i

/-- 大圆速度。 -/
def gc1 (X V : Points n) (s : ℝ) : Points n := fun i =>
  (-(‖V i‖ * Real.sin (s * ‖V i‖))) • X i + Real.cos (s * ‖V i‖) • V i

/-- 大圆在零处的加速度。 -/
def gc2 (X V : Points n) : Points n := fun i => (-(‖V i‖ ^ 2)) • X i

theorem point_smul (x v : E) (s : ℝ) :
    point x (s • v) = Real.cos (s * ‖v‖) • x + gcS ‖v‖ s • v := by
  rw [point_series]
  have hn : ‖s • v‖ ^ 2 = (s * ‖v‖) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  rw [hn, cosR_sq]
  congr 1
  by_cases hv : ‖v‖ = 0
  · have : v = 0 := norm_eq_zero.mp hv
    simp [this]
  by_cases hs : s = 0
  · simp [hs, gcS, hv]
  have hsv : s * ‖v‖ ≠ 0 := mul_ne_zero hs hv
  rw [sincR_sq hsv, smul_smul]
  simp only [gcS, hv, ↓reduceIte]
  congr 1
  field_simp

theorem gc_eq (X V : Points n) (s : ℝ) : onSlice X (s • V) = gc X V s := by
  funext i
  rw [onSlice_eq, Pi.smul_apply, point_smul]
  rfl

theorem gcS_deriv (ρ s : ℝ) : HasDerivAt (gcS ρ) (Real.cos (s * ρ)) s := by
  by_cases hρ : ρ = 0
  · have h : gcS ρ = id := by funext t; simp [gcS, hρ]
    rw [h, hρ, mul_zero, Real.cos_zero]
    exact hasDerivAt_id s
  have h : gcS ρ = fun t => Real.sin (t * ρ) / ρ := by funext t; simp [gcS, hρ]
  rw [h]
  have h1 := ((hasDerivAt_id s).mul_const ρ).sin.div_const ρ
  refine h1.congr_deriv ?_
  simp only [id, one_mul]
  field_simp

theorem gc_deriv (X V : Points n) (s : ℝ) : HasDerivAt (gc X V) (gc1 X V s) s := by
  refine hasDerivAt_points fun i => ?_
  have hc := (((hasDerivAt_id s).mul_const ‖V i‖).cos).smul_const (X i)
  have hs := (gcS_deriv ‖V i‖ s).smul_const (V i)
  refine (hc.add hs).congr_deriv ?_
  simp only [gc1, id, one_mul]
  congr 1
  rw [neg_mul, mul_comm]

theorem gc1_deriv (X V : Points n) : HasDerivAt (gc1 X V) (gc2 X V) 0 := by
  refine hasDerivAt_points fun i => ?_
  have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const ‖V i‖).sin.const_mul ‖V i‖).neg).smul_const
    (X i)
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const ‖V i‖).cos).smul_const (V i)
  refine (h1.add h2).congr_deriv ?_
  simp only [gc2, id, zero_mul, Real.cos_zero, Real.sin_zero, one_mul, neg_zero,
    zero_smul, add_zero]
  congr 1
  ring

theorem gc_zero (X V : Points n) : gc X V 0 = X := by
  funext i; simp [gc, gcS]

theorem gc1_zero (X V : Points n) : gc1 X V 0 = V := by
  funext i; simp [gc1]

end Sphere.Work.M529
