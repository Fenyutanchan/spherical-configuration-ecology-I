import SphereWork.M542.Coerc3

/-!
# M542：加权一阶式、二阶型与合力

对称系数 `c` 下，`∑_{i<j} c_{ij} edgeD = ∑_i ⟪v_i, F_i⟫`，其中 `F_i = ∑_{j≠i} c_{ij} Z_j` 是合力。
取 `c = f'(G) + W`，正接触的一阶式就是这个和；若每个合力都平行于对应的点，则一阶式在切向量上为零。
二阶式在 `W` 只放在 `G = M` 的边上时等于二次型 `Q(v) = ∑_{i<j} [f''(G) edgeD² + c(2⟪v_i,v_j⟫ - G(‖v_i‖²+‖v_j‖²))]`。
记 `B` 为其极化。合力平行时 `B(x, r) = 0` 对旋转速度 `r` 成立，故 `Q` 在加上旋转后不变；
点组与系数在半转下不变时，偶、奇切向场之间 `B = 0`。
无序边求和的引理取自本人已合并的 `SphereWork/M545/Sums.lean`（PR #846）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 无序边上的和 -/

section pairs
variable {n : ℕ}

theorem sum_gt_eq (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F j i =
      ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j := by
  simp only [sum_filter]
  rw [sum_comm]

theorem sum_ne_split (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j +
        ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne, not_lt.mpr h.le]

/-- 对称函数在无序边上的和是有序对和的一半。 -/
theorem sum_lt_half (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j =
      (1 / 2) * ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  have h2 : ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
    rw [← sum_gt_eq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hF j i
  rw [sum_ne_split, h2]
  ring

/-- 有序对和在交换两下标时不变。 -/
theorem sum_ne_swap (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F j i =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- 有序对和在下标同时作双射时不变。 -/
theorem sum_ne_perm (F : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F (σ i) (σ j) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  simp only [sum_filter]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- 对称函数的无序边和在下标作双射时不变。 -/
theorem sum_lt_perm (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F (σ i) (σ j) =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
  rw [sum_lt_half _ (fun i j => hF (σ i) (σ j)), sum_lt_half F hF, sum_ne_perm]

/-- 对称系数下两端之和的无序边和。 -/
theorem pair_split (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s i j = s j i) (y : Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), s i j * (y i + y j) =
      ∑ i, (∑ j ∈ univ.filter (fun j => j ≠ i), s i j) * y i := by
  rw [sum_lt_half (fun i j => s i j * (y i + y j)) (fun i j => by rw [hs, add_comm])]
  have e : ∀ i j, s i j * (y i + y j) = s i j * y i + s j i * y j := fun i j => by
    rw [hs j i]; ring
  simp only [e, sum_add_distrib]
  rw [sum_ne_swap (fun i j => s i j * y i)]
  simp only [sum_mul]
  ring

end pairs

/-- 有序对和在下标同时平移时不变。 -/
theorem sum_ne_shift (F : Fin 8 → Fin 8 → ℝ) (s : Fin 8) :
    ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F (i + s) (j + s) =
      ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), F i j := by
  simp only [sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun j => ?_
  simp only [Equiv.coe_addRight, ne_eq, add_left_inj]

/-! ## 合力 -/

/-- 点 `i` 处的合力。 -/
def force {n : ℕ} (Z : Points n) (c : Fin n → Fin n → ℝ) (i : Fin n) : E :=
  ∑ j ∈ univ.filter (fun j => j ≠ i), c i j • Z j

/-- 对称系数的加权边微分和等于速度与合力的内积和。 -/
theorem csum_grad {n : ℕ} (Z v : Points n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), c i j * edgeD Z v i j =
      ∑ i, ⟪v i, force Z c i⟫ := by
  rw [sum_lt_half (fun i j => c i j * edgeD Z v i j) (fun i j => by
    rw [hc i j, edgeD_symm])]
  have e1 : ∀ i j, c i j * edgeD Z v i j = c i j * ⟪v i, Z j⟫ + c j i * ⟪v j, Z i⟫ := by
    intro i j
    unfold edgeD
    rw [hc j i, real_inner_comm (Z i) (v j)]
    ring
  simp only [e1, sum_add_distrib]
  rw [sum_ne_swap (fun i j => c i j * ⟪v i, Z j⟫)]
  have e2 : ∀ i, ⟪v i, force Z c i⟫ = ∑ j ∈ univ.filter (fun j => j ≠ i), c i j * ⟪v i, Z j⟫ := by
    intro i
    unfold force
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
  simp only [e2]
  ring

/-- 合力与点的内积。 -/
theorem force_inner {n : ℕ} (Z : Points n) (c : Fin n → Fin n → ℝ) (i : Fin n) :
    ⟪force Z c i, Z i⟫ = ∑ j ∈ univ.filter (fun j => j ≠ i), c i j * ⟪Z i, Z j⟫ := by
  unfold force
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_comm]

/-- 合力平行于单位点：切向分量为零。 -/
theorem force_parallel {x F : E} (hx : ‖x‖ = 1) (h : ∀ t : E, ⟪x, t⟫ = 0 → ⟪t, F⟫ = 0) :
    F = ⟪F, x⟫ • x := by
  set t := F - ⟪F, x⟫ • x with ht
  have hxt : ⟪x, t⟫ = 0 := by
    rw [ht, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      real_inner_comm]
    ring
  have h1 := h t hxt
  have h2 : ⟪t, t⟫ = 0 := by
    have : ⟪t, t⟫ = ⟪t, F⟫ - ⟪F, x⟫ * ⟪t, x⟫ := by
      conv_lhs => rw [ht]
      rw [inner_sub_right, real_inner_smul_right]
    rw [this, h1, real_inner_comm x t, hxt]; ring
  have h3 : t = 0 := inner_self_eq_zero.mp h2
  rw [ht, sub_eq_zero] at h3
  exact h3

/-! ## 一阶式与二阶型 -/

section forms
variable (f : ℝ → ℝ) (Z : Points 8) (W : Fin 8 → Fin 8 → ℝ)

/-- 正接触中的一阶式。 -/
def lagr1 (v : Points 8) : ℝ :=
  firstVar f Z v + ∑ i, ∑ j ∈ univ.filter (fun j => i < j), W i j * edgeD Z v i j

/-- 正接触中的二阶式。 -/
def lagr2 (M : ℝ) (v : Points 8) : ℝ :=
  secondVar f Z v + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
    W i j * (2 * ⟪v i, v j⟫ - M * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))

/-- 边上的系数 `f'(G) + W`。 -/
def cc (i j : Fin 8) : ℝ := deriv f ⟪Z i, Z j⟫ + W i j

/-- 二阶型的极化。 -/
def bform (v w : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
    (iteratedDeriv 2 f ⟪Z i, Z j⟫ * (edgeD Z v i j * edgeD Z w i j) +
      cc f Z W i j * (⟪v i, w j⟫ + ⟪w i, v j⟫ - ⟪Z i, Z j⟫ * (⟪v i, w i⟫ + ⟪v j, w j⟫)))

/-- 二阶型。 -/
def qform (v : Points 8) : ℝ := bform f Z W v v

theorem cc_symm (hW : ∀ i j, W i j = W j i) (i j : Fin 8) : cc f Z W i j = cc f Z W j i := by
  unfold cc; rw [real_inner_comm, hW]

theorem lagr1_eq (v : Points 8) :
    lagr1 f Z W v = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), cc f Z W i j * edgeD Z v i j := by
  unfold lagr1 firstVar cc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem lagr1_force (hW : ∀ i j, W i j = W j i) (v : Points 8) :
    lagr1 f Z W v = ∑ i, ⟪v i, force Z (cc f Z W) i⟫ := by
  rw [lagr1_eq, csum_grad Z v _ (cc_symm f Z W hW)]

/-- 合力的切向分量为零时一阶式在切向量上为零。 -/
theorem lagr1_zero (hW : ∀ i j, W i j = W j i)
    (h : ∀ i, ∀ t : E, ⟪Z i, t⟫ = 0 → ⟪t, force Z (cc f Z W) i⟫ = 0)
    (v : Points 8) (hv : Tangent Z v) : lagr1 f Z W v = 0 := by
  rw [lagr1_force f Z W hW]
  exact sum_eq_zero fun i _ => h i (v i) (hv i)

/-- `W` 只放在 `G = M` 的边上时，二阶式等于二次型。 -/
theorem lagr2_eq {M : ℝ} (hWM : ∀ i j, i < j → W i j ≠ 0 → ⟪Z i, Z j⟫ = M) (v : Points 8) :
    lagr2 f Z W M v = qform f Z W v := by
  unfold lagr2 qform bform secondVar cc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hij := (mem_filter.mp hj).2
  have e : W i j * (2 * ⟪v i, v j⟫ - M * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
      W i j * (2 * ⟪v i, v j⟫ - ⟪Z i, Z j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    by_cases h0 : W i j = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hWM i j hij h0]
  rw [e, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  ring

theorem bform_symm (v w : Points 8) : bform f Z W v w = bform f Z W w v := by
  unfold bform
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (v i) (w i), real_inner_comm (v j) (w j)]
  ring

theorem bform_add_left (u v w : Points 8) :
    bform f Z W (u + v) w = bform f Z W u w + bform f Z W v w := by
  unfold bform
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [edgeD_add, Pi.add_apply, inner_add_left, inner_add_right]
  ring

theorem bform_smul_left (r : ℝ) (v w : Points 8) :
    bform f Z W (r • v) w = r * bform f Z W v w := by
  unfold bform
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [edgeD_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

theorem qform_add (v w : Points 8) :
    qform f Z W (v + w) = qform f Z W v + qform f Z W w + 2 * bform f Z W v w := by
  unfold qform
  rw [bform_add_left, bform_symm f Z W v (v + w), bform_symm f Z W w (v + w), bform_add_left,
    bform_add_left, bform_symm f Z W w v]
  ring

theorem qform_smul (r : ℝ) (v : Points 8) : qform f Z W (r • v) = r ^ 2 * qform f Z W v := by
  unfold qform
  rw [bform_smul_left, bform_symm, bform_smul_left]
  ring

end forms

/-! ## 旋转不变性 -/

section rot
variable {f : ℝ → ℝ} {Z : Points 8} {W : Fin 8 → Fin 8 → ℝ}

/-- 合力平行时，二阶型的极化在旋转速度上为零。 -/
theorem bform_rot (hW : ∀ i j, W i j = W j i)
    (hpar : ∀ i, force Z (cc f Z W) i = ⟪force Z (cc f Z W) i, Z i⟫ • Z i)
    (x r : Points 8) (hr : Rotational Z r) : bform f Z W x r = 0 := by
  obtain ⟨A, hA, hrA⟩ := hr
  have hcs := cc_symm f Z W hW
  have hrD : ∀ i j, edgeD Z r i j = 0 := fun i j => by
    unfold edgeD; rw [hrA i, hrA j]; exact hA _ _
  -- 合力在旋转下的像
  have hFr : ∀ i, force r (cc f Z W) i =
      ⟪force Z (cc f Z W) i, Z i⟫ • r i := by
    intro i
    have : force r (cc f Z W) i = A (force Z (cc f Z W) i) := by
      unfold force
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, hrA j]
    rw [this, hpar i, map_smul, ← hrA i]
    congr 1
    rw [← hpar i]
  have h1 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      cc f Z W i j * (⟪x i, r j⟫ + ⟪r i, x j⟫) =
      ∑ i, ⟪force Z (cc f Z W) i, Z i⟫ * ⟪x i, r i⟫ := by
    have := csum_grad r x (cc f Z W) hcs
    unfold edgeD at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    rw [hFr i, real_inner_smul_right]
  have h2 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      cc f Z W i j * ⟪Z i, Z j⟫ * (⟪x i, r i⟫ + ⟪x j, r j⟫) =
      ∑ i, ⟪force Z (cc f Z W) i, Z i⟫ * ⟪x i, r i⟫ := by
    rw [pair_split (fun i j => cc f Z W i j * ⟪Z i, Z j⟫)
      (fun i j => by rw [hcs, real_inner_comm]) (fun i => ⟪x i, r i⟫)]
    refine sum_congr rfl fun i _ => ?_
    rw [force_inner]
  unfold bform
  have e : ∀ i j, iteratedDeriv 2 f ⟪Z i, Z j⟫ * (edgeD Z x i j * edgeD Z r i j) +
      cc f Z W i j * (⟪x i, r j⟫ + ⟪r i, x j⟫ - ⟪Z i, Z j⟫ * (⟪x i, r i⟫ + ⟪x j, r j⟫)) =
      cc f Z W i j * (⟪x i, r j⟫ + ⟪r i, x j⟫) -
        cc f Z W i j * ⟪Z i, Z j⟫ * (⟪x i, r i⟫ + ⟪x j, r j⟫) := by
    intro i j; rw [hrD i j]; ring
  simp only [e, sum_sub_distrib]
  rw [h1, h2, sub_self]

/-- 合力平行时，二阶型在加上旋转速度后不变。 -/
theorem qform_add_rot (hW : ∀ i j, W i j = W j i)
    (hpar : ∀ i, force Z (cc f Z W) i = ⟪force Z (cc f Z W) i, Z i⟫ • Z i)
    (v r : Points 8) (hr : Rotational Z r) : qform f Z W (v + r) = qform f Z W v := by
  rw [qform_add, bform_rot hW hpar v r hr]
  unfold qform
  rw [bform_rot hW hpar r r hr]
  ring

end rot

/-! ## 半转下的偶奇分解 -/

section half
variable {f : ℝ → ℝ} {Z : Points 8} {W : Fin 8 → Fin 8 → ℝ}

theorem edgeD_shift_even (hZ : ∀ i, Z (i + 4) = tau (Z i)) {v : Points 8}
    (hv : ∀ i, v (i + 4) = tau (v i)) (i j : Fin 8) :
    edgeD Z v (i + 4) (j + 4) = edgeD Z v i j := by
  unfold edgeD; rw [hZ, hZ, hv, hv, inner_tau, inner_tau]

theorem edgeD_shift_odd (hZ : ∀ i, Z (i + 4) = tau (Z i)) {v : Points 8}
    (hv : ∀ i, v (i + 4) = -tau (v i)) (i j : Fin 8) :
    edgeD Z v (i + 4) (j + 4) = -edgeD Z v i j := by
  unfold edgeD; rw [hZ, hZ, hv, hv, inner_neg_left, inner_neg_right, inner_tau, inner_tau]; ring

/-- 偶、奇切向场之间极化为零。 -/
theorem bform_even_odd (hZ : ∀ i, Z (i + 4) = tau (Z i))
    (hWs : ∀ i j, W (i + 4) (j + 4) = W i j) (hW : ∀ i j, W i j = W j i)
    {u v : Points 8} (hu : ∀ i, u (i + 4) = tau (u i)) (hv : ∀ i, v (i + 4) = -tau (v i)) :
    bform f Z W u v = 0 := by
  set S : Fin 8 → Fin 8 → ℝ := fun i j =>
    iteratedDeriv 2 f ⟪Z i, Z j⟫ * (edgeD Z u i j * edgeD Z v i j) +
      cc f Z W i j * (⟪u i, v j⟫ + ⟪v i, u j⟫ - ⟪Z i, Z j⟫ * (⟪u i, v i⟫ + ⟪u j, v j⟫)) with hS
  have hSs : ∀ i j, S i j = S j i := by
    intro i j
    simp only [hS]
    rw [real_inner_comm (Z i), edgeD_symm Z u, edgeD_symm Z v, cc_symm f Z W hW,
      real_inner_comm (u i) (v j), real_inner_comm (v i) (u j)]
    ring
  have hG : ∀ i j, ⟪Z (i + 4), Z (j + 4)⟫ = ⟪Z i, Z j⟫ := fun i j => by
    rw [hZ, hZ, inner_tau]
  have hc : ∀ i j, cc f Z W (i + 4) (j + 4) = cc f Z W i j := fun i j => by
    unfold cc; rw [hG, hWs]
  have hsh : ∀ i j, S (i + 4) (j + 4) = -S i j := by
    intro i j
    simp only [hS]
    rw [hG, hc, edgeD_shift_even hZ hu, edgeD_shift_odd hZ hv, hu, hu, hv, hv]
    simp only [inner_neg_left, inner_neg_right, inner_tau]
    ring
  have hsum : ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i), S i j = 0 := by
    have h := sum_ne_shift S 4
    simp only [hsh, sum_neg_distrib] at h
    linarith
  show ∑ i, ∑ j ∈ univ.filter (fun j => i < j), S i j = 0
  rw [sum_lt_half S hSs, hsum, mul_zero]

end half

end Sphere.Work.M542
