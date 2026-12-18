import SphereTasks.Part5

/-!
# M522：七点编码的坐标与内积表

编码根 `codeM` 是三次式 `3m³ - 9m² - 3m + 1` 在题面有理区间内的唯一根；下环深度
`b = gapDepth codeM (2π/3)` 满足 `3b² = 1 + 2m` 与 `√(1-m²)√(1-b²) = 2m(1+b)`。
七点编码的内积只有七类：对角 `1`、北极与上环 `m`、北极与下环 `-b`、上环两点
`(3m²-1)/2`、下环两点 `m`、相邻跨层 `m`、相对跨层 `-m(2+3b)`。
编码根、深度关系与坐标的证明取自已合并的 `SphereProofs/M517.lean`（项目贡献者）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M529.First
open Sphere Sphere.Tasks

/-! ## 坐标 -/

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [ip]; rfl

theorem xyz_eta (p : E) : p = xyz (p 0) (p 1) (p 2) := by
  ext k; fin_cases k <;> rfl

theorem xyz_ext {x y z x' y' z' : ℝ} (h0 : x = x') (h1 : y = y') (h2 : z = z') :
    xyz x y z = xyz x' y' z' := by
  rw [h0, h1, h2]

theorem polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

theorem polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

theorem xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

theorem fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

/-! ## 编码根 -/

/-- 编码三次式。 -/
def codePoly (m : ℝ) : ℝ := 3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1

theorem codeRoot_exists : ∃ m : ℝ, isCodeRoot m := by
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

theorem codeRoot_unique {m₁ m₂ : ℝ} (h₁ : isCodeRoot m₁) (h₂ : isCodeRoot m₂) : m₁ = m₂ := by
  have hdiff : (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) = 0 := by
    calc
      (m₁ - m₂) * (3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3) =
          (3 * m₁ ^ 3 - 9 * m₁ ^ 2 - 3 * m₁ + 1) -
            (3 * m₂ ^ 3 - 9 * m₂ ^ 2 - 3 * m₂ + 1) := by ring
      _ = 0 := by rw [h₁.2.2, h₂.2.2, sub_self]
  have hneg : 3 * (m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2) - 9 * (m₁ + m₂) - 3 < 0 := by
    nlinarith [h₁.1, h₁.2.1, h₂.1, h₂.2.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hneg.ne)

theorem codeM_spec : isCodeRoot codeM := by
  obtain ⟨m₀, hm₀⟩ := codeRoot_exists
  have hset : {m : ℝ | isCodeRoot m} = {m₀} := by
    ext m
    exact ⟨fun hm => codeRoot_unique hm hm₀, fun hm => hm ▸ hm₀⟩
  have hcm : codeM = m₀ := by
    unfold codeM
    rw [hset, csInf_singleton]
  exact hcm ▸ hm₀

theorem m_bounds : 0.2101 < codeM ∧ codeM < 0.2102 := by
  have h := codeM_spec
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-! ## 下环深度 -/

/-- 编码的下环深度。 -/
def bq : ℝ := gapDepth codeM (2 * Real.pi / 3)

theorem depth_rels : 0 < bq ∧ bq < 1 ∧ 3 * bq ^ 2 = 1 + 2 * codeM ∧
    Real.sqrt (1 - codeM ^ 2) * Real.sqrt (1 - bq ^ 2) = 2 * codeM * (1 + bq) := by
  obtain ⟨hl, hu, hp⟩ := codeM_spec
  set m := codeM with hmdef
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 / 4 := by linarith
  have hd : 0 < 1 + 3 * m ^ 2 := by positivity
  have hb : bq * (1 + 3 * m ^ 2) = 1 - 5 * m ^ 2 := by
    apply (eq_div_iff hd.ne').mp
    unfold bq gapDepth
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb_pos : 0 < bq := by nlinarith
  have hb_lt : bq < 1 := by nlinarith
  have hb₂ : 3 * bq ^ 2 = 1 + 2 * m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3 * bq ^ 2 * (1 + 3 * m ^ 2) ^ 2 = 3 * (bq * (1 + 3 * m ^ 2)) ^ 2 := by ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 -
            2 * (m - 1) * (3 * m + 1) * (3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1) := by
        rw [hb]; ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 := by rw [hp]; ring
  refine ⟨hb_pos, hb_lt, hb₂, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - m ^ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 1 - bq ^ 2)]
  nlinarith [hb, hb₂]

theorem b_bounds : 0.688 < bq ∧ bq < 0.6881 := by
  obtain ⟨hb0, -, hb2, -⟩ := depth_rels
  obtain ⟨hm1, hm2⟩ := m_bounds
  constructor <;> nlinarith

/-! ## 编码的坐标 -/

theorem optSeven_0 : optSeven 0 = xyz 0 0 1 := by
  simp [optSeven, gapPoints]

theorem optSeven_1 : optSeven 1 = polar codeM 0 := by
  simp [optSeven, gapPoints]

theorem optSeven_2 : optSeven 2 = polar (-bq) (Real.pi / 3) := by
  simp [optSeven, gapPoints, bq]
  ring_nf

theorem optSeven_3 : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  simp [optSeven, gapPoints]

theorem optSeven_4 : optSeven 4 = polar (-bq) Real.pi := by
  simp [optSeven, gapPoints, bq]
  ring_nf

theorem optSeven_5 : optSeven 5 = polar codeM (4 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

theorem optSeven_6 : optSeven 6 = polar (-bq) (5 * Real.pi / 3) := by
  simp [optSeven, gapPoints, bq]
  ring_nf

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

theorem cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three]

theorem cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]

theorem cos_third (t : ℝ) (h : t = -(2 * Real.pi / 3) ∨ t = 2 * Real.pi / 3 ∨
    t = -(4 * Real.pi / 3) ∨ t = 4 * Real.pi / 3) : Real.cos t = -(1 / 2) := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, cos_two_pi_div_three]
  · exact cos_two_pi_div_three
  · rw [Real.cos_neg, cos_four_pi_div_three]
  · exact cos_four_pi_div_three

theorem cos_sixth (t : ℝ) (h : t = -(Real.pi / 3) ∨ t = Real.pi / 3 ∨
    t = -(5 * Real.pi / 3) ∨ t = 5 * Real.pi / 3) : Real.cos t = 1 / 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi_div_three]
  · exact Real.cos_pi_div_three
  · rw [Real.cos_neg, cos_five_pi_div_three]
  · exact cos_five_pi_div_three

theorem cos_half (t : ℝ) (h : t = -Real.pi ∨ t = Real.pi) : Real.cos t = -1 := by
  rcases h with rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi]
  · exact Real.cos_pi

/-! ## 内积表 -/

/-- 上环两点的内积。 -/
def uq : ℝ := (3 * codeM ^ 2 - 1) / 2

/-- 相对跨层的内积。 -/
def gq : ℝ := -(codeM * (2 + 3 * bq))

/-- 内积的七种类型。 -/
def typ : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 1, 2, 1, 2], ![1, 0, 5, 3, 6, 3, 5], ![2, 5, 0, 5, 4, 6, 4],
    ![1, 3, 5, 0, 5, 3, 6], ![2, 6, 4, 5, 0, 5, 4], ![1, 3, 6, 3, 5, 0, 5],
    ![2, 5, 4, 6, 4, 5, 0]]

/-- 各类型的内积值。 -/
def val : Fin 7 → ℝ := ![1, codeM, -bq, uq, codeM, codeM, gq]

/-- 编码的内积表。 -/
def gtab (i j : Fin 7) : ℝ := val (typ i j)

theorem typ_symm (i j : Fin 7) : typ i j = typ j i := by revert i j; decide

theorem gtab_symm (i j : Fin 7) : gtab i j = gtab j i := by
  unfold gtab; rw [typ_symm]

theorem optSeven_norm (i : Fin 7) : ‖optSeven i‖ = 1 := by
  obtain ⟨hl, hu, -⟩ := codeM_spec
  have hm2 : codeM ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hb0, hb1, _, _⟩ := depth_rels
  have hb2 : (-bq) ^ 2 ≤ 1 := by nlinarith
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0]; exact xyz_north_norm
  · rw [optSeven_1]; exact polar_norm hm2
  · rw [optSeven_2]; exact polar_norm hb2
  · rw [optSeven_3]; exact polar_norm hm2
  · rw [optSeven_4]; exact polar_norm hb2
  · rw [optSeven_5]; exact polar_norm hm2
  · rw [optSeven_6]; exact polar_norm hb2

theorem gram_lt (i j : Fin 7) (hij : i < j) : ⟪optSeven i, optSeven j⟫ = gtab i j := by
  obtain ⟨hl, hu, -⟩ := codeM_spec
  obtain ⟨hb0, hb1, hb_eq, hcross⟩ := depth_rels
  have hm2 : 0 ≤ 1 - codeM ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 - bq ^ 2 := by nlinarith
  have hnorth_up (a : ℝ) : ⟪xyz 0 0 1, polar codeM a⟫ = codeM := by
    simp [polar, inner_xyz]
  have hnorth_dn (a : ℝ) : ⟪xyz 0 0 1, polar (-bq) a⟫ = -bq := by
    simp [polar, inner_xyz]
  have hcross_pos (a c : ℝ) (hcos : Real.cos (a - c) = 1 / 2) :
      ⟪polar codeM a, polar (-bq) c⟫ = codeM := by
    rw [polar_inner, hcos, neg_sq]
    linarith [hcross]
  have hcross_pos' (a c : ℝ) (hcos : Real.cos (a - c) = 1 / 2) :
      ⟪polar (-bq) a, polar codeM c⟫ = codeM := by
    rw [real_inner_comm]
    exact hcross_pos c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have hcross_opp (a c : ℝ) (hcos : Real.cos (a - c) = -1) :
      ⟪polar codeM a, polar (-bq) c⟫ = gq := by
    rw [polar_inner, hcos, neg_sq]
    unfold gq
    linarith [hcross]
  have hcross_opp' (a c : ℝ) (hcos : Real.cos (a - c) = -1) :
      ⟪polar (-bq) a, polar codeM c⟫ = gq := by
    rw [real_inner_comm]
    exact hcross_opp c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have hup_up (a c : ℝ) (hcos : Real.cos (a - c) = -(1 / 2)) :
      ⟪polar codeM a, polar codeM c⟫ = uq := by
    rw [polar_inner, hcos, ← sq, Real.sq_sqrt hm2]
    unfold uq
    ring
  have hdn_dn (a c : ℝ) (hcos : Real.cos (a - c) = -(1 / 2)) :
      ⟪polar (-bq) a, polar (-bq) c⟫ = codeM := by
    rw [polar_inner, hcos, neg_sq, ← sq, Real.sq_sqrt hb2]
    linarith [hb_eq]
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd hij (by decide)
  all_goals simp only [gtab, typ, val, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [optSeven_0, optSeven_1, hnorth_up]
  · rw [optSeven_0, optSeven_2, hnorth_dn]
  · rw [optSeven_0, optSeven_3, hnorth_up]
  · rw [optSeven_0, optSeven_4, hnorth_dn]
  · rw [optSeven_0, optSeven_5, hnorth_up]
  · rw [optSeven_0, optSeven_6, hnorth_dn]
  · rw [optSeven_1, optSeven_2, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]
  · rw [optSeven_1, optSeven_3, hup_up _ _ (cos_third _ (Or.inl (by ring)))]
  · rw [optSeven_1, optSeven_4, hcross_opp _ _ (cos_half _ (Or.inl (by ring)))]
  · rw [optSeven_1, optSeven_5, hup_up _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))]
  · rw [optSeven_1, optSeven_6,
      hcross_pos _ _ (cos_sixth _ (Or.inr (Or.inr (Or.inl (by ring)))))]
  · rw [optSeven_2, optSeven_3, hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))]
  · rw [optSeven_2, optSeven_4, hdn_dn _ _ (cos_third _ (Or.inl (by ring)))]
  · rw [optSeven_2, optSeven_5, hcross_opp' _ _ (cos_half _ (Or.inl (by ring)))]
  · rw [optSeven_2, optSeven_6, hdn_dn _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))]
  · rw [optSeven_3, optSeven_4, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]
  · rw [optSeven_3, optSeven_5, hup_up _ _ (cos_third _ (Or.inl (by ring)))]
  · rw [optSeven_3, optSeven_6, hcross_opp _ _ (cos_half _ (Or.inl (by ring)))]
  · rw [optSeven_4, optSeven_5, hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))]
  · rw [optSeven_4, optSeven_6, hdn_dn _ _ (cos_third _ (Or.inl (by ring)))]
  · rw [optSeven_5, optSeven_6, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]

/-- 编码的全部内积。 -/
theorem gram_O (i j : Fin 7) : ⟪optSeven i, optSeven j⟫ = gtab i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact gram_lt i j h
  · rw [real_inner_self_eq_norm_sq, optSeven_norm]
    have : typ i i = 0 := by revert i; decide
    simp [gtab, this, val]
  · rw [real_inner_comm, gram_lt j i h, gtab_symm]

end Sphere.Work.M529.First
