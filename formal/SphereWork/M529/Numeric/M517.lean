import SphereTasks.Part1A
import SphereTasks.Part5

namespace Sphere.Proofs.M529Work.Numeric
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M517Aux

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

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - t ^ 2) * Real.cos (a - c) + s * t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

private lemma polar_norm {z a : ℝ} (hz : z ^ 2 ≤ 1) : ‖polar z a‖ = 1 := by
  have hsq : ‖polar z a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polar_inner, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)]
    ring
  nlinarith [norm_nonneg (polar z a)]

private lemma xyz_north_norm : ‖xyz 0 0 1‖ = 1 := by
  have hsq : ‖xyz 0 0 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]
    norm_num
  nlinarith [norm_nonneg (xyz 0 0 1)]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma depth_rels {m : ℝ} (hm : isCodeRoot m) :
    let b := gapDepth m (2 * Real.pi / 3)
    0 < b ∧ b < 1 ∧ (3 * b ^ 2 - 1) / 2 = m ∧
      Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - b ^ 2) / 2 = m * (1 + b) := by
  obtain ⟨hl, hu, hp⟩ := hm
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 / 4 := by linarith
  have hm₂ : m ^ 2 ≤ 1 / 16 := by nlinarith
  let b := gapDepth m (2 * Real.pi / 3)
  have hd : 0 < 1 + 3 * m ^ 2 := by positivity
  have hb : b * (1 + 3 * m ^ 2) = 1 - 5 * m ^ 2 := by
    apply (eq_div_iff hd.ne').mp
    dsimp only [b, gapDepth]
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb_pos : 0 < b := by nlinarith
  have hb_lt : b < 1 := by nlinarith
  have hb₂ : 3 * b ^ 2 = 1 + 2 * m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3 * b ^ 2 * (1 + 3 * m ^ 2) ^ 2 = 3 * (b * (1 + 3 * m ^ 2)) ^ 2 := by ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 -
            2 * (m - 1) * (3 * m + 1) * (3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1) := by
        rw [hb]; ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 := by rw [hp]; ring
  refine ⟨hb_pos, hb_lt, by linarith, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - m ^ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]
  nlinarith [hb, hb₂]

private lemma optSeven_0 : optSeven 0 = xyz 0 0 1 := by
  simp [optSeven, gapPoints]

private lemma optSeven_1 : optSeven 1 = polar codeM 0 := by
  simp [optSeven, gapPoints]

private lemma optSeven_2 :
    optSeven 2 = polar (-gapDepth codeM (2 * Real.pi / 3)) (Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_3 : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  simp [optSeven, gapPoints]

private lemma optSeven_4 :
    optSeven 4 = polar (-gapDepth codeM (2 * Real.pi / 3)) Real.pi := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_5 : optSeven 5 = polar codeM (4 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma optSeven_6 :
    optSeven 6 = polar (-gapDepth codeM (2 * Real.pi / 3)) (5 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

private lemma cos_third (t : ℝ) (h : t = -(2 * Real.pi / 3) ∨ t = 2 * Real.pi / 3 ∨
    t = -(4 * Real.pi / 3) ∨ t = 4 * Real.pi / 3) : Real.cos t = -(1 / 2) := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, cos_two_pi_div_three]
  · exact cos_two_pi_div_three
  · rw [Real.cos_neg, cos_four_pi_div_three]
  · exact cos_four_pi_div_three

private lemma cos_sixth (t : ℝ) (h : t = -(Real.pi / 3) ∨ t = Real.pi / 3 ∨
    t = -(5 * Real.pi / 3) ∨ t = 5 * Real.pi / 3) : Real.cos t = 1 / 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi_div_three]
  · exact Real.cos_pi_div_three
  · rw [Real.cos_neg, cos_five_pi_div_three]
  · exact cos_five_pi_div_three

private lemma cos_half (t : ℝ) (h : t = -Real.pi ∨ t = Real.pi) : Real.cos t = -1 := by
  rcases h with rfl | rfl
  · rw [Real.cos_neg, Real.cos_pi]
  · exact Real.cos_pi

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private def contactSet : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 3), (0, 5), (1, 2), (1, 6), (2, 3), (2, 4), (2, 6), (3, 4), (4, 5), (4, 6), (5, 6)}

private lemma optSeven_norm (i : Fin 7) : ‖optSeven i‖ = 1 := by
  have hm := codeM_spec.1
  have hm2 : codeM ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2.1]
  obtain ⟨hb0, hb1, _, _⟩ := depth_rels hm
  have hb2 : (-gapDepth codeM (2 * Real.pi / 3)) ^ 2 ≤ 1 := by nlinarith
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0]; exact xyz_north_norm
  · rw [optSeven_1]; exact polar_norm hm2
  · rw [optSeven_2]; exact polar_norm hb2
  · rw [optSeven_3]; exact polar_norm hm2
  · rw [optSeven_4]; exact polar_norm hb2
  · rw [optSeven_5]; exact polar_norm hm2
  · rw [optSeven_6]; exact polar_norm hb2

private noncomputable def tF_val : ℝ :=
  -codeM * gapDepth codeM (2 * Real.pi / 3) -
    2 * codeM * (1 + gapDepth codeM (2 * Real.pi / 3))

private lemma optSeven_inner_table (i j : Fin 7) (hij : i < j) :
    ((i, j) ∈ contactSet → ⟪optSeven i, optSeven j⟫ = codeM) ∧
    ((i, j) ∉ contactSet → ⟪optSeven i, optSeven j⟫ < codeM) ∧
    ((i, j) ∈ ({(1, 4), (2, 5), (3, 6)} : Finset (Fin 7 × Fin 7)) →
      ⟪optSeven i, optSeven j⟫ = tF_val) ∧
    ((i, j) ∉ ({(1, 4), (2, 5), (3, 6)} : Finset (Fin 7 × Fin 7)) →
      tF_val < ⟪optSeven i, optSeven j⟫) := by
  have hm := codeM_spec.1
  have hm0 : 0.21 < codeM := by linarith [hm.1]
  have hm1 : codeM < 0.22 := by linarith [hm.2.1]
  let b := gapDepth codeM (2 * Real.pi / 3)
  obtain ⟨hb0, hb1, hb_eq, hcross⟩ := depth_rels hm
  have hnb : tF_val < -b := by
    dsimp [tF_val, b]
    nlinarith
  have hntU : tF_val < (3 * codeM ^ 2 - 1) / 2 := by
    dsimp [tF_val, b]
    nlinarith
  have hntF : tF_val < codeM := by
    dsimp [tF_val, b]
    nlinarith
  have htU_lt : (3 * codeM ^ 2 - 1) / 2 < codeM := by nlinarith
  have hnb_lt : -b < codeM := by linarith
  have hnorth_up (a : ℝ) : ⟪xyz 0 0 1, polar codeM a⟫ = codeM := by
    simp [polar, inner_xyz]
  have hnorth_dn (a : ℝ) : ⟪xyz 0 0 1, polar (-b) a⟫ = -b := by
    simp [polar, inner_xyz]
  have hcross_pos (a c : ℝ) (hcos : Real.cos (a - c) = 1 / 2) :
      ⟪polar codeM a, polar (-b) c⟫ = codeM := by
    rw [polar_inner, hcos, neg_sq]
    linarith [hcross]
  have hcross_pos' (a c : ℝ) (hcos : Real.cos (a - c) = 1 / 2) :
      ⟪polar (-b) a, polar codeM c⟫ = codeM := by
    rw [real_inner_comm]
    exact hcross_pos c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have hcross_opp (a c : ℝ) (hcos : Real.cos (a - c) = -1) :
      ⟪polar codeM a, polar (-b) c⟫ = tF_val := by
    rw [polar_inner, hcos, neg_sq]
    dsimp [tF_val, b]
    linarith [hcross]
  have hcross_opp' (a c : ℝ) (hcos : Real.cos (a - c) = -1) :
      ⟪polar (-b) a, polar codeM c⟫ = tF_val := by
    rw [real_inner_comm]
    exact hcross_opp c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have hup_up (a c : ℝ) (hcos : Real.cos (a - c) = -(1 / 2)) :
      ⟪polar codeM a, polar codeM c⟫ = (3 * codeM ^ 2 - 1) / 2 := by
    rw [polar_inner, hcos, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - codeM ^ 2)]
    ring
  have hdn_dn (a c : ℝ) (hcos : Real.cos (a - c) = -(1 / 2)) :
      ⟪polar (-b) a, polar (-b) c⟫ = codeM := by
    rw [polar_inner, hcos, neg_sq, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]
    linarith [hb_eq]
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | refine ⟨fun _ => ?_, fun h => absurd (by decide) h, fun h => absurd h (by decide), fun _ => ?_⟩
    | refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), fun _ => ?_⟩
    | refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun h => absurd (by decide) h⟩
  -- (0, 1)
  · rw [optSeven_0, optSeven_1, hnorth_up]
  · rw [optSeven_0, optSeven_1, hnorth_up]; exact hntF
  -- (0, 2)
  · rw [optSeven_0, optSeven_2, hnorth_dn _]; exact hnb_lt
  · rw [optSeven_0, optSeven_2, hnorth_dn _]; exact hnb
  -- (0, 3)
  · rw [optSeven_0, optSeven_3, hnorth_up]
  · rw [optSeven_0, optSeven_3, hnorth_up]; exact hntF
  -- (0, 4)
  · rw [optSeven_0, optSeven_4, hnorth_dn _]; exact hnb_lt
  · rw [optSeven_0, optSeven_4, hnorth_dn _]; exact hnb
  -- (0, 5)
  · rw [optSeven_0, optSeven_5, hnorth_up]
  · rw [optSeven_0, optSeven_5, hnorth_up]; exact hntF
  -- (0, 6)
  · rw [optSeven_0, optSeven_6, hnorth_dn _]; exact hnb_lt
  · rw [optSeven_0, optSeven_6, hnorth_dn _]; exact hnb
  -- (1, 2)
  · rw [optSeven_1, optSeven_2]; exact hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [optSeven_1, optSeven_2, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]; exact hntF
  -- (1, 3)
  · rw [optSeven_1, optSeven_3, hup_up _ _ (cos_third _ (Or.inl (by ring)))]; exact htU_lt
  · rw [optSeven_1, optSeven_3, hup_up _ _ (cos_third _ (Or.inl (by ring)))]; exact hntU
  -- (1, 4)
  · rw [optSeven_1, optSeven_4, hcross_opp _ _ (cos_half _ (Or.inl (by ring)))]; exact hntF
  · rw [optSeven_1, optSeven_4]; exact hcross_opp _ _ (cos_half _ (Or.inl (by ring)))
  -- (1, 5)
  · rw [optSeven_1, optSeven_5, hup_up _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))]; exact htU_lt
  · rw [optSeven_1, optSeven_5, hup_up _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))]; exact hntU
  -- (1, 6)
  · rw [optSeven_1, optSeven_6]; exact hcross_pos _ _ (cos_sixth _ (Or.inr (Or.inr (Or.inl (by ring)))))
  · rw [optSeven_1, optSeven_6, hcross_pos _ _ (cos_sixth _ (Or.inr (Or.inr (Or.inl (by ring)))))]; exact hntF
  -- (2, 3)
  · rw [optSeven_2, optSeven_3]; exact hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [optSeven_2, optSeven_3, hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))]; exact hntF
  -- (2, 4)
  · rw [optSeven_2, optSeven_4]; exact hdn_dn _ _ (cos_third _ (Or.inl (by ring)))
  · rw [optSeven_2, optSeven_4, hdn_dn _ _ (cos_third _ (Or.inl (by ring)))]; exact hntF
  -- (2, 5)
  · rw [optSeven_2, optSeven_5, hcross_opp' _ _ (cos_half _ (Or.inl (by ring)))]; exact hntF
  · rw [optSeven_2, optSeven_5]; exact hcross_opp' _ _ (cos_half _ (Or.inl (by ring)))
  -- (2, 6)
  · rw [optSeven_2, optSeven_6]; exact hdn_dn _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))
  · rw [optSeven_2, optSeven_6, hdn_dn _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))]; exact hntF
  -- (3, 4)
  · rw [optSeven_3, optSeven_4]; exact hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [optSeven_3, optSeven_4, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]; exact hntF
  -- (3, 5)
  · rw [optSeven_3, optSeven_5, hup_up _ _ (cos_third _ (Or.inl (by ring)))]; exact htU_lt
  · rw [optSeven_3, optSeven_5, hup_up _ _ (cos_third _ (Or.inl (by ring)))]; exact hntU
  -- (3, 6)
  · rw [optSeven_3, optSeven_6, hcross_opp _ _ (cos_half _ (Or.inl (by ring)))]; exact hntF
  · rw [optSeven_3, optSeven_6]; exact hcross_opp _ _ (cos_half _ (Or.inl (by ring)))
  -- (4, 5)
  · rw [optSeven_4, optSeven_5]; exact hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [optSeven_4, optSeven_5, hcross_pos' _ _ (cos_sixth _ (Or.inl (by ring)))]; exact hntF
  -- (4, 6)
  · rw [optSeven_4, optSeven_6]; exact hdn_dn _ _ (cos_third _ (Or.inl (by ring)))
  · rw [optSeven_4, optSeven_6, hdn_dn _ _ (cos_third _ (Or.inl (by ring)))]; exact hntF
  -- (5, 6)
  · rw [optSeven_5, optSeven_6]; exact hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [optSeven_5, optSeven_6, hcross_pos _ _ (cos_sixth _ (Or.inl (by ring)))]; exact hntF

private lemma optSeven_config : Configuration optSeven := by
  refine ⟨fun i j hij => ?_, optSeven_norm⟩
  by_contra hne
  have hm := codeM_spec.1
  have hm_lt : codeM < 1 := by linarith [hm.2.1]
  have hle : ⟪optSeven i, optSeven j⟫ ≤ codeM := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · by_cases hc : (i, j) ∈ contactSet
      · exact ((optSeven_inner_table i j hlt).1 hc).le
      · exact ((optSeven_inner_table i j hlt).2.1 hc).le
    · rw [real_inner_comm]
      by_cases hc : (j, i) ∈ contactSet
      · exact ((optSeven_inner_table j i hlt).1 hc).le
      · exact ((optSeven_inner_table j i hlt).2.1 hc).le
  have hself : ⟪optSeven i, optSeven j⟫ = 1 := by
    rw [hij, real_inner_self_eq_norm_sq, optSeven_norm j]
    norm_num
  linarith

private lemma optSeven_maxEq : MaxEq optSeven codeM := by
  refine ⟨fun i j hij => ?_, 0, 1, by decide, ?_⟩
  · by_cases hc : (i, j) ∈ contactSet
    · exact ((optSeven_inner_table i j hij).1 hc).le
    · exact ((optSeven_inner_table i j hij).2.1 hc).le
  · exact ((optSeven_inner_table 0 1 (by decide)).1 (by decide)).symm

private lemma optSeven_contact_ncard :
    {e : Fin 7 × Fin 7 | e.1 < e.2 ∧ ⟪optSeven e.1, optSeven e.2⟫ = codeM}.ncard = 12 := by
  have hset :
      {e : Fin 7 × Fin 7 | e.1 < e.2 ∧ ⟪optSeven e.1, optSeven e.2⟫ = codeM} =
        (contactSet : Set (Fin 7 × Fin 7)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hij, heq⟩
      by_contra hnot
      have hlt := (optSeven_inner_table i j hij).2.1 hnot
      linarith
    · intro hmem
      have hij : i < j := by
        rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [contactSet]
      exact ⟨hij, (optSeven_inner_table i j hij).1 hmem⟩
  rw [hset, Set.ncard_coe_finset]
  decide

private lemma optSeven_pole_tF (k : Fin 7) : ⟪optSeven 0, optSeven k⟫ ≠ tF_val := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [real_inner_self_eq_norm_sq, optSeven_norm 0]
    have hm := codeM_spec.1
    have hb0 := (depth_rels hm).1
    have hm0 : 0 < codeM := by linarith [hm.1]
    dsimp [tF_val]
    nlinarith
  · have h0k : (0 : Fin 7) < k := Fin.pos_of_ne_zero hk
    have hnot : ((0 : Fin 7), k) ∉ ({(1, 4), (2, 5), (3, 6)} : Finset (Fin 7 × Fin 7)) := by
      fin_cases k <;> decide
    exact ((optSeven_inner_table 0 k h0k).2.2.2 hnot).ne'

private lemma optSeven_nonpole_tF (i : Fin 7) (hi : i ≠ 0) :
    ∃ j : Fin 7, ⟪optSeven i, optSeven j⟫ = tF_val := by
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨4, (optSeven_inner_table 1 4 (by decide)).2.2.1 (by decide)⟩
  · exact ⟨5, (optSeven_inner_table 2 5 (by decide)).2.2.1 (by decide)⟩
  · exact ⟨6, (optSeven_inner_table 3 6 (by decide)).2.2.1 (by decide)⟩
  · exact ⟨1, by rw [real_inner_comm]; exact (optSeven_inner_table 1 4 (by decide)).2.2.1 (by decide)⟩
  · exact ⟨2, by rw [real_inner_comm]; exact (optSeven_inner_table 2 5 (by decide)).2.2.1 (by decide)⟩
  · exact ⟨3, by rw [real_inner_comm]; exact (optSeven_inner_table 3 6 (by decide)).2.2.1 (by decide)⟩

private noncomputable def turnLM (a s : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s 1
  map_add' p q := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring

private lemma turn_norm (a s : ℝ) (hs : Sign s) (p : E) : ‖turn a s 1 p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖turn a s 1 p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := by
      ext k; fin_cases k <;> rfl
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [inner_xyz, inner_xyz]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      (Real.cos a * p 0 - Real.sin a * (s * p 1)) * (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
          (Real.sin a * p 0 + Real.cos a * (s * p 1)) * (Real.sin a * p 0 + Real.cos a * (s * p 1)) +
          1 * p 2 * (1 * p 2) =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * p 0 ^ 2 +
            (Real.cos a ^ 2 + Real.sin a ^ 2) * (s ^ 2 * p 1 ^ 2) + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hcs, hs2]; ring
  nlinarith [norm_nonneg (turn a s 1 p), norm_nonneg p]

private noncomputable def turnO (a s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM a s) (turn_norm a s hs)).toLinearIsometryEquiv rfl

private lemma turn_xyz_north (a s : ℝ) : turn a s 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k
  fin_cases k <;> simp [turn, xyz]

private lemma turn_polar_pos (a z φ : ℝ) : turn a 1 1 (polar z φ) = polar z (φ + a) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

private lemma turn_polar_neg (a z φ : ℝ) : turn a (-1) 1 (polar z φ) = polar z (a - φ) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_sub, Real.sin_sub] <;> ring

private lemma polar_add_two_pi (z φ : ℝ) : polar z (φ + 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polar_sub_two_pi (z φ : ℝ) : polar z (φ - 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma turn_add_pos (a b : ℝ) (p : E) :
    turn (a + b) 1 1 p = turn a 1 1 (turn b 1 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

private lemma turn_neg_comp (a : ℝ) (p : E) :
    turn a (-1) 1 p = turn a 1 1 (turn 0 (-1) 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz]

private lemma turn_zero_pos (p : E) : turn 0 1 1 p = p := by
  ext k
  fin_cases k <;> simp [turn, xyz]

private def rotPerm : Fin 7 → Fin 7 := ![0, 3, 4, 5, 6, 1, 2]
private def refPerm : Fin 7 → Fin 7 := ![0, 1, 6, 5, 4, 3, 2]

private lemma rot_optSeven (i : Fin 7) :
    turn (2 * Real.pi / 3) 1 1 (optSeven i) = optSeven (rotPerm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0, turn_xyz_north, ← optSeven_0]; refine congrArg optSeven ?_; decide
  · rw [optSeven_1, turn_polar_pos, zero_add, ← optSeven_3]; refine congrArg optSeven ?_; decide
  · rw [optSeven_2, turn_polar_pos, show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      ← optSeven_4]; refine congrArg optSeven ?_; decide
  · rw [optSeven_3, turn_polar_pos, show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring,
      ← optSeven_5]; refine congrArg optSeven ?_; decide
  · rw [optSeven_4, turn_polar_pos, show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring,
      ← optSeven_6]; refine congrArg optSeven ?_; decide
  · rw [optSeven_5, turn_polar_pos, show 4 * Real.pi / 3 + 2 * Real.pi / 3 = 0 + 2 * Real.pi by ring,
      polar_add_two_pi, ← optSeven_1]; refine congrArg optSeven ?_; decide
  · rw [optSeven_6, turn_polar_pos,
      show 5 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + 2 * Real.pi by ring,
      polar_add_two_pi, ← optSeven_2]; refine congrArg optSeven ?_; decide

private lemma ref_optSeven (i : Fin 7) :
    turn 0 (-1) 1 (optSeven i) = optSeven (refPerm i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0, turn_xyz_north, ← optSeven_0]; refine congrArg optSeven ?_; decide
  · rw [optSeven_1, turn_polar_neg, sub_zero, ← optSeven_1]; refine congrArg optSeven ?_; decide
  · rw [optSeven_2, turn_polar_neg, show 0 - Real.pi / 3 = 5 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_6]; refine congrArg optSeven ?_; decide
  · rw [optSeven_3, turn_polar_neg, show 0 - 2 * Real.pi / 3 = 4 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_5]; refine congrArg optSeven ?_; decide
  · rw [optSeven_4, turn_polar_neg, show 0 - Real.pi = Real.pi - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_4]; refine congrArg optSeven ?_; decide
  · rw [optSeven_5, turn_polar_neg, show 0 - 4 * Real.pi / 3 = 2 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_3]; refine congrArg optSeven ?_; decide
  · rw [optSeven_6, turn_polar_neg, show 0 - 5 * Real.pi / 3 = Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_2]; refine congrArg optSeven ?_; decide

private def c3vPerm (j : Fin 3) (pos : Bool) : Fin 7 → Fin 7 :=
  let r := match j with
    | 0 => id
    | 1 => rotPerm
    | 2 => rotPerm ∘ rotPerm
  if pos then r else r ∘ refPerm

private lemma turn_C3v_pos (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) 1 1 (optSeven i) = optSeven (c3vPerm j true i) := by
  rcases fin3_cases j with rfl | rfl | rfl
  · simp [c3vPerm, turn_zero_pos]
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num, rot_optSeven]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by
        norm_num; ring,
      turn_add_pos, rot_optSeven, rot_optSeven]
    rfl

private lemma turn_C3v_neg (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) (-1) 1 (optSeven i) = optSeven (c3vPerm j false i) := by
  rw [turn_neg_comp, ref_optSeven]
  rcases fin3_cases j with rfl | rfl | rfl
  · simp [c3vPerm, turn_zero_pos]
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num, rot_optSeven]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by
        norm_num; ring,
      turn_add_pos, rot_optSeven, rot_optSeven]
    rfl

private lemma C3v_preserves (j : Fin 3) (s : ℝ) (hs : Sign s) :
    Preserves optSeven (turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1) := by
  let U := turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs
  have hU : (U : E → E) = turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 := rfl
  rw [← hU]
  have hsub : (U : E → E) '' Set.range optSeven ⊆ Set.range optSeven := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hU]
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]; exact ⟨_, rfl⟩
    · rw [turn_C3v_neg]; exact ⟨_, rfl⟩
  have hge : (Set.range optSeven).ncard ≤ ((U : E → E) '' Set.range optSeven).ncard := by
    rw [Set.ncard_image_of_injective _ U.injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge (Set.finite_range optSeven)

private lemma fullGroup_optSeven : FullGroup optSeven = C3v := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hpres⟩
    have hU0 : U (optSeven 0) = optSeven 0 := by
      have hmem : U (optSeven 0) ∈ Set.range optSeven := by
        rw [← hpres]; exact ⟨optSeven 0, ⟨0, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      by_contra hne0
      have hi0 : i ≠ 0 := fun h0 => hne0 (hi.symm.trans (congrArg optSeven h0))
      obtain ⟨j, hj⟩ := optSeven_nonpole_tF i hi0
      have hj_mem : optSeven j ∈ U '' Set.range optSeven := by
        rw [hpres]; exact ⟨j, rfl⟩
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hj_mem
      have heq : ⟪optSeven 0, optSeven k⟫ = tF_val := by
        calc
          ⟪optSeven 0, optSeven k⟫ = ⟪U (optSeven 0), U (optSeven k)⟫ :=
            (U.inner_map_map _ _).symm
          _ = ⟪optSeven i, optSeven j⟫ := by rw [hi, hk]
          _ = tF_val := hj
      exact optSeven_pole_tF k heq
    have hupper (k : Fin 7) (hk : k = 1 ∨ k = 3) :
        U (optSeven k) = optSeven 1 ∨ U (optSeven k) = optSeven 3 ∨ U (optSeven k) = optSeven 5 := by
      have hmem : U (optSeven k) ∈ Set.range optSeven := by
        rw [← hpres]; exact ⟨optSeven k, ⟨k, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      have h0i : ⟪optSeven 0, optSeven i⟫ = codeM := by
        calc
          ⟪optSeven 0, optSeven i⟫ = ⟪U (optSeven 0), U (optSeven k)⟫ := by
            rw [hU0, hi]
          _ = ⟪optSeven 0, optSeven k⟫ := U.inner_map_map _ _
          _ = codeM := by
            rcases hk with rfl | rfl
            · exact (optSeven_inner_table 0 1 (by decide)).1 (by decide)
            · exact (optSeven_inner_table 0 3 (by decide)).1 (by decide)
      have hi_upper : i = 1 ∨ i = 3 ∨ i = 5 := by
        rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [real_inner_self_eq_norm_sq, optSeven_norm 0] at h0i
          linarith [codeM_spec.1.2.1]
        · exact Or.inl rfl
        · exfalso
          exact ((optSeven_inner_table 0 2 (by decide)).2.1 (by decide)).ne h0i
        · exact Or.inr (Or.inl rfl)
        · exfalso
          exact ((optSeven_inner_table 0 4 (by decide)).2.1 (by decide)).ne h0i
        · exact Or.inr (Or.inr rfl)
        · exfalso
          exact ((optSeven_inner_table 0 6 (by decide)).2.1 (by decide)).ne h0i
      rcases hi_upper with rfl | rfl | rfl
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)
    have hU1 := hupper 1 (Or.inl rfl)
    have hU3 := hupper 3 (Or.inr rfl)
    have hU13 : U (optSeven 1) ≠ U (optSeven 3) := fun h =>
      optSeven_config.1.ne (by decide : (1 : Fin 7) ≠ 3) (U.injective h)
    have hmatch (j : Fin 3) (s : ℝ) (hs : Sign s)
        (h1 : turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (optSeven 1) = U (optSeven 1))
        (h3 : turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (optSeven 3) = U (optSeven 3)) :
        (U : E → E) ∈ C3v := by
      let V := turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs
      have hV0 : V (optSeven 0) = U (optSeven 0) := by
        change turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 (optSeven 0) = U (optSeven 0)
        rw [optSeven_0, turn_xyz_north, ← optSeven_0, hU0]
      have hV1 : V (optSeven 1) = U (optSeven 1) := h1
      have hV3 : V (optSeven 3) = U (optSeven 3) := h3
      have hm := codeM_spec.1
      let r := Real.sqrt (1 - codeM ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hm.1, hm.2.1])
      let s3 := Real.sin (2 * Real.pi / 3)
      have hs3_sq : s3 ^ 2 = 3 / 4 := by
        have h := Real.cos_sq_add_sin_sq (2 * Real.pi / 3)
        rw [cos_two_pi_div_three] at h
        dsimp [s3]
        linarith
      have hs3_ne : s3 ≠ 0 := by intro h; rw [h] at hs3_sq; norm_num at hs3_sq
      have he001 : xyz 0 0 1 = optSeven 0 := optSeven_0.symm
      have he100 : xyz 1 0 0 = r⁻¹ • (optSeven 1 - codeM • optSeven 0) := by
        rw [optSeven_1, optSeven_0]
        ext k
        fin_cases k <;> simp [polar, xyz, r, hr_pos.ne']
      have he010 :
          xyz 0 1 0 = (r * s3)⁻¹ •
            (optSeven 3 - codeM • optSeven 0 + (1 / 2 : ℝ) • (optSeven 1 - codeM • optSeven 0)) := by
        rw [optSeven_3, optSeven_1, optSeven_0]
        ext k
        rcases fin3_cases k with rfl | rfl | rfl
        · simp [polar, xyz, cos_two_pi_div_three]; ring
        · simp [polar, xyz]
          dsimp [r, s3]
          field_simp [show Real.sqrt (1 - codeM ^ 2) ≠ 0 from hr_pos.ne',
            show Real.sin (2 * Real.pi / 3) ≠ 0 from hs3_ne]
        · simp [polar, xyz]
      have hVe001 : V (xyz 0 0 1) = U (xyz 0 0 1) := by rw [he001, hV0]
      have hVe100 : V (xyz 1 0 0) = U (xyz 1 0 0) := by
        rw [he100, map_smul, map_sub, map_smul, map_smul, map_sub, map_smul, hV1, hV0]
      have hVe010 : V (xyz 0 1 0) = U (xyz 0 1 0) := by
        rw [he010, map_smul, map_add, map_sub, map_smul, map_smul, map_sub, map_smul,
          map_smul, map_add, map_sub, map_smul, map_smul, map_sub, map_smul, hV3, hV0, hV1]
      have hUV : (U : E → E) = (V : E → E) := by
        ext p k
        have hp : p = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
          ext m
          fin_cases m <;> simp [xyz]
        have hVp : V p = U p := by
          conv_lhs => rw [hp]
          conv_rhs => rw [hp]
          simp only [map_add, map_smul, hVe100, hVe010, hVe001]
        rw [hVp]
      rw [hUV]
      exact ⟨j, s, hs, rfl⟩
    rcases hU1 with h1 | h1 | h1 <;> rcases hU3 with h3 | h3 | h3
    · exact absurd (h1.trans h3.symm) hU13
    · exact hmatch 0 1 (Or.inl rfl)
        (by rw [turn_C3v_pos 0 1, show c3vPerm 0 true 1 = 1 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos 0 3, show c3vPerm 0 true 3 = 3 by decide]; exact h3.symm)
    · exact hmatch 0 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg 0 1, show c3vPerm 0 false 1 = 1 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg 0 3, show c3vPerm 0 false 3 = 5 by decide]; exact h3.symm)
    · exact hmatch 1 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg 1 1, show c3vPerm 1 false 1 = 3 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg 1 3, show c3vPerm 1 false 3 = 1 by decide]; exact h3.symm)
    · exact absurd (h1.trans h3.symm) hU13
    · exact hmatch 1 1 (Or.inl rfl)
        (by rw [turn_C3v_pos 1 1, show c3vPerm 1 true 1 = 3 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos 1 3, show c3vPerm 1 true 3 = 5 by decide]; exact h3.symm)
    · exact hmatch 2 1 (Or.inl rfl)
        (by rw [turn_C3v_pos 2 1, show c3vPerm 2 true 1 = 5 by decide]; exact h1.symm)
        (by rw [turn_C3v_pos 2 3, show c3vPerm 2 true 3 = 1 by decide]; exact h3.symm)
    · exact hmatch 2 (-1) (Or.inr rfl)
        (by rw [turn_C3v_neg 2 1, show c3vPerm 2 false 1 = 5 by decide]; exact h1.symm)
        (by rw [turn_C3v_neg 2 3, show c3vPerm 2 false 3 = 3 by decide]; exact h3.symm)
    · exact absurd (h1.trans h3.symm) hU13
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨⟨turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs, rfl⟩, C3v_preserves j s hs⟩

private lemma optSeven_orbit_0 :
    orbit C3v (optSeven 0) = {optSeven 0} := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rw [optSeven_0, turn_xyz_north]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
      by simp [turn_zero_pos]⟩

private lemma optSeven_orbit_1 :
    orbit C3v (optSeven 1) = ({optSeven 1, optSeven 3, optSeven 5} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm]
    · rw [turn_C3v_neg]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm, refPerm]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 0 1, show c3vPerm 0 true 1 = 1 by decide]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 1 1, show c3vPerm 1 true 1 = 3 by decide]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 2 1, show c3vPerm 2 true 1 = 5 by decide]⟩

private lemma optSeven_orbit_2 :
    orbit C3v (optSeven 2) = ({optSeven 2, optSeven 4, optSeven 6} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_pos]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm]
    · rw [turn_C3v_neg]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [c3vPerm, rotPerm, refPerm]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 0 2, show c3vPerm 0 true 2 = 2 by decide]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 1 2, show c3vPerm 1 true 2 = 4 by decide]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_pos 2 2, show c3vPerm 2 true 2 = 6 by decide]⟩

private lemma optSeven_hasType : HasType optSeven C3v [1, 3, 3] := by
  constructor
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simpa using fullGroup_optSeven⟩
  · rw [fullGroup_optSeven]
    let p : Fin 3 → E := ![optSeven 0, optSeven 1, optSeven 2]
    refine ⟨p, ?_, ?_⟩
    · intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · refine ⟨⟨0, rfl⟩, ?_⟩
        dsimp [p]
        rw [optSeven_orbit_0, Set.ncard_singleton]
      · refine ⟨⟨1, rfl⟩, ?_⟩
        dsimp [p]
        rw [optSeven_orbit_1]
        have hset : ({optSeven 1, optSeven 3, optSeven 5} : Set E) =
            ↑(({1, 3, 5} : Finset (Fin 7)).image optSeven) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ optSeven_config.1]
        exact (by decide : ({1, 3, 5} : Finset (Fin 7)).card = ([1, 3, 3] : List ℕ).get 1)
      · refine ⟨⟨2, rfl⟩, ?_⟩
        dsimp [p]
        rw [optSeven_orbit_2]
        have hset : ({optSeven 2, optSeven 4, optSeven 6} : Set E) =
            ↑(({2, 4, 6} : Finset (Fin 7)).image optSeven) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ optSeven_config.1]
        exact (by decide : ({2, 4, 6} : Finset (Fin 7)).card = ([1, 3, 3] : List ℕ).get 2)
    · rintro x ⟨k, rfl⟩
      have horb_mem (k : Fin 7) (i : Fin 3) : optSeven k ∈ orbit C3v (p i) ↔
          (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
          (i = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6)) := by
        rcases fin3_cases i with rfl | rfl | rfl
        · dsimp [p]
          rw [optSeven_orbit_0, Set.mem_singleton_iff]
          constructor
          · intro hk; exact Or.inl ⟨rfl, optSeven_config.1 hk⟩
          · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [optSeven_orbit_1]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inl ⟨trivial, Or.inl (optSeven_config.1 h)⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inl (optSeven_config.1 h))⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inr (optSeven_config.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨_, h | h | h⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [optSeven_orbit_2]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inr ⟨trivial, Or.inl (optSeven_config.1 h)⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inl (optSeven_config.1 h))⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inr (optSeven_config.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h | h⟩)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
      have huniq (k : Fin 7) (i₀ : Fin 3) (h₀ : optSeven k ∈ orbit C3v (p i₀))
          (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
            (j = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6))) → j = i₀) :
          ∃! i : Fin 3, optSeven k ∈ orbit C3v (p i) :=
        ⟨i₀, h₀, fun j hj => hdec j ((horb_mem k j).mp hj)⟩
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact huniq 0 0 ((horb_mem 0 0).mpr (by decide)) (by decide)
      · exact huniq 1 1 ((horb_mem 1 1).mpr (by decide)) (by decide)
      · exact huniq 2 2 ((horb_mem 2 2).mpr (by decide)) (by decide)
      · exact huniq 3 1 ((horb_mem 3 1).mpr (by decide)) (by decide)
      · exact huniq 4 2 ((horb_mem 4 2).mpr (by decide)) (by decide)
      · exact huniq 5 1 ((horb_mem 5 1).mpr (by decide)) (by decide)
      · exact huniq 6 2 ((horb_mem 6 2).mpr (by decide)) (by decide)

end M517Aux

theorem M517_proved : M517 :=
  ⟨M517Aux.codeM_spec.1, M517Aux.codeM_spec.2, M517Aux.optSeven_config,
    M517Aux.optSeven_maxEq, M517Aux.optSeven_hasType, M517Aux.optSeven_contact_ncard⟩

end Sphere.Proofs.M529Work.Numeric
