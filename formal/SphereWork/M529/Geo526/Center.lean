import SphereTasks.Part5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs.M529Work.Geo526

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

lemma depth_decrease {a m : ℝ} (ha : 0 ≤ a) (hm : a ≤ m) : depth m ≤ depth a := by
  simp only [depth_formula]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hs := pow_le_pow_left₀ ha hm 2
  nlinarith only [hs]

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

lemma cross_center_identity {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    Real.sqrt (1-m^2) * Real.sqrt (1-depth m^2) / 2 = m*(1+depth m) := by
  have hden : 1+3*m^2 ≠ 0 := by positivity
  have hms : 0 ≤ 1-m^2 := by nlinarith [hm, hm']
  rw [depthRadius hm hm']
  calc
    _ = (2*m*(Real.sqrt (1-m^2)*Real.sqrt (1-m^2)))/(1+3*m^2) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hms, depth_formula]
      field_simp [hden]
      <;> ring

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

private lemma center_0 (m : ℝ) : center m 0 = xyz 0 0 1 := by
  simp [center, gapLine, gapPoints, depth]

private lemma center_1 (m : ℝ) : center m 1 = polar m 0 := by
  simp [center, gapLine, gapPoints, depth]

private lemma center_2 (m : ℝ) :
    center m 2 = polar (-depth m) (Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]
  ring_nf

private lemma center_3 (m : ℝ) : center m 3 = polar m (2 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]

private lemma center_4 (m : ℝ) :
    center m 4 = polar (-depth m) Real.pi := by
  simp [center, gapLine, gapPoints, depth]
  ring_nf

private lemma center_5 (m : ℝ) : center m 5 = polar m (4 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]
  ring_nf

private lemma center_6 (m : ℝ) :
    center m 6 = polar (-depth m) (5 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]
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

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

lemma center_units {m : ℝ} (hm : 0 < m) (hm' : m < 1/4) (i : Fin 7) :
    ‖center m i‖ = 1 := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [hm, hm']
  have hdp := depth_pos hm hm'
  have hh := pow_le_pow_left₀ hdp.le (depth_lt_one hm).le 2
  have hb2 : (-depth m) ^ 2 ≤ 1 := by simpa using hh
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [center_0]; exact xyz_north_norm
  · rw [center_1]; exact polar_norm hm2
  · rw [center_2]; exact polar_norm hb2
  · rw [center_3]; exact polar_norm hm2
  · rw [center_4]; exact polar_norm hb2
  · rw [center_5]; exact polar_norm hm2
  · rw [center_6]; exact polar_norm hb2

lemma center_cap {m : ℝ} (hbase : codeM ≤ m) (hm' : m < 1/4) :
    MaxLe (center m) m := by
  have hm : 0 < m := codeM_pos.trans_le hbase
  let b := depth m
  have hb0 : 0 < b := depth_pos hm hm'
  have hb1 : b < 1 := depth_lt_one hm
  have hbb := depth_decrease codeM_pos.le hbase
  have hlower : (3*b^2 - 1)/2 ≤ m := by
    have hh := pow_le_pow_left₀ hb0.le hbb 2
    have hv := centerLower_code
    dsimp [b] at hh ⊢
    nlinarith only [hh, hv, hbase]
  have hcross := cross_center_identity hm hm'
  have northUp (a : ℝ) : ⟪xyz 0 0 1, polar m a⟫ ≤ m := by
    simp [polar, inner_xyz]
  have northDown (a : ℝ) : ⟪xyz 0 0 1, polar (-b) a⟫ ≤ m := by
    simp only [polar, inner_xyz, zero_mul, one_mul, zero_add]
    linarith
  have posCross (a c : ℝ) (hcos : Real.cos (a-c) = 1/2) :
      ⟪polar m a, polar (-b) c⟫ ≤ m := by
    rw [polar_inner, hcos, neg_sq]
    dsimp [b]
    linarith only [hcross]
  have posCross' (a c : ℝ) (hcos : Real.cos (a-c) = 1/2) :
      ⟪polar (-b) a, polar m c⟫ ≤ m := by
    rw [real_inner_comm]
    exact posCross c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have negCross (a c : ℝ) (hcos : Real.cos (a-c) = -1) :
      ⟪polar m a, polar (-b) c⟫ ≤ m := by
    rw [polar_inner, hcos, neg_sq]
    have hn := mul_nonneg (Real.sqrt_nonneg (1-m^2)) (Real.sqrt_nonneg (1-b^2))
    have hb := mul_nonneg hm.le hb0.le
    nlinarith only [hn, hb, hm]
  have negCross' (a c : ℝ) (hcos : Real.cos (a-c) = -1) :
      ⟪polar (-b) a, polar m c⟫ ≤ m := by
    rw [real_inner_comm]
    exact negCross c a (by rw [← Real.cos_neg, neg_sub]; exact hcos)
  have upUp (a c : ℝ) (hcos : Real.cos (a-c) = -(1/2)) :
      ⟪polar m a, polar m c⟫ ≤ m := by
    rw [polar_inner, hcos, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1-m^2)]
    nlinarith [hm, hm']
  have downDown (a c : ℝ) (hcos : Real.cos (a-c) = -(1/2)) :
      ⟪polar (-b) a, polar (-b) c⟫ ≤ m := by
    rw [polar_inner, hcos, neg_sq, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1-b^2)]
    linarith only [hlower]
  intro i j hij
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd hij (by decide)
  · rw [center_0, center_1]; exact northUp _
  · rw [center_0, center_2]; exact northDown _
  · rw [center_0, center_3]; exact northUp _
  · rw [center_0, center_4]; exact northDown _
  · rw [center_0, center_5]; exact northUp _
  · rw [center_0, center_6]; exact northDown _
  · rw [center_1, center_2]; exact posCross _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [center_1, center_3]; exact upUp _ _ (cos_third _ (Or.inl (by ring)))
  · rw [center_1, center_4]; exact negCross _ _ (cos_half _ (Or.inl (by ring)))
  · rw [center_1, center_5]; exact upUp _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))
  · rw [center_1, center_6]; exact posCross _ _ (cos_sixth _ (Or.inr (Or.inr (Or.inl (by ring)))))
  · rw [center_2, center_3]; exact posCross' _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [center_2, center_4]; exact downDown _ _ (cos_third _ (Or.inl (by ring)))
  · rw [center_2, center_5]; exact negCross' _ _ (cos_half _ (Or.inl (by ring)))
  · rw [center_2, center_6]; exact downDown _ _ (cos_third _ (Or.inr (Or.inr (Or.inl (by ring)))))
  · rw [center_3, center_4]; exact posCross _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [center_3, center_5]; exact upUp _ _ (cos_third _ (Or.inl (by ring)))
  · rw [center_3, center_6]; exact negCross _ _ (cos_half _ (Or.inl (by ring)))
  · rw [center_4, center_5]; exact posCross' _ _ (cos_sixth _ (Or.inl (by ring)))
  · rw [center_4, center_6]; exact downDown _ _ (cos_third _ (Or.inl (by ring)))
  · rw [center_5, center_6]; exact posCross _ _ (cos_sixth _ (Or.inl (by ring)))

end

end Sphere.Proofs.M529Work.Geo526
