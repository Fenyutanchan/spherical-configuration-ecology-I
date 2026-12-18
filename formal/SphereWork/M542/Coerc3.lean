import SphereWork.M542.Coerc2

/-!
# M542：奇方向二次型的强制性（定理）

见本目录 `Coerc.lean` 的说明。
本文件复制自本人已合并的 `SphereWork/M545/Coerc3.lean`（PR #846）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem norm_le_one_of_sq {u : E} (h : ‖u‖ ^ 2 ≤ 1) : ‖u‖ ≤ 1 := by
  nlinarith [norm_nonneg u]

theorem unit_coords' {x : E} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have := congrArg (· ^ 2) hx
  simp only [one_pow] at this
  rw [← real_inner_self_eq_norm_sq, ip] at this
  linarith

theorem Zv_norm_le {m : Points 8} (hm : ∀ i, ‖m i‖ = 1) (j : Fin 8) : ‖Zv m j‖ ≤ 1 := by
  apply norm_le_one_of_sq
  have h := unit_coords' (hm j)
  rw [← real_inner_self_eq_norm_sq]
  unfold Zv
  rw [inner_xyz]
  nlinarith [sq_nonneg (m j 2), sq_nonneg (m j 0), sq_nonneg (m j 1)]

theorem Fv_norm_le {m : Points 8} (hm : ∀ i, ‖m i‖ = 1) (j : Fin 8) : ‖Fv m j‖ ≤ 1 := by
  apply norm_le_one_of_sq
  have h := unit_coords' (hm j)
  rw [← real_inner_self_eq_norm_sq]
  unfold Fv
  rw [inner_xyz]
  nlinarith [sq_nonneg (m j 2)]

theorem V_norm_le {z f : E} (hz : ‖z‖ ≤ 1) (hf : ‖f‖ ≤ 1) (a b : ℝ) {C : ℝ} (ha : |a| ≤ C)
    (hb : |b| ≤ C) : ‖a • z + b • f‖ ^ 2 ≤ 4 * C ^ 2 := by
  have h1 : ‖a • z + b • f‖ ≤ 2 * C := by
    calc ‖a • z + b • f‖ ≤ ‖a • z‖ + ‖b • f‖ := norm_add_le _ _
      _ = |a| * ‖z‖ + |b| * ‖f‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ C * 1 + C * 1 := add_le_add (mul_le_mul ha hz (norm_nonneg _)
          ((abs_nonneg _).trans ha)) (mul_le_mul hb hf (norm_nonneg _) ((abs_nonneg _).trans ha))
      _ = 2 * C := by ring
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

theorem wc_norm_sum {m : Points 8} (hm : ∀ i, ‖m i‖ = 1) (c : Fin 6 → ℝ) :
    ∑ i, ‖wc m c i‖ ^ 2 ≤ 24 * ‖c‖ ^ 2 := by
  have hc : ∀ i, |c i| ≤ ‖c‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm c i
  have h1 := V_norm_le (Zv_norm_le hm 1) (Fv_norm_le hm 1) (c 0) (c 3) (hc 0) (hc 3)
  have h2 := V_norm_le (Zv_norm_le hm 2) (Fv_norm_le hm 2) (c 1) (c 4) (hc 1) (hc 4)
  have h3 := V_norm_le (Zv_norm_le hm 3) (Fv_norm_le hm 3) (c 2) (c 5) (hc 2) (hc 5)
  simp only [Fin.sum_univ_eight, wc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, norm_zero, norm_neg, norm_tau, V1, V2, V3]
  nlinarith

/-- 编码附近各点的高度平方小于一半。 -/
theorem heights_near : ∀ᶠ m : Points 8 in 𝓝 optEight, ∀ j : Fin 8, m j 2 ^ 2 < 1 / 2 := by
  refine eventually_all.mpr fun j => ?_
  have hcj : Continuous (fun m : Points 8 => m j 2 ^ 2) := by fun_prop
  refine hcj.continuousAt.eventually_lt continuousAt_const ?_
  have hz2 : zq ^ 2 = codeQ := zq_sq
  have hq := q_bounds
  have key : ∀ j : Fin 8, optEight j 2 = zq ∨ optEight j 2 = -zq := by
    intro j
    rw [optEight_ring8]
    fin_cases j
    · left; rfl
    · right; rfl
    · left; rfl
    · right; rfl
    · left; rfl
    · right; rfl
    · left; rfl
    · right; rfl
  rcases key j with h | h <;> rw [h] <;> nlinarith

/-- 由切平面标架得到系数。 -/
def coef (m v : Points 8) : Fin 6 → ℝ :=
  ![v 1 2 / (1 - m 1 2 ^ 2), v 2 2 / (1 - m 2 2 ^ 2), v 3 2 / (1 - m 3 2 ^ 2),
    (m 1 0 * v 1 1 - m 1 1 * v 1 0) / (1 - m 1 2 ^ 2),
    (m 2 0 * v 2 1 - m 2 1 * v 2 0) / (1 - m 2 2 ^ 2),
    (m 3 0 * v 3 1 - m 3 1 * v 3 0) / (1 - m 3 2 ^ 2)]

theorem wc_coef {m v : Points 8} (hmn : ∀ i, ‖m i‖ = 1) (hz : ∀ j, m j 2 ^ 2 < 1)
    (hv : Tangent m v) (hodd : ∀ i, v (i + 4) = -tau (v i)) (hv0 : v 0 = 0) :
    wc m (coef m v) = v := by
  have f1 := frame_split (hmn 1) (hz 1) (hv 1)
  have f2 := frame_split (hmn 2) (hz 2) (hv 2)
  have f3 := frame_split (hmn 3) (hz 3) (hv 3)
  have e1 : V1 m (coef m v) = v 1 := by rw [f1]; rfl
  have e2 : V2 m (coef m v) = v 2 := by rw [f2]; rfl
  have e3 : V3 m (coef m v) = v 3 := by rw [f3]; rfl
  have e4 : v 4 = 0 := by
    rw [show (4 : Fin 8) = 0 + 4 from rfl, hodd 0, hv0, tau_zero, neg_zero]
  funext i
  fin_cases i
  · exact hv0.symm
  · exact e1
  · exact e2
  · exact e3
  · exact e4.symm
  · show -tau (V1 m (coef m v)) = v 5
    rw [e1, show (5 : Fin 8) = 1 + 4 from rfl, hodd 1]
  · show -tau (V2 m (coef m v)) = v 6
    rw [e2, show (6 : Fin 8) = 2 + 4 from rfl, hodd 2]
  · show -tau (V3 m (coef m v)) = v 7
    rw [e3, show (7 : Fin 8) = 3 + 4 from rfl, hodd 3]

section coerc
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hM535 : M535) (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j) (hk : 0 < k)

include hf in
theorem Qf_O_eq (v : Points 8) : Qf w lam (betaF w lam) optEight v =
    secondVar f optEight v + betaF w lam *
      ∑ i, (2 * ⟪v i, v (i + 2)⟫ - codeQ * (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2)) := by
  have e1 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (fdd w lam ⟪optEight i, optEight j⟫ * edgeD optEight v i j ^ 2 +
        fd w lam ⟪optEight i, optEight j⟫ * (2 * ⟪v i, v j⟫ -
          ⟪optEight i, optEight j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) = secondVar f optEight v := by
    unfold secondVar
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hij := optEight_inner_lt i j (mem_filter.mp hj).2
    rw [deriv2_f hf hij, deriv_f hf hij]
    rfl
  have e2 : ∑ i, (2 * ⟪v i, v (i + 2)⟫ - ⟪optEight i, optEight (i + 2)⟫ *
      (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2)) =
      ∑ i, (2 * ⟪v i, v (i + 2)⟫ - codeQ * (‖v i‖ ^ 2 + ‖v (i + 2)‖ ^ 2)) :=
    sum_congr rfl fun i _ => by rw [O8_A]
  unfold Qf
  rw [e1, e2]

include hM535 hf hpos hk

/-- 编码处的正性。 -/
theorem pos_at_O (c : Fin 6 → ℝ) (hc : c ≠ 0) (hL : LA optEight (wc optEight c) = 0) :
    0 < Qf w lam (betaF w lam) optEight (wc optEight c) := by
  set v := wc optEight c with hvdef
  have htan : Tangent optEight v := wc_tangent optEight_norm O8_sym c
  have hA : ∀ i, edgeD optEight v i (i + 2) = 0 := by
    intro i
    have h := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg
      (edgeD optEight v k (k + 2)))).mp hL i (mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have hodd : ∀ i, v (i + 4) = -(halfTurn (xyz 0 0 1) (v i)) := fun i => by
    rw [halfTurn_ez]; exact wc_odd optEight c i
  have h0 : v 0 = 0 := rfl
  have h4 : v 4 = 0 := rfl
  have hrot : ¬ Rotational optEight v := by
    intro hR
    apply hc
    apply wc_O_zero
    · intro j
      have := rot_edgeD hR 0 j
      unfold edgeD at this
      rw [h0, inner_zero_left, zero_add] at this
      exact this
    · intro j
      have := rot_edgeD hR 4 j
      unfold edgeD at this
      rw [h4, inner_zero_left, zero_add] at this
      exact this
  have h := oddCurv_code hM535 hf hpos hk v htan hrot hA hodd
  rw [Qf_O_eq hf]
  exact h

/-- 编码附近系数单位球上的一致正性。 -/
theorem coerc_core : ∃ K c1 ρ : ℝ, 0 ≤ K ∧ 0 < c1 ∧ 0 < ρ ∧ ∀ m : Points 8,
    dist m optEight < ρ → (∀ j : Fin 8, m j 2 ^ 2 < 1 / 2) ∧ ∀ c : Fin 6 → ℝ, ‖c‖ = 1 →
      c1 / 2 < Qf w lam (betaF w lam) m (wc m c) + K * LA m (wc m c) := by
  have hS : IsCompact (Metric.sphere (0 : Fin 6 → ℝ) 1) := isCompact_sphere 0 1
  have hwO : Continuous (fun c : Fin 6 → ℝ => wc optEight c) := by
    have := cont_wc.comp (Continuous.prodMk (continuous_const (y := optEight)) continuous_id)
    exact this
  have hQc : Continuous (fun c : Fin 6 → ℝ => Qf w lam (betaF w lam) optEight (wc optEight c)) := by
    have := (cont_Qf w lam (betaF w lam)).comp
      (Continuous.prodMk (continuous_const (y := optEight)) hwO)
    exact this
  have hLc : Continuous (fun c : Fin 6 → ℝ => LA optEight (wc optEight c)) := by
    have := cont_LA.comp (Continuous.prodMk (continuous_const (y := optEight)) hwO)
    exact this
  obtain ⟨K, c1, hK, hc1, hKc⟩ := pd_of_kernel hS hQc hLc (fun c => LA_nonneg _ _)
    (fun c hc hL => pos_at_O hM535 hf hpos hk c (by
      intro h0; rw [Metric.mem_sphere, h0, dist_self] at hc; norm_num at hc) hL)
  have hΦc : Continuous (fun p : Points 8 × (Fin 6 → ℝ) =>
      Qf w lam (betaF w lam) p.1 (wc p.1 p.2) + K * LA p.1 (wc p.1 p.2)) := by
    have h1 : Continuous (fun p : Points 8 × (Fin 6 → ℝ) => (p.1, wc p.1 p.2)) :=
      continuous_fst.prodMk cont_wc
    have h2 := (cont_Qf w lam (betaF w lam)).comp h1
    have h3 := cont_LA.comp h1
    exact h2.add ((continuous_const (y := K)).mul h3)
  have hP : ∀ c ∈ Metric.sphere (0 : Fin 6 → ℝ) 1, ∀ᶠ z : Points 8 × (Fin 6 → ℝ) in
      𝓝 (optEight, c), c1 / 2 <
        Qf w lam (betaF w lam) z.1 (wc z.1 z.2) + K * LA z.1 (wc z.1 z.2) := by
    intro c hc
    have h := hKc c hc
    exact (hΦc.continuousAt (x := (optEight, c))).eventually (lt_mem_nhds (by linarith))
  have htube := hS.eventually_forall_of_forall_eventually
    (P := fun m c => c1 / 2 < Qf w lam (betaF w lam) m (wc m c) + K * LA m (wc m c)) hP
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (htube.and heights_near)
  refine ⟨K, c1, ρ, hK, hc1, hρ, fun m hm => ⟨(hball hm).2, fun c hc => ?_⟩⟩
  exact (hball hm).1 c (by rw [mem_sphere_zero_iff_norm]; exact hc)

/-- 对称点组处奇切向场的强制性。 -/
theorem coerc : ∃ K c0 ρ : ℝ, 0 ≤ K ∧ 0 < c0 ∧ 0 < ρ ∧ ∀ m : Points 8, dist m optEight < ρ →
    (∀ i, ‖m i‖ = 1) → (∀ i, m (i + 4) = tau (m i)) → ∀ v : Points 8, Tangent m v →
    (∀ i, v (i + 4) = -tau (v i)) → v 0 = 0 →
    c0 * ∑ i, ‖v i‖ ^ 2 ≤ Qf w lam (betaF w lam) m v + K * LA m v := by
  obtain ⟨K, c1, ρ, hK, hc1, hρ, hcore⟩ := coerc_core hM535 hf hpos hk
  refine ⟨K, c1 / 48, ρ, hK, by positivity, hρ, fun m hm hmn hsym v hv hodd hv0 => ?_⟩
  obtain ⟨hz, hpos'⟩ := hcore m hm
  have hz' : ∀ j, m j 2 ^ 2 < 1 := fun j => (hz j).trans (by norm_num)
  have hvw := wc_coef hmn hz' hv hodd hv0
  generalize coef m v = c at hvw
  have hnorm := wc_norm_sum hmn c
  subst hvw
  by_cases hc0 : c = 0
  · have : wc m c = 0 := by
      rw [hc0, show (0 : Fin 6 → ℝ) = (0 : ℝ) • (0 : Fin 6 → ℝ) by simp, wc_smul, zero_smul]
    rw [this]
    have q0 : Qf w lam (betaF w lam) m 0 = 0 := by
      have h := Qf_smul w lam (betaF w lam) m 0 0
      rw [zero_smul] at h
      have h2 : (0 : ℝ) ^ 2 * Qf w lam (betaF w lam) m 0 = 0 := by ring
      linarith
    have l0 : LA m 0 = 0 := by
      have h := LA_smul m 0 0
      rw [zero_smul] at h
      have h2 : (0 : ℝ) ^ 2 * LA m 0 = 0 := by ring
      linarith
    rw [q0, l0]
    simp
  · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hc'n : ‖‖c‖⁻¹ • c‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
    have h1 := hpos' (‖c‖⁻¹ • c) hc'n
    have hwc : wc m c = ‖c‖ • wc m (‖c‖⁻¹ • c) := by
      rw [← wc_smul, smul_smul, mul_inv_cancel₀ hcn.ne', one_smul]
    have hq := Qf_smul w lam (betaF w lam) m (wc m (‖c‖⁻¹ • c)) ‖c‖
    have hl := LA_smul m (wc m (‖c‖⁻¹ • c)) ‖c‖
    rw [← hwc] at hq hl
    rw [hq, hl]
    generalize Qf w lam (betaF w lam) m (wc m (‖c‖⁻¹ • c)) = A at h1 ⊢
    generalize LA m (wc m (‖c‖⁻¹ • c)) = B at h1 ⊢
    generalize ∑ i, ‖wc m c i‖ ^ 2 = N at hnorm ⊢
    nlinarith [sq_nonneg ‖c‖]

end coerc

end Sphere.Work.M542
