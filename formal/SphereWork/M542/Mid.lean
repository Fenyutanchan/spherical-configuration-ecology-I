import SphereWork.M542.Even

/-!
# M542：曲线中点的调权与唯一性

记 `g` 为混合势沿曲线的能量。`g` 为偶函数，故 `g'(0) = g'''(0) = 0`；若 `g'''' > 0`，
则 `g''' > 0`，`h(t) = t g''(t) - g'(t)` 严格递增且为正，`g'(t)/t` 严格递增。
中点处 `g'(V/2) = 0`（这正是 `mixW` 的定义），故 `g` 在 `[0, V/2]` 上严格递减、
在 `[V/2, V]` 上严格递增，且 `g''(V/2) = h(V/2)/(V/2) > 0`。

两个原子的一阶导数在中点都以 `V/2` 为因子消失：由中值定理 `g'(V/2)/(V/2)` 是某点的
二阶导数，趋于 `2·curveCoef 2 s`，故 `mixW (q + δ) → mixW0`。
四阶导数在 `(q, 0)` 处为 `24(curveCoef 4 (1/10) + mixW0·curveCoef 4 20) > 0`，由连续性
在附近且权在 `mixW0` 附近时保持为正。
本文件复制自本人已合并的 `SphereWork/M541/C/Mid.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 一维分析 -/

/-- 中点是唯一最低点且二阶导数为正。 -/
theorem mid_unique {g0 g1 g2 g3 g4 : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (d0 : ∀ t ∈ Set.Icc 0 V, HasDerivAt g0 (g1 t) t)
    (d1 : ∀ t ∈ Set.Icc 0 V, HasDerivAt g1 (g2 t) t)
    (d2 : ∀ t ∈ Set.Icc 0 V, HasDerivAt g2 (g3 t) t)
    (d3 : ∀ t ∈ Set.Icc 0 V, HasDerivAt g3 (g4 t) t)
    (h1 : g1 0 = 0) (h3 : g3 0 = 0) (h4 : ∀ t ∈ Set.Icc 0 V, 0 < g4 t)
    (hmid : g1 (V / 2) = 0) :
    0 < g2 (V / 2) ∧ ∀ t ∈ Set.Icc 0 V, t ≠ V / 2 → g0 (V / 2) < g0 t := by
  -- 三阶导数在 `(0, V]` 上为正
  have m3 : StrictMonoOn g3 (Set.Icc 0 V) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 V)
    · intro t ht; exact (d3 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(d3 t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact h4 t (Set.Ioo_subset_Icc_self ht)
  have p3 : ∀ t ∈ Set.Ioc 0 V, 0 < g3 t := by
    intro t ht
    have := m3 ⟨le_rfl, hV.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    rwa [h3] at this
  -- `t g₂(t) - g₁(t)` 严格递增
  have dh : ∀ t ∈ Set.Icc 0 V, HasDerivAt (fun t => t * g2 t - g1 t) (t * g3 t) t := by
    intro t ht
    have e := ((hasDerivAt_id' t).mul (d2 t ht)).sub (d1 t ht)
    have hx : 1 * g2 t + t * g3 t - g2 t = t * g3 t := by ring
    rw [hx] at e
    exact e
  have mh : StrictMonoOn (fun t => t * g2 t - g1 t) (Set.Icc 0 V) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 V)
    · intro t ht; exact (dh t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(dh t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact mul_pos ht.1 (p3 t ⟨ht.1, ht.2.le⟩)
  have ph : ∀ t ∈ Set.Ioc 0 V, 0 < t * g2 t - g1 t := by
    intro t ht
    have := mh ⟨le_rfl, hV.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only [zero_mul, h1, sub_zero] at this
    exact this
  -- `g₁(t)/t` 严格递增
  have dk : ∀ t ∈ Set.Ioc 0 V,
      HasDerivAt (fun t => g1 t / t) ((t * g2 t - g1 t) / t ^ 2) t := by
    intro t ht
    have e := (d1 t ⟨ht.1.le, ht.2⟩).div (hasDerivAt_id' t) ht.1.ne'
    have hx : (g2 t * t - g1 t * 1) / t ^ 2 = (t * g2 t - g1 t) / t ^ 2 := by ring
    rw [hx] at e
    exact e
  have mk : StrictMonoOn (fun t => g1 t / t) (Set.Ioc 0 V) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 V)
    · intro t ht; exact (dk t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(dk t (Set.Ioo_subset_Ioc_self ht)).deriv]
      exact div_pos (ph t (Set.Ioo_subset_Ioc_self ht)) (pow_pos ht.1 2)
  have hV2 : V / 2 ∈ Set.Ioc 0 V := ⟨by linarith, by linarith⟩
  have neg1 : ∀ t ∈ Set.Ioo 0 (V / 2), g1 t < 0 := by
    intro t ht
    have := mk ⟨ht.1, by linarith [ht.2]⟩ hV2 ht.2
    simp only [hmid, zero_div] at this
    have := mul_neg_of_neg_of_pos this ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne'] at this
  have pos1 : ∀ t ∈ Set.Ioc (V / 2) V, 0 < g1 t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have := mk hV2 ⟨ht0, ht.2⟩ ht.1
    simp only [hmid, zero_div] at this
    have := mul_pos this ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at this
  -- 两段上的单调性
  have anti0 : StrictAntiOn g0 (Set.Icc 0 (V / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (V / 2))
    · intro t ht; exact (d0 t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(d0 t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
      exact neg1 t ht
  have mono0 : StrictMonoOn g0 (Set.Icc (V / 2) V) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (V / 2) V)
    · intro t ht; exact (d0 t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(d0 t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
      exact pos1 t ⟨ht.1, ht.2.le⟩
  refine ⟨?_, fun t ht hne => ?_⟩
  · have := ph (V / 2) hV2
    rw [hmid, sub_zero] at this
    exact pos_of_mul_pos_right this (by linarith)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact anti0 ⟨ht.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · exact mono0 ⟨le_rfl, by linarith⟩ ⟨hgt.le, ht.2⟩ hgt

/-! ## 极限 -/

/-- 曲线段一致地靠近 `(q, 0)`。 -/
theorem seg_near {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 ((codeQ, 0) : ℝ × ℝ)) {a : ℝ → ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ a δ → ((codeQ + δ, t) : ℝ × ℝ) ∈ N := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hN
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < η := nhdsWithin_le_nhds (eventually_lt_nhds hη)
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ < η := ha.eventually (eventually_lt_nhds hη)
  filter_upwards [e1, e2, self_mem_nhdsWithin] with δ h1 h2 (h3 : 0 < δ)
  intro t ht
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero,
    abs_of_pos h3]
  exact max_lt h1 (by linarith)

/-- 由中值定理，斜率趋于二阶偏导数。 -/
theorem slope_lim {A B : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 ((codeQ, 0) : ℝ × ℝ))
    (hd : ∀ M t, ((M, t) : ℝ × ℝ) ∈ U → HasDerivAt (fun v => A (M, v)) (B (M, t)) t)
    (h0 : ∀ M, ((M, 0) : ℝ × ℝ) ∈ U → A (M, 0) = 0) (hB : ContinuousAt B (codeQ, 0))
    {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) (hapos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < a δ) :
    Tendsto (fun δ => A (codeQ + δ, a δ) / a δ) (𝓝[>] 0) (𝓝 (B (codeQ, 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hN : B ⁻¹' Metric.ball (B (codeQ, 0)) ε ∩ U ∈ 𝓝 ((codeQ, 0) : ℝ × ℝ) :=
    Filter.inter_mem (hB.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)) hU
  filter_upwards [seg_near hN ha, hapos] with δ hseg hpos
  have hcont : ContinuousOn (fun v => A (codeQ + δ, v)) (Set.Icc 0 (a δ)) := by
    intro t ht
    have hm := (hseg t (by rw [abs_of_nonneg ht.1]; exact ht.2)).2
    exact (hd _ _ hm).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => A (codeQ + δ, v))
    (fun v => B (codeQ + δ, v)) hpos hcont
    (fun t ht => hd _ _ (hseg t (by rw [abs_of_pos ht.1]; exact ht.2.le)).2)
  have hA0 := h0 _ (hseg 0 (by rw [abs_zero]; exact hpos.le)).2
  simp only [hA0, sub_zero] at hslope
  rw [← hslope]
  exact (hseg ξ (by rw [abs_of_pos hξ.1]; exact hξ.2.le)).1

/-- 四阶导数在权与点的邻域内保持为正。 -/
theorem pos_near {A B : ℝ × ℝ → ℝ} (hA : ContinuousAt A (codeQ, 0))
    (hB : ContinuousAt B (codeQ, 0)) {w0 : ℝ} (h : 0 < A (codeQ, 0) + w0 * B (codeQ, 0)) :
    ∃ ρ > 0, ∀ w, |w - w0| < ρ → ∀ p : ℝ × ℝ, dist p (codeQ, 0) < ρ → 0 < A p + w * B p := by
  have hA' : ContinuousAt (fun x : ℝ × (ℝ × ℝ) => A x.2) (w0, (codeQ, 0)) :=
    hA.comp_of_eq continuousAt_snd rfl
  have hB' : ContinuousAt (fun x : ℝ × (ℝ × ℝ) => B x.2) (w0, (codeQ, 0)) :=
    hB.comp_of_eq continuousAt_snd rfl
  have hc := hA'.add (continuousAt_fst.mul hB')
  have hev := continuousAt_const.eventually_lt hc
    (show (0 : ℝ) < A (codeQ, 0) + w0 * B (codeQ, 0) from h)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ, hρ, fun w hw p hp => ?_⟩
  have hd : dist ((w, p) : ℝ × (ℝ × ℝ)) (w0, (codeQ, 0)) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact max_lt hw hp
  exact hball hd

/-! ## 两个原子 -/

/-- 混合势的能量关于权仿射。 -/
theorem energy_mix (w : ℝ) (X : Points 8) :
    Energy (dot (mixSoft w)) X =
      Energy (dot (softExp (1 / 10))) X + w * Energy (dot (softExp 20)) X := by
  unfold Energy dot mixSoft
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

abbrev E1 : ℝ × ℝ → ℝ := EE (softExp (1 / 10))
abbrev E2 : ℝ × ℝ → ℝ := EE (softExp 20)

/-- 混合势沿曲线的 `k` 阶偏导数。 -/
def Dm (k : ℕ) (w : ℝ) (p : ℝ × ℝ) : ℝ := vdn k E1 p + w * vdn k E2 p

theorem curveEnergy_mix (w M t : ℝ) : curveEnergy (mixSoft w) M t = Dm 0 w (M, t) := by
  unfold curveEnergy Dm
  rw [energy_mix]
  rfl

end Sphere.Work.M542
