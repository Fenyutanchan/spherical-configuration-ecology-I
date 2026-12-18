import SphereWork.M542.ThreeAt

/-!
# M542：右端点的两个导数

曲线能量对 `v` 的导数在 `v = 0` 处为零；若它的 `v` 二阶偏导数在 `(q, 0)` 处为负，
则在附近 `0 < v` 时一阶导数为负（中值定理），且一阶导数趋于零。
边 `(3,4)` 沿曲线切向的微分 `G₃'` 是 `(M, v)` 的连续函数，在 `(q, 0)` 处为
`q(1 + √2/2) + ψ₁(1 - q)√2/2 > 0`，故在附近为正。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section dE
variable {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 4 f t)
include hf

/-- 二阶偏导数在 `(q, 0)` 为负时，附近 `0 < v` 处一阶导数为负。 -/
theorem dE_neg (hneg : iteratedDeriv 2 (curveEnergy f codeQ) 0 < 0) :
    ∃ ρ > 0, ∀ M v, dist ((M, v) : ℝ × ℝ) (codeQ, 0) < ρ → 0 < v →
      deriv (curveEnergy f M) v < 0 := by
  obtain ⟨r, hr, hball⟩ := curve_ball
  have S := EE_smooth hball hf
  have hc : ContinuousAt (vdn 2 (EE f)) (codeQ, 0) :=
    (S.c2.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  have hv : vdn 2 (EE f) (codeQ, 0) = iteratedDeriv 2 (curveEnergy f codeQ) 0 :=
    EE_base hr S (by norm_num)
  rw [← hv] at hneg
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hneg))
  refine ⟨min ρ1 r, lt_min hρ1 hr, fun M v hd hv0 => ?_⟩
  have hU : ∀ t ∈ Set.Icc (0 : ℝ) v,
      ((M, t) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) (min ρ1 r) := by
    intro t ht
    rw [Metric.mem_ball]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hd ⊢
    refine lt_of_le_of_lt (max_le (le_max_left _ _) ?_) hd
    rw [abs_of_nonneg ht.1]
    exact le_trans (le_trans ht.2 (le_abs_self v)) (le_max_right _ _)
  have hin : ∀ t ∈ Set.Icc (0 : ℝ) v, ((M, t) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r :=
    fun t ht => Metric.ball_subset_ball (min_le_right _ _) (hU t ht)
  -- 中值定理
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt (fun x => vdn 1 (EE f) (M, x)) (vdn 2 (EE f) (M, t)) t :=
    fun t ht => S.d1 (hin t ht)
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun x => vdn 1 (EE f) (M, x))
    (fun x => vdn 2 (EE f) (M, x)) hv0
    (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd1 t (Set.Ioo_subset_Icc_self ht))
  have h0 : vdn 1 (EE f) (M, 0) = 0 := (EE_odd hball S (hin 0 ⟨le_rfl, hv0.le⟩)).1
  have hξn : vdn 2 (EE f) (M, ξ) < 0 :=
    hb1 (lt_of_lt_of_le (hU ξ (Set.Ioo_subset_Icc_self hξ)) (min_le_left _ _))
  have hfun : (fun x => EE f (M, x)) = curveEnergy f M := funext fun x => rfl
  have e1 := S.iter (M := M) 1 (by norm_num) v (hin v ⟨hv0.le, le_rfl⟩)
  rw [hfun, iteratedDeriv_one] at e1
  rw [e1]
  rw [h0, sub_zero] at hξe
  have : vdn 1 (EE f) (M, v) = v * vdn 2 (EE f) (M, ξ) := by
    field_simp at hξe; linarith
  rw [this]
  exact mul_neg_of_pos_of_neg hv0 hξn

/-- 一阶导数在 `(q, 0)` 附近趋于零。 -/
theorem dE_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => deriv (curveEnergy f (codeQ + δ)) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := curve_ball
  have S := EE_smooth hball hf
  have hb := Metric.mem_ball_self hr (x := ((codeQ, 0) : ℝ × ℝ))
  have hc : ContinuousAt (vdn 1 (EE f)) (codeQ, 0) :=
    (S.c1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hb))
  have h0 : vdn 1 (EE f) (codeQ, 0) = 0 := (EE_odd hball S hb).1
  have hpair := pair_tendsto hg
  have t := hc.tendsto.comp hpair
  rw [h0] at t
  refine t.congr' ?_
  filter_upwards [hpair.eventually (Metric.isOpen_ball.mem_nhds hb)] with δ hδ
  have e1 := S.iter (M := codeQ + δ) 1 (by norm_num) (g δ) hδ
  have hfun : (fun x => EE f (codeQ + δ, x)) = curveEnergy f (codeQ + δ) := funext fun x => rfl
  rw [hfun, iteratedDeriv_one] at e1
  simp only [Function.comp]
  exact e1.symm

end dE

/-! ## 边 `(3,4)` 沿曲线的微分 -/

/-- 边 `(3,4)` 沿曲线切向的微分。 -/
def dG3 (M v : ℝ) : ℝ :=
  d34 (hA (cpt M v)) (hE (cpt M v)) (hC (cpt M v)) (hS (cpt M v)) (vd cU (M, v)) 1 (vd cΨ (M, v))

theorem dG3_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => dG3 (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (d34 (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0 1
        (Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2))) := by
  have hpair := pair_tendsto hg
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp hpair
  obtain ⟨vA, -, -, vE, vC, vS⟩ := base_vals
  have tA : Tendsto (fun δ => hA (cpt (codeQ + δ) (g δ))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt codeQ)) := by
    rw [← vA]; exact (cont_hA.tendsto base).comp hp
  have tE : Tendsto (fun δ => hE (cpt (codeQ + δ) (g δ))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt codeQ)) := by
    rw [← vE]; exact (cont_hE.tendsto base).comp hp
  have tC : Tendsto (fun δ => hC (cpt (codeQ + δ) (g δ))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2 / 2)) := by
    rw [← vC]; exact (cont_hC.tendsto base).comp hp
  have tS : Tendsto (fun δ => hS (cpt (codeQ + δ) (g δ))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2 / 2)) := by
    rw [← vS]; exact (cont_hS.tendsto base).comp hp
  have tU : Tendsto (fun δ => vd cU (codeQ + δ, g δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := cU_vd_contAt.tendsto.comp hpair; rw [cU_vd_q0] at this; exact this
  have tΨ : Tendsto (fun δ => vd cΨ (codeQ + δ, g δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2)) := by
    have := cΨ_vd_contAt.tendsto.comp hpair; rw [cΨ_vd_q0] at this; exact this
  have hR : R (Real.sqrt codeQ) ≠ 0 :=
    (R_pos (show Real.sqrt codeQ ^ 2 < 1 by rw [sq_sqrt_q]; linarith [q_bounds.2])).ne'
  have tRA := (cont_R.tendsto _).comp tA
  have tRE := (cont_R.tendsto _).comp tE
  unfold dG3 d34
  exact ((tU.mul ((tA.mul tE).add (((tA.pow 2).mul tRE).mul tS |>.div tRA hR))).neg.add
    ((tendsto_const_nhds (x := (1 : ℝ))).mul ((tA.mul tE).add
      (((tE.pow 2).mul tRA).mul tS |>.div tRE hR)))).add (tΨ.mul ((tRA.mul tRE).mul tC))

theorem dG3_lim_pos : 0 < d34 (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt 2 / 2)
    (Real.sqrt 2 / 2) 0 1 (Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2) := by
  have hq := q_pos
  have hq1 := q_bounds
  have hR : 0 < R (Real.sqrt codeQ) := R_pos (by rw [sq_sqrt_q]; linarith)
  have hs : 0 < Real.sqrt codeQ := sqrt_q_pos
  have hψ := psi1_pos
  have h2 : 0 < Real.sqrt 2 := by positivity
  unfold d34
  have : 0 < Real.sqrt codeQ ^ 2 * R (Real.sqrt codeQ) * (Real.sqrt 2 / 2) /
      R (Real.sqrt codeQ) := by positivity
  have : 0 < Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2 *
      (R (Real.sqrt codeQ) * R (Real.sqrt codeQ) * (Real.sqrt 2 / 2)) := by positivity
  nlinarith [mul_pos hs hs]

end Sphere.Work.M542
