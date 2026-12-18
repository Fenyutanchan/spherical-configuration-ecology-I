import SphereWork.M542.EvenPos

/-!
# M542：截面上的符号

能量沿 `x = u + v` 方向（`y` 固定）与沿 `y = u - v` 方向（`x` 固定）都是偶函数；
若二阶导数在编码点为负，则在编码点附近，`x > 0` 时 `x` 方向导数为负，`y > 0` 时 `y` 方向导数为负，
`y = 0` 时 `y` 方向导数为零。两条近端边的边微分在 `x, y` 方向上：对角项为正，
`u ≥ v` 时 `G₁` 的 `y` 分量非正，`u + v ≥ 0` 时 `G₂` 的 `x` 分量非正，且在数值界下两非对角项都小。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section D2neg
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

/-- 偶函数且二阶导数为负：端点处的一阶导数为负。 -/
theorem deriv_neg_of_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p0 w : V} {r : ℝ}
    (hr : 0 < r) (hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • w ∈ U)
    (hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ G) (p0 + t • w) w w < 0)
    (heven : ∀ t : ℝ, G (p0 + (-t) • w) = G (p0 + t • w)) :
    fderiv ℝ G (p0 + r • w) w < 0 := by
  have hseg' : ∀ t ∈ Set.Icc 0 r, p0 + t • w ∈ U := fun t ht =>
    hseg t ⟨by linarith [ht.1], ht.2⟩
  have h0 : p0 + (0 : ℝ) • w ∈ U := hseg' 0 ⟨le_rfl, hr.le⟩
  have hD0 : fderiv ℝ G (p0 + (0 : ℝ) • w) w = 0 := by
    have h1 := line_hasDerivAt hG hU h0
    have h1' : HasDerivAt (fun t : ℝ => G (p0 + t • w)) (fderiv ℝ G (p0 + (0 : ℝ) • w) w)
        (-0 : ℝ) := by
      rw [neg_zero]; exact h1
    have h2 := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : ((fun t : ℝ => G (p0 + t • w)) ∘ Neg.neg) = fun t : ℝ => G (p0 + t • w) := by
      funext t; simp only [Function.comp]; exact heven t
    rw [heq] at h2
    have := h1.unique h2
    linarith
  have hD1 : StrictAntiOn (fun t : ℝ => fderiv ℝ G (p0 + t • w) w) (Set.Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
    · intro t ht
      exact (line_hasDerivAt2 hG hU (hseg' t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(line_hasDerivAt2 hG hU (hseg' t (Set.Ioo_subset_Icc_self ht))).deriv]
      exact hneg t (Set.Ioo_subset_Icc_self ht)
  have := hD1 ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
  simp only at this
  linarith

end D2neg

/-! ## 截面坐标的距离 -/

theorem dist_base_le {p : P4} {ρ : ℝ} (h : dist p base < ρ) :
    |p.1 - codeQ| < ρ ∧ |p.2.1| < ρ ∧ |p.2.2.1| < ρ ∧ |p.2.2.2| < ρ := by
  obtain ⟨M, u, v, ψ⟩ := p
  simp only [base, Prod.dist_eq, Real.dist_eq, sub_zero] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) h
  · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h
  · exact lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) h
  · exact lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) h

/-- 二阶导数在编码点为负时，附近为负。 -/
theorem D2_neg_near {G : P4 → ℝ} {ε : ℝ} (hε : 0 < ε) (hG : ContDiffOn ℝ 2 G (Metric.ball base ε))
    {w : P4} (hd : fderiv ℝ (fderiv ℝ G) base w w < 0) :
    ∃ ρ > 0, ρ ≤ ε ∧ ∀ p, dist p base < ρ → fderiv ℝ (fderiv ℝ G) p w w < 0 := by
  have hc := (cont_D2 hG Metric.isOpen_ball w).continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hd))
  exact ⟨min ρ ε, lt_min hρ hε, min_le_right _ _, fun p hp => hb (lt_of_lt_of_le hp
    (min_le_left _ _))⟩

section signs
variable {G : P4 → ℝ} {ε : ℝ}

/-- `x` 方向的导数在 `x > 0` 时为负。 -/
theorem Fx_neg (hε : 0 < ε) (hG : ContDiffOn ℝ 2 G (Metric.ball base ε))
    (hsym : ∀ M u v ψ, G (M, -v, -u, ψ) = G (M, u, v, ψ))
    (hd : fderiv ℝ (fderiv ℝ G) base wx wx < 0) :
    ∃ ρ > 0, ∀ p : P4, dist p base < ρ → 0 < p.2.1 + p.2.2.1 → fderiv ℝ G p wx < 0 := by
  obtain ⟨ρ1, hρ1, hρε, hneg⟩ := D2_neg_near hε hG hd
  refine ⟨ρ1 / 4, by positivity, fun p hp hx => ?_⟩
  obtain ⟨M, u, v, ψ⟩ := p
  simp only at hx
  obtain ⟨h1, h2, h3, h4⟩ := dist_base_le hp
  set x := u + v with hxdef
  set p0 : P4 := (M, u - x / 2, v - x / 2, ψ) with hp0
  have hline : ∀ t : ℝ, p0 + t • wx = (M, u - x / 2 + t / 2, v - x / 2 + t / 2, ψ) := by
    intro t; simp only [hp0, wx, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> simp <;> ring
  have hpx : p0 + x • wx = (M, u, v, ψ) := by rw [hline]; ext <;> simp
  have hxle : x ≤ 2 * (ρ1 / 4) := by
    have := abs_lt.mp h2; have := abs_lt.mp h3; linarith
  have hin : ∀ t ∈ Set.Icc (-x) x, dist (p0 + t • wx) base < ρ1 := by
    intro t ht
    rw [hline]
    apply dist_base_lt
    · simp only at h1; linarith
    · rw [abs_lt] at h2 ⊢; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_lt] at h3 ⊢; constructor <;> linarith [ht.1, ht.2]
    · simp only at h4; linarith
  have h := deriv_neg_of_D2 (hG.mono (Metric.ball_subset_ball hρε)) Metric.isOpen_ball hx
    (fun t ht => Metric.mem_ball.mpr (hin t ht))
    (fun t ht => hneg _ (hin t ⟨by linarith [ht.1], ht.2⟩))
    (fun t => by
      have e1 : u - x / 2 + -t / 2 = -(v - x / 2 + t / 2) := by rw [hxdef]; ring
      have e2 : v - x / 2 + -t / 2 = -(u - x / 2 + t / 2) := by rw [hxdef]; ring
      rw [hline, hline, e1, e2, hsym])
  rw [hpx] at h
  exact h

/-- `y` 方向的导数在 `y > 0` 时为负。 -/
theorem Fy_neg (hε : 0 < ε) (hG : ContDiffOn ℝ 2 G (Metric.ball base ε))
    (hsym : ∀ M u v ψ, G (M, v, u, ψ) = G (M, u, v, ψ))
    (hd : fderiv ℝ (fderiv ℝ G) base wy wy < 0) :
    ∃ ρ > 0, ∀ p : P4, dist p base < ρ → 0 < p.2.1 - p.2.2.1 → fderiv ℝ G p wy < 0 := by
  obtain ⟨ρ1, hρ1, hρε, hneg⟩ := D2_neg_near hε hG hd
  refine ⟨ρ1 / 4, by positivity, fun p hp hy => ?_⟩
  obtain ⟨M, u, v, ψ⟩ := p
  simp only at hy
  obtain ⟨h1, h2, h3, h4⟩ := dist_base_le hp
  set y := u - v with hydef
  set p0 : P4 := (M, u - y / 2, v + y / 2, ψ) with hp0
  have hline : ∀ t : ℝ, p0 + t • wy = (M, u - y / 2 + t / 2, v + y / 2 - t / 2, ψ) := by
    intro t; simp only [hp0, wy, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> simp <;> ring
  have hpy : p0 + y • wy = (M, u, v, ψ) := by rw [hline]; ext <;> simp
  have hin : ∀ t ∈ Set.Icc (-y) y, dist (p0 + t • wy) base < ρ1 := by
    intro t ht
    rw [hline]
    apply dist_base_lt
    · simp only at h1; linarith
    · rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith [ht.1, ht.2]
    · simp only at h4; linarith
  have h := deriv_neg_of_D2 (hG.mono (Metric.ball_subset_ball hρε)) Metric.isOpen_ball hy
    (fun t ht => Metric.mem_ball.mpr (hin t ht))
    (fun t ht => hneg _ (hin t ⟨by linarith [ht.1], ht.2⟩))
    (fun t => by
      have e1 : u - y / 2 + -t / 2 = v + y / 2 - t / 2 := by rw [hydef]; ring
      have e2 : v + y / 2 - -t / 2 = u - y / 2 + t / 2 := by rw [hydef]; ring
      rw [hline, hline, e1, e2, hsym])
  rw [hpy] at h
  exact h

/-- `y = 0` 时 `y` 方向的导数为零。 -/
theorem Fy_zero (hsym : ∀ M u v ψ, G (M, v, u, ψ) = G (M, u, v, ψ)) {M u ψ : ℝ}
    (hd : DifferentiableAt ℝ G (M, u, u, ψ)) : fderiv ℝ G (M, u, u, ψ) wy = 0 := by
  apply fderiv_even_zero hd
  intro t
  have e1 : ((M, u, u, ψ) : P4) + (-t) • wy = (M, u - t / 2, u + t / 2, ψ) := by
    simp only [wy, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> simp <;> ring
  have e2 : ((M, u, u, ψ) : P4) + t • wy = (M, u + t / 2, u - t / 2, ψ) := by
    simp only [wy, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> simp <;> ring
  rw [e1, e2, hsym]

end signs

/-! ## 能量的对称 -/

theorem F_swap (f : ℝ → ℝ) (M u v ψ : ℝ) : F f (M, v, u, ψ) = F f (M, u, v, ψ) :=
  energy_shape f (shape_swap M u v ψ)

theorem F_negswap (f : ℝ → ℝ) (M u v ψ : ℝ) : F f (M, -v, -u, ψ) = F f (M, u, v, ψ) := by
  rw [F_swap f M (-u) (-v) ψ]
  exact energy_shape f (shape_neg M u v ψ)

end Sphere.Work.M542
