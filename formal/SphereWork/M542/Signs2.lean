import SphereWork.M542.Base

/-!
# M542：两原子截面能量的符号（关于权一致）

对两个在编码点的球上二阶光滑的函数 `F₁, F₂` 与权 `w`，若 `F₁ + w₀F₂` 沿方向 `d` 在编码点的
二阶导数为负，则在编码点附近且 `w` 接近 `w₀` 时 `F₁ + wF₂` 沿 `d` 的二阶导数一致为负；
沿 `x` 或 `y` 方向的偶函数性质于是给出一阶导数的符号，与 `w` 无关地成立。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section two
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G1 G2 : V → ℝ} {U : Set V}

/-- 两函数之和的二阶导数为负、且都为偶函数时，端点处的一阶导数为负。 -/
theorem deriv_neg_of_D2' (hG1 : ContDiffOn ℝ 2 G1 U) (hG2 : ContDiffOn ℝ 2 G2 U)
    (hU : IsOpen U) {p0 w : V} {r c : ℝ} (hr : 0 < r)
    (hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • w ∈ U)
    (hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ G1) (p0 + t • w) w w +
      c * fderiv ℝ (fderiv ℝ G2) (p0 + t • w) w w < 0)
    (he1 : ∀ t : ℝ, G1 (p0 + (-t) • w) = G1 (p0 + t • w))
    (he2 : ∀ t : ℝ, G2 (p0 + (-t) • w) = G2 (p0 + t • w)) :
    fderiv ℝ G1 (p0 + r • w) w + c * fderiv ℝ G2 (p0 + r • w) w < 0 := by
  have hseg' : ∀ t ∈ Set.Icc 0 r, p0 + t • w ∈ U := fun t ht =>
    hseg t ⟨by linarith [ht.1], ht.2⟩
  have h0 : p0 + (0 : ℝ) • w ∈ U := hseg' 0 ⟨le_rfl, hr.le⟩
  have hz : ∀ {G : V → ℝ}, ContDiffOn ℝ 2 G U → (∀ t : ℝ, G (p0 + (-t) • w) = G (p0 + t • w)) →
      fderiv ℝ G (p0 + (0 : ℝ) • w) w = 0 := by
    intro G hG heven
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
  have hD1 : StrictAntiOn (fun t : ℝ => fderiv ℝ G1 (p0 + t • w) w +
      c * fderiv ℝ G2 (p0 + t • w) w) (Set.Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
    · intro t ht
      exact ((line_hasDerivAt2 hG1 hU (hseg' t ht)).continuousAt.add
        ((line_hasDerivAt2 hG2 hU (hseg' t ht)).continuousAt.const_mul c)).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hm := hseg' t (Set.Ioo_subset_Icc_self ht)
      have hD : HasDerivAt (fun t : ℝ => fderiv ℝ G1 (p0 + t • w) w +
          c * fderiv ℝ G2 (p0 + t • w) w) (fderiv ℝ (fderiv ℝ G1) (p0 + t • w) w w +
          c * fderiv ℝ (fderiv ℝ G2) (p0 + t • w) w w) t :=
        (line_hasDerivAt2 hG1 hU hm).add ((line_hasDerivAt2 hG2 hU hm).const_mul c)
      rw [hD.deriv]
      exact hneg t (Set.Ioo_subset_Icc_self ht)
  have := hD1 ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
  simp only at this
  rw [hz hG1 he1, hz hG2 he2] at this
  linarith

end two

section signs
variable {F1 F2 : P4 → ℝ} {ε : ℝ}

/-- 二阶导数在编码点附近、权在 `w₀` 附近时一致为负。 -/
theorem D2_neg_unif (hε : 0 < ε) (hF1 : ContDiffOn ℝ 2 F1 (Metric.ball base ε))
    (hF2 : ContDiffOn ℝ 2 F2 (Metric.ball base ε)) {d : P4} {w0 : ℝ}
    (hd : fderiv ℝ (fderiv ℝ F1) base d d + w0 * fderiv ℝ (fderiv ℝ F2) base d d < 0) :
    ∃ ρ > 0, ρ ≤ ε ∧ ∀ p : P4, dist p base < ρ → ∀ w : ℝ, |w - w0| < ρ →
      fderiv ℝ (fderiv ℝ F1) p d d + w * fderiv ℝ (fderiv ℝ F2) p d d < 0 := by
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have c1 := (cont_D2 hF1 Metric.isOpen_ball d).continuousAt (Metric.isOpen_ball.mem_nhds hb)
  have c2 := (cont_D2 hF2 Metric.isOpen_ball d).continuousAt (Metric.isOpen_ball.mem_nhds hb)
  have hc : ContinuousAt (fun x : P4 × ℝ => fderiv ℝ (fderiv ℝ F1) x.1 d d +
      x.2 * fderiv ℝ (fderiv ℝ F2) x.1 d d) (base, w0) := by
    have a1 : ContinuousAt (fun x : P4 × ℝ => fderiv ℝ (fderiv ℝ F1) x.1 d d) (base, w0) :=
      ContinuousAt.comp (g := fun p : P4 => fderiv ℝ (fderiv ℝ F1) p d d) (f := Prod.fst)
        (x := (base, w0)) c1 continuousAt_fst
    have a2 : ContinuousAt (fun x : P4 × ℝ => fderiv ℝ (fderiv ℝ F2) x.1 d d) (base, w0) :=
      ContinuousAt.comp (g := fun p : P4 => fderiv ℝ (fderiv ℝ F2) p d d) (f := Prod.fst)
        (x := (base, w0)) c2 continuousAt_fst
    exact a1.add (continuousAt_snd.mul a2)
  have hval : fderiv ℝ (fderiv ℝ F1) (base, w0).1 d d +
      (base, w0).2 * fderiv ℝ (fderiv ℝ F2) (base, w0).1 d d < (0 : ℝ) := hd
  have hev := hc.eventually (gt_mem_nhds hval)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ρ ε, lt_min hρ hε, min_le_right _ _, fun p hp w hw => ?_⟩
  have hpw : dist (p, w) (base, w0) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_lt_of_le hp (min_le_left _ _)) (lt_of_lt_of_le hw (min_le_left _ _))
  have h := hball hpw
  exact h

/-- `x` 方向导数在 `x > 0` 时为负（关于权一致）。 -/
theorem Fx_neg2 (hε : 0 < ε) (hF1 : ContDiffOn ℝ 2 F1 (Metric.ball base ε))
    (hF2 : ContDiffOn ℝ 2 F2 (Metric.ball base ε))
    (hs1 : ∀ M u v ψ, F1 (M, -v, -u, ψ) = F1 (M, u, v, ψ))
    (hs2 : ∀ M u v ψ, F2 (M, -v, -u, ψ) = F2 (M, u, v, ψ)) {w0 : ℝ}
    (hd : fderiv ℝ (fderiv ℝ F1) base wx wx + w0 * fderiv ℝ (fderiv ℝ F2) base wx wx < 0) :
    ∃ ρ > 0, ∀ p : P4, dist p base < ρ → ∀ w : ℝ, |w - w0| < ρ → 0 < p.2.1 + p.2.2.1 →
      fderiv ℝ F1 p wx + w * fderiv ℝ F2 p wx < 0 := by
  obtain ⟨ρ1, hρ1, hρε, hneg⟩ := D2_neg_unif hε hF1 hF2 hd
  refine ⟨ρ1 / 4, by positivity, fun p hp w hw hx => ?_⟩
  obtain ⟨M, u, v, ψ⟩ := p
  simp only at hx
  obtain ⟨h1, h2, h3, h4⟩ := dist_base_le hp
  set x := u + v with hxdef
  set p0 : P4 := (M, u - x / 2, v - x / 2, ψ) with hp0
  have hline : ∀ t : ℝ, p0 + t • wx = (M, u - x / 2 + t / 2, v - x / 2 + t / 2, ψ) := by
    intro t; simp only [hp0, wx, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ext <;> simp <;> ring
  have hpx : p0 + x • wx = (M, u, v, ψ) := by rw [hline]; ext <;> simp
  have hin : ∀ t ∈ Set.Icc (-x) x, dist (p0 + t • wx) base < ρ1 := by
    intro t ht
    rw [hline]
    apply dist_base_lt
    · simp only at h1; linarith
    · rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith [ht.1, ht.2]
    · rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith [ht.1, ht.2]
    · simp only at h4; linarith
  have hw' : |w - w0| < ρ1 := by linarith
  have hev : ∀ (G : P4 → ℝ), (∀ M u v ψ, G (M, -v, -u, ψ) = G (M, u, v, ψ)) →
      ∀ t : ℝ, G (p0 + (-t) • wx) = G (p0 + t • wx) := by
    intro G hs t
    have e1 : u - x / 2 + -t / 2 = -(v - x / 2 + t / 2) := by rw [hxdef]; ring
    have e2 : v - x / 2 + -t / 2 = -(u - x / 2 + t / 2) := by rw [hxdef]; ring
    rw [hline, hline, e1, e2, hs]
  have h := deriv_neg_of_D2' (hF1.mono (Metric.ball_subset_ball hρε))
    (hF2.mono (Metric.ball_subset_ball hρε)) Metric.isOpen_ball hx
    (fun t ht => Metric.mem_ball.mpr (hin t ht))
    (fun t ht => hneg _ (hin t ⟨by linarith [ht.1], ht.2⟩) w hw') (hev F1 hs1) (hev F2 hs2)
  rw [hpx] at h
  exact h

/-- `y` 方向导数在 `y > 0` 时为负（关于权一致）。 -/
theorem Fy_neg2 (hε : 0 < ε) (hF1 : ContDiffOn ℝ 2 F1 (Metric.ball base ε))
    (hF2 : ContDiffOn ℝ 2 F2 (Metric.ball base ε))
    (hs1 : ∀ M u v ψ, F1 (M, v, u, ψ) = F1 (M, u, v, ψ))
    (hs2 : ∀ M u v ψ, F2 (M, v, u, ψ) = F2 (M, u, v, ψ)) {w0 : ℝ}
    (hd : fderiv ℝ (fderiv ℝ F1) base wy wy + w0 * fderiv ℝ (fderiv ℝ F2) base wy wy < 0) :
    ∃ ρ > 0, ∀ p : P4, dist p base < ρ → ∀ w : ℝ, |w - w0| < ρ → 0 < p.2.1 - p.2.2.1 →
      fderiv ℝ F1 p wy + w * fderiv ℝ F2 p wy < 0 := by
  obtain ⟨ρ1, hρ1, hρε, hneg⟩ := D2_neg_unif hε hF1 hF2 hd
  refine ⟨ρ1 / 4, by positivity, fun p hp w hw hy => ?_⟩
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
  have hw' : |w - w0| < ρ1 := by linarith
  have hev : ∀ (G : P4 → ℝ), (∀ M u v ψ, G (M, v, u, ψ) = G (M, u, v, ψ)) →
      ∀ t : ℝ, G (p0 + (-t) • wy) = G (p0 + t • wy) := by
    intro G hs t
    have e1 : u - y / 2 + -t / 2 = v + y / 2 - t / 2 := by rw [hydef]; ring
    have e2 : v + y / 2 - -t / 2 = u - y / 2 + t / 2 := by rw [hydef]; ring
    rw [hline, hline, e1, e2, hs]
  have h := deriv_neg_of_D2' (hF1.mono (Metric.ball_subset_ball hρε))
    (hF2.mono (Metric.ball_subset_ball hρε)) Metric.isOpen_ball hy
    (fun t ht => Metric.mem_ball.mpr (hin t ht))
    (fun t ht => hneg _ (hin t ⟨by linarith [ht.1], ht.2⟩) w hw') (hev F1 hs1) (hev F2 hs2)
  rw [hpy] at h
  exact h

end signs

end Sphere.Work.M542
