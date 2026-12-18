import SphereWork.M542.Mid

/-!
# M542：截面能量的二阶型与扭角斜率

编码处扭角斜率 `ψ₁ = √2·q(1 + q)/(1 - q)²`；沿曲线的二阶链式法则；偶函数的方向导数为零；
由三个对称，截面中心 `(M, 0, 0, 0)` 处的梯度为零、二阶型在 `(u, v, ψ)` 上为对角形，
在编码点附近保持正定。正方反棱柱与 `inHalf M 0 0 0` 只差编号。
本文件取自本人已合并的 `SphereWork/M539/Slope.lean`、`Part1.lean` 与 `Convex.lean`（PR #821），
光滑性假设改为由四阶光滑的势给出。
-/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem dcd_zero (M : ℝ) : dcd M 0 = 0 := by
  have h1 : dck M 0 = 0 := by rw [dck, cb_zero, ce_zero]; ring
  have h2 : dcr M 0 = 0 := by rw [dcr, h1, cb_zero, ce_zero]; ring
  rw [dcd, h1, h2]; simp

theorem hasDerivAt_R {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (h1 : g x ^ 2 < 1) :
    HasDerivAt (fun v => R (g v)) (-(g x * g') / R (g x)) x := by
  have hpos : 0 < 1 - g x ^ 2 := by linarith
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hg.pow 2)).sqrt hpos.ne'
  unfold R
  refine h.congr_deriv ?_
  have hs : Real.sqrt (1 - g x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- `(1 + q)/(1 - q) = K`。 -/
theorem K_eq : (1 + codeQ) = eightK * (1 - codeQ) := by
  have h := q_mul
  have hs := sqrt2_sq
  have hsp : 0 < Real.sqrt 2 := by positivity
  unfold eightK
  field_simp
  linear_combination h

/-- 扭角在编码处的斜率。 -/
theorem hasDerivAt_psi_q :
    HasDerivAt (fun v => curvePsi codeQ v)
      (Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2) 0 := by
  have hq := q_bounds
  have hr := sqrt_q_pos
  have hr2 := sq_sqrt_q
  have hcr := cr_q0_pos
  have hcd0 := cd_q0
  have hce0 := ce_zero codeQ
  have hRq2 := Rq_sq
  have hRq : 0 < R (Real.sqrt codeQ) := R_pos (by rw [hr2]; linarith)
  -- 两个高度的导数
  have hd : HasDerivAt (fun v => cd codeQ v) 0 0 := by
    have := hasDerivAt_cd (M := codeQ) (v := 0) hcr.ne'
    rwa [dcd_zero] at this
  have he : HasDerivAt (fun v => ce codeQ v) (-ce codeQ 0) 0 := hasDerivAt_ce codeQ 0
  have hd1 : cd codeQ 0 ^ 2 < 1 := by rw [hcd0, hr2]; linarith
  have he1 : ce codeQ 0 ^ 2 < 1 := by rw [hce0, hr2]; linarith
  have hRd := hasDerivAt_R hd hd1
  have hRe := hasDerivAt_R he he1
  have hN := (hasDerivAt_const (0 : ℝ) codeQ).add (hd.mul he)
  have hD := hRd.mul hRe
  have hDne : R (cd codeQ 0) * R (ce codeQ 0) ≠ 0 := by
    rw [hcd0, hce0]; positivity
  have hz := hN.div hD hDne
  -- 反余弦
  have hz0 : (codeQ + cd codeQ 0 * ce codeQ 0) / (R (cd codeQ 0) * R (ce codeQ 0)) =
      Real.sqrt 2 / 2 := zz_q0
  have hs2 := sqrt2_bounds
  have ha := Real.hasDerivAt_arccos (x := Real.sqrt 2 / 2) (by linarith) (by linarith)
  rw [← hz0] at ha
  have hψ := (ha.comp (0 : ℝ) hz).sub_const (Real.pi / 4)
  simp only [curvePsi_eq, cpsi]
  refine hψ.congr_deriv ?_
  -- 化简
  rw [hz0]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hcd0, hce0]
  have hsq : Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt 2 / 2 := by
    rw [div_pow, sqrt2_sq]
    rw [show (1 : ℝ) - 2 / 2 ^ 2 = (Real.sqrt 2 / 2) ^ 2 by rw [div_pow, sqrt2_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h1q : (1 - codeQ) ≠ 0 := by linarith
  generalize Real.sqrt codeQ = r at hr hr2 hRq hRq2 ⊢
  generalize R r = ρ at hRq hRq2 ⊢
  have hs := sqrt2_sq
  field_simp
  linear_combination (2 * (codeQ - 1) ^ 2 * (2 * codeQ + r ^ 2 + ρ ^ 2)) * hr2 +
    (codeQ * (codeQ ^ 2 * Real.sqrt 2 ^ 2 + 2 * codeQ ^ 2 - codeQ * ρ ^ 2 * Real.sqrt 2 ^ 2 -
      4 * codeQ - ρ ^ 2 * Real.sqrt 2 ^ 2 - Real.sqrt 2 ^ 2 + 2)) * hRq2 +
    (-codeQ * (codeQ - 1) ^ 2 * (codeQ + 1)) * hs

/-! ## 光滑球 -/

theorem F_ball {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 4 f t) :
    ∃ ε > 0, (∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) ∧
      ContDiffOn ℝ 4 (F f) (Metric.ball base ε) := by
  obtain ⟨ε, hε, hgood⟩ := good_ball
  refine ⟨ε, hε, hgood, fun p hp => ?_⟩
  have hG := hgood p hp
  have h1 : ContDiffAt ℝ 4 (Fc f) p := cd_Fc hf hG
  have h2 : F f =ᶠ[𝓝 p] Fc f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hgood q hq)
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

/-! ## 一般引理 -/

section general
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem deriv_differentiableAt {γ : ℝ → V} (hγ : ContDiffAt ℝ 2 γ 0) :
    DifferentiableAt ℝ (deriv γ) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := hγ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ γ t 1) 0 := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt (by norm_num)

/-- 沿曲线的二阶链式法则。 -/
theorem iter2_curve (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {γ : ℝ → V}
    (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 ∈ U) :
    iteratedDeriv 2 (fun t => G (γ t)) 0 =
      fderiv ℝ (fderiv ℝ G) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ G (γ 0) (deriv (deriv γ) 0) := by
  have hγd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t :=
    (hγ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hγU : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  have hGd : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx =>
    (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hderiv : deriv (fun t => G (γ t)) =ᶠ[𝓝 0] fun t => fderiv ℝ G (γ t) (deriv γ t) := by
    filter_upwards [hγd, hγU] with t h1 h2
    exact ((hGd _ h2).hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt).deriv
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ G) (γ 0) :=
    (h1.contDiffAt (hU.mem_nhds h0)).differentiableAt (by norm_num)
  have hA := hDd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hB := (deriv_differentiableAt hγ).hasDerivAt
  have hC := hA.clm_apply hB
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  exact hC.deriv

/-- 偶函数在零处的方向导数为零。 -/
theorem fderiv_even_zero {p w : V} (hd : DifferentiableAt ℝ G p)
    (heven : ∀ t : ℝ, G (p + (-t) • w) = G (p + t • w)) : fderiv ℝ G p w = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w) 0 := by
    have hl := line_deriv p w (0 : ℝ)
    have hd' : DifferentiableAt ℝ G (p + (0 : ℝ) • w) := by simpa using hd
    exact hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h1' : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w)
      (-0 : ℝ) := by rw [neg_zero]; exact h1
  have h2 := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : ((fun t : ℝ => G (p + t • w)) ∘ Neg.neg) = fun t : ℝ => G (p + t • w) := by
    funext t; simp only [Function.comp]; exact heven t
  rw [heq] at h2
  have := h1.unique h2
  simp only [zero_smul, add_zero] at this
  linarith

/-- 对称给出二阶型交叉项为零。 -/
theorem cross_zero (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w1 w2 : V} (hp : p ∈ U)
    (hsym : ∀ t : ℝ, G (p + t • (w1 + w2)) = G (p + t • (-w1 + w2))) :
    fderiv ℝ (fderiv ℝ G) p w1 w2 + fderiv ℝ (fderiv ℝ G) p w2 w1 = 0 := by
  have h1 := iter2_line hG hU (w := w1 + w2) hp
  have h2 := iter2_line hG hU (w := -w1 + w2) hp
  have hfun : (fun t : ℝ => G (p + t • (w1 + w2))) = fun t : ℝ => G (p + t • (-w1 + w2)) :=
    funext hsym
  rw [hfun, h2] at h1
  simp only [map_add, map_neg, add_apply, neg_apply] at h1
  linarith

end general

/-! ## 编码点的一阶与二阶量 -/

def wψ : P4 := (0, 0, 0, 1)

theorem F_line (f : ℝ → ℝ) (p w : P4) (t : ℝ) :
    F f (p + t • w) = F f (p.1 + t * w.1, p.2.1 + t * w.2.1, p.2.2.1 + t * w.2.2.1,
      p.2.2.2 + t * w.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := p; obtain ⟨w1, w2, w3, w4⟩ := w
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

/-- 在 `v = ψ = 0` 的点，`DF` 沿 `(0, 0, 1, z)` 为零（由反射对称）。 -/
theorem DF_v_zero {f : ℝ → ℝ} {M a z : ℝ} (hd : DifferentiableAt ℝ (F f) (M, a, 0, 0)) :
    fderiv ℝ (F f) (M, a, 0, 0) (0, 0, 1, z) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M a t (t * z)
  rw [show -(t * z) = -t * z by ring] at this
  exact energy_shape f this

/-- 在 `u = v = ψ = 0` 的点，`DF` 沿 `(0, x, y, 0)` 为零。 -/
theorem DF_uv_zero {f : ℝ → ℝ} {M x y : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) (0, x, y, 0) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, zero_add]
  have := shape_neg M (t * x) (t * y) 0
  rw [show -(t * x) = -t * x by ring, show -(t * y) = -t * y by ring] at this
  exact energy_shape f this

theorem DF_psi_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) wψ = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [wψ, mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M 0 0 t
  rw [neg_zero] at this
  exact energy_shape f this

/-- `DF` 在 `(M, 0, 0, 0)` 处只依赖 `M` 分量。 -/
theorem DF_slice_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0))
    (w : P4) (hw : w.1 = 0) : fderiv ℝ (F f) (M, 0, 0, 0) w = 0 := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp only at hw
  subst hw
  have hdec : ((0 : ℝ), w2, w3, w4) = ((0 : ℝ), w2, w3, (0 : ℝ)) + w4 • wψ := by
    simp [wψ]
  rw [hdec, map_add, map_smul, DF_uv_zero hd, DF_psi_zero hd, smul_zero, add_zero]

theorem hasDerivAt_fst' {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : ℝ → ℝ × P}
    {g' : ℝ × P} {x : ℝ} (h : HasDerivAt g g' x) : HasDerivAt (fun t => (g t).1) g'.1 x := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := P) (p := g x)).comp_hasDerivAt x h
  exact this

/-! ## 正方反棱柱 -/

section ap
variable (M : ℝ)
theorem ap0 : antiprism M 0 = polar (Real.sqrt M) 0 := by simp [antiprism]
theorem ap1 : antiprism M 1 = polar (Real.sqrt M) (Real.pi / 2) := by
  simp only [antiprism]; norm_num
theorem ap2 : antiprism M 2 = polar (Real.sqrt M) Real.pi := by
  simp only [antiprism]; norm_num; congr 1; ring
theorem ap3 : antiprism M 3 = polar (Real.sqrt M) (3 * (Real.pi / 2)) := by
  simp only [antiprism]; norm_num
theorem ap4 : antiprism M 4 = polar (-Real.sqrt M) (Real.pi / 4) := by
  simp only [antiprism]; norm_num
theorem ap5 : antiprism M 5 = polar (-Real.sqrt M) (Real.pi / 2 + Real.pi / 4) := by
  simp only [antiprism]; norm_num
theorem ap6 : antiprism M 6 = polar (-Real.sqrt M) (Real.pi + Real.pi / 4) := by
  simp only [antiprism]; norm_num; congr 1; ring
theorem ap7 : antiprism M 7 = polar (-Real.sqrt M) (3 * (Real.pi / 2) + Real.pi / 4) := by
  simp only [antiprism]; norm_num
end ap

theorem antiprism_pts (M : ℝ) (i : Fin 8) :
    inHalf M 0 0 0 i = antiprism M (![0, 4, 1, 5, 2, 6, 3, 7] i) := by
  have c4 := cos_pi4; have s4 := sin_pi4
  have ca : Real.cos (Real.pi / 2 + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.cos_add_pi_div_two, s4]
  have sa : Real.sin (Real.pi / 2 + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [add_comm, Real.sin_add_pi_div_two, c4]
  have cb : Real.cos (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.cos_add_pi, c4]
  have sb : Real.sin (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.sin_add_pi, s4]
  have cc : Real.cos (3 * (Real.pi / 2) + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi, s4, neg_neg]
  have sc : Real.sin (3 * (Real.pi / 2) + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi, c4]
  have c3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have s3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [inHalf_ring8]
  simp only [neg_zero, Real.exp_zero, mul_one, add_zero, c4, s4]
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show ring8 _ _ _ _ _ _ 0 = antiprism M 0
    rw [ring8_0, ap0, polar_eq, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  · show ring8 _ _ _ _ _ _ 1 = antiprism M 4
    rw [ring8_1, ap4, polar_neg, c4, s4]
  · show ring8 _ _ _ _ _ _ 2 = antiprism M 1
    rw [ring8_2, ap1, polar_eq, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
  · show ring8 _ _ _ _ _ _ 3 = antiprism M 5
    rw [ring8_3, ap5, polar_neg, ca, sa]
    refine xyz_ext ?_ rfl rfl; ring
  · show ring8 _ _ _ _ _ _ 4 = antiprism M 2
    rw [ring8_4, ap2, polar_eq, Real.cos_pi, Real.sin_pi]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 5 = antiprism M 6
    rw [ring8_5, ap6, polar_neg, cb, sb]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 6 = antiprism M 3
    rw [ring8_6, ap3, polar_eq, c3, s3]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 7 = antiprism M 7
    rw [ring8_7, ap7, polar_neg, cc, sc]
    refine xyz_ext rfl ?_ rfl; ring

theorem shape_antiprism (M : ℝ) : shape (inHalf M 0 0 0) = shape (antiprism M) := by
  let σ : Equiv.Perm (Fin 8) :=
    ⟨![0, 4, 1, 5, 2, 6, 3, 7], ![0, 2, 4, 6, 1, 3, 5, 7], by decide, by decide⟩
  exact shape_of_pts (LinearIsometryEquiv.refl ℝ E) σ (fun i => antiprism_pts M i)

/-! ## 截面上的二阶型 -/

theorem dist_base_lt {p : P4} {ε : ℝ} (h1 : |p.1 - codeQ| < ε) (h2 : |p.2.1| < ε)
    (h3 : |p.2.2.1| < ε) (h4 : |p.2.2.2| < ε) : dist p base < ε := by
  obtain ⟨M, u, v, ψ⟩ := p
  simp only [base, Prod.dist_eq, Real.dist_eq, sub_zero] at *
  exact max_lt h1 (max_lt h2 (max_lt h3 h4))

section slice
variable {f : ℝ → ℝ} {ε : ℝ}

theorem slice_form (hsm : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)) (hε : 0 < ε) (a b c : ℝ) :
    fderiv ℝ (fderiv ℝ (F f)) base ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c) =
      (a ^ 2 + b ^ 2) * fderiv ℝ (fderiv ℝ (F f)) base wh wh +
        c ^ 2 * fderiv ℝ (fderiv ℝ (F f)) base wψ wψ := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  set B := fderiv ℝ (fderiv ℝ (F f)) base with hBdef
  have Lh := iter2_line hsm hU (w := wh) hb
  have Lv := iter2_line hsm hU (w := wv) hb
  have hvh : (fun t : ℝ => F f (base + t • wv)) = fun t : ℝ => F f (base + t • wh) := by
    funext t
    simp only [F, base_line, wv, wh]
    simp only [mul_zero, add_zero, mul_one]
    exact energy_shape f (shape_swap codeQ t 0 0)
  rw [hvh, Lh] at Lv
  have c1 : B wv wh + B wh wv = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wv, wh, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_refl codeQ t t 0
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have c2 : B wh wψ + B wψ wh = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wψ, wh, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_neg codeQ t 0 t
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have c3 : B wv wψ + B wψ wv = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wv, wψ, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_neg codeQ 0 t t
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have hdec : ((0 : ℝ), a, b, c) = a • wh + b • wv + c • wψ := by
    simp [wh, wv, wψ]
  rw [hdec]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [← Lv]
  linear_combination (a * b) * c1 + (a * c) * c2 + (b * c) * c3

theorem norm_slice_sq (a b c : ℝ) : ‖((0 : ℝ), a, b, c)‖ ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hT : ‖((0 : ℝ), a, b, c)‖ ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    have ha : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg b, sq_nonneg c])
    have hb : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg c])
    have hc : |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le (Real.sqrt_nonneg _) (max_le ha (max_le hb hc))
  calc ‖((0 : ℝ), a, b, c)‖ ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)

/-- 截面上的正定性在编码点附近保持。 -/
theorem slice_posdef (hsm : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)) (hε : 0 < ε)
    (h1 : 0 < fderiv ℝ (fderiv ℝ (F f)) base wh wh)
    (h2 : 0 < fderiv ℝ (fderiv ℝ (F f)) base wψ wψ) :
    ∃ ρ > 0, ρ ≤ ε ∧ ∀ p, dist p base < ρ → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      0 < fderiv ℝ (fderiv ℝ (F f)) p ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c) := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  set B := fderiv ℝ (fderiv ℝ (F f)) base with hBdef
  set m := min (B wh wh) (B wψ wψ) with hm
  have hm0 : 0 < m := lt_min h1 h2
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (F f))) (Metric.ball base ε) :=
    (hsm.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hca := (hcont.continuousAt (hU.mem_nhds hb))
  have hball0 : ∀ᶠ y in 𝓝 (fderiv ℝ (fderiv ℝ (F f)) base),
      dist y (fderiv ℝ (fderiv ℝ (F f)) base) < m / 2 :=
    Metric.eventually_nhds_iff.mpr ⟨m / 2, by positivity, fun y hy => hy⟩
  have hev : ∀ᶠ p in 𝓝 base,
      dist (fderiv ℝ (fderiv ℝ (F f)) p) (fderiv ℝ (fderiv ℝ (F f)) base) < m / 2 :=
    hca.eventually hball0
  obtain ⟨ρ1, hρ1, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ρ1 ε, lt_min hρ1 hε, min_le_right _ _, fun p hp a b c hne => ?_⟩
  have hp1 : dist p base < ρ1 := lt_of_lt_of_le hp (min_le_left _ _)
  have hdist0 := hball hp1
  have hdist : ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ < m / 2 := by
    have e := dist_eq_norm (fderiv ℝ (fderiv ℝ (F f)) p) B
    rw [← e]; exact hdist0
  set w : P4 := ((0 : ℝ), a, b, c) with hw
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases hne with h | h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg b, sq_nonneg c]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a, sq_nonneg c]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a, sq_nonneg b]
  have hBw : B w w = (a ^ 2 + b ^ 2) * B wh wh + c ^ 2 * B wψ wψ := slice_form hsm hε a b c
  have hBlow : m * (a ^ 2 + b ^ 2 + c ^ 2) ≤ B w w := by
    rw [hBw]
    have := min_le_left (B wh wh) (B wψ wψ)
    have := min_le_right (B wh wh) (B wψ wψ)
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hdiff : |(fderiv ℝ (fderiv ℝ (F f)) p - B) w w| ≤
      ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ * ‖w‖ * ‖w‖ := by
    have := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (F f)) p - B) w w
    rwa [Real.norm_eq_abs] at this
  have hn := norm_slice_sq a b c
  have hsplit : fderiv ℝ (fderiv ℝ (F f)) p w w =
      B w w + (fderiv ℝ (fderiv ℝ (F f)) p - B) w w := by
    simp
  rw [hsplit]
  have h3 : ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ * ‖w‖ * ‖w‖ ≤ m / 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul hdist.le hn (sq_nonneg _) (by positivity)
  have := abs_le.mp (hdiff.trans h3)
  nlinarith

end slice

end Sphere.Work.M542
