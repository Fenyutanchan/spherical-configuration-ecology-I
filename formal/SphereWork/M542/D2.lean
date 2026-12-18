import SphereWork.M542.Energy4

/-!
# M542：沿直线的二阶导数与严格凹性

对开集上二阶连续可微的 `G`，沿直线 `t ↦ p + t•w` 的一、二阶导数分别是
`DG(p + t•w) w` 与 `D²G(p + t•w) w w`，后者关于基点连续。
若沿直线的函数为偶函数且二阶导数在 `[0, r]` 上为负，则它在 `[0, r]` 上严格递减。
在编码点，`x = u + v` 与 `y = u - v` 两个方向的二阶导数都等于 `heightCoef f q`。
本文件取自本人在 PR #820（M538）中的 `D2.lean`，把沿直线的引理推广到一般赋范空间。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/D2.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section D2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem line_deriv (p w : V) (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add p

theorem line_hasDerivAt (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {t : ℝ}
    (ht : p + t • w ∈ U) :
    HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + t • w) w) t := by
  have hd : DifferentiableAt ℝ G (p + t • w) :=
    (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  exact hd.hasFDerivAt.comp_hasDerivAt t (line_deriv p w t)

theorem line_hasDerivAt2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {t : ℝ}
    (ht : p + t • w ∈ U) :
    HasDerivAt (fun t : ℝ => fderiv ℝ G (p + t • w) w)
      (fderiv ℝ (fderiv ℝ G) (p + t • w) w w) t := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (p + t • w) :=
    (h1.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t (line_deriv p w t)
  have h3 := h2.clm_apply (hasDerivAt_const t w)
  refine h3.congr_deriv ?_
  simp

theorem iter2_line (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} (hp : p ∈ U) :
    iteratedDeriv 2 (fun t : ℝ => G (p + t • w)) 0 = fderiv ℝ (fderiv ℝ G) p w w := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ U := by
    have hc : Continuous (fun t : ℝ => p + t • w) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hp)
  have hderiv : deriv (fun t : ℝ => G (p + t • w)) =ᶠ[𝓝 0]
      fun t : ℝ => fderiv ℝ G (p + t • w) w :=
    hev.mono fun t ht => (line_hasDerivAt hG hU ht).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  have := (line_hasDerivAt2 hG hU (p := p) (w := w) (t := 0) (by simpa using hp)).deriv
  simpa using this

theorem cont_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) (w : V) :
    ContinuousOn (fun p => fderiv ℝ (fderiv ℝ G) p w w) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ G)) U :=
    h1.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (h2.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- 偶函数且二阶导数为负：在 `[0, r]` 上严格递减。 -/
theorem strictAnti_of_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p0 w : V} {r : ℝ}
    (hr : 0 < r) (hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • w ∈ U)
    (hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ G) (p0 + t • w) w w < 0)
    (heven : ∀ t : ℝ, G (p0 + (-t) • w) = G (p0 + t • w)) :
    StrictAntiOn (fun t : ℝ => G (p0 + t • w)) (Set.Icc 0 r) := by
  have hseg' : ∀ t ∈ Set.Icc 0 r, p0 + t • w ∈ U := fun t ht =>
    hseg t ⟨by linarith [ht.1], ht.2⟩
  have h0 : p0 + (0 : ℝ) • w ∈ U := hseg' 0 ⟨le_rfl, hr.le⟩
  -- 一阶导数在零点为零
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
  -- 一阶导数严格递减
  have hD1 : StrictAntiOn (fun t : ℝ => fderiv ℝ G (p0 + t • w) w) (Set.Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
    · intro t ht
      exact (line_hasDerivAt2 hG hU (hseg' t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(line_hasDerivAt2 hG hU (hseg' t (Set.Ioo_subset_Icc_self ht))).deriv]
      exact hneg t (Set.Ioo_subset_Icc_self ht)
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
  · intro t ht
    exact (line_hasDerivAt hG hU (hseg' t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(line_hasDerivAt hG hU (hseg' t (Set.Ioo_subset_Icc_self ht))).deriv]
    have := hD1 ⟨le_rfl, hr.le⟩ (Set.Ioo_subset_Icc_self ht) ht.1
    simp only at this
    linarith

end D2

/-! ## 编码点的二阶导数 -/

def wx : P4 := (0, 1 / 2, 1 / 2, 0)
def wy : P4 := (0, 1 / 2, -(1 / 2), 0)
def wh : P4 := (0, 1, 0, 0)
def wv : P4 := (0, 0, 1, 0)

theorem base_line (w : P4) (t : ℝ) :
    base + t • w = (codeQ + t * w.1, t * w.2.1, t * w.2.2.1, t * w.2.2.2) := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp only [base, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add]

theorem base_D2 {f : ℝ → ℝ} {U : Set P4} (hU : IsOpen U) (hFU : ContDiffOn ℝ 2 (F f) U)
    (hb : base ∈ U) :
    fderiv ℝ (fderiv ℝ (F f)) base wx wx = heightCoef f codeQ ∧
      fderiv ℝ (fderiv ℝ (F f)) base wy wy = heightCoef f codeQ := by
  set B := fderiv ℝ (fderiv ℝ (F f)) base with hBdef
  have Lh := iter2_line hFU hU (w := wh) hb
  have Lv := iter2_line hFU hU (w := wv) hb
  have Lx := iter2_line hFU hU (w := wx) hb
  have Ly := iter2_line hFU hU (w := wy) hb
  -- 高度系数
  have hH : heightCoef f codeQ = iteratedDeriv 2 (fun t : ℝ => F f (base + t • wh)) 0 / 2 := by
    have hfun : (fun x => Energy (dot f) (inHalf codeQ (id x) ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x)))
        = fun t : ℝ => F f (base + t • wh) := by
      funext t; simp [F, wh, base]
    simp only [heightCoef, cfLine, hfun]
    norm_num
  -- 交换 `u, v`
  have hvh : (fun t : ℝ => F f (base + t • wv)) = fun t : ℝ => F f (base + t • wh) := by
    funext t
    simp only [F, base_line, wv, wh]
    simp only [mul_zero, add_zero, mul_one]
    exact energy_shape f (shape_swap codeQ t 0 0)
  -- 反射
  have hyx : (fun t : ℝ => F f (base + t • wy)) = fun t : ℝ => F f (base + t • wx) := by
    funext t
    simp only [F, base_line, wy, wx]
    simp only [mul_zero, add_zero, mul_neg]
    have := shape_refl codeQ (t * (1 / 2)) (t * (1 / 2)) 0
    rw [neg_zero] at this
    exact energy_shape f this
  rw [hvh, Lh] at Lv
  rw [hyx, Lx] at Ly
  have hsum : wx + wy = wh := by simp [wx, wy, wh]; norm_num
  have hdif : wx - wy = wv := by simp [wx, wy, wv]; norm_num
  have par : B (wx + wy) (wx + wy) + B (wx - wy) (wx - wy) = 2 * B wx wx + 2 * B wy wy := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    ring
  rw [hsum, hdif, ← Lv, ← Ly] at par
  have hx : B wx wx = heightCoef f codeQ := by
    rw [hH, Lh]; linarith
  exact ⟨hx, by rw [← Ly, hx]⟩

end Sphere.Work.M542
