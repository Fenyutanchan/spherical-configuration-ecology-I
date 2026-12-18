import SphereWork.M542.CaseRight

/-!
# M542：截面中心（正方反棱柱）

截面中心 `p = (M, 0, 0, 0)` 处只有步距二边活跃，近端乘子全取零。由对称，截面能量在中心的三个方向导数
为零，故三个驻点式都成立。沿截面直线 `p + t w`，乘子矩阵下的加权能量与截面能量只差常数，
故截面速度上的二次型等于截面能量沿直线的二阶导数，即截面二阶型；后者在 `α(s) > 0`、`γ(s) > 0`
时于中心附近正定（取自本人已合并的 M539）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section line
variable {f f1 f2 : ℝ → ℝ} {ρ A0 A1 B0 B1 : ℝ} {p w : P4}
  (hgood : ∀ p' : P4, dist p' base < ρ → Good (hA p') (hB p') (hH p') (hE p') (hC p') (hS p'))
  (hp : dist p base < ρ) (hw : w.1 = 0) (hM : 0 ≤ p.1)
include hgood hp hw hM

omit hgood hw hM in
theorem line_near : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p + t • w) base < ρ := by
  have hc : Continuous (fun t : ℝ => p + t • w) := by fun_prop
  have := hc.continuousAt (x := 0)
  have hb : (fun t : ℝ => p + t • w) 0 ∈ Metric.ball base ρ := by simpa using hp
  exact this.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hb)

/-- 沿截面直线，二次型等于截面能量的二阶导数。 -/
theorem qform_line (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hpar : ∀ i, force (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2)
      (cc f (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (wmat A0 A1 B0 B1 0 0 0)) i =
      ⟪force (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2)
        (cc f (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (wmat A0 A1 B0 B1 0 0 0)) i,
        inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 i⟫ • inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 i) :
    qform f (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (wmat A0 A1 B0 B1 0 0 0) (vel p w) =
      iteratedDeriv 2 (fun t : ℝ => F f (p + t • w)) 0 := by
  set Γ : ℝ → Points 8 := fun t => inHalf p.1 (p.2.1 + t * w.2.1) (p.2.2.1 + t * w.2.2.1)
    (p.2.2.2 + t * w.2.2.2) with hΓ
  have hΓp : ∀ t, Γ t = inHalf (p + t • w).1 (p + t • w).2.1 (p + t • w).2.2.1
      (p + t • w).2.2.2 := by
    intro t; rw [P4_line p w t hw]
  have hu : ContDiffAt ℝ 2 (fun t : ℝ => p.2.1 + t * w.2.1) 0 := by fun_prop
  have hv : ContDiffAt ℝ 2 (fun t : ℝ => p.2.2.1 + t * w.2.2.1) 0 := by fun_prop
  have hψ : ContDiffAt ℝ 2 (fun t : ℝ => p.2.2.2 + t * w.2.2.2) 0 := by fun_prop
  have hp0 : ((p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2) : P4) = p := by
    simp
  have hG0 : Good (hA (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2))
      (hB (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2))
      (hH (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2))
      (hE (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2))
      (hC (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2))
      (hS (p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2)) := by
    rw [hp0]; exact hgood p hp
  have hΓc : ContDiffAt ℝ 2 Γ 0 := inHalf_contDiffAt hu hv hψ hG0
  have hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖Γ t i‖ = 1 := by
    filter_upwards [line_near hp] with t ht
    intro i
    rw [hΓp, inHalf_hgt]
    exact (hgood _ ht).norm i
  have hlam : ∀ᶠ t in 𝓝 (0 : ℝ), lam (wmat A0 A1 B0 B1 0 0 0) f (Γ t) =
      F f (p + t • w) + 2 * p.1 * (A0 + A1 + B0 + B1) := by
    filter_upwards [line_near hp] with t ht
    have hG := hgood _ ht
    have hM' : 0 ≤ (p + t • w).1 := by
      rw [P4_line p w t hw]; exact hM
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := inHalf_pairs hG hM'
    rw [hΓp, lam_wmat, e1, e2, e3, e4, e5, e6, e7, e8]
    have h1 : (p + t • w).1 = p.1 := by rw [P4_line p w t hw]
    unfold F
    rw [h1]
    ring
  have hΓ0 : Γ 0 = inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [hΓ, zero_mul, add_zero]
  have h := qform_along hf hf1 (wmat_symm A0 A1 B0 B1 0 0 0) hΓc hunit (by rw [hΓ0]; exact hpar)
    hlam
  rw [hΓ0] at h
  have hd : HasDerivAt Γ (vel p w) 0 := by
    have hu' : HasDerivAt (fun t : ℝ => p.2.1 + t * w.2.1) w.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add p.2.1
    have hv' : HasDerivAt (fun t : ℝ => p.2.2.1 + t * w.2.2.1) w.2.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2.1).const_add p.2.2.1
    have hψ' : HasDerivAt (fun t : ℝ => p.2.2.2 + t * w.2.2.2) w.2.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2.2).const_add p.2.2.2
    have := inHalf_hasDerivAt hu' hv' hψ' hG0
    rw [hp0] at this
    have hw' : ((0 : ℝ), w.2.1, w.2.2.1, w.2.2.2) = w := by
      obtain ⟨w1, w2, w3, w4⟩ := w; simp only at hw; subst hw; rfl
    rw [hw'] at this
    exact this
  rw [hd.deriv] at h
  exact h.symm

end line

/-- 编码点的二阶量（取自本人已合并的 M539 `CasePos.lean`）。 -/
theorem base_D2vals {s ε : ℝ} (hsm : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base ε))
    (hε : 0 < ε) :
    fderiv ℝ (fderiv ℝ (F (softExp s))) base wh wh = 2 * heightCoef (softExp s) codeQ ∧
      fderiv ℝ (fderiv ℝ (F (softExp s))) base wψ wψ = eightGamma s := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have Lh := iter2_line hsm hU (w := wh) hb
  have Lψ := iter2_line hsm hU (w := wψ) hb
  constructor
  · have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ (id x) ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x)))
        = fun t : ℝ => F (softExp s) (base + t • wh) := by
      funext t; simp [F, wh, base]
    simp only [heightCoef, cfLine, hfun]
    rw [Lh]
    norm_num
    ring
  · have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x) (id x)))
        = fun t : ℝ => F (softExp s) (base + t • wψ) := by
      funext t; simp [F, wψ, base]
    simp only [eightGamma, cfLine, hfun]
    rw [Lψ]
    ring

/-- 截面中心的高度与扭角。 -/
theorem center_vals (M : ℝ) :
    hA ((M, 0, 0, 0) : P4) = Real.sqrt M ∧ hB ((M, 0, 0, 0) : P4) = Real.sqrt M ∧
      hH ((M, 0, 0, 0) : P4) = Real.sqrt M ∧ hE ((M, 0, 0, 0) : P4) = Real.sqrt M ∧
      hC ((M, 0, 0, 0) : P4) = Real.sqrt 2 / 2 ∧ hS ((M, 0, 0, 0) : P4) = Real.sqrt 2 / 2 := by
  simp [hA, hB, hH, hE, hC, hS, Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem phi_zero (Z : Points 8) (a b h e : ℝ) : phi Z (dzv a b h e 0 0) (dφv 0) = 0 := by
  funext k
  fin_cases k <;> simp [phi, dzv, dφv]

/-- 截面中心处的正接触（固定放宽量）。 -/
theorem anti_at {s M ε ρ ρO η : ℝ} (hs : 0 < s) (hqM : codeQ < M) (hM1 : M < 1)
    (hρε : ρ ≤ ε)
    (hgood : ∀ p' : P4, dist p' base < ε → Good (hA p') (hB p') (hH p') (hE p') (hC p') (hS p'))
    (hsm : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base ε))
    (hpd : ∀ p, dist p base < ρ → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      0 < fderiv ℝ (fderiv ℝ (F (softExp s))) p ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c))
    (hp : dist ((M, 0, 0, 0) : P4) base < ρ) (hodd : OddOK s 1 ρO η) (hη : 0 < η)
    (hZO : dist (inHalf M 0 0 0) optEight < ρO)
    (hAη : |wA0 (pot s 1 0) (inHalf M 0 0 0) M 0 - (eightBeta s + 0 * eightBeta 1)| < η ∧
      |wA1 (pot s 1 0) (inHalf M 0 0 0) M 0 - (eightBeta s + 0 * eightBeta 1)| < η ∧
      |wB0 (pot s 1 0) (inHalf M 0 0 0) M 0 - (eightBeta s + 0 * eightBeta 1)| < η ∧
      |wB1 (pot s 1 0) (inHalf M 0 0 0) M 0 - (eightBeta s + 0 * eightBeta 1)| < η)
    (hApos : 0 < wA0 (pot s 1 0) (inHalf M 0 0 0) M 0 ∧
      0 < wA1 (pot s 1 0) (inHalf M 0 0 0) M 0 ∧
      0 < wB0 (pot s 1 0) (inHalf M 0 0 0) M 0 ∧ 0 < wB1 (pot s 1 0) (inHalf M 0 0 0) M 0) :
    positiveContact (inHalf M 0 0 0) M (pot s 1 0) := by
  set p : P4 := (M, 0, 0, 0) with hpdef
  have hpε : dist p base < ε := lt_of_lt_of_le hp hρε
  have hG := hgood p hpε
  have hpin : p ∈ Metric.ball base ε := hpε
  have hsm' : ContDiffOn ℝ 2 (F (pot s 1 0)) (Metric.ball base ε) := by rw [pot_zero]; exact hsm
  have hd : DifferentiableAt ℝ (F (pot s 1 0)) p :=
    (hsm'.contDiffAt (Metric.isOpen_ball.mem_nhds hpin)).differentiableAt (by norm_num)
  have hM0 : 0 < M := lt_trans q_pos hqM
  have hZ : inHalf M 0 0 0 = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := inHalf_hgt p
  rw [hZ] at hZO hAη hApos ⊢
  have hah : hA p * hH p = M := hAH p hM0.le
  have hbe : hB p * hE p = M := hBE p hM0.le
  -- 近端边都不活跃
  obtain ⟨va, vb, vh, ve, vc, vs⟩ := center_vals M
  have hQ := anti_Qp_lt hqM hM1
  have h0 : Qp (hA p) (hB p) (hC p) < M := by rw [va, vb, vc]; exact hQ
  have h12 : Qp (hH p) (hB p) (hS p) < M := by rw [vh, vb, vs]; exact hQ
  have h23 : Qp (hH p) (hE p) (hC p) < M := by rw [vh, ve, vc]; exact hQ
  have h34 : Qp (hA p) (hE p) (hS p) < M := by rw [va, ve, vs]; exact hQ
  -- 三个驻点式：截面能量在中心的方向导数为零
  have ha1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hb1 : hB p ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : hH p ^ 2 < 1 := by linarith [hG.uh]
  have he1 : hE p ^ 2 < 1 := by linarith [hG.ue]
  have hf : ∀ t, HasDerivAt (pot s 1 0) (pot1 s 1 0 t) t :=
    fun t => pot_hasDerivAt (w := 0) hs.ne' one_ne_zero t
  have hslice : ∀ wu wv wψ : ℝ, lagr1 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
      (wfull (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0 0 0)
      (phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
        (dzv (hA p) (hB p) (hH p) (hE p) wu wv) (dφv wψ)) = 0 := by
    intro wu wv wψ
    have e1 : lagr1 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
        (wfull (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0 0 0)
        (phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
          (dzv (hA p) (hB p) (hH p) (hE p) wu wv) (dφv wψ)) =
        firstVar (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
          (phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
            (dzv (hA p) (hB p) (hH p) (hE p) wu wv) (dφv wψ)) +
          2 * (0 * d12 (hB p) (hH p) (hC p) (hS p) wu wv wψ +
            0 * d23 (hH p) (hE p) (hC p) (hS p) wu wv wψ +
            0 * d34 (hA p) (hE p) (hC p) (hS p) wu wv wψ) :=
      lagr1_slice ha1 hb1 hh1 he1
    have e2 := fderiv_F_eq hf (w := ((0 : ℝ), wu, wv, wψ)) rfl hG hd
    rw [inHalf_hgt, vel_ring, DF_slice_zero hd _ rfl] at e2
    have e3 : firstVar (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
        (phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
          (dzv (hA p) (hB p) (hH p) (hE p) wu wv) (dφv wψ)) = 0 := e2.symm
    rw [e1, e3]
    ring
  have hx := hslice (1 / 2) (1 / 2) 0
  have hy := hslice (1 / 2) (-(1 / 2)) 0
  have hψ := hslice 0 0 1
  have hpar := stat_ring hG hah hbe hx hy hψ
  refine contact_of hG hah hbe h0 (Or.inr ⟨h12, rfl⟩) (Or.inr ⟨h23, rfl⟩) (Or.inr ⟨h34, rfl⟩)
    hx hy hψ hApos ?_ ?_
  · -- 偶部：截面二阶型正定
    intro wu wv wψ _ _ _
    by_cases hz : wu = 0 ∧ wv = 0 ∧ wψ = 0
    · left
      obtain ⟨rfl, rfl, rfl⟩ := hz
      exact phi_zero _ _ _ _ _
    · right
      have hne : wu ≠ 0 ∨ wv ≠ 0 ∨ wψ ≠ 0 := by
        by_contra hc
        simp only [not_or, ne_eq, not_not] at hc
        exact hz hc
      have hq := qform_line (f := pot s 1 0) (p := p) (w := ((0 : ℝ), wu, wv, wψ))
        (A0 := wA0 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0)
        (A1 := wA1 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0)
        (B0 := wB0 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0)
        (B1 := wB1 (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0)
        hgood hpε rfl hM0.le hf (pot1_hasDerivAt 0) (by rw [inHalf_hgt]; exact hpar)
      rw [inHalf_hgt, vel_ring] at hq
      have hq' : qform (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
          (wfull (pot s 1 0) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M 0 0 0)
          (phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
            (dzv (hA p) (hB p) (hH p) (hE p) wu wv) (dφv wψ)) =
          iteratedDeriv 2 (fun t : ℝ => F (pot s 1 0) (p + t • ((0 : ℝ), wu, wv, wψ))) 0 := hq
      rw [hq', pot_zero, iter2_line hsm Metric.isOpen_ball hpin]
      exact hpd p hp wu wv wψ hne
  · -- 奇部：强制性
    intro u hu hu4 hu0 hedge
    have hm : |(0 : ℝ)| < η := by rw [abs_zero]; exact hη
    exact hodd _ 0 _ _ _ _ 0 0 0 hZO hG.norm (ring8_sym _ _ _ _ _ _) le_rfl hAη.1 hAη.2.1
      hAη.2.2.1 hAη.2.2.2 hm hm hm u hu hu4 hu0 hedge

/-- 反棱柱（`s > T₂`）在小放宽量时有正接触。 -/
theorem anti_contact (hM535 : M535) (hM536 : M536) {s : ℝ} (hs : 0 < s) (h2 : eightT2 < s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), positiveContact (antiprism (codeQ + δ)) (codeQ + δ) (softExp s) := by
  obtain ⟨ε, hε, hgood, hF⟩ := F_ball (softExp_smooth4 s)
  have hsm : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base ε) := hF.of_le (by norm_num)
  obtain ⟨hvh, hvψ⟩ := base_D2vals hsm hε
  have hα : 0 < eightAlpha s := by
    rcases lt_trichotomy (eightAlpha s) 0 with h | h | h
    · exact absurd (((hM536.2.2.2.2.2.2 s hs).2.2.1).mp h) (not_lt.mpr h2.le)
    · exact absurd (((hM536.2.2.2.2.2.2 s hs).2.2.2).mp h) h2.ne'
    · exact h
  have hq := q_pos
  have hh : 0 < fderiv ℝ (fderiv ℝ (F (softExp s))) base wh wh := by
    rw [hvh, heightCoef_eq]; positivity
  have hψ : 0 < fderiv ℝ (fderiv ℝ (F (softExp s))) base wψ wψ := by
    rw [hvψ]; exact (hM535 s hs).2.1
  obtain ⟨ρ, hρ, hρε, hpd⟩ := slice_posdef hsm hε hh hψ
  obtain ⟨ρO, η, hρO, hη, hodd⟩ := odd_pos hM535 hs one_pos
  have hpt : Tendsto (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) (𝓝[>] (0 : ℝ)) (𝓝 base) := by
    have hc : Continuous (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hZ : Tendsto (fun δ : ℝ => inHalf (codeQ + δ) 0 0 0) (𝓝[>] (0 : ℝ)) (𝓝 optEight) := by
    have := (inHalf_continuous.tendsto base).comp hpt
    have e : inHalf base.1 base.2.1 base.2.2.1 base.2.2.2 = optEight := inHalf_base
    rw [e] at this
    exact this
  have hWA := wA_ev hM535 hs one_pos (le_refl (0 : ℝ)) (w := fun _ => (0 : ℝ))
    tendsto_const_nhds hZ (m := fun _ => 0) tendsto_const_nhds hη
  have hWB := wB_ev hM535 hs one_pos (le_refl (0 : ℝ)) (w := fun _ => (0 : ℝ))
    tendsto_const_nhds hZ (m := fun _ => 0) tendsto_const_nhds hη
  filter_upwards [hpt.eventually (Metric.ball_mem_nhds base hρ),
    hZ.eventually (Metric.ball_mem_nhds optEight hρO), hWA, hWB, M_lt_one,
    self_mem_nhdsWithin] with δ hpd' hzd hwa hwb hM1 hδ
  have hδ0 : 0 < δ := hδ
  have hc := anti_at hs (by linarith) hM1 hρε hgood hsm hpd hpd' hodd hη hzd
    ⟨hwa.1.1, hwa.2.1, hwb.1.1, hwb.2.1⟩ ⟨hwa.1.2, hwa.2.2, hwb.1.2, hwb.2.2⟩
  rw [pot_zero] at hc
  exact positiveContact_of_shape (shape_antiprism _).symm hc

end Sphere.Work.M542
