import SphereWork.M542.Near

/-!
# M542：曲线点与两条近端等式

曲线点 `alongCurve M v` 的下层高度 `h = curveD M v`、`e = √M e⁻ᵛ`，
`cos θ = (M + he)/(R(h)R(e))` 使第一条近端边取 `M`；由二次式得
`sin θ = (M + hb)/(R(h)R(b))`，第二条近端边也取 `M`。
本文件取自本人在 PR #820（M538）中的 `CurvePts.lean`（删去单调性比较）。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Contacts.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 一般的比较 -/

section compare
variable {a b h e c s M : ℝ}

/-- 由四条跨环正号边的上界得内积上界。 -/
theorem maxLe_ring8 (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (h1 : Qp a b c ≤ M) (h2 : Qp a e s ≤ M) (h3 : Qp h b s ≤ M) (h4 : Qp h e c ≤ M) :
    MaxLe (ring8 a b h e c s) M := by
  intro i j hij
  rw [hG.ip]
  have hM := hG.M_pos hah
  have ua := hG.ua; have ub := hG.ub; have uh := hG.uh; have ue := hG.ue
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd hij (by decide)
  | (simp only [tab]; simp; linarith)

end compare

/-! ## 曲线点 -/

/-- 曲线点的四个参数。 -/
def cpt (M v : ℝ) : P4 := (M, curveU M v, v, curvePsi M v)

theorem along_eq (M v : ℝ) :
    alongCurve M v = ring8 (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v))
      (hC (cpt M v)) (hS (cpt M v)) :=
  inHalf_hgt (cpt M v)

theorem hAH (p : P4) (hM : 0 ≤ p.1) : hA p * hH p = p.1 := by
  unfold hA hH
  calc Real.sqrt p.1 * Real.exp p.2.1 * (Real.sqrt p.1 * Real.exp (-p.2.1))
      = Real.sqrt p.1 ^ 2 * (Real.exp p.2.1 * Real.exp (-p.2.1)) := by ring
    _ = p.1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt hM]

theorem hBE (p : P4) (hM : 0 ≤ p.1) : hB p * hE p = p.1 := by
  unfold hB hE
  calc Real.sqrt p.1 * Real.exp p.2.2.1 * (Real.sqrt p.1 * Real.exp (-p.2.2.1))
      = Real.sqrt p.1 ^ 2 * (Real.exp p.2.2.1 * Real.exp (-p.2.2.1)) := by ring
    _ = p.1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt hM]

theorem hAB (p : P4) (hM : 0 ≤ p.1) : hA p * hB p = p.1 * Real.exp (p.2.1 + p.2.2.1) := by
  unfold hA hB
  rw [Real.exp_add]
  calc Real.sqrt p.1 * Real.exp p.2.1 * (Real.sqrt p.1 * Real.exp p.2.2.1)
      = Real.sqrt p.1 ^ 2 * (Real.exp p.2.1 * Real.exp p.2.2.1) := by ring
    _ = p.1 * (Real.exp p.2.1 * Real.exp p.2.2.1) := by rw [Real.sq_sqrt hM]

theorem hB_le_hA {p : P4} (h : p.2.2.1 ≤ p.2.1) : hB p ≤ hA p := by
  unfold hA hB
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Real.sqrt_nonneg _)

theorem hB_lt_hA {p : P4} (hM : 0 < p.1) (h : p.2.2.1 < p.2.1) : hB p < hA p := by
  unfold hA hB
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) (Real.sqrt_pos.mpr hM)

/-- 曲线角的参数。 -/
def zz (M v : ℝ) : ℝ := (M + cd M v * ce M v) / (R (cd M v) * R (ce M v))

theorem cpsi_q0 : curvePsi codeQ 0 = 0 := by
  rw [curvePsi_eq, cpsi, cd_q0, ce_zero]
  have hR : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by rw [← sq, Rq_sq]
  have h1 : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := by rw [← sq, sq_sqrt_q]
  rw [hR, h1]
  have hz : (codeQ + codeQ) / (1 - codeQ) = Real.cos (Real.pi / 4) := by
    rw [cos_pi4, div_eq_iff (by linarith [q_bounds.2])]
    linear_combination (-1 : ℝ) * q_half
  rw [hz, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

theorem cpt_q0 : cpt codeQ 0 = base := by
  simp [cpt, base, curveU_q0, cpsi_q0]

theorem contAt_curveU : ContinuousAt (fun p : ℝ × ℝ => curveU p.1 p.2) (codeQ, 0) := by
  have hcd : cd codeQ 0 ≠ 0 := by rw [cd_q0]; exact sqrt_q_pos.ne'
  have h1 : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt p.1 / cd p.1 p.2) (codeQ, 0) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousAt.div contAt_cd hcd
  have h2 : Real.sqrt codeQ / cd codeQ 0 ≠ 0 := by
    rw [cd_q0, div_self sqrt_q_pos.ne']; norm_num
  simp only [curveU_eq]
  exact h1.log h2

theorem contAt_curvePsi : ContinuousAt (fun p : ℝ × ℝ => curvePsi p.1 p.2) (codeQ, 0) := by
  have hR : R (cd codeQ 0) * R (ce codeQ 0) ≠ 0 := by
    rw [cd_q0, ce_zero, ← sq, Rq_sq]; linarith [q_bounds.2]
  have h1 : ContinuousAt (fun p : ℝ × ℝ => (p.1 + cd p.1 p.2 * ce p.1 p.2) /
      (R (cd p.1 p.2) * R (ce p.1 p.2))) (codeQ, 0) :=
    (continuous_fst.continuousAt.add (contAt_cd.mul cont_ce.continuousAt)).div
      ((cont_R.continuousAt.comp contAt_cd).mul (cont_R.continuousAt.comp cont_ce.continuousAt))
      hR
  simp only [curvePsi_eq, cpsi]
  exact (Real.continuous_arccos.continuousAt.comp h1).sub continuousAt_const

theorem cpt_tendsto : Tendsto (fun p : ℝ × ℝ => cpt p.1 p.2) (𝓝 (codeQ, 0)) (𝓝 base) := by
  have h : ContinuousAt (fun p : ℝ × ℝ => cpt p.1 p.2) (codeQ, 0) := by
    unfold cpt
    exact continuous_fst.continuousAt.prodMk (contAt_curveU.prodMk
      (continuous_snd.continuousAt.prodMk contAt_curvePsi))
  have := h.tendsto
  rwa [cpt_q0] at this

/-- 曲线点附近的数值界。 -/
theorem curve_good : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0),
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)) :=
  cpt_tendsto.eventually good_near

/-- 曲线点附近 `curveD` 的定义域条件。 -/
theorem curve_dom : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), 0 < p.1 ∧ 0 < cr p.1 p.2 ∧ 0 < cd p.1 p.2 := by
  obtain ⟨η, hη, hb⟩ := du_box (show (0 : ℝ) < 1 by norm_num)
  rw [Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun p hp => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hp
  obtain ⟨h1, h2, h3, -⟩ := hb p.1 p.2 (lt_of_le_of_lt (le_max_left _ _) hp)
    (lt_of_le_of_lt (le_max_right _ _) hp)
  exact ⟨h1, h2, h3⟩

/-- 曲线点的下层高度。 -/
theorem hH_cpt {M v : ℝ} (hM : 0 < M) (hd : 0 < cd M v) : hH (cpt M v) = cd M v := by
  simp only [hH, cpt]
  rw [curveU_eq, Real.exp_neg, Real.exp_log (div_pos (Real.sqrt_pos.mpr hM) hd)]
  field_simp

theorem hB_cpt (M v : ℝ) : hB (cpt M v) = cb M v := rfl
theorem hE_cpt (M v : ℝ) : hE (cpt M v) = ce M v := rfl

theorem hC_cpt (M v : ℝ) : hC (cpt M v) = Real.cos (Real.arccos (zz M v)) := by
  simp only [hC, cpt, curvePsi_eq, cpsi, zz]; ring_nf

theorem hS_cpt (M v : ℝ) : hS (cpt M v) = Real.sin (Real.arccos (zz M v)) := by
  simp only [hS, cpt, curvePsi_eq, cpsi, zz]; ring_nf

/-- 曲线上的二次式。 -/
theorem cd_quad {M v : ℝ} (hr : 0 ≤ cr M v) :
    cd M v ^ 2 + 2 * ck M v * cd M v + cb M v ^ 2 + ce M v ^ 2 - 1 = 0 := by
  have h := Real.sq_sqrt hr
  unfold cd
  rw [cr] at h ⊢
  nlinarith [h]

/-- 两条近端边都取 `M`。 -/
theorem curve_contacts {M v : ℝ}
    (hG : Good (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v))
      (hC (cpt M v)) (hS (cpt M v)))
    (hM : 0 < M) (hr : 0 < cr M v) (hd : 0 < cd M v) :
    Qp (hH (cpt M v)) (hE (cpt M v)) (hC (cpt M v)) = M ∧
      Qp (hH (cpt M v)) (hB (cpt M v)) (hS (cpt M v)) = M := by
  have eH := hH_cpt hM hd
  have hRh := hG.Rh; have hRe := hG.Re; have hRb := hG.Rb
  rw [eH] at hRh
  rw [hE_cpt] at hRe
  rw [hB_cpt] at hRb
  have sh := hG.sh; have se := hG.se; have sb := hG.sb
  rw [eH] at sh
  rw [hE_cpt] at se
  rw [hB_cpt] at sb
  have uh := hG.uh; have ue := hG.ue; have ub := hG.ub
  rw [eH] at uh
  rw [hE_cpt] at ue
  rw [hB_cpt] at ub
  set h := cd M v with hhdef
  set b := cb M v with hbdef
  set e := ce M v with hedef
  set k := ck M v with hkdef
  have pb := hG.pb; have pe := hG.pe; have ph := hG.ph
  rw [hB_cpt] at pb; rw [hE_cpt] at pe; rw [eH] at ph
  have hbe : b * e = M := cb_ce hM.le v
  have hk : k * (1 + M) = M * (b + e) := by
    have : (1 + M) ≠ 0 := by positivity
    rw [hkdef, ck, ← hbdef, ← hedef]; field_simp
  have hq : h ^ 2 + 2 * k * h + b ^ 2 + e ^ 2 - 1 = 0 := cd_quad hr.le
  have rh2 := R_sq sh; have re2 := R_sq se; have rb2 := R_sq sb
  -- 恒等式
  have hid : (M + h * e) ^ 2 * (1 - b ^ 2) + (M + h * b) ^ 2 * (1 - e ^ 2) =
      (1 - h ^ 2) * (1 - b ^ 2) * (1 - e ^ 2) := by
    linear_combination (1 - M ^ 2) * hq +
      (-(h ^ 2 + 1) * (b * e + M) - 2 * M * b * h - 2 * M * e * h) * hbe +
      (-2 * h * (1 - M)) * hk
  set z := zz M v with hzdef
  have hz : z = (M + h * e) / (R h * R e) := rfl
  set w := (M + h * b) / (R h * R b) with hwdef
  have hw0 : 0 ≤ w := by positivity
  have hzw : z ^ 2 + w ^ 2 = 1 := by
    rw [hz, hwdef, div_pow, div_pow, mul_pow, mul_pow, rh2, re2, rb2]
    have h1 : 0 < 1 - h ^ 2 := by linarith
    have h2 : 0 < 1 - e ^ 2 := by linarith
    have h3 : 0 < 1 - b ^ 2 := by linarith
    field_simp
    linear_combination hid
  have hz1 : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg w]
  have hcz : Real.cos (Real.arccos z) = z := Real.cos_arccos hz1.1 hz1.2
  have hsz : Real.sin (Real.arccos z) = w := by
    rw [Real.sin_arccos]
    have : 1 - z ^ 2 = w ^ 2 := by linarith
    rw [this, Real.sqrt_sq hw0]
  constructor
  · rw [eH, hE_cpt, hC_cpt, ← hzdef, hcz, Qp, hz]
    field_simp
    ring
  · rw [eH, hB_cpt, hS_cpt, ← hzdef, hsz, Qp, hwdef]
    field_simp
    ring

end Sphere.Work.M542
