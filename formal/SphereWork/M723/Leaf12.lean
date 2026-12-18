import SphereWork.M723.Lows
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# M723：第 1、2 类叶

第 1 类：盒内全部点违反角域（`ℓ+m > 2.078` 时由第四组两条边违反前三条边界）。
第 2 类：某组下界超过 `0.53`，或两条、三条不同边的下界之和超过 `0.97`、`1.395`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped RealInnerProductSpace

lemma B2_nat : B2 = 2 * B := by unfold B2 B; norm_num

lemma c_real (s : St) (j : Fin 7) : ((s.get j).c : ℝ) = (ctrOf s).a j * 2 ^ 64 + B := by
  simp only [ctrOf]; exact toR_def _

lemma r_real (s : St) (j : Fin 7) : (rad j (s.get j).k : ℝ) = (ctrOf s).r j * 2 ^ 64 := by
  simp only [ctrOf]; field_simp

lemma box_lo {c : Ctr} {ω : Fin 7 → ℝ} (hb : InBox c ω) (j : Fin 7) : c.a j - c.r j ≤ ω j := by
  have := (abs_le.mp (hb j)).1; linarith

lemma box_hi {c : Ctr} {ω : Fin 7 → ℝ} (hb : InBox c ω) (j : Fin 7) : ω j ≤ c.a j + c.r j := by
  have := (abs_le.mp (hb j)).2; linarith

lemma pi_lt_d : π < 3217 / 1024 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith

/-- `t ∈ (2.078, π]` 时 `cos t < -0.485`。 -/
lemma cos_lt_2078 {t : ℝ} (h1 : 2078 / 1000 < t) (h2 : t ≤ π) : cos t < -0.485 := by
  have hp := Real.pi_lt_d4
  have e : cos t = -cos (π - t) := by rw [cos_pi_sub]; ring
  have h3 : cos (1.0636 : ℝ) ≤ cos (π - t) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have h4 : C_poly 4 (1.0636 : ℝ) ≤ cos (1.0636 : ℝ) := (taylor_trig_bounds 1).2.2.1 _ (by norm_num)
  have h5 : (0.485 : ℝ) < C_poly 4 (1.0636 : ℝ) := by
    simp only [C_poly, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]
  linarith

/-- 第四组在 `ℓ + m > 2.078` 时超过 `0.485`。 -/
lemma tg4_ge {ω : Fin 7 → ℝ} (h : Hyp ω) (hlm : 2078 / 1000 < ω 0 + ω 1) : 0.485 < (angOf ω).tg 4 := by
  obtain ⟨h0, h01, h1, -⟩ := h
  have hθ := θd_pos
  have c0 : 0 ≤ cos (ω 0) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have c1 : 0 ≤ cos (ω 1) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hz := cos_le_one (angOf ω).z
  have e : (angOf ω).tg 4 = -(cos (ω 0) * cos (ω 1) * cos (angOf ω).z) + sin (ω 0) * sin (ω 1) := by
    simp [Ang.tg, angOf]
  have hc := cos_lt_2078 hlm (by linarith)
  rw [cos_add] at hc
  have : cos (ω 0) * cos (ω 1) * cos (angOf ω).z ≤ cos (ω 0) * cos (ω 1) :=
    mul_le_of_le_one_right (mul_nonneg c0 c1) hz
  rw [e]; linarith

/-- 第 1 类叶的可靠性。 -/
theorem ex1_sound {s : St} (h : ex1 s = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    False := by
  simp only [ex1, Bool.or_eq_true, Nat.blt_eq] at h
  have hB2 := B2_nat; have hU := U64_nat
  have cl : (s.l.c : ℝ) = (ctrOf s).a 0 * 2 ^ 64 + B := c_real s 0
  have cm : (s.m.c : ℝ) = (ctrOf s).a 1 * 2 ^ 64 + B := c_real s 1
  have cp : (s.p.c : ℝ) = (ctrOf s).a 2 * 2 ^ 64 + B := c_real s 2
  have cq : (s.q.c : ℝ) = (ctrOf s).a 3 * 2 ^ 64 + B := c_real s 3
  have cx : (s.x.c : ℝ) = (ctrOf s).a 4 * 2 ^ 64 + B := c_real s 4
  have rl : (rad 0 s.l.k : ℝ) = (ctrOf s).r 0 * 2 ^ 64 := r_real s 0
  have rm : (rad 1 s.m.k : ℝ) = (ctrOf s).r 1 * 2 ^ 64 := r_real s 1
  have rp : (rad 2 s.p.k : ℝ) = (ctrOf s).r 2 * 2 ^ 64 := r_real s 2
  have rq : (rad 3 s.q.k : ℝ) = (ctrOf s).r 3 * 2 ^ 64 := r_real s 3
  have rx : (rad 4 s.x.k : ℝ) = (ctrOf s).r 4 * 2 ^ 64 := r_real s 4
  have rd : (rad 5 s.d.k : ℝ) = (ctrOf s).r 5 * 2 ^ 64 := r_real s 5
  have l0 := box_lo hb 0; have l1 := box_lo hb 1; have l2 := box_lo hb 2; have l3 := box_lo hb 3
  have l4 := box_lo hb 4; have u1 := box_hi hb 1; have u2 := box_hi hb 2
  obtain ⟨h0, h01, h1, h2, h2', h3, h3', hsum, hx0, hxp, hf, hcfg, hT⟩ := hh
  have hp := pi_lt_d
  rcases h with ((hA | hB) | hC) | hD
  · have hR : ((1000 * (rad 0 s.l.k + rad 1 s.m.k + B2) + 2078 * U64 : ℕ) : ℝ) <
        ((1000 * (s.l.c + s.m.c) : ℕ) : ℝ) := by exact_mod_cast hA
    push_cast at hR
    rw [hB2, hU, cl, cm, rl, rm] at hR; push_cast at hR
    have hlm : 2078 / 1000 < ω 0 + ω 1 := by linarith
    have hh' : Hyp ω := ⟨h0, h01, h1, h2, h2', h3, h3', hsum, hx0, hxp, hf, hcfg, hT⟩
    have t4 := tg4_ge hh' hlm
    have e1 := ip_at hh' 0 2 (by decide)
    have e2 := ip_at hh' 1 3 (by decide)
    have g1 : grp 0 2 = 4 := by decide
    have g2 : grp 1 3 = 4 := by decide
    have := two_edges hT (e := 1) (f := 8) (by norm_num) (by norm_num) (by norm_num)
    have p1 : epair 1 = (0, 2) := rfl
    have p8 : epair 8 = (1, 3) := rfl
    rw [p1, p8] at this
    rw [e1, e2, g1, g2] at this
    linarith
  · have hR : ((s.m.c + rad 0 s.l.k + rad 1 s.m.k : ℕ) : ℝ) < (s.l.c : ℝ) := by exact_mod_cast hB
    push_cast at hR
    rw [cl, cm, rl, rm] at hR
    linarith
  · have hR : ((1024 * (rad 5 s.d.k + rad 2 s.p.k + rad 3 s.q.k + B2) + 2181 * U64 : ℕ) : ℝ) <
        ((1024 * (mag s.d.c + s.p.c + s.q.c) : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at hR
    have hmd : (mag s.d.c : ℝ) = |(ctrOf s).a 5| * 2 ^ 64 := mag_real _
    rw [hB2, hU, cp, cq, rd, rp, rq, hmd] at hR; push_cast at hR
    have hd5 : |(ctrOf s).a 5| - (ctrOf s).r 5 ≤ |ω 5| := by
      have := hb 5
      have := abs_sub_abs_le_abs_sub ((ctrOf s).a 5) (ω 5)
      rw [abs_sub_comm] at this; linarith
    have : ω 2 + ω 3 + |ω 5| > 2181 / 1024 := by linarith
    have : π - θd ≥ ω 2 + ω 3 + |ω 5| := hsum
    simp only [θd] at this
    linarith
  · have hR : ((s.p.c + rad 4 s.x.k + rad 2 s.p.k : ℕ) : ℝ) < (s.x.c : ℝ) := by exact_mod_cast hD
    push_cast at hR
    rw [cp, cx, rx, rp] at hR
    linarith

/-! ## 第 2 类 -/

/-- 第 `e` 条边的下界。 -/
theorem edge_ge (hM : M432) {s : St} (hv : Valid s) (hρ : rhoOK s = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) {e : ℕ} (he : e < 28) (hpos : B ≤ lowE s e) :
    toR (lowE s e) ≤ ⟪(angOf ω).pts (epair e).1, (angOf ω).pts (epair e).2⟫ := by
  obtain ⟨hlt, hg⟩ := epair_spec e he
  have hgl : EG.getD e 0 < 18 := by rw [hg]; exact (grp _ _).isLt
  have hl : lowE s e = (lows s).getD (EG.getD e 0) 0 := rfl
  rw [hl] at hpos ⊢
  refine (low_le hM hv hρ hb _ hgl hpos).trans_eq ?_
  rw [ip_at hh _ _ hlt]
  congr 1
  exact Fin.ext hg

lemma toR_two (x y : ℕ) : toR x + toR y = ((x + y : ℕ) : ℝ) / 2 ^ 64 - 2 * (B : ℝ) / 2 ^ 64 := by
  unfold toR; push_cast; ring

lemma toR_three (x y z : ℕ) :
    toR x + toR y + toR z = ((x + y + z : ℕ) : ℝ) / 2 ^ 64 - 3 * (B : ℝ) / 2 ^ 64 := by
  unfold toR; push_cast; ring

lemma lows_default (s : St) {g : ℕ} (hg : 18 ≤ g) : (lows s).getD g 0 = 0 := by
  apply List.getD_eq_default
  simp only [lows, G.eaffL, List.length_map, List.length_cons, List.length_nil]; omega

/-- `top`、`two`、`three` 证书的可靠性。 -/
theorem top_sound (hM : M432) {s : St} (hv : Valid s) (hρ : rhoOK s = true) {g : ℕ}
    (h : Nat.ble (Nat.add B T53) ((lows s).getD g 0) = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) : False := by
  rw [Nat.ble_eq] at h
  have hg : g < 18 := by
    by_contra hg; rw [lows_default s (by omega)] at h
    have : 0 < B := by unfold B; norm_num
    show False; change B + T53 ≤ 0 at h; omega
  obtain ⟨hge, hgg⟩ := gedge_spec g hg
  have hl : lowE s (gedge g) = (lows s).getD g 0 := by simp only [lowE, hgg]
  have hpos : B ≤ lowE s (gedge g) := by rw [hl]; change B + T53 ≤ _ at h; omega
  have k := edge_ge hM hv hρ hb hh hge hpos
  have k2 := one_edge hh.2.2.2.2.2.2.2.2.2.2.2.2 (epair_spec _ hge).1
  rw [hl] at k
  have : toR (B + T53) ≤ toR ((lows s).getD g 0) := toR_le h
  rw [toR_add_B] at this
  have hT : (0.53 : ℝ) ≤ (T53 : ℝ) / 2 ^ 64 := by norm_num [T53]
  linarith

theorem two_sound (hM : M432) {s : St} (hv : Valid s) (hρ : rhoOK s = true) {e f : ℕ}
    (hef : e ≠ f) (he : e < 28) (hf : f < 28) (pe : B ≤ lowE s e) (pf : B ≤ lowE s f)
    (h : B2 + T97 ≤ lowE s e + lowE s f) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) : False := by
  have k1 := edge_ge hM hv hρ hb hh he pe
  have k2 := edge_ge hM hv hρ hb hh hf pf
  have k := two_edges hh.2.2.2.2.2.2.2.2.2.2.2.2 he hf hef
  have hs := toR_two (lowE s e) (lowE s f)
  have hR : ((B2 + T97 : ℕ) : ℝ) ≤ ((lowE s e + lowE s f : ℕ) : ℝ) := by exact_mod_cast h
  rw [B2_nat] at hR; push_cast at hR
  have hT : (0.97 : ℝ) * 2 ^ 64 ≤ (T97 : ℝ) := by norm_num [T97]
  have : (0.97 : ℝ) ≤ toR (lowE s e) + toR (lowE s f) := by
    unfold toR; rw [← add_div, le_div_iff₀ (by positivity)]; linarith
  linarith

theorem three_sound (hM : M432) {s : St} (hv : Valid s) (hρ : rhoOK s = true) {e f g : ℕ}
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (he : e < 28) (hf : f < 28) (hg : g < 28)
    (pe : B ≤ lowE s e) (pf : B ≤ lowE s f) (pg : B ≤ lowE s g)
    (h : B2 + B + T1395 ≤ lowE s e + lowE s f + lowE s g) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) : False := by
  have k1 := edge_ge hM hv hρ hb hh he pe
  have k2 := edge_ge hM hv hρ hb hh hf pf
  have k3 := edge_ge hM hv hρ hb hh hg pg
  have k := three_edges hh.2.2.2.2.2.2.2.2.2.2.2.2 he hf hg hef heg hfg
  have hs := toR_three (lowE s e) (lowE s f) (lowE s g)
  have hR : ((B2 + B + T1395 : ℕ) : ℝ) ≤ ((lowE s e + lowE s f + lowE s g : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [B2_nat] at hR; push_cast at hR
  have hT : (1.395 : ℝ) * 2 ^ 64 ≤ (T1395 : ℝ) := by norm_num [T1395]
  have : (1.395 : ℝ) ≤ toR (lowE s e) + toR (lowE s f) + toR (lowE s g) := by
    unfold toR; rw [← add_div, ← add_div, le_div_iff₀ (by positivity)]; linarith
  linarith

end Sphere.Work.M723
