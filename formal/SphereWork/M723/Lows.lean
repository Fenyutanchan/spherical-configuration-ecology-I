import SphereWork.M723.Leaf

/-! # M723：边下界的盒上最小值（`lows`）

`rowMin` 计算行在 `[0,1]^7` 上的最小值。结果不小于 `B`（非负）时未发生截断，
其实数值不超过行在任一盒参数处的值，从而不超过对应的内积。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped RealInnerProductSpace

/-- `rowMin` 的折叠步。 -/
def rstep (acc v : ℕ) : ℕ := Nat.sub acc (Nat.sub B v)

lemma foldl_rstep_le (vs : List ℕ) (c : ℕ) : vs.foldl rstep c ≤ c := by
  induction vs generalizing c with
  | nil => simp
  | cons v vs ih => simp only [List.foldl_cons]; exact (ih _).trans (Nat.sub_le _ _)

lemma rstep_real {c v : ℕ} (h : B ≤ rstep c v) :
    toR (rstep c v) = toR c + min 0 (toR v) := by
  unfold rstep at h ⊢
  show toR (c - (B - v)) = _
  have hB : 0 < B := by unfold B; norm_num
  have hle : B - v ≤ c := by
    have : 0 < c - (B - v) := lt_of_lt_of_le hB h
    omega
  unfold toR
  rw [Nat.cast_sub hle]
  rcases le_total B v with hv | hv
  · rw [Nat.sub_eq_zero_of_le hv]
    have hv' : (B : ℝ) ≤ v := by exact_mod_cast hv
    have : 0 ≤ ((v : ℝ) - B) / 2 ^ 64 := div_nonneg (by linarith) (by positivity)
    rw [min_eq_left this]; push_cast; ring
  · rw [Nat.cast_sub hv]
    have hv' : (v : ℝ) ≤ B := by exact_mod_cast hv
    have : ((v : ℝ) - B) / 2 ^ 64 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right this]; ring

lemma foldl_rstep_real (vs : List ℕ) (c : ℕ) (h : B ≤ vs.foldl rstep c) :
    toR (vs.foldl rstep c) = toR c + (vs.map (fun v => min 0 (toR v))).sum := by
  induction vs generalizing c with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at h ⊢
    have h1 : B ≤ rstep c v := h.trans (foldl_rstep_le vs (rstep c v))
    rw [ih _ h, rstep_real h1]
    ring

lemma min_le_xi {t ξ : ℝ} (hξ : 0 ≤ ξ ∧ ξ ≤ 1) : min 0 t ≤ t * ξ := by
  rcases le_total 0 t with h | h
  · rw [min_eq_left h]; exact mul_nonneg h hξ.1
  · rw [min_eq_right h]; nlinarith

/-- 八元行的盒上最小值。 -/
lemma rowMin_le (c v0 v1 v2 v3 v4 v5 v6 : ℕ) (h : B ≤ rowMin [c, v0, v1, v2, v3, v4, v5, v6])
    (ξ : Fin 7 → ℝ) (hξ : ∀ j, 0 ≤ ξ j ∧ ξ j ≤ 1) :
    toR (rowMin [c, v0, v1, v2, v3, v4, v5, v6]) ≤ rowVal c v0 v1 v2 v3 v4 v5 v6 ξ := by
  have e : rowMin [c, v0, v1, v2, v3, v4, v5, v6] = [v0, v1, v2, v3, v4, v5, v6].foldl rstep c := rfl
  rw [e] at h ⊢
  rw [foldl_rstep_real _ _ h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold rowVal
  have := min_le_xi (t := toR v0) (hξ 0); have := min_le_xi (t := toR v1) (hξ 1)
  have := min_le_xi (t := toR v2) (hξ 2); have := min_le_xi (t := toR v3) (hξ 3)
  have := min_le_xi (t := toR v4) (hξ 4); have := min_le_xi (t := toR v5) (hξ 5)
  have := min_le_xi (t := toR v6) (hξ 6)
  linarith

/-- 各组的 `lows`。 -/
lemma lows_0 (s : St) : (lows s).getD 0 0 = rowMin [G.E0_c s, G.E0_0 s, B, B, B, B, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_1 (s : St) : (lows s).getD 1 0 = rowMin [G.E1_c s, B, G.E1_1 s, B, B, B, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_2 (s : St) : (lows s).getD 2 0 = rowMin [G.E2_c s, B, B, G.E2_2 s, B, B, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_3 (s : St) : (lows s).getD 3 0 = rowMin [G.E3_c s, B, B, B, G.E3_3 s, B, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_4 (s : St) : (lows s).getD 4 0 = rowMin [G.E4_c s, G.E4_0 s, G.E4_1 s, B, B, G.E4_4 s, G.E4_5 s, G.E4_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_5 (s : St) : (lows s).getD 5 0 = rowMin [G.E5_c s, G.E5_0 s, G.E5_1 s, B, B, G.E5_4 s, G.E5_5 s, G.E5_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_6 (s : St) : (lows s).getD 6 0 = rowMin [G.E6_c s, G.E6_0 s, B, G.E6_2 s, B, G.E6_4 s, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_7 (s : St) : (lows s).getD 7 0 = rowMin [G.E7_c s, G.E7_0 s, B, G.E7_2 s, B, G.E7_4 s, B, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_8 (s : St) : (lows s).getD 8 0 = rowMin [G.E8_c s, B, G.E8_1 s, B, G.E8_3 s, B, B, G.E8_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_9 (s : St) : (lows s).getD 9 0 = rowMin [G.E9_c s, B, G.E9_1 s, B, G.E9_3 s, B, B, G.E9_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_10 (s : St) : (lows s).getD 10 0 = rowMin [G.E10_c s, G.E10_0 s, B, B, G.E10_3 s, G.E10_4 s, G.E10_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_11 (s : St) : (lows s).getD 11 0 = rowMin [G.E11_c s, G.E11_0 s, B, B, G.E11_3 s, G.E11_4 s, G.E11_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_12 (s : St) : (lows s).getD 12 0 = rowMin [G.E12_c s, B, G.E12_1 s, G.E12_2 s, B, B, G.E12_5 s, G.E12_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_13 (s : St) : (lows s).getD 13 0 = rowMin [G.E13_c s, B, G.E13_1 s, G.E13_2 s, B, B, G.E13_5 s, G.E13_6 s] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_14 (s : St) : (lows s).getD 14 0 = rowMin [G.E14_c s, B, B, G.E14_2 s, G.E14_3 s, B, G.E14_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_15 (s : St) : (lows s).getD 15 0 = rowMin [G.E15_c s, B, B, G.E15_2 s, G.E15_3 s, B, G.E15_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_16 (s : St) : (lows s).getD 16 0 = rowMin [G.E16_c s, B, B, G.E16_2 s, G.E16_3 s, B, G.E16_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
lemma lows_17 (s : St) : (lows s).getD 17 0 = rowMin [G.E17_c s, B, B, G.E17_2 s, G.E17_3 s, B, G.E17_5 s, B] := by
  simp only [lows, G.eaffL, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]

/-- 组 `g` 的一条代表边。 -/
def gedge (g : ℕ) : ℕ := [0, 13, 22, 27, 1, 2, 4, 3, 17, 16, 5, 6, 14, 15, 23, 26, 24, 25].getD g 0

lemma gedge_spec (g : ℕ) (hg : g < 18) : gedge g < 28 ∧ EG.getD (gedge g) 0 = g := by
  interval_cases g <;> decide

/-- 组 `g` 的下界不超过盒内任一点处该组的内积。 -/
theorem low_le (hM : M432) {s : St} (hv : Valid s) (hρ : rhoOK s = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (g : ℕ) (hg : g < 18) (hpos : B ≤ (lows s).getD g 0) :
    toR ((lows s).getD g 0) ≤ (angOf ω).tg ⟨g, hg⟩ := by
  have h := inAp_of hv hρ
  have hr : ∀ j, 0 < (ctrOf s).r j := by
    intro j; simp only [ctrOf]; rw [rad_nat]; have := Rr_le j
    have : 0 < Rr j := by fin_cases j <;> decide
    positivity
  have hξ := xi_mem hb hr
  interval_cases g
  · rw [lows_0] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_0 hM h hb hr)
  · rw [lows_1] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_1 hM h hb hr)
  · rw [lows_2] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_2 hM h hb hr)
  · rw [lows_3] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_3 hM h hb hr)
  · rw [lows_4] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_4 hM h hb hr)
  · rw [lows_5] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_5 hM h hb hr)
  · rw [lows_6] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_6 hM h hb hr)
  · rw [lows_7] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_7 hM h hb hr)
  · rw [lows_8] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_8 hM h hb hr)
  · rw [lows_9] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_9 hM h hb hr)
  · rw [lows_10] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_10 hM h hb hr)
  · rw [lows_11] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_11 hM h hb hr)
  · rw [lows_12] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_12 hM h hb hr)
  · rw [lows_13] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_13 hM h hb hr)
  · rw [lows_14] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_14 hM h hb hr)
  · rw [lows_15] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_15 hM h hb hr)
  · rw [lows_16] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_16 hM h hb hr)
  · rw [lows_17] at hpos ⊢
    exact (rowMin_le _ _ _ _ _ _ _ _ hpos _ hξ).trans (erow_le_17 hM h hb hr)

end Sphere.Work.M723

