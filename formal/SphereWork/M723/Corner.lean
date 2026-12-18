import SphereWork.M723.Cmp

/-!
# M723：角盒上的余弦与角度界

前四个角的盒在 `[0, π]` 内，余弦在盒上单调，故 `lo ≤ cos ω_j ≤ hi`（`G.lo*`、`G.hi*`）。
`x1, d1, y1, z1, f1`（单位 `2^-64`）控制 `|x|, |d|, |y|, |z|, |f|`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G

/-! ## 自然数运算的实数形式 -/

lemma ndist_cast (x y : ℕ) : ((ndist x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
  unfold ndist
  rcases le_total x y with h | h
  · rw [natadd_cast, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos]
    · push_cast; ring
    · have : (x : ℝ) ≤ y := by exact_mod_cast h
      linarith
  · rw [natadd_cast, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg]
    · push_cast; ring
    · have : (y : ℝ) ≤ x := by exact_mod_cast h
      linarith

lemma natmin_cast (x y : ℕ) : ((Nat.min x y : ℕ) : ℝ) = min (x : ℝ) y := by
  show ((min x y : ℕ) : ℝ) = _; exact Nat.cast_min x y

lemma natmax_cast (x y : ℕ) : ((Nat.max x y : ℕ) : ℝ) = max (x : ℝ) y := by
  show ((max x y : ℕ) : ℝ) = _; exact Nat.cast_max x y

/-- `X ∸ B` 的实数值（`B < X` 时）。 -/
lemma subB_real {X : ℕ} (h : B < X) : ((Nat.sub X B : ℕ) : ℝ) = toR X * 2 ^ 64 := by
  rw [natsub_cast h.le, toR_def X]; ring

/-- `X ∸ B` 总不小于 `toR X · 2^64`。 -/
lemma subB_ge (X : ℕ) : toR X * 2 ^ 64 ≤ ((Nat.sub X B : ℕ) : ℝ) := by
  have h := natsub_ge X B
  have e : toR X * 2 ^ 64 = (X : ℝ) - B := by unfold toR; field_simp
  rw [e]; exact h

/-! ## 余弦在盒角上的界 -/

lemma corner_gen {a r ω lo hi : ℝ} (h0 : 0 ≤ a - r) (hπ : a + r ≤ π) (hω : |ω - a| ≤ r)
    (hlo : lo ≤ cos a * cos r - sin a * sin r) (hhi : cos a * cos r + sin a * sin r ≤ hi) :
    lo ≤ cos ω ∧ cos ω ≤ hi := by
  have h1 := abs_le.mp hω
  rw [← cos_add] at hlo; rw [← cos_sub] at hhi
  constructor
  · exact hlo.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) hπ (by linarith))
  · exact (cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)).trans hhi

/-- 前四个角的盒在 `[0, π]` 内。 -/
lemma box_pi {s : St} (hv : Valid s) (j : Fin 7) (hj : j.val < 4) :
    0 ≤ (ctrOf s).a j - (ctrOf s).r j ∧ (ctrOf s).a j + (ctrOf s).r j ≤ π := by
  have hn := hv.nest j
  have h1 := neg_abs_le ((ctrOf s).a j - (C0r j : ℝ) / 4096)
  have h2 := le_abs_self ((ctrOf s).a j - (C0r j : ℝ) / 4096)
  have hp := Real.pi_gt_three
  have key : ((C0r j : ℝ) - Rr j) / 4096 ≤ (ctrOf s).a j - (ctrOf s).r j ∧
      (ctrOf s).a j + (ctrOf s).r j ≤ ((C0r j : ℝ) + Rr j) / 4096 := by
    constructor <;> linarith
  have hv' : (Rr j : ℝ) ≤ C0r j ∧ (C0r j : ℝ) + Rr j ≤ 3 * 4096 := by
    fin_cases j <;> simp at hj <;> norm_num [C0r, Rr]
  constructor
  · have : (0 : ℝ) ≤ ((C0r j : ℝ) - Rr j) / 4096 := div_nonneg (by linarith [hv'.1]) (by norm_num)
    linarith [key.1]
  · have : ((C0r j : ℝ) + Rr j) / 4096 ≤ 3 := by rw [div_le_iff₀ (by norm_num)]; linarith [hv'.2]
    linarith [key.2]

lemma dc_big : (4297195538 / 2 ^ 80 : ℝ) ≤ (((67108864 : ℕ) : ℝ) / 2 ^ 64) := by norm_num
lemma eps_nonneg : (0 : ℝ) ≤ (((36893488147 : ℕ) : ℝ) / 2 ^ 64) := by positivity

section
variable {s : St} (hv : Valid s) (hρ : rhoOK s = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω)
include hv hρ hb

lemma cos_l_bd : toR (lol s) ≤ cos (ω 0) ∧ cos (ω 0) ≤ toR (hil s) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.lol h).1
  have e2 := abs_le.mp (A.hil h).1
  rw [R.lol_eq] at e1; rw [R.hil_eq] at e2
  simp only [R.cl, R.chl, R.sl, R.shl, R.eps, R.dc] at e1 e2
  obtain ⟨h0, hπ⟩ := box_pi hv 0 (by decide)
  have := dc_big; have := eps_nonneg
  exact corner_gen h0 hπ (hb 0) (by linarith) (by linarith)

lemma cos_m_bd : toR (lom s) ≤ cos (ω 1) ∧ cos (ω 1) ≤ toR (him s) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.lom h).1
  have e2 := abs_le.mp (A.him h).1
  rw [R.lom_eq] at e1; rw [R.him_eq] at e2
  simp only [R.cm, R.chm, R.sm, R.shm, R.eps, R.dc] at e1 e2
  obtain ⟨h0, hπ⟩ := box_pi hv 1 (by decide)
  have := dc_big; have := eps_nonneg
  exact corner_gen h0 hπ (hb 1) (by linarith) (by linarith)

lemma cos_p_bd : toR (lop s) ≤ cos (ω 2) ∧ cos (ω 2) ≤ toR (hip s) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.lop h).1
  have e2 := abs_le.mp (A.hip h).1
  rw [R.lop_eq] at e1; rw [R.hip_eq] at e2
  simp only [R.cp, R.chp, R.sp, R.shp, R.eps, R.dc] at e1 e2
  obtain ⟨h0, hπ⟩ := box_pi hv 2 (by decide)
  have := dc_big; have := eps_nonneg
  exact corner_gen h0 hπ (hb 2) (by linarith) (by linarith)

lemma cos_q_bd : toR (loq s) ≤ cos (ω 3) ∧ cos (ω 3) ≤ toR (hiq s) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.loq h).1
  have e2 := abs_le.mp (A.hiq h).1
  rw [R.loq_eq] at e1; rw [R.hiq_eq] at e2
  simp only [R.cq, R.chq, R.sq, R.shq, R.eps, R.dc] at e1 e2
  obtain ⟨h0, hπ⟩ := box_pi hv 3 (by decide)
  have := dc_big; have := eps_nonneg
  exact corner_gen h0 hπ (hb 3) (by linarith) (by linarith)

end

/-! ## 角度的界 -/

lemma rad_mul (j k : ℕ) : (rad j k : ℝ) / 2 ^ 64 * 2 ^ 64 = rad j k := div_mul_cancel₀ _ (by positivity)

lemma box_mul {s : St} {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (j : Fin 7) :
    |ω j * 2 ^ 64 - toR (s.get j).c * 2 ^ 64| ≤ (rad j (s.get j).k : ℝ) := by
  have h := hb j
  have e : ω j * 2 ^ 64 - toR (s.get j).c * 2 ^ 64 = (ω j - (ctrOf s).a j) * 2 ^ 64 := by
    simp only [ctrOf]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 64)
  simp only [ctrOf] at this; rw [rad_mul] at this; exact this

lemma mag_ge (X : ℕ) : |toR X * 2 ^ 64| = (mag X : ℝ) := by
  rw [mag_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]

lemma ang_x {s : St} {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    |ω 4| * 2 ^ 64 ≤ (x1 s : ℝ) := by
  have hx0 : 0 ≤ ω 4 := hh.2.2.2.2.2.2.2.2.1
  have h4' := box_mul hb 4
  change |ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64| ≤ (rad 4 s.x.k : ℝ) at h4'
  have h4 := abs_le.mp h4'
  have hs := subB_ge s.x.c
  have hs0 : (0 : ℝ) ≤ ((Nat.sub s.x.c B : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hx0]
  unfold x1; rw [natadd_cast]
  rcases le_total 0 (toR s.x.c) with hc | hc
  · linarith [h4.2]
  · have : ω 4 * 2 ^ 64 ≤ rad 4 s.x.k := by nlinarith [h4.2]
    linarith

lemma ang_d {s : St} {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) :
    |ω 5| * 2 ^ 64 ≤ (d1 s : ℝ) := by
  have h5 := box_mul hb 5
  have hm := mag_ge s.d.c
  unfold d1; rw [natadd_cast, ← hm]
  change |ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64| ≤ (rad 5 s.d.k : ℝ) at h5
  have e : |ω 5| * 2 ^ 64 = |ω 5 * 2 ^ 64| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  rw [e]
  calc |ω 5 * 2 ^ 64| = |(ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64) + toR s.d.c * 2 ^ 64| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

lemma ang_f {s : St} {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) :
    |ω 6| * 2 ^ 64 ≤ (f1 s : ℝ) := by
  have h6 := box_mul hb 6
  have hm := mag_ge s.f.c
  unfold f1; rw [natadd_cast, ← hm]
  change |ω 6 * 2 ^ 64 - toR s.f.c * 2 ^ 64| ≤ (rad 6 s.f.k : ℝ) at h6
  have e : |ω 6| * 2 ^ 64 = |ω 6 * 2 ^ 64| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  rw [e]
  calc |ω 6 * 2 ^ 64| = |(ω 6 * 2 ^ 64 - toR s.f.c * 2 ^ 64) + toR s.f.c * 2 ^ 64| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- 两个偏移量之和的中心。 -/
lemma toR_sum2 {X Y : ℕ} (h : B ≤ X + Y) : toR (Nat.sub (Nat.add X Y) B) = toR X + toR Y := by
  unfold toR; rw [natsub_cast (by simpa using h), natadd_cast]; ring

lemma get_c_ge (s : St) (hv : Valid s) (j : Fin 7) : B ≤ (s.get j).c + 4 * 2 ^ 64 := by
  have hn := hv.nest j
  have h1 := neg_abs_le ((ctrOf s).a j - (C0r j : ℝ) / 4096)
  have hr : (0 : ℝ) ≤ (ctrOf s).r j := by simp only [ctrOf]; positivity
  have hC : (0 : ℝ) ≤ C0r j := Nat.cast_nonneg _
  have hR : (Rr j : ℝ) ≤ 12868 := by exact_mod_cast Rr_le j
  have ha : -4 ≤ (ctrOf s).a j := by
    have : (ctrOf s).a j ≥ (C0r j : ℝ) / 4096 - (Rr j : ℝ) / 4096 := by linarith
    have : (0 : ℝ) ≤ (C0r j : ℝ) / 4096 := by positivity
    linarith
  simp only [ctrOf] at ha
  have e := toR_def (s.get j).c
  have hB := B_eq
  have : ((B : ℕ) : ℝ) ≤ ((s.get j).c : ℝ) + 4 * 2 ^ 64 := by rw [e]; nlinarith
  exact_mod_cast this

lemma ang_y {s : St} (hv : Valid s) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) :
    |(angOf ω).y| * 2 ^ 64 ≤ (y1 s : ℝ) := by
  have h4 := box_mul hb 4
  have h5 := box_mul hb 5
  change |ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64| ≤ (rad 4 s.x.k : ℝ) at h4
  change |ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64| ≤ (rad 5 s.d.k : ℝ) at h5
  have g4 := get_c_ge s hv 4; have g5 := get_c_ge s hv 5
  have hB : B ≤ s.x.c + s.d.c := by
    change B ≤ s.x.c + 4 * 2 ^ 64 at g4; change B ≤ s.d.c + 4 * 2 ^ 64 at g5
    unfold B at *; omega
  have hm := mag_ge (Nat.sub (Nat.add s.x.c s.d.c) B)
  rw [toR_sum2 hB] at hm
  unfold y1; rw [natadd_cast, natadd_cast, ← hm]
  have e : |(angOf ω).y| * 2 ^ 64 = |ω 4 * 2 ^ 64 + ω 5 * 2 ^ 64| := by
    simp only [angOf, Ang.y]; rw [← add_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  rw [e]
  calc |ω 4 * 2 ^ 64 + ω 5 * 2 ^ 64| =
      |(toR s.x.c + toR s.d.c) * 2 ^ 64 + (ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64) +
        (ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64)| := by ring_nf
    _ ≤ |(toR s.x.c + toR s.d.c) * 2 ^ 64| + |ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64| +
        |ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64| := abs_add_three _ _ _
    _ ≤ _ := by linarith

lemma ang_z {s : St} (hv : Valid s) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) :
    |(angOf ω).z| * 2 ^ 64 ≤ (z1 s : ℝ) := by
  have h4 := box_mul hb 4
  have h5 := box_mul hb 5
  have h6 := box_mul hb 6
  change |ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64| ≤ (rad 4 s.x.k : ℝ) at h4
  change |ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64| ≤ (rad 5 s.d.k : ℝ) at h5
  change |ω 6 * 2 ^ 64 - toR s.f.c * 2 ^ 64| ≤ (rad 6 s.f.k : ℝ) at h6
  have g4 := get_c_ge s hv 4; have g5 := get_c_ge s hv 5; have g6 := get_c_ge s hv 6
  change B ≤ s.x.c + 4 * 2 ^ 64 at g4; change B ≤ s.d.c + 4 * 2 ^ 64 at g5
  change B ≤ s.f.c + 4 * 2 ^ 64 at g6
  have hB : B ≤ s.x.c + s.d.c := by unfold B at *; omega
  have hB2 : B ≤ Nat.add (Nat.sub (Nat.add s.x.c s.d.c) B) s.f.c := by
    simp only [Nat.add_eq, Nat.sub_eq]; unfold B at *; omega
  have hm := mag_ge (Nat.sub (Nat.add (Nat.sub (Nat.add s.x.c s.d.c) B) s.f.c) B)
  rw [toR_sum2 hB2, toR_sum2 hB] at hm
  unfold z1; rw [natadd_cast, natadd_cast, natadd_cast, ← hm]
  have e : |(angOf ω).z| * 2 ^ 64 = |ω 4 * 2 ^ 64 + ω 5 * 2 ^ 64 + ω 6 * 2 ^ 64| := by
    simp only [angOf, Ang.z]; rw [← add_mul, ← add_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  rw [e]
  have t := abs_add_three ((toR s.x.c + toR s.d.c + toR s.f.c) * 2 ^ 64)
    ((ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64) + (ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64))
    (ω 6 * 2 ^ 64 - toR s.f.c * 2 ^ 64)
  have t2 := abs_add_le (ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64) (ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64)
  have e2 : ω 4 * 2 ^ 64 + ω 5 * 2 ^ 64 + ω 6 * 2 ^ 64 =
      (toR s.x.c + toR s.d.c + toR s.f.c) * 2 ^ 64 +
        ((ω 4 * 2 ^ 64 - toR s.x.c * 2 ^ 64) + (ω 5 * 2 ^ 64 - toR s.d.c * 2 ^ 64)) +
        (ω 6 * 2 ^ 64 - toR s.f.c * 2 ^ 64) := by ring
  rw [e2]; linarith

end Sphere.Work.M723
