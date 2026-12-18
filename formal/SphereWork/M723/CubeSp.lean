import SphereWork.M723.Leaf3

/-!
# M723：立方体邻域与两个特殊判据

* `cube_sound`：`cubeOK` 推出 `cubeNeighborhood`（中心余弦、`|cos ω - cos a| ≤ |ω - a|`、`1/√3` 的十进制界）；
* `spA_sound`：`cos ℓ · cos (x - p) ≥ 0.485`，第 6 组两条边之和超过 `2 · 0.485`；
* `spB_sound`：`cos m · cos (|f| - q) ≥ 0.485`，按 `f` 的符号落在第 8 或第 9 组。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G
open scoped RealInnerProductSpace

lemma cos_lip (x y : ℝ) : |cos x - cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 := abs_sin_le_abs (x := (x - y) / 2)
  have h2 := abs_sin_le_one ((x + y) / 2)
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_two]
  rw [h3] at h1
  have h4 := abs_nonneg (sin ((x - y) / 2))
  have h5 := abs_nonneg (sin ((x + y) / 2))
  nlinarith

lemma inv_sqrt3 : |(57735027 / 10 ^ 8 : ℝ) - 1 / Real.sqrt 3| ≤ 1 / 10 ^ 7 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (1.7320508 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 3 < 1.7320509 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a1 : 1 / Real.sqrt 3 < 1 / 1.7320508 := one_div_lt_one_div_of_lt (by norm_num) hlo
  have a2 : 1 / 1.7320509 < 1 / Real.sqrt 3 := one_div_lt_one_div_of_lt h3 hhi
  rw [abs_le]; constructor
  · norm_num at a1 ⊢; linarith
  · norm_num at a2 ⊢; linarith

/-! ## 立方体邻域 -/

lemma cube_coord {s : St} (hv : Valid s) (hρ : rhoOK s = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω)
    (j : Fin 7) (hB : B < (s.get j).cm)
    (h : Nat.ble (Nat.add (ndist (Nat.mul 100000000 (Nat.sub (s.get j).cm B)) (Nat.mul 57735027 U64))
      (Nat.mul 100000000 (rad j (s.get j).k))) (Nat.mul 2799000 U64) = true) :
    |cos (ω j) - 1 / Real.sqrt 3| ≤ 0.028 := by
  have hr := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp h)
  rw [natadd_cast, ndist_cast, natmul_cast, natmul_cast, natmul_cast, natmul_cast, subB_real hB,
    U64_real] at hr
  have htc := hv.tc j
  have hcr := (rhoOK_get hρ j).1
  have hcrR : ((s.get j).cr : ℝ) ≤ 4096 := by exact_mod_cast hcr
  have hl := cos_lip (ω j) ((ctrOf s).a j)
  have hbj := hb j
  have hs := inv_sqrt3
  have hrj : (ctrOf s).r j = (rad j (s.get j).k : ℝ) / 2 ^ 64 := rfl
  set r := (ctrOf s).r j
  set c := toR (s.get j).cm
  have hcen : |c - 57735027 / 10 ^ 8| + r ≤ 2799000 / 10 ^ 8 := by
    have e1 : |(100000000 : ℝ) * (c * 2 ^ 64) - 57735027 * 2 ^ 64| = 10 ^ 8 * 2 ^ 64 * |c - 57735027 / 10 ^ 8| := by
      rw [show (100000000 : ℝ) * (c * 2 ^ 64) - 57735027 * 2 ^ 64 = (10 ^ 8 * 2 ^ 64) * (c - 57735027 / 10 ^ 8) by ring,
        abs_mul, abs_of_pos (by positivity)]
    have e2 : (rad j (s.get j).k : ℝ) = r * 2 ^ 64 := by rw [hrj]; field_simp
    simp only [Nat.cast_ofNat] at hr
    rw [e1, e2] at hr
    have : (10 ^ 8 * 2 ^ 64 : ℝ) * (|c - 57735027 / 10 ^ 8| + r) ≤ 10 ^ 8 * 2 ^ 64 * (2799000 / 10 ^ 8) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have t1 : |cos (ω j) - cos ((ctrOf s).a j)| ≤ r := hl.trans hbj
  have t2 : |c - cos ((ctrOf s).a j)| ≤ 4096 / 2 ^ 64 := htc.trans (by
    apply div_le_div_of_nonneg_right hcrR (by positivity))
  calc |cos (ω j) - 1 / Real.sqrt 3|
      = |(cos (ω j) - cos ((ctrOf s).a j)) - (c - cos ((ctrOf s).a j)) + (c - 57735027 / 10 ^ 8) +
          (57735027 / 10 ^ 8 - 1 / Real.sqrt 3)| := by ring_nf
    _ ≤ |cos (ω j) - cos ((ctrOf s).a j)| + |c - cos ((ctrOf s).a j)| + |c - 57735027 / 10 ^ 8| +
          |57735027 / 10 ^ 8 - 1 / Real.sqrt 3| := by
        have := abs_add_le ((cos (ω j) - cos ((ctrOf s).a j)) - (c - cos ((ctrOf s).a j)) +
          (c - 57735027 / 10 ^ 8)) (57735027 / 10 ^ 8 - 1 / Real.sqrt 3)
        have := abs_add_le ((cos (ω j) - cos ((ctrOf s).a j)) - (c - cos ((ctrOf s).a j)))
          (c - 57735027 / 10 ^ 8)
        have := abs_sub (cos (ω j) - cos ((ctrOf s).a j)) (c - cos ((ctrOf s).a j))
        linarith
    _ ≤ 0.028 := by norm_num at hs hcen t2 ⊢; linarith

/-- 第 6 类叶的立方体邻域。 -/
theorem cube_sound {s : St} (hv : Valid s) (hρ : rhoOK s = true) (hc : cubeOK s = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    cubeNeighborhood (cos (ω 0)) (cos (ω 1)) (cos (ω 2)) (cos (ω 3)) (ω 4) (angOf ω).y (angOf ω).z := by
  have ex := ang_x hb hh
  have ey := ang_y hv hb
  have ez := ang_z hv hb
  unfold cubeOK at hc
  generalize x1 s = X1 at hc ex
  generalize y1 s = Y1 at hc ey
  generalize z1 s = Z1 at hc ez
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hm⟩, hp⟩, hq⟩, bl⟩, bm⟩, bp⟩, bq⟩, hxyz⟩ := hc
  have kl := cube_coord hv hρ hb 0 (blt_true.mp bl) hl
  have km := cube_coord hv hρ hb 1 (blt_true.mp bm) hm
  have kp := cube_coord hv hρ hb 2 (blt_true.mp bp) hp
  have kq := cube_coord hv hρ hb 3 (blt_true.mp bq) hq
  have hr := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp hxyz)
  rw [natmul_cast, natmul_cast, natmax_cast, natmax_cast, U64_real] at hr
  simp only [Nat.cast_ofNat] at hr
  have m1 := le_max_left (max (X1 : ℝ) Y1) Z1
  have m2 := le_max_right (max (X1 : ℝ) Y1) Z1
  have m3 := le_max_left (X1 : ℝ) Y1
  have m4 := le_max_right (X1 : ℝ) Y1
  have h28 : ∀ t : ℝ, |t| * 2 ^ 64 ≤ max (max (X1 : ℝ) Y1) Z1 → |t| ≤ 0.028 := by
    intro t ht
    have : |t| * 2 ^ 64 ≤ 0.028 * 2 ^ 64 := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  obtain ⟨h0, h01, h1, -⟩ := hh
  have hθ := θd_pos
  refine ⟨cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) h01,
    h28 _ (by linarith), h28 _ (by linarith), h28 _ (by linarith), ?_⟩
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact kl
  · exact km
  · exact kp
  · exact kq

/-! ## 特殊判据 -/

/-- 同一组的两条边内积都至少 `0.485` 时与前三条边界矛盾。 -/
lemma two_in_group {ω : Fin 7 → ℝ} (hh : Hyp ω) {e f : ℕ} (he : e < 28) (hf : f < 28) (hef : e ≠ f)
    {g : Fin 18} (hge : grp (epair e).1 (epair e).2 = g) (hgf : grp (epair f).1 (epair f).2 = g)
    (h : 0.485 ≤ (angOf ω).tg g) : False := by
  have k := two_edges hh.2.2.2.2.2.2.2.2.2.2.2.2 he hf hef
  rw [ip_at hh _ _ (epair_spec e he).1, ip_at hh _ _ (epair_spec f hf).1, hge, hgf] at k
  linarith

lemma cos_abs_add {θ R : ℝ} (hθ : |θ| ≤ π) : cos (|θ| + R) = cos θ * cos R - |sin θ| * sin R := by
  rw [cos_add, cos_abs]
  congr 2
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at hθ ⊢
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h hθ)]
  · rw [abs_of_nonpos h] at hθ ⊢
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -θ) hθ
    rw [sin_neg] at this ⊢
    rw [abs_of_nonpos (by linarith)]

/-- 乘积判据：`0.485 ≤ X·Y ≤ x·y`。 -/
lemma omul_485 {X Y : ℕ} {x y : ℝ} (hX : B < X) (hY : B < Y) (hx : toR X ≤ x) (hy : toR Y ≤ y)
    (h : Nat.ble (Nat.add B T485) (omul X Y) = true) : 0.485 ≤ x * y := by
  have h1 := toR_le (ble_true.mp h)
  rw [show Nat.add B T485 = B + T485 from rfl, toR_add_B] at h1
  have hT : (0.485 : ℝ) ≤ (T485 : ℝ) / 2 ^ 64 := by norm_num [T485]
  have pX : 0 < toR X := by rw [lt_toR_iff]; push_cast; simp only [zero_mul, zero_add]; exact_mod_cast hX
  have pY : 0 < toR Y := by rw [lt_toR_iff]; push_cast; simp only [zero_mul, zero_add]; exact_mod_cast hY
  have hm := (toR_omul (X := X) (Y := Y) (by nlinarith)).2
  have := mul_le_mul hx hy pY.le (pX.le.trans hx)
  linarith

section
variable {s : St} (hv : Valid s) (hρ : rhoOK s = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω)
include hv hρ hb

lemma spA1_le : toR (spA1 s) ≤ cos (ω 0) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.spA1 h).1
  rw [R.spA1_eq] at e1
  simp only [R.cl, R.chl, R.sl, R.shl, R.dc] at e1
  obtain ⟨h0, hπ⟩ := box_pi hv 0 (by decide)
  have := dc_big
  exact (corner_gen (hi := 2) h0 hπ (hb 0) (by norm_num at e1 this ⊢; linarith)
    (by nlinarith [cos_le_one (ctrOf s |>.a 0), cos_le_one (ctrOf s |>.r 0), sin_le_one (ctrOf s |>.a 0),
      sin_le_one (ctrOf s |>.r 0), neg_one_le_cos (ctrOf s |>.a 0), neg_one_le_cos (ctrOf s |>.r 0),
      neg_one_le_sin (ctrOf s |>.a 0), neg_one_le_sin (ctrOf s |>.r 0)])).1

lemma spB1_le : toR (spB1 s) ≤ cos (ω 1) := by
  have h := inAp_of hv hρ
  have e1 := abs_le.mp (A.spB1 h).1
  rw [R.spB1_eq] at e1
  simp only [R.cm, R.chm, R.sm, R.shm, R.dc] at e1
  obtain ⟨h0, hπ⟩ := box_pi hv 1 (by decide)
  have := dc_big
  exact (corner_gen (hi := 2) h0 hπ (hb 1) (by norm_num at e1 this ⊢; linarith)
    (by nlinarith [cos_le_one (ctrOf s |>.a 1), cos_le_one (ctrOf s |>.r 1), sin_le_one (ctrOf s |>.a 1),
      sin_le_one (ctrOf s |>.r 1), neg_one_le_cos (ctrOf s |>.a 1), neg_one_le_cos (ctrOf s |>.r 1),
      neg_one_le_sin (ctrOf s |>.a 1), neg_one_le_sin (ctrOf s |>.r 1)])).1

end

lemma rad_le_big (j k : ℕ) : rad j k ≤ 12868 * 2 ^ 52 := by
  rw [rad_nat]
  exact Nat.mul_le_mul (Rr_le j) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 52 k))

lemma c_ge_rad {s : St} (hv : Valid s) (j : Fin 7) (k : ℕ) : rad j k ≤ (s.get j).c := by
  have g := get_c_ge s hv j
  have r := rad_le_big j k
  unfold B at g; omega

lemma tg6_eq (ω : Fin 7 → ℝ) : (angOf ω).tg 6 = cos (ω 0) * cos (ω 4 - ω 2) := by
  simp only [Ang.tg, angOf, Matrix.cons_val]
lemma tg8_eq (ω : Fin 7 → ℝ) : (angOf ω).tg 8 = cos (ω 1) * cos (ω 6 - ω 3) := by
  simp only [Ang.tg, angOf, Matrix.cons_val]
lemma tg9_eq (ω : Fin 7 → ℝ) : (angOf ω).tg 9 = cos (ω 1) * cos (ω 6 + ω 3) := by
  simp only [Ang.tg, angOf, Matrix.cons_val]

/-- 特殊判据 A 的可靠性。 -/
theorem spA_sound {s : St} (hv : Valid s) (hρ : rhoOK s = true) (hk : spAok s = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) : False := by
  have hca := spA1_le hv hρ hb
  have h := inAp_of hv hρ
  have e2 := abs_le.mp (A.spA2 h).1
  rw [R.spA2_eq, R.cpx_eq, R.spx_eq, R.cPX_eq, R.sPX_eq] at e2
  simp only [R.cp, R.cx, R.sp, R.sx, R.chp, R.chx, R.shp, R.shx, R.dc] at e2
  set a2 := (ctrOf s).a 2
  set a4 := (ctrOf s).a 4
  set r2 := (ctrOf s).r 2
  set r4 := (ctrOf s).r 4
  have key : (cos a2 * cos a4 + sin a2 * sin a4) * (cos r2 * cos r4 - sin r2 * sin r4) -
      (sin a2 * cos a4 - cos a2 * sin a4) * (sin r2 * cos r4 + cos r2 * sin r4) =
      cos ((a2 - a4) + (r2 + r4)) := by
    rw [cos_add, cos_sub, sin_sub, cos_add r2 r4, sin_add r2 r4]
  rw [key] at e2
  have hdc := dc_big
  have hB2 : toR (spA2 s) ≤ cos ((a2 - a4) + (r2 + r4)) := by norm_num at e2 hdc ⊢; linarith
  have hx0 : 0 ≤ ω 4 := hh.2.2.2.2.2.2.2.2.1
  have hxp : ω 4 ≤ ω 2 := hh.2.2.2.2.2.2.2.2.2.1
  have hb2 := abs_le.mp (hb 2)
  have hb4 := abs_le.mp (hb 4)
  have hrx := c_ge_rad hv 4 s.x.k
  have tp : toR (Nat.add s.p.c (rad 2 s.p.k)) = a2 + r2 := toR_add_nat _ _
  have tx : toR (Nat.sub s.x.c (rad 4 s.x.k)) = a4 - r4 := toR_sub_nat hrx
  unfold spAok at hk
  generalize spA1 s = CA at hk hca
  generalize spA2 s = CB at hk hB2
  generalize Nat.add s.p.c (rad 2 s.p.k) = BP at hk tp
  generalize Nat.sub s.x.c (rad 4 s.x.k) = BX at hk tx
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  have h1' := toR_le (ble_true.mp h1)
  rw [show Nat.add BX (Nat.mul 3 U64) = BX + 3 * U64 from rfl, toR_add_nat] at h1'
  have hU3 : ((3 * U64 : ℕ) : ℝ) / 2 ^ 64 = 3 := by push_cast; rw [U64_real]; field_simp
  rw [hU3] at h1'
  have hcos : toR (bif Nat.ble BP BX then Nat.add B U64 else CB) ≤ cos (ω 4 - ω 2) := by
    cases hpx : Nat.ble BP BX
    · rw [Bool.cond_false]
      refine hB2.trans ?_
      rw [show ω 4 - ω 2 = -(ω 2 - ω 4) by ring, cos_neg]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]) (by linarith)
    · rw [Bool.cond_true, show Nat.add B U64 = B + U64 from rfl, toR_add_B, U64_real]
      have hle := toR_le (ble_true.mp hpx)
      have : ω 4 - ω 2 = 0 := by linarith
      rw [this, cos_zero]; norm_num
  have h485 := omul_485 (blt_true.mp h2) (blt_true.mp h3) hca hcos h4
  rw [← tg6_eq] at h485
  exact two_in_group hh (e := 4) (f := 10) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) h485

/-- 特殊判据 B 的可靠性。 -/
theorem spB_sound {s : St} (hv : Valid s) (hρ : rhoOK s = true) (hk : spBok s = true) {ω : Fin 7 → ℝ}
    (hb : InBox (ctrOf s) ω) (hh : Hyp ω) : False := by
  have hcm := spB1_le hv hρ hb
  have h := inAp_of hv hρ
  have eP := abs_le.mp (A.spB2P h).1
  have eN := abs_le.mp (A.spB2N h).1
  rw [R.spB2P_eq, R.cfmq_eq, R.sfmq_eq, R.cFQ_eq, R.sFQ_eq] at eP
  rw [R.spB2N_eq, R.cfpq_eq, R.sfpq_eq, R.cFQ_eq, R.sFQ_eq] at eN
  simp only [R.cf, R.cq, R.sf, R.sq, R.chf, R.chq, R.shf, R.shq, R.dc] at eP eN
  set a3 := (ctrOf s).a 3
  set a6 := (ctrOf s).a 6
  set r3 := (ctrOf s).r 3
  set r6 := (ctrOf s).r 6
  set θ := |a6| - a3 with hθ
  have hR0 : 0 ≤ r6 + r3 := by
    have : 0 < r6 := ctr_pos s 6
    have : 0 < r3 := ctr_pos s 3
    linarith
  have ecF : cos r6 * cos r3 - sin r6 * sin r3 = cos (r6 + r3) := (cos_add r6 r3).symm
  have esF : sin r6 * cos r3 + cos r6 * sin r3 = sin (r6 + r3) := (sin_add r6 r3).symm
  rw [ecF, esF] at eP eN
  have hP : 0 ≤ a6 → cos a6 * cos a3 + sin a6 * sin a3 = cos θ ∧ |sin a6 * cos a3 - cos a6 * sin a3| = |sin θ| := by
    intro h0
    rw [hθ, abs_of_nonneg h0, cos_sub, sin_sub]; exact ⟨rfl, rfl⟩
  have hN : a6 < 0 → cos a6 * cos a3 - sin a6 * sin a3 = cos θ ∧ |-(sin a6 * cos a3 + cos a6 * sin a3)| = |sin θ| := by
    intro h0
    rw [hθ, abs_of_neg h0, show -a6 - a3 = -(a6 + a3) by ring, cos_neg, sin_neg, cos_add, sin_add]
    exact ⟨rfl, rfl⟩
  -- 盒内 `t = |f| - q` 离 `θ` 不超过 `r6 + r3`
  have hb3 := abs_le.mp (hb 3)
  have hb6 := hb 6
  have ht : |(|ω 6| - ω 3) - θ| ≤ r6 + r3 := by
    have k1 := abs_abs_sub_abs_le (ω 6) a6
    have k2 := le_trans k1 hb6
    rw [hθ, abs_le]; constructor
    · have := (abs_le.mp k2).1; linarith
    · have := (abs_le.mp k2).2; linarith
  -- 界 `bnd`
  have hq0 : B < s.q.c := by
    obtain ⟨h0, -⟩ := box_pi hv 3 (by decide)
    have : 0 < a3 := by have := ctr_pos s 3; linarith
    have : 0 * 2 ^ 64 + (B : ℝ) < s.q.c := (lt_toR_iff _ _).mp this
    have : (B : ℝ) < s.q.c := by linarith
    exact_mod_cast this
  have hdc := dc_big
  have hcos : ∀ X : ℕ, toR X ≤ cos θ * cos (r6 + r3) - |sin θ| * sin (r6 + r3) →
      |θ| + (r6 + r3) < 3 → toR X ≤ cos (|ω 6| - ω 3) := by
    intro X hX h3
    have hπ := Real.pi_gt_three
    rw [← cos_abs_add (by linarith [abs_nonneg θ])] at hX
    refine hX.trans ?_
    rw [← cos_abs (|ω 6| - ω 3)]
    have := abs_le.mp ht
    have hta : |(|ω 6| - ω 3)| ≤ |θ| + (r6 + r3) := by
      rw [abs_le]; constructor
      · have := neg_abs_le θ; linarith
      · have := le_abs_self θ; linarith
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hta
  unfold spBok at hk
  generalize spB1 s = CM at hk hcm
  generalize spB2P s = CP at hk eP
  generalize spB2N s = CN at hk eN
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  -- `||f| - q| + F + Q < 3`
  have h1' := (Nat.cast_lt (α := ℝ)).mpr (blt_true.mp h1)
  rw [natadd_cast, natadd_cast, show Nat.add (Nat.sub (mag s.f.c) (Nat.sub s.q.c B))
      (Nat.sub (Nat.sub s.q.c B) (mag s.f.c)) = ndist (mag s.f.c) (Nat.sub s.q.c B) from rfl,
    ndist_cast, mag_real, subB_real hq0, natmul_cast, U64_real] at h1'
  have hr6 : (rad 6 s.f.k : ℝ) = r6 * 2 ^ 64 := by
    show (rad 6 s.f.k : ℝ) = (rad 6 s.f.k : ℝ) / 2 ^ 64 * 2 ^ 64; field_simp
  have hr3 : (rad 3 s.q.k : ℝ) = r3 * 2 ^ 64 := by
    show (rad 3 s.q.k : ℝ) = (rad 3 s.q.k : ℝ) / 2 ^ 64 * 2 ^ 64; field_simp
  rw [hr6, hr3] at h1'
  have hbnd : |θ| + (r6 + r3) < 3 := by
    have e : |θ| * 2 ^ 64 = abs (|toR s.f.c| * 2 ^ 64 - toR s.q.c * 2 ^ 64) := by
      rw [hθ, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; rfl
    simp only [Nat.cast_ofNat] at h1'
    have : (|θ| + (r6 + r3)) * 2 ^ 64 < 3 * 2 ^ 64 := by rw [add_mul, e]; linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hcb : toR (bif Nat.ble B s.f.c then CP else CN) ≤ cos (|ω 6| - ω 3) := by
    cases hs : Nat.ble B s.f.c
    · rw [Bool.cond_false]
      have hneg : a6 < 0 := by
        have h1 : ((s.f.c : ℕ) : ℝ) < B := by exact_mod_cast ble_false.mp hs
        show toR s.f.c < 0
        unfold toR
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      obtain ⟨c1, c2⟩ := hN hneg
      rw [c1, c2] at eN
      exact hcos CN (by norm_num at eN hdc ⊢; linarith) hbnd
    · rw [Bool.cond_true]
      have hpos : 0 ≤ a6 := by
        have := toR_le (ble_true.mp hs)
        rwa [toR_B] at this
      obtain ⟨c1, c2⟩ := hP hpos
      rw [c1, c2] at eP
      exact hcos CP (by norm_num at eP hdc ⊢; linarith) hbnd
  have h485 := omul_485 (blt_true.mp h2) (blt_true.mp h3) hcm hcb h4
  rcases le_or_gt 0 (ω 6) with hf | hf
  · rw [abs_of_nonneg hf, ← tg8_eq] at h485
    exact two_in_group hh (e := 17) (f := 21) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) h485
  · rw [abs_of_neg hf, show -ω 6 - ω 3 = -(ω 6 + ω 3) by ring, cos_neg, ← tg9_eq] at h485
    exact two_in_group hh (e := 16) (f := 20) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) h485

end Sphere.Work.M723
