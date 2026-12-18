import SphereWork.M723.BandAbs

/-!
# M723：一个次数段的可靠性

`bandOK` 通过时，对段内每个次数 `k` 和满足高度条件的 `v`，参照反棱柱的移位幂和不超过构型的值。
证明把 `bandOK` 的各项化为实数（`BandSums`、`BandScal`），再代入抽象判据 `cut_real`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G
open scoped RealInnerProductSpace

/-- 每组内积不小于 `-1`。 -/
lemma tg_ge {ω : Fin 7 → ℝ} (hh : Hyp ω) (g : Fin 18) : -1 ≤ (angOf ω).tg g := by
  have hconf : Configuration (angOf ω).pts := hh.2.2.2.2.2.2.2.2.2.2.2.1
  have key : ∀ i j : Fin 8, i < j → -1 ≤ (angOf ω).tg (grp i j) := by
    intro i j hij
    rw [← ip_at hh i j hij]
    have h1 := abs_real_inner_le_norm ((angOf ω).pts i) ((angOf ω).pts j)
    rw [hconf.2 i, hconf.2 j, mul_one] at h1
    exact (abs_le.mp h1).1
  fin_cases g
  · exact key 0 1 (by decide)
  · exact key 2 3 (by decide)
  · exact key 4 5 (by decide)
  · exact key 6 7 (by decide)
  · exact key 0 2 (by decide)
  · exact key 0 3 (by decide)
  · exact key 0 5 (by decide)
  · exact key 0 4 (by decide)
  · exact key 2 7 (by decide)
  · exact key 2 6 (by decide)
  · exact key 0 6 (by decide)
  · exact key 0 7 (by decide)
  · exact key 2 4 (by decide)
  · exact key 2 5 (by decide)
  · exact key 4 6 (by decide)
  · exact key 5 7 (by decide)
  · exact key 4 7 (by decide)
  · exact key 5 6 (by decide)

section
variable (s : St) (cx : Cx) (il ih : ℕ) (cube : Bool) (a : ℕ) (d : Bd)

/-! ## 实数量 -/

/-- 斜率 `σ`。 -/
def kσ : ℝ := (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) / 2 ^ 40
/-- `β`。 -/
def kβ : ℝ := ((bk_beta s cx il ih cube a d : ℕ) : ℝ) / 2 ^ 64
/-- 割在盒上的最小值。 -/
def kCmin : ℝ :=
  (((bk_Cp0 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn0 s cx il ih cube a d : ℕ) -
    (((Nat.sub (bk_Cn1 s cx il ih cube a d) (bk_Cp1 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn2 s cx il ih cube a d) (bk_Cp2 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn3 s cx il ih cube a d) (bk_Cp3 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn4 s cx il ih cube a d) (bk_Cp4 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn5 s cx il ih cube a d) (bk_Cp5 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn6 s cx il ih cube a d) (bk_Cp6 s cx il ih cube a d) : ℕ) : ℝ) +
     ((Nat.sub (bk_Cn7 s cx il ih cube a d) (bk_Cp7 s cx il ih cube a d) : ℕ) : ℝ))) / 2 ^ 150
def kc : ℝ := ((bk_c s cx il ih cube a d : ℕ) : ℝ) / 2 ^ 150
def klo0 : ℝ := (((bk_lo0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ)) / 2 ^ 150
def khi0 : ℝ := (((bk_hi0p s cx il ih cube a d : ℕ) : ℝ) - (bk_S86 s cx il ih cube a d : ℕ)) / 2 ^ 150
def klo1 : ℝ := (((bk_lo1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ)) / 2 ^ 150
def khi1 : ℝ := (((bk_hi1p s cx il ih cube a d : ℕ) : ℝ) - (bk_n1 s cx il ih cube a d : ℕ)) / 2 ^ 150
def ksl : ℝ := (((bk_slP s cx il ih cube a d : ℕ) : ℝ) - (bk_slN s cx il ih cube a d : ℕ)) / 2 ^ 150
def ksh : ℝ := (((bk_shP s cx il ih cube a d : ℕ) : ℝ) - (bk_shN s cx il ih cube a d : ℕ)) / 2 ^ 150
def kM : ℝ := (((bk_mP s cx il ih cube a d : ℕ) : ℝ) - (bk_mN s cx il ih cube a d : ℕ)) / 2 ^ 150
/-- `Σ_g w_g ŷ_g`。 -/
def kSr : ℝ := ∑ g, wR g * yR d a g

lemma kM_eq : kM s cx il ih cube a d =
    max (max (klo0 s cx il ih cube a d - ksl s cx il ih cube a d) (khi0 s cx il ih cube a d - ksh s cx il ih cube a d))
      (max (klo1 s cx il ih cube a d - ksl s cx il ih cube a d) (khi1 s cx il ih cube a d - ksh s cx il ih cube a d)) := by
  unfold kM klo0 khi0 klo1 khi1 ksl ksh
  rw [bk_M_real]
  have hc : (0 : ℝ) ≤ 2 ^ 150 := by positivity
  simp only [← sub_div]
  rw [max_div_div_right hc, max_div_div_right hc, max_div_div_right hc]

lemma kcut (hcut : Nat.add (bk_neg s cx il ih cube a d) (bk_mP s cx il ih cube a d) <
    Nat.add (bk_Cp0 s cx il ih cube a d) (bk_mN s cx il ih cube a d)) :
    kM s cx il ih cube a d < kCmin s cx il ih cube a d - kc s cx il ih cube a d := by
  have h : (((Nat.add (bk_neg s cx il ih cube a d) (bk_mP s cx il ih cube a d)) : ℕ) : ℝ) <
      ((Nat.add (bk_Cp0 s cx il ih cube a d) (bk_mN s cx il ih cube a d) : ℕ) : ℝ) := by exact_mod_cast hcut
  rw [natadd_cast, natadd_cast, bk_neg_real] at h
  unfold kM kCmin kc
  rw [div_sub_div_same, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

lemma kSr_eq : ((bk_S s cx il ih cube a d : ℕ) : ℝ) = 2 ^ 64 * kSr a d := bk_S_real s cx il ih cube a d

lemma kβ_nonneg : 0 ≤ kβ s cx il ih cube a d := by unfold kβ; positivity

lemma kβ_ge (hu : 0 < d.u) : (2 ^ 44 / (d.u : ℝ)) ^ (a - 1) ≤ kβ s cx il ih cube a d := by
  have hua : 0 < Nat.pow d.u (Nat.sub a 1) := Nat.pow_pos hu
  have h := ceil_ge (Nat.shiftLeft 1 (Nat.add (Nat.mul 44 (Nat.sub a 1)) 64)) (Nat.pow d.u (Nat.sub a 1)) hua
  have hb : bk_beta s cx il ih cube a d =
      Nat.div (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 44 (Nat.sub a 1)) 64)) (Nat.sub (Nat.pow d.u (Nat.sub a 1)) 1))
        (Nat.pow d.u (Nat.sub a 1)) := rfl
  unfold kβ; rw [hb]
  rw [natshl_cast] at h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq] at h ⊢
  have huR : (0 : ℝ) < d.u := by exact_mod_cast hu
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  push_cast
  rw [div_pow, pow_add, ← pow_mul]; field_simp

lemma knrm (hn : Nat.mul (Nat.pow d.u a) (bk_nrm s cx il ih cube a d) ≤
    Nat.shiftLeft 1 (Nat.mul (Nat.add 44 d.p) a)) :
    (d.u : ℝ) ^ a * (∑ g, wR g * ((qOf d g : ℝ) ^ (a - 1) * qOf d g)) ≤ 2 ^ ((44 + d.p) * a) := by
  have h : ((Nat.mul (Nat.pow d.u a) (bk_nrm s cx il ih cube a d) : ℕ) : ℝ) ≤
      ((Nat.shiftLeft 1 (Nat.mul (Nat.add 44 d.p) a) : ℕ) : ℝ) := by exact_mod_cast hn
  rw [natmul_cast, natshl_cast, bk_nrm_real] at h
  simp only [Nat.pow_eq, Nat.mul_eq, Nat.add_eq] at h
  push_cast at h ⊢
  linarith

/-! ## 割的下界 -/

lemma kW_ge (hM : M432) {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c) (hb : InBox c ω) (hr : ∀ j, 0 < c.r j) :
    kCmin s cx il ih cube a d + kσ s cx il ih cube a d * Lval cx (xiOf c ω) ≤
      ∑ g, wR g * yR d a g * (angOf ω).tg g := by
  have hξ := xi_mem hb hr
  have wy : ∀ g, 0 ≤ wR g * yR d a g := fun g => mul_nonneg (by unfold wR; positivity) (yR_nonneg d a g)
  have m0 := mul_le_mul_of_nonneg_left (erow_le_0 hM h hb hr) (wy 0)
  have m1 := mul_le_mul_of_nonneg_left (erow_le_1 hM h hb hr) (wy 1)
  have m2 := mul_le_mul_of_nonneg_left (erow_le_2 hM h hb hr) (wy 2)
  have m3 := mul_le_mul_of_nonneg_left (erow_le_3 hM h hb hr) (wy 3)
  have m4 := mul_le_mul_of_nonneg_left (erow_le_4 hM h hb hr) (wy 4)
  have m5 := mul_le_mul_of_nonneg_left (erow_le_5 hM h hb hr) (wy 5)
  have m6 := mul_le_mul_of_nonneg_left (erow_le_6 hM h hb hr) (wy 6)
  have m7 := mul_le_mul_of_nonneg_left (erow_le_7 hM h hb hr) (wy 7)
  have m8 := mul_le_mul_of_nonneg_left (erow_le_8 hM h hb hr) (wy 8)
  have m9 := mul_le_mul_of_nonneg_left (erow_le_9 hM h hb hr) (wy 9)
  have m10 := mul_le_mul_of_nonneg_left (erow_le_10 hM h hb hr) (wy 10)
  have m11 := mul_le_mul_of_nonneg_left (erow_le_11 hM h hb hr) (wy 11)
  have m12 := mul_le_mul_of_nonneg_left (erow_le_12 hM h hb hr) (wy 12)
  have m13 := mul_le_mul_of_nonneg_left (erow_le_13 hM h hb hr) (wy 13)
  have m14 := mul_le_mul_of_nonneg_left (erow_le_14 hM h hb hr) (wy 14)
  have m15 := mul_le_mul_of_nonneg_left (erow_le_15 hM h hb hr) (wy 15)
  have m16 := mul_le_mul_of_nonneg_left (erow_le_16 hM h hb hr) (wy 16)
  have m17 := mul_le_mul_of_nonneg_left (erow_le_17 hM h hb hr) (wy 17)
  have p1 := pair_xi (bk_Cp1 s cx il ih cube a d) (bk_Cn1 s cx il ih cube a d) (hξ 0)
  have p2 := pair_xi (bk_Cp2 s cx il ih cube a d) (bk_Cn2 s cx il ih cube a d) (hξ 1)
  have p3 := pair_xi (bk_Cp3 s cx il ih cube a d) (bk_Cn3 s cx il ih cube a d) (hξ 2)
  have p4 := pair_xi (bk_Cp4 s cx il ih cube a d) (bk_Cn4 s cx il ih cube a d) (hξ 3)
  have p5 := pair_xi (bk_Cp5 s cx il ih cube a d) (bk_Cn5 s cx il ih cube a d) (hξ 4)
  have p6 := pair_xi (bk_Cp6 s cx il ih cube a d) (bk_Cn6 s cx il ih cube a d) (hξ 5)
  have p7 := pair_xi (bk_Cp7 s cx il ih cube a d) (bk_Cn7 s cx il ih cube a d) (hξ 6)
  have hid : (((bk_Cp0 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn0 s cx il ih cube a d : ℕ) +
      (((bk_Cp1 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn1 s cx il ih cube a d : ℕ)) * xiOf c ω 0 +
      (((bk_Cp2 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn2 s cx il ih cube a d : ℕ)) * xiOf c ω 1 +
      (((bk_Cp3 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn3 s cx il ih cube a d : ℕ)) * xiOf c ω 2 +
      (((bk_Cp4 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn4 s cx il ih cube a d : ℕ)) * xiOf c ω 3 +
      (((bk_Cp5 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn5 s cx il ih cube a d : ℕ)) * xiOf c ω 4 +
      (((bk_Cp6 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn6 s cx il ih cube a d : ℕ)) * xiOf c ω 5 +
      (((bk_Cp7 s cx il ih cube a d : ℕ) : ℝ) - (bk_Cn7 s cx il ih cube a d : ℕ)) * xiOf c ω 6) / 2 ^ 150 =
      (wR 0 * yR d a 0 * rowVal (E0_c s) (E0_0 s) B B B B B B (xiOf c ω) +
       wR 1 * yR d a 1 * rowVal (E1_c s) B (E1_1 s) B B B B B (xiOf c ω) +
       wR 2 * yR d a 2 * rowVal (E2_c s) B B (E2_2 s) B B B B (xiOf c ω) +
       wR 3 * yR d a 3 * rowVal (E3_c s) B B B (E3_3 s) B B B (xiOf c ω) +
       wR 4 * yR d a 4 * rowVal (E4_c s) (E4_0 s) (E4_1 s) B B (E4_4 s) (E4_5 s) (E4_6 s) (xiOf c ω) +
       wR 5 * yR d a 5 * rowVal (E5_c s) (E5_0 s) (E5_1 s) B B (E5_4 s) (E5_5 s) (E5_6 s) (xiOf c ω) +
       wR 6 * yR d a 6 * rowVal (E6_c s) (E6_0 s) B (E6_2 s) B (E6_4 s) B B (xiOf c ω) +
       wR 7 * yR d a 7 * rowVal (E7_c s) (E7_0 s) B (E7_2 s) B (E7_4 s) B B (xiOf c ω) +
       wR 8 * yR d a 8 * rowVal (E8_c s) B (E8_1 s) B (E8_3 s) B B (E8_6 s) (xiOf c ω) +
       wR 9 * yR d a 9 * rowVal (E9_c s) B (E9_1 s) B (E9_3 s) B B (E9_6 s) (xiOf c ω) +
       wR 10 * yR d a 10 * rowVal (E10_c s) (E10_0 s) B B (E10_3 s) (E10_4 s) (E10_5 s) B (xiOf c ω) +
       wR 11 * yR d a 11 * rowVal (E11_c s) (E11_0 s) B B (E11_3 s) (E11_4 s) (E11_5 s) B (xiOf c ω) +
       wR 12 * yR d a 12 * rowVal (E12_c s) B (E12_1 s) (E12_2 s) B B (E12_5 s) (E12_6 s) (xiOf c ω) +
       wR 13 * yR d a 13 * rowVal (E13_c s) B (E13_1 s) (E13_2 s) B B (E13_5 s) (E13_6 s) (xiOf c ω) +
       wR 14 * yR d a 14 * rowVal (E14_c s) B B (E14_2 s) (E14_3 s) B (E14_5 s) B (xiOf c ω) +
       wR 15 * yR d a 15 * rowVal (E15_c s) B B (E15_2 s) (E15_3 s) B (E15_5 s) B (xiOf c ω) +
       wR 16 * yR d a 16 * rowVal (E16_c s) B B (E16_2 s) (E16_3 s) B (E16_5 s) B (xiOf c ω) +
       wR 17 * yR d a 17 * rowVal (E17_c s) B B (E17_2 s) (E17_3 s) B (E17_5 s) B (xiOf c ω)) -
      kσ s cx il ih cube a d * Lval cx (xiOf c ω) := by
    rw [bk_C0_real, bk_C1_real, bk_C2_real, bk_C3_real, bk_C4_real, bk_C5_real, bk_C6_real, bk_C7_real,
      bk_E0_real, bk_E1_real, bk_E2_real, bk_E3_real, bk_E4_real, bk_E5_real, bk_E6_real, bk_E7_real]
    unfold Lval kσ rowVal
    simp only [toR_B]
    ring
  rw [sum18]
  unfold kCmin
  linarith

lemma kσ_pos_iff : 0 < kσ s cx il ih cube a d ↔ bk_sn s cx il ih cube a d < bk_sp s cx il ih cube a d := by
  unfold kσ
  constructor
  · intro h
    by_contra hc
    have h1 : ((bk_sp s cx il ih cube a d : ℕ) : ℝ) ≤ (bk_sn s cx il ih cube a d : ℕ) := by exact_mod_cast not_lt.mp hc
    have : (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) / 2 ^ 40 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · intro h
    have h1 : ((bk_sn s cx il ih cube a d : ℕ) : ℝ) < (bk_sp s cx il ih cube a d : ℕ) := by exact_mod_cast h
    exact div_pos (by linarith) (by positivity)

lemma kσ_neg_iff : kσ s cx il ih cube a d < 0 ↔ bk_sp s cx il ih cube a d < bk_sn s cx il ih cube a d := by
  unfold kσ
  constructor
  · intro h
    by_contra hc
    have h1 : ((bk_sn s cx il ih cube a d : ℕ) : ℝ) ≤ (bk_sp s cx il ih cube a d : ℕ) := by exact_mod_cast not_lt.mp hc
    have : 0 ≤ (((bk_sp s cx il ih cube a d : ℕ) : ℝ) - (bk_sn s cx il ih cube a d : ℕ)) / 2 ^ 40 :=
      div_nonneg (by linarith) (by positivity)
    linarith
  · intro h
    have h1 : ((bk_sp s cx il ih cube a d : ℕ) : ℝ) < (bk_sn s cx il ih cube a d : ℕ) := by exact_mod_cast h
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma ksl_le : ksl s cx il ih cube a d ≤ kσ s cx il ih cube a d * htR il := by
  have hdl : (0 : ℝ) < hd il := by exact_mod_cast hd_pos il
  have := bk_sl_le s cx il ih cube a d
  unfold ksl kσ htR; rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := this
    _ = _ := by field_simp

lemma ksh_le : ksh s cx il ih cube a d ≤ kσ s cx il ih cube a d * htR ih := by
  have hdh : (0 : ℝ) < hd ih := by exact_mod_cast hd_pos ih
  have := bk_sh_le s cx il ih cube a d
  unfold ksh kσ htR; rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := this
    _ = _ := by field_simp

lemma ksl_le_min (hσ : 0 < kσ s cx il ih cube a d) :
    ksl s cx il ih cube a d ≤ kσ s cx il ih cube a d * (((cx.minP : ℝ) - cx.minN) / 2 ^ 110) := by
  have h1 := bk_sl_le_min s cx il ih cube a d ((kσ_pos_iff s cx il ih cube a d).mp hσ)
  unfold ksl kσ; rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h1
    _ = _ := by field_simp

lemma kc_ge (hσ : kσ s cx il ih cube a d < 0) :
    -kσ s cx il ih cube a d * (((cx.maxP : ℝ) - cx.maxN) / 2 ^ 110 - htR ih) ≤ kc s cx il ih cube a d := by
  have hdh : (0 : ℝ) < hd ih := by exact_mod_cast hd_pos ih
  have hcg := bk_c_ge s cx il ih cube a d ((kσ_neg_iff s cx il ih cube a d).mp hσ)
  unfold kc kσ htR
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hcg
  field_simp; ring

lemma kσ_flat (hf : bk_flat s cx il ih cube a d = true) : kσ s cx il ih cube a d = 0 := by
  obtain ⟨h1, h2⟩ := bk_flat_zero s cx il ih cube a d hf
  unfold kσ; rw [h1, h2]; simp

lemma kend0 (hβ0 : 0 ≤ kβ s cx il ih cube a d) (ha5 : 5 ≤ a) (ha64 : a ≤ 64) (hil : 17 ≤ il) (hlh : il ≤ ih)
    (hih : ih ≤ 69) :
    supportPower a (kSr a d) (kβ s cx il ih cube a d) (htR il) 1 ≤ klo0 s cx il ih cube a d ∧
    supportPower a (kSr a d) (kβ s cx il ih cube a d) (htR ih) 1 ≤ khi0 s cx il ih cube a d := by
  have hS := kSr_eq s cx il ih cube a d
  have hS86 := bk_S86_real s cx il ih cube a d
  constructor
  · refine (end_one ha5 ha64 hil (by omega) hβ0).trans (le_of_eq ?_)
    unfold klo0 kβ; rw [bk_lo0p_real, hS86, hS]; ring
  · refine (end_one ha5 ha64 (by omega) hih hβ0).trans (le_of_eq ?_)
    unfold khi0 kβ; rw [bk_hi0p_real, hS86, hS]; ring

lemma kend (hβ0 : 0 ≤ kβ s cx il ih cube a d) (ha5 : 5 ≤ a) (ha64 : a ≤ 64) (hil : 17 ≤ il)
    (hlh : il ≤ ih) (hih : ih ≤ 69)
    (hbnd : bk_inf s cx il ih cube a d = true ∨ (a ≤ d.b ∧ d.b ≤ 64)) {k : ℕ} (hak : a ≤ k)
    (hkb : d.b = 0 ∨ k ≤ d.b) :
    ∃ rlo : ℝ, 0 ≤ rlo ∧ rlo ≤ (a : ℝ) / k ∧
      supportPower a (kSr a d) (kβ s cx il ih cube a d) (htR il) rlo ≤ klo1 s cx il ih cube a d ∧
      supportPower a (kSr a d) (kβ s cx il ih cube a d) (htR ih) rlo ≤ khi1 s cx il ih cube a d := by
  have ha0 : 0 < a := by omega
  have hS := kSr_eq s cx il ih cube a d
  have hS86 := bk_S86_real s cx il ih cube a d
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  have hdl : (0 : ℝ) < hd il := by exact_mod_cast hd_pos il
  have hdh : (0 : ℝ) < hd ih := by exact_mod_cast hd_pos ih
  by_cases hb0 : d.b = 0
  · obtain ⟨l1, h1⟩ := bk_inf_lo1 s cx il ih cube a d hb0
    have hn1 : ((bk_n1 s cx il ih cube a d : ℕ) : ℝ) = 0 := by
      rw [bk_inf_n1 s cx il ih cube a d hb0 ha0]; rfl
    refine ⟨0, le_rfl, by positivity, ?_, ?_⟩
    · rw [end_zero]; unfold klo1; rw [hn1, sub_zero, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) l1
      rw [hS86, hS]; unfold htR; ring
    · rw [end_zero]; unfold khi1; rw [hn1, sub_zero, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h1
      rw [hS86, hS]; unfold htR; ring
  · have hbk : k ≤ d.b := hkb.resolve_left hb0
    have hbR : (0 : ℝ) < d.b := by exact_mod_cast (by omega : 0 < d.b)
    have hab : a ≤ d.b := le_trans hak hbk
    have hb64 : d.b ≤ 64 := by
      rcases hbnd with hi | ⟨_, h2⟩
      · unfold bk_inf at hi; exact absurd (Nat.eq_of_beq_eq_true hi) hb0
      · exact h2
    have hle : (a : ℝ) / d.b ≤ (a : ℝ) / k := by
      apply div_le_div_of_nonneg_left haR.le hkR; exact_mod_cast hbk
    rcases eq_or_lt_of_le hab with heq | hlt
    · obtain ⟨e1, e2, e3⟩ := bk_eq_1 s cx il ih cube a d heq.symm ha0
      have hone : (a : ℝ) / d.b = 1 := by rw [← heq]; exact div_self haR.ne'
      obtain ⟨h0, h1⟩ := kend0 s cx il ih cube a d hβ0 ha5 ha64 hil hlh hih
      refine ⟨1, by norm_num, by rw [← hone]; exact hle, h0.trans (le_of_eq ?_), h1.trans (le_of_eq ?_)⟩
      · unfold klo0 klo1; rw [e1, e3]
      · unfold khi0 khi1; rw [e2, e3]
    · obtain ⟨f1, f2, f3⟩ := bk_fin_1 s cx il ih cube a d hlt
      have g1 := end_ratio ha5 hab hb64 hil (by omega) hβ0 (S := kSr a d)
      have g2 := end_ratio ha5 hab hb64 (by omega) hih hβ0 (S := kSr a d)
      rw [hS86, hS] at f1 f2 f3
      refine ⟨(a : ℝ) / d.b, by positivity, hle, ?_, ?_⟩
      · refine g1.trans ?_
        unfold klo1 kβ htR
        rw [le_div_iff₀ (by positivity)]
        have e : (kSr a d * ((hn il : ℝ) / hd il - (a : ℝ) / d.b * (1 + (hn il : ℝ) / hd il)) +
            (bk_beta s cx il ih cube a d : ℕ) / 2 ^ 64 * ((a : ℝ) / d.b) * (gridAt il a d.b : ℕ) / 2 ^ 44) * 2 ^ 150 =
            2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * a * (gridAt il a d.b : ℕ) / d.b +
              2 ^ 86 * (2 ^ 64 * kSr a d) * hn il * (d.b - a) / (hd il * d.b) -
              2 ^ 86 * (2 ^ 64 * kSr a d) * a / d.b := by
          field_simp; ring
        rw [e]; linarith
      · refine g2.trans ?_
        unfold khi1 kβ htR
        rw [le_div_iff₀ (by positivity)]
        have e : (kSr a d * ((hn ih : ℝ) / hd ih - (a : ℝ) / d.b * (1 + (hn ih : ℝ) / hd ih)) +
            (bk_beta s cx il ih cube a d : ℕ) / 2 ^ 64 * ((a : ℝ) / d.b) * (gridAt ih a d.b : ℕ) / 2 ^ 44) * 2 ^ 150 =
            2 ^ 42 * (bk_beta s cx il ih cube a d : ℕ) * a * (gridAt ih a d.b : ℕ) / d.b +
              2 ^ 86 * (2 ^ 64 * kSr a d) * hn ih * (d.b - a) / (hd ih * d.b) -
              2 ^ 86 * (2 ^ 64 * kSr a d) * a / d.b := by
          field_simp; ring
        rw [e]; linarith

end

/-- 斜率情形的抽象判别。 -/
lemma case_abs {σ c sl hl hh v L Lmin Lmax : ℝ} (hc0 : 0 ≤ c) (hslm : 0 < σ → sl ≤ σ * Lmin)
    (hcneg : σ < 0 → -σ * (Lmax - hh) ≤ c) (hLmin : Lmin ≤ L) (hLmax : L ≤ Lmax)
    (hvE : v = max hl (min (1 / 3) L)) (hhh : hh = 1 / 3 ∨ Lmax ≤ hh) (hh3 : hh ≤ 1 / 3) :
    σ * (v - L) ≤ c ∨ (v = hl ∧ sl ≤ σ * L) := by
  rcases lt_or_ge L hl with hLl | hLl
  · have hvl : v = hl := by rw [hvE]; exact max_eq_left ((min_le_right _ _).trans hLl.le)
    rcases lt_or_ge 0 σ with hσ | hσ
    · exact Or.inr ⟨hvl, (hslm hσ).trans (mul_le_mul_of_nonneg_left hLmin hσ.le)⟩
    · left; rw [hvl]; nlinarith
  · left
    have hvL' : v ≤ L := by rw [hvE]; exact max_le hLl (min_le_right _ _)
    rcases lt_or_ge σ 0 with hσ | hσ
    · rcases le_or_gt L (1 / 3) with hL3 | hL3
      · have : L ≤ v := by rw [hvE]; exact le_max_of_le_right (le_min hL3 le_rfl)
        nlinarith
      · have hv3 : 1 / 3 ≤ v := by rw [hvE]; exact le_max_of_le_right (le_min le_rfl hL3.le)
        rcases hhh with h1 | h1
        · have h2 := hcneg hσ
          have : L - v ≤ Lmax - hh := by rw [h1]; linarith
          nlinarith
        · linarith
    · nlinarith

/-! ## 一个次数段 -/

/-- 一个次数段的可靠性。 -/
theorem band_sound (hM430 : M430) (hM431 : M431) (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ}
    (h : InAp s c) (hb : InBox c ω) (hr : ∀ j, 0 < c.r j) (hh : Hyp ω)
    {cx : Cx} (hcx : CxMM cx) {il ih : ℕ} {cube : Bool} {a : ℕ} {d : Bd}
    (hok : bandOK s cx il ih cube a d = true)
    (hil : 17 ≤ il) (hlh : il ≤ ih) (hih : ih ≤ 69)
    {v : ℝ} (hv : htR il ≤ v ∧ v ≤ htR ih)
    (hvL : bk_flat s cx il ih cube a d = false →
      v = max (htR il) (min (1 / 3) (Lval cx (xiOf c ω))) ∧
      (ih ≠ 69 → ((cx.maxP : ℝ) - cx.maxN) / 2 ^ 110 ≤ htR ih))
    {k : ℕ} (hak : a ≤ k) (hkb : d.b = 0 ∨ k ≤ d.b) :
    squareEnergy (fun t => (1 + t) ^ k) v ≤ ∑ g, wR g * (1 + (angOf ω).tg g) ^ k := by
  rw [bandOK_eq] at hok
  unfold bandOK' at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, ble_true, blt_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu0, hu1⟩, ha5⟩, ha64⟩, hbnd⟩, hnrm⟩, hcut⟩ := hok
  have ha1 : 1 < a := by omega
  have hbl := htR_bounds hil (by omega : il ≤ 69)
  have hbh := htR_bounds (by omega : 17 ≤ ih) hih
  have hmono := htR_mono hlh hih
  have hv0 : 0 ≤ v := by linarith [hbl.1, hv.1]
  have hβ0 := kβ_nonneg s cx il ih cube a d
  have hβ := beta_bound ha1 d hu0 (knrm s cx il ih cube a d hnrm) (kβ_ge s cx il ih cube a d hu0)
  have hc0 : 0 ≤ kc s cx il ih cube a d := by unfold kc; positivity
  have hcase : kσ s cx il ih cube a d * (v - Lval cx (xiOf c ω)) ≤ kc s cx il ih cube a d ∨
      (v = htR il ∧ ksl s cx il ih cube a d ≤ kσ s cx il ih cube a d * Lval cx (xiOf c ω)) := by
    cases hf : bk_flat s cx il ih cube a d
    · obtain ⟨hvE, hLmax⟩ := hvL hf
      have hLb := Lval_bounds hcx (xi_mem hb hr)
      have hhh : htR ih = 1 / 3 ∨ ((cx.maxP : ℝ) - cx.maxN) / 2 ^ 110 ≤ htR ih := by
        by_cases h69 : ih = 69
        · left; rw [h69, htR_69]
        · right; exact hLmax h69
      exact case_abs hc0 (ksl_le_min s cx il ih cube a d) (kc_ge s cx il ih cube a d) hLb.1 hLb.2 hvE hhh hbh.2
    · left
      rw [kσ_flat s cx il ih cube a d hf, zero_mul]; exact hc0
  obtain ⟨hlo0, hhi0⟩ := kend0 s cx il ih cube a d hβ0 ha5 ha64 hil hlh hih
  obtain ⟨rlo, hr0, hrr, hlo1, hhi1⟩ := kend s cx il ih cube a d hβ0 ha5 ha64 hil hlh hih hbnd hak hkb
  have hr1 : (a : ℝ) / k ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast hak
  have hW := kW_ge s cx il ih cube a d hM h hb hr
  have hcutR := kcut s cx il ih cube a d hcut
  rw [kM_eq] at hcutR
  by_contra hfail
  have hfb := fail_bound hM430 ha1 hak hv0 (angOf ω).tg (yR d a) (tg_ge hh) (yR_nonneg d a) hβ
    (lt_of_not_ge hfail)
  have key := cut_real hM431 ha1 hβ0 (by linarith [hbl.1]) hmono hbh.2 hv hr0 hrr hr1
    hlo0 hhi0 hlo1 hhi1 (ksl_le s cx il ih cube a d) (ksh_le s cx il ih cube a d) hc0 hcase hW hfb
  linarith

end Sphere.Work.M723
