import SphereWork.M723.BandSound

/-!
# M723：比较叶的可靠性

`bandsOK` 逐段覆盖从 5 起的全部次数（第 6 类止于 63）。第 5 类叶用 M429 的高度上界与 M428 的截断高度
推出 `compareFromFive`；第 6 类叶在 `v = max 0.282 h_*` 处比较五至六十三次。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G

lemma ctr_pos (s : St) : ∀ j, 0 < (ctrOf s).r j := by
  intro j; simp only [ctrOf]; rw [rad_nat]; have := Rr_le j
  have : 0 < Rr j := by fin_cases j <;> decide
  positivity

lemma innerHeight_eq (X : Points 8) : innerHeight X = hStar X := rfl

lemma innerHeight_le (X : Points 8) : innerHeight X ≤ 1 / 3 := by
  unfold innerHeight; linarith [Real.sqrt_nonneg ((‖∑ i, X i‖ ^ 2 + frameError X) / 96)]

/-- 次数段序列覆盖从起点到 `stop`（`0` 为无穷）的全部次数。 -/
theorem bands_sound (hM430 : M430) (hM431 : M431) (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ}
    (h : InAp s c) (hb : InBox c ω) (hr : ∀ j, 0 < c.r j) (hh : Hyp ω)
    {cx : Cx} (hcx : CxMM cx) {il ih : ℕ} {cube : Bool}
    (hil : 17 ≤ il) (hlh : il ≤ ih) (hih : ih ≤ 69)
    {v : ℝ} (hv : htR il ≤ v ∧ v ≤ htR ih)
    (hvL : (cube || Nat.beq il ih) = false →
      v = max (htR il) (min (1 / 3) (Lval cx (xiOf c ω))) ∧
      (ih ≠ 69 → ((cx.maxP : ℝ) - cx.maxN) / 2 ^ 110 ≤ htR ih)) (stop : ℕ) :
    ∀ (n P a : ℕ), bandsOK s cx il ih cube stop n P a = true → ∀ k, a ≤ k → (stop = 0 ∨ k ≤ stop) →
      squareEnergy (fun t => (1 + t) ^ k) v ≤ ∑ g, wR g * (1 + (angOf ω).tg g) ^ k := by
  intro n
  induction n with
  | zero => intro P a hok; simp [bandsOK] at hok
  | succ n ihn =>
    intro P a hok k hak hks
    simp only [bandsOK, Bool.and_eq_true] at hok
    obtain ⟨hband, hrest⟩ := hok
    by_cases hkb : (readBand P).1.b = 0 ∨ k ≤ (readBand P).1.b
    · exact band_sound hM430 hM431 hM h hb hr hh hcx hband hil hlh hih hv hvL hak hkb
    · push_neg at hkb
      obtain ⟨hb0, hbk⟩ := hkb
      rcases n with _ | n
      · have h00 : Nat.beq 0 0 = true := rfl
        simp only [h00, Bool.cond_true] at hrest
        have := Nat.eq_of_beq_eq_true hrest
        rcases hks with hs | hs <;> omega
      · have hn0 : Nat.beq (n + 1) 0 = false := rfl
        simp only [hn0, Bool.cond_false, Bool.and_eq_true] at hrest
        obtain ⟨_, hrec⟩ := hrest
        exact ihn _ _ hrec k (by simp only [Nat.add_eq]; omega) hks

/-- 第 5 类比较叶。 -/
theorem cmp_sound (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) (hM : M432)
    {s : St} (hv : Valid s) (hρ : rhoOK s = true) {hint : Bool} {P : ℕ}
    (hc : cmpOK s hint false P = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    compareFromFive (angOf ω).pts := by
  have h := inAp_of hv hρ
  have hr := ctr_pos s
  unfold cmpOK at hc
  generalize readHd P = hdr at hc
  simp only [Bool.and_eq_true, Bool.cond_false, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hnr, hle⟩, ⟨⟨⟨h17, h60⟩, h69⟩, hmax⟩⟩, hbands⟩ := hc
  rw [ble_true] at hle h17 h60 h69
  have hL := height_le hM429 hM h hb hr hh hint hdr hnr
  set L := Lval (mkCx s hint hdr) (xiOf (ctrOf s) ω) with hLdef
  have hbl := htR_bounds h17 (by omega : hdr.il ≤ 69)
  have hd2 : htR hdr.il ≤ 0.325 := by
    rw [htR_lt _ (by omega)]
    have : (hdr.il : ℝ) ≤ 60 := by exact_mod_cast h60
    rw [div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨hw, hk⟩ := hM428 (angOf ω).pts (htR hdr.il) L (by linarith [hbl.1]) hd2 hL
  set v := max (htR hdr.il) (min (1 / 3) L) with hvdef
  have hbh := htR_bounds (by omega : 17 ≤ hdr.ih) h69
  have hmono := htR_mono hle h69
  have hLmax : hdr.ih ≠ 69 →
      (((mkCx s hint hdr).maxP : ℝ) - (mkCx s hint hdr).maxN) / 2 ^ 110 ≤ htR hdr.ih := by
    intro hne
    have hb69 : Nat.beq hdr.ih 69 = false := beq_false hne
    rcases hmax with h1 | h1
    · rw [hb69] at h1; exact absurd h1 (by decide)
    · rw [ble_true] at h1
      have h2 : ((Nat.mul (mkCx s hint hdr).maxP (hd hdr.ih) : ℕ) : ℝ) ≤
          ((Nat.add (Nat.mul (mkCx s hint hdr).maxN (hd hdr.ih)) (Nat.shiftLeft (hn hdr.ih) 110) : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [natmul_cast, natadd_cast, natmul_cast, natshl_cast] at h2
      have hdh : (0 : ℝ) < hd hdr.ih := by exact_mod_cast hd_pos hdr.ih
      unfold htR
      rw [div_le_div_iff₀ (by positivity) hdh]
      linarith
  have hLb := Lval_bounds (mkCx_mm s hint hdr) (xi_mem hb hr)
  have hvr : htR hdr.il ≤ v ∧ v ≤ htR hdr.ih := by
    refine ⟨le_max_left _ _, max_le hmono ?_⟩
    by_cases h69' : hdr.ih = 69
    · rw [h69', htR_69]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (hLb.2.trans (hLmax h69'))
  have hcmp := bands_sound hM430 hM431 hM h hb hr hh (mkCx_mm s hint hdr) h17 hle h69 hvr
    (fun _ => ⟨rfl, hLmax⟩) 0 _ _ _ hbands
  have hv0 : 0 ≤ v := by linarith [hbl.1, hvr.1]
  have hv1 : v ≤ 1 := by linarith [hbh.2, hvr.2]
  refine ⟨min 0.325 v, le_min (by norm_num) (by linarith [hbl.1, hvr.1]), min_le_left _ _, ?_⟩
  intro n hn5
  rw [innerHeight_eq]
  calc shiftSum (antiprism (max (min 0.325 v) (hStar (angOf ω).pts))) n
      ≤ shiftSum (antiprism v) n := hk n hn5
    _ = squareEnergy (fun t => (1 + t) ^ n) v := shiftSum_antiprism hv0 hv1 n
    _ ≤ ∑ g, wR g * (1 + (angOf ω).tg g) ^ n := hcmp n hn5 (Or.inl rfl)
    _ = shiftSum (angOf ω).pts n := (shiftSum_groups hh n).symm

/-- 第 6 类比较叶的比较部分。 -/
theorem cube_cmp_sound (hM430 : M430) (hM431 : M431) (hM : M432)
    {s : St} (hv : Valid s) (hρ : rhoOK s = true) {hint : Bool} {P : ℕ}
    (hc : cmpOK s hint true P = true) {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    cubeOK s = true ∧ ∀ n : ℕ, 5 ≤ n → n < 64 →
      shiftSum (antiprism (max 0.282 (innerHeight (angOf ω).pts))) n ≤ shiftSum (angOf ω).pts n := by
  have h := inAp_of hv hρ
  have hr := ctr_pos s
  unfold cmpOK at hc
  generalize readHd P = hdr at hc
  simp only [Bool.and_eq_true, Bool.cond_true] at hc
  obtain ⟨⟨⟨hnr, hle⟩, ⟨⟨h17, h69⟩, hcube⟩⟩, hbands⟩ := hc
  have e17 : hdr.il = 17 := Nat.eq_of_beq_eq_true h17
  have e69 : hdr.ih = 69 := Nat.eq_of_beq_eq_true h69
  refine ⟨hcube, ?_⟩
  set v := max 0.282 (innerHeight (angOf ω).pts) with hvdef
  have hvr : htR hdr.il ≤ v ∧ v ≤ htR hdr.ih := by
    rw [e17, e69, htR_69, htR_lt 17 (by norm_num)]
    refine ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (innerHeight_le _)⟩
  have hcmp := bands_sound hM430 hM431 hM h hb hr hh (mkCx_mm s hint hdr) (by omega) (by omega) (by omega)
    hvr (fun hf => by simp at hf) 63 _ _ _ hbands
  have hv0 : 0 ≤ v := le_trans (by norm_num) (le_max_left _ _)
  have hv1 : v ≤ 1 := max_le (by norm_num) ((innerHeight_le _).trans (by norm_num))
  intro n hn5 hn64
  calc shiftSum (antiprism v) n = squareEnergy (fun t => (1 + t) ^ n) v := shiftSum_antiprism hv0 hv1 n
    _ ≤ ∑ g, wR g * (1 + (angOf ω).tg g) ^ n := hcmp n hn5 (Or.inr (by omega))
    _ = shiftSum (angOf ω).pts n := (shiftSum_groups hh n).symm

end Sphere.Work.M723
