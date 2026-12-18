import SphereWork.M723.Region

/-!
# M723：第 3 类叶的可靠性

把 `k3ok` 的自然数判据转成 `large_real`、`sm_real` 的实数前提（比例 `W = U64 = 2^64`）。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G

lemma U64_real : ((U64 : ℕ) : ℝ) = 2 ^ 64 := by rw [U64_nat]; push_cast; ring

lemma U64_pos : (0 : ℝ) < (U64 : ℕ) := by rw [U64_real]; positivity

/-- 前四个余弦小于一。 -/
lemma cos_lt_one_of {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : cos t < 1 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1 h0
  rwa [cos_zero] at this

lemma hyp_cos_lt {ω : Fin 7 → ℝ} (hh : Hyp ω) :
    cos (ω 0) < 1 ∧ cos (ω 2) < 1 ∧ cos (ω 3) < 1 := by
  obtain ⟨h0, h01, h1, h2, h2', h3, h3', -⟩ := hh
  have hθ := θd_pos; have hp := pi_pos
  exact ⟨cos_lt_one_of (by linarith) (by linarith), cos_lt_one_of (by linarith) (by linarith),
    cos_lt_one_of (by linarith) (by linarith)⟩

/-- 下界 `X ∸ B` 与上界 `Y ∸ B` 夹住 `c · W`。 -/
lemma clamp_real {X Y : ℕ} {c : ℝ} (hX : B < X) (h1 : toR X ≤ c) (h2 : c ≤ toR Y) :
    ((Nat.sub X B : ℕ) : ℝ) ≤ c * (U64 : ℕ) ∧ c * (U64 : ℕ) ≤ ((Nat.sub Y B : ℕ) : ℝ) := by
  rw [U64_real, subB_real hX]
  exact ⟨by nlinarith, (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (subB_ge Y)⟩

lemma subB_pos {X : ℕ} (hX : B < X) : (0 : ℝ) < ((Nat.sub X B : ℕ) : ℝ) := by
  have : 0 < Nat.sub X B := by simp only [Nat.sub_eq]; omega
  exact_mod_cast this

/-- 第 3 类叶。 -/
theorem k3_sound {s : St} (hv : Valid s) (hρ : rhoOK s = true) {large : Bool} (hk : k3ok s large = true)
    {ω : Fin 7 → ℝ} (hb : InBox (ctrOf s) ω) (hh : Hyp ω) :
    fourCriticalRegion (cos (ω 0)) (cos (ω 1)) (cos (ω 2)) (cos (ω 3)) (ω 4) (angOf ω).y (angOf ω).z := by
  obtain ⟨la, ha⟩ := cos_l_bd hv hρ hb
  obtain ⟨lm, hm⟩ := cos_m_bd hv hρ hb
  obtain ⟨lp, hp⟩ := cos_p_bd hv hρ hb
  obtain ⟨lq, hq⟩ := cos_q_bd hv hρ hb
  obtain ⟨ca1, cu1, cv1⟩ := hyp_cos_lt hh
  have hW := U64_pos
  have ex := ang_x hb hh
  have ed := ang_d hb
  have ey := ang_y hv hb
  have ef := ang_f hb
  have ez := ang_z hv hb
  rw [← U64_real] at ex ed ey ef ez
  have ed' : |(angOf ω).y - ω 4| * (U64 : ℕ) ≤ (d1 s : ℝ) := by
    have : (angOf ω).y - ω 4 = ω 5 := by simp only [angOf, Ang.y]; ring
    rw [this]; exact ed
  have ef' : |(angOf ω).z - (angOf ω).y| * (U64 : ℕ) ≤ (f1 s : ℝ) := by
    have : (angOf ω).z - (angOf ω).y = ω 6 := by simp only [angOf, Ang.y, Ang.z]; ring
    rw [this]; exact ef
  unfold k3ok at hk
  generalize lol s = Lo0 at hk la
  generalize lom s = Lo1 at hk lm
  generalize lop s = Lo2 at hk lp
  generalize loq s = Lo3 at hk lq
  generalize hil s = Hi0 at hk ha
  generalize him s = Hi1 at hk hm
  generalize hip s = Hi2 at hk hp
  generalize hiq s = Hi3 at hk hq
  generalize x1 s = X1 at hk ex
  generalize d1 s = D1 at hk ed'
  generalize y1 s = Y1 at hk ey
  generalize f1 s = F1 at hk ef'
  generalize z1 s = Z1 at hk ez
  simp only [Bool.and_eq_true, blt_true] at hk
  obtain ⟨⟨⟨⟨pl, pm⟩, pp⟩, pq⟩, hrest⟩ := hk
  have hA := clamp_real pl la ha
  have hB := clamp_real pm lm hm
  have hU := clamp_real pp lp hp
  have hV := clamp_real pq lq hq
  have pA := subB_pos pl
  have pB := subB_pos pm
  have pU := subB_pos pp
  have pV := subB_pos pq
  generalize Nat.sub Lo0 B = A0 at hrest hA pA
  generalize Nat.sub Lo1 B = B0 at hrest hB pB
  generalize Nat.sub Lo2 B = U0 at hrest hU pU
  generalize Nat.sub Lo3 B = V0 at hrest hV pV
  generalize Nat.sub Hi0 B = A1 at hrest hA
  generalize Nat.sub Hi1 B = B1 at hrest hB
  generalize Nat.sub Hi2 B = U1 at hrest hU
  generalize Nat.sub Hi3 B = V1 at hrest hV
  clear la ha lm hm lp hp lq hq
  cases large
  · rw [Bool.cond_false] at hrest
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hrest
    have c1n := blt_true.mp c1
    have c1r : (B1 : ℝ) < A0 := Nat.cast_lt.mpr c1n
    have e1 : B0 ≤ A1 := by
      have : (B0 : ℝ) ≤ A1 := (hB.1.trans hB.2).trans (c1r.le.trans (hA.1.trans hA.2))
      exact_mod_cast this
    have e2 : B1 ≤ A0 := c1n.le
    have r2 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c2)
    have r3 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c3)
    have r4 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c4)
    have r5 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c5)
    have r6 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c6)
    have r7 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c7)
    have r8 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c8)
    simp only [natmul_cast, natadd_cast, natmin_cast, natmax_cast, ndist_cast, natsub_cast e1,
      natsub_cast e2, Nat.cast_ofNat] at r2 r3 r4 r5 r6 r7 r8
    exact sm_real hW hA hB hU hV pA pB pU pV ex ed' ey ef' ez ca1 cu1 cv1 c1r r2 r3 r4 r5 r6 r7 r8
  · rw [Bool.cond_true] at hrest
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := hrest
    have r1 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c1)
    have r2 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c2)
    have r3 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c3)
    have r4 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c4)
    have r5 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c5)
    have r6 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c6)
    have r7 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c7)
    have r8 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c8)
    have r9 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c9)
    have r10 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c10)
    have r11 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c11)
    have r12 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c12)
    have r13 := (Nat.cast_le (α := ℝ)).mpr (ble_true.mp c13)
    simp only [natmul_cast, natadd_cast, natmin_cast, natmax_cast, ndist_cast, Nat.cast_ofNat]
      at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
    exact large_real hW hA hB hU hV pA pB pU pV ex ed' ey ef' ez ca1 cu1 cv1 r1 r2 r3 r4 r5 r6 r7 r8 r9
      r10 r11 r12 r13

end Sphere.Work.M723
