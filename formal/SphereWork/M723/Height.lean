import SphereWork.M723.Moments
import SphereWork.M723.BandCode

/-!
# M723：镜面与高度上界

`(angOf ω).pts` 关于第三坐标平面对称。比较叶头部给出五个分量 `η_i = (v_i - 2^46)/2^46`，
范数核对保证 `Σ η_i^2 ≤ 1`。把五个矩近似（`Moments.lean`）代入 M429，得到 `hStar ≤ L(ξ)`，
其中 `L` 是 `mkCx` 编码的仿射式（分母 `2^110`），并给出它在盒上的最小、最大值。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G
open scoped RealInnerProductSpace

/-! ## 镜面 -/

lemma refl_xyz (a b c : ℝ) : reflection (xyz 0 0 1) (xyz a b c) = xyz a b (-c) := by
  unfold reflection
  rw [inner_xyz]
  ext i
  fin_cases i <;> simp [xyz]; ring

/-- 镜像配对。 -/
def mPair : Fin 8 → Fin 8 := ![1, 0, 3, 2, 4, 5, 6, 7]

lemma mPair_mPair (i : Fin 8) : mPair (mPair i) = i := by
  fin_cases i <;> rfl

lemma refl_explicit (w : Ang) (i : Fin 8) :
    reflection (xyz 0 0 1) (explicitPts w i) = explicitPts w (mPair i) := by
  fin_cases i <;> simp [explicitPts, mPair, refl_xyz]

/-- 第三坐标平面是镜面。 -/
theorem mirror_pts (w : Ang) (hR : w.Range) : Mirror w.pts (xyz 0 0 1) := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]; simp [xyz, Fin.sum_univ_three]
  · unfold Preserves
    rw [pts_explicit w hR]
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨mPair i, (refl_explicit w i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨explicitPts w (mPair i), ⟨mPair i, rfl⟩, by rw [refl_explicit, mPair_mPair]⟩

/-! ## 单位向量 `η` -/

/-- `η = (v - 2^46)/2^46`。 -/
def eta (v : ℕ) : ℝ := ((v : ℝ) - 2 ^ 46) / 2 ^ 46

lemma absV_real (v : ℕ) : ((absV v : ℕ) : ℝ) = |(v : ℝ) - 2 ^ 46| := by
  unfold absV
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total v 70368744177664 with hv | hv
  · have hR : (v : ℝ) ≤ 70368744177664 := by exact_mod_cast hv
    rw [Nat.sub_eq_zero_of_le hv, zero_add, Nat.cast_sub hv, abs_of_nonpos (by norm_num; linarith)]
    push_cast; ring
  · have hR : (70368744177664 : ℝ) ≤ v := by exact_mod_cast hv
    rw [Nat.sub_eq_zero_of_le hv, add_zero, Nat.cast_sub hv, abs_of_nonneg (by norm_num; linarith)]
    push_cast; ring

lemma abs_eta (v : ℕ) : |eta v| = ((absV v : ℕ) : ℝ) / 2 ^ 46 := by
  rw [absV_real, eta, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 46)]

/-- 范数核对给出 `Σ η_i^2 ≤ 1`。 -/
lemma eta_sum {v0 v1 v2 v3 v4 : ℕ}
    (h : Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (absV v0) (absV v0))
      (Nat.mul (absV v1) (absV v1))) (Nat.mul (absV v2) (absV v2))) (Nat.mul (absV v3) (absV v3)))
      (Nat.mul (absV v4) (absV v4))) 4951760157141521099596496896 = true) :
    eta v0 ^ 2 + eta v1 ^ 2 + eta v2 ^ 2 + eta v3 ^ 2 + eta v4 ^ 2 ≤ 1 := by
  have h' := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h'
  have hR : ((absV v0 * absV v0 + absV v1 * absV v1 + absV v2 * absV v2 + absV v3 * absV v3 +
      absV v4 * absV v4 : ℕ) : ℝ) ≤ (4951760157141521099596496896 : ℕ) := by exact_mod_cast h'
  push_cast at hR
  have e : ∀ v : ℕ, eta v ^ 2 = ((absV v : ℕ) : ℝ) * ((absV v : ℕ) : ℝ) / 2 ^ 92 := by
    intro v
    rw [← sq_abs, abs_eta]; ring
  rw [e, e, e, e, e, ← add_div, ← add_div, ← add_div, ← add_div, div_le_one (by positivity)]
  norm_num at hR ⊢; linarith

/-! ## 仿射高度 -/

/-- `mkCx` 编码的仿射高度上界在盒参数 `ξ` 处的值。 -/
def Lval (cx : Cx) (ξ : Fin 7 → ℝ) : ℝ :=
  (((cx.p0 : ℝ) - cx.n0) + ((cx.p1 : ℝ) - cx.n1) * ξ 0 + ((cx.p2 : ℝ) - cx.n2) * ξ 1 +
    ((cx.p3 : ℝ) - cx.n3) * ξ 2 + ((cx.p4 : ℝ) - cx.n4) * ξ 3 + ((cx.p5 : ℝ) - cx.n5) * ξ 4 +
    ((cx.p6 : ℝ) - cx.n6) * ξ 5 + ((cx.p7 : ℝ) - cx.n7) * ξ 6) / 2 ^ 110

section fields
variable (s : St) (hint : Bool) (h : Hd)

lemma cx_p1 : ((mkCx s hint h).p1 : ℝ) - (mkCx s hint h).n1 =
    -2 ^ 110 * (eta h.v0 * toR (M0_0 s) + eta h.v2 * toR (M2_0 s) + eta h.v3 * toR (M3_0 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p2 : ((mkCx s hint h).p2 : ℝ) - (mkCx s hint h).n2 =
    -2 ^ 110 * (eta h.v0 * toR (M0_1 s) + eta h.v1 * toR (M1_1 s) + eta h.v2 * toR (M2_1 s) +
      eta h.v3 * toR (M3_1 s) + eta h.v4 * toR (M4_1 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p3 : ((mkCx s hint h).p3 : ℝ) - (mkCx s hint h).n3 =
    -2 ^ 110 * (eta h.v0 * toR (M0_2 s) + eta h.v1 * toR (M1_2 s) + eta h.v3 * toR (M3_2 s) +
      eta h.v4 * toR (M4_2 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p4 : ((mkCx s hint h).p4 : ℝ) - (mkCx s hint h).n4 =
    -2 ^ 110 * (eta h.v0 * toR (M0_3 s) + eta h.v1 * toR (M1_3 s) + eta h.v3 * toR (M3_3 s) +
      eta h.v4 * toR (M4_3 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p5 : ((mkCx s hint h).p5 : ℝ) - (mkCx s hint h).n5 =
    -2 ^ 110 * (eta h.v0 * toR (M0_4 s) + eta h.v1 * toR (M1_4 s) + eta h.v3 * toR (M3_4 s) +
      eta h.v4 * toR (M4_4 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p6 : ((mkCx s hint h).p6 : ℝ) - (mkCx s hint h).n6 =
    -2 ^ 110 * (eta h.v0 * toR (M0_5 s) + eta h.v1 * toR (M1_5 s) + eta h.v3 * toR (M3_5 s) +
      eta h.v4 * toR (M4_5 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p7 : ((mkCx s hint h).p7 : ℝ) - (mkCx s hint h).n7 =
    -2 ^ 110 * (eta h.v0 * toR (M0_6 s) + eta h.v1 * toR (M1_6 s) + eta h.v3 * toR (M3_6 s) +
      eta h.v4 * toR (M4_6 s)) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

lemma cx_p0 : ((mkCx s hint h).p0 : ℝ) - (mkCx s hint h).n0 =
    -2 ^ 110 * (eta h.v0 * toR (M0_c s) + eta h.v1 * toR (M1_c s) + eta h.v2 * toR (M2_c s) +
      eta h.v3 * toR (M3_c s) + eta h.v4 * toR (M4_c s)) +
    (((absV h.v0 : ℕ) : ℝ) * ((Nat.sub (Er0 s) B : ℕ) : ℝ) + ((absV h.v1 : ℕ) : ℝ) * ((Nat.sub (Er1 s) B : ℕ) : ℝ) +
      ((absV h.v2 : ℕ) : ℝ) * ((Nat.sub (Er2 s) B : ℕ) : ℝ) + ((absV h.v3 : ℕ) : ℝ) * ((Nat.sub (Er3 s) B : ℕ) : ℝ) +
      ((absV h.v4 : ℕ) : ℝ) * ((Nat.sub (Er4 s) B : ℕ) : ℝ)) +
    (432691411368273375577899592406358 : ℝ) + (((bif hint then hintTerm s else 0) : ℕ) : ℝ) := by
  simp only [mkCx, Nat.add_eq, Nat.mul_eq]; push_cast; simp only [eta, toR]; ring

end fields

/-- `|η| ε ≤ |v - 2^46| (E ∸ B) / 2^110`。 -/
lemma er_term (v E : ℕ) :
    |eta v| * toR E ≤ ((absV v : ℕ) : ℝ) * ((Nat.sub E B : ℕ) : ℝ) / 2 ^ 110 := by
  rw [abs_eta]
  have hA : (0 : ℝ) ≤ ((absV v : ℕ) : ℝ) := Nat.cast_nonneg _
  have hE : toR E ≤ ((Nat.sub E B : ℕ) : ℝ) / 2 ^ 64 := by
    unfold toR
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases le_total B E with hBE | hBE
    · rw [Nat.sub_eq, Nat.cast_sub hBE]
    · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le hBE]
      have : (E : ℝ) ≤ B := by exact_mod_cast hBE
      push_cast; linarith
  calc ((absV v : ℕ) : ℝ) / 2 ^ 46 * toR E ≤ ((absV v : ℕ) : ℝ) / 2 ^ 46 * (((Nat.sub E B : ℕ) : ℝ) / 2 ^ 64) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- M429 的右端不超过编码的仿射高度。 -/
theorem Lval_ge (s : St) (hint : Bool) (h : Hd) (ξ : Fin 7 → ℝ) :
    1 / 3 - (eta h.v0 * rowVal (M0_c s) (M0_0 s) (M0_1 s) (M0_2 s) (M0_3 s) (M0_4 s) (M0_5 s) (M0_6 s) ξ +
      eta h.v1 * rowVal (M1_c s) B (M1_1 s) (M1_2 s) (M1_3 s) (M1_4 s) (M1_5 s) (M1_6 s) ξ +
      eta h.v2 * rowVal (M2_c s) (M2_0 s) (M2_1 s) B B B B B ξ +
      eta h.v3 * rowVal (M3_c s) (M3_0 s) (M3_1 s) (M3_2 s) (M3_3 s) (M3_4 s) (M3_5 s) (M3_6 s) ξ +
      eta h.v4 * rowVal (M4_c s) B (M4_1 s) (M4_2 s) (M4_3 s) (M4_4 s) (M4_5 s) (M4_6 s) ξ) +
    (|eta h.v0| * toR (Er0 s) + |eta h.v1| * toR (Er1 s) + |eta h.v2| * toR (Er2 s) +
      |eta h.v3| * toR (Er3 s) + |eta h.v4| * toR (Er4 s)) ≤ Lval (mkCx s hint h) ξ := by
  unfold Lval
  rw [cx_p0, cx_p1, cx_p2, cx_p3, cx_p4, cx_p5, cx_p6, cx_p7]
  have e0 := er_term h.v0 (Er0 s)
  have e1 := er_term h.v1 (Er1 s)
  have e2 := er_term h.v2 (Er2 s)
  have e3 := er_term h.v3 (Er3 s)
  have e4 := er_term h.v4 (Er4 s)
  have hH : (0 : ℝ) ≤ (((bif hint then hintTerm s else 0) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hT : (1 / 3 : ℝ) ≤ (432691411368273375577899592406358 : ℝ) / 2 ^ 110 := by norm_num
  simp only [rowVal, toR_B]
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at e0 e1 e2 e3 e4
  rw [le_div_iff₀ (by positivity)] at hT
  linarith

/-! ## 盒上的最小、最大值 -/

lemma pair_xi (p n : ℕ) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    -((Nat.sub n p : ℕ) : ℝ) ≤ ((p : ℝ) - n) * t ∧ ((p : ℝ) - n) * t ≤ ((Nat.sub p n : ℕ) : ℝ) := by
  rcases le_total p n with hpn | hpn
  · rw [Nat.sub_eq, Nat.sub_eq, Nat.cast_sub hpn, Nat.sub_eq_zero_of_le hpn]
    have : (p : ℝ) ≤ n := by exact_mod_cast hpn
    constructor <;> push_cast <;> nlinarith
  · rw [Nat.sub_eq, Nat.sub_eq, Nat.cast_sub hpn, Nat.sub_eq_zero_of_le hpn]
    have : (n : ℝ) ≤ p := by exact_mod_cast hpn
    constructor <;> push_cast <;> nlinarith

/-- `mkCx` 的最小、最大值字段。 -/
def CxMM (cx : Cx) : Prop :=
  cx.minP = cx.p0 ∧ cx.maxN = cx.n0 ∧
  cx.minN = Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add cx.n0 (Nat.sub cx.n1 cx.p1))
    (Nat.sub cx.n2 cx.p2)) (Nat.sub cx.n3 cx.p3)) (Nat.sub cx.n4 cx.p4)) (Nat.sub cx.n5 cx.p5))
    (Nat.sub cx.n6 cx.p6)) (Nat.sub cx.n7 cx.p7) ∧
  cx.maxP = Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add cx.p0 (Nat.sub cx.p1 cx.n1))
    (Nat.sub cx.p2 cx.n2)) (Nat.sub cx.p3 cx.n3)) (Nat.sub cx.p4 cx.n4)) (Nat.sub cx.p5 cx.n5))
    (Nat.sub cx.p6 cx.n6)) (Nat.sub cx.p7 cx.n7)

lemma mkCx_mm (s : St) (hint : Bool) (h : Hd) : CxMM (mkCx s hint h) := ⟨rfl, rfl, rfl, rfl⟩

theorem Lval_bounds {cx : Cx} (hc : CxMM cx) {ξ : Fin 7 → ℝ} (hξ : ∀ j, 0 ≤ ξ j ∧ ξ j ≤ 1) :
    ((cx.minP : ℝ) - cx.minN) / 2 ^ 110 ≤ Lval cx ξ ∧ Lval cx ξ ≤ ((cx.maxP : ℝ) - cx.maxN) / 2 ^ 110 := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have a1 := pair_xi cx.p1 cx.n1 (hξ 0)
  have a2 := pair_xi cx.p2 cx.n2 (hξ 1)
  have a3 := pair_xi cx.p3 cx.n3 (hξ 2)
  have a4 := pair_xi cx.p4 cx.n4 (hξ 3)
  have a5 := pair_xi cx.p5 cx.n5 (hξ 4)
  have a6 := pair_xi cx.p6 cx.n6 (hξ 5)
  have a7 := pair_xi cx.p7 cx.n7 (hξ 6)
  unfold Lval
  rw [h1, h2, h3, h4]
  simp only [Nat.add_eq]
  push_cast
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith

/-! ## 高度上界 -/

/-- 比较叶头部的范数核对。 -/
def nrmOK (h : Hd) : Prop :=
  Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (absV h.v0) (absV h.v0))
    (Nat.mul (absV h.v1) (absV h.v1))) (Nat.mul (absV h.v2) (absV h.v2))) (Nat.mul (absV h.v3) (absV h.v3)))
    (Nat.mul (absV h.v4) (absV h.v4))) 4951760157141521099596496896 = true

/-- 叶内每点的内高度不超过编码的仿射高度。 -/
theorem height_le (hM429 : M429) (hM : M432) {s : St} {c : Ctr} {ω : Fin 7 → ℝ} (h : InAp s c)
    (hb : InBox c ω) (hr : ∀ j, 0 < c.r j) (hh : Hyp ω) (hint : Bool) (hd : Hd) (hn : nrmOK hd) :
    hStar (angOf ω).pts ≤ Lval (mkCx s hint hd) (xiOf c ω) := by
  have hR := hyp_range hh
  have hmir := mirror_pts (angOf ω) hR
  have hconf : Configuration (angOf ω).pts := hh.2.2.2.2.2.2.2.2.2.2.2.1
  have m0 := mom0_le hM h hb hr hh
  have m1 := mom1_le hM h hb hr hh
  have m2 := mom2_le hM h hb hr hh
  have m3 := mom3_le hM h hb hr hh
  have m4 := mom4_le hM h hb hr hh
  have he := eta_sum hn
  have key := hM429 (angOf ω).pts hconf hmir
    ![rowVal (M0_c s) (M0_0 s) (M0_1 s) (M0_2 s) (M0_3 s) (M0_4 s) (M0_5 s) (M0_6 s) (xiOf c ω),
      rowVal (M1_c s) B (M1_1 s) (M1_2 s) (M1_3 s) (M1_4 s) (M1_5 s) (M1_6 s) (xiOf c ω),
      rowVal (M2_c s) (M2_0 s) (M2_1 s) B B B B B (xiOf c ω),
      rowVal (M3_c s) (M3_0 s) (M3_1 s) (M3_2 s) (M3_3 s) (M3_4 s) (M3_5 s) (M3_6 s) (xiOf c ω),
      rowVal (M4_c s) B (M4_1 s) (M4_2 s) (M4_3 s) (M4_4 s) (M4_5 s) (M4_6 s) (xiOf c ω)]
    ![toR (Er0 s), toR (Er1 s), toR (Er2 s), toR (Er3 s), toR (Er4 s)]
    ![eta hd.v0, eta hd.v1, eta hd.v2, eta hd.v3, eta hd.v4]
    (by
      intro i
      fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m3
      · exact m4)
    (by simp only [Fin.sum_univ_five]; exact he)
  simp only [Fin.sum_univ_five] at key
  exact key.trans (Lval_ge s hint hd (xiOf c ω))

end Sphere.Work.M723
