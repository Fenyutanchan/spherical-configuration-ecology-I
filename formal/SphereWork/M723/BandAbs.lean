import SphereWork.M723.BandScal

/-!
# M723：次数段割判据的抽象形式

* 网格高度 `htR j = hn j / hd j`（`17 ≤ j ≤ 69` 时在 `[0.282, 1/3]` 内且单调）；
* 范数核对推出 M430 所需的共轭范数界 `β`；
* `cut_real`：由 M431 的两种凸性，比较失败时割的最小值不超过四个端点式的最大值加修正；
* `end_one`、`end_ratio`、`end_zero`：`r = 1`、`r = a/b`、`r = 0` 端点处 `supportPower` 的网格上界。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

/-! ## 网格高度 -/

/-- 网格高度。 -/
def htR (j : ℕ) : ℝ := (hn j : ℝ) / hd j

lemma htR_lt (j : ℕ) (hj : j < 69) : htR j = (265 + j : ℝ) / 1000 := by
  unfold htR hn hd
  rw [beq_false (by omega : j ≠ 69)]
  simp only [Bool.cond_false, Nat.add_eq]; push_cast; ring

lemma htR_69 : htR 69 = 1 / 3 := by
  unfold htR hn hd; norm_num

lemma htR_bounds {j : ℕ} (h1 : 17 ≤ j) (h2 : j ≤ 69) : 0.282 ≤ htR j ∧ htR j ≤ 1 / 3 := by
  rcases Nat.lt_or_ge j 69 with h | h
  · rw [htR_lt j h]
    have a1 : (17 : ℝ) ≤ j := by exact_mod_cast h1
    have a2 : (j : ℝ) ≤ 68 := by exact_mod_cast (by omega : j ≤ 68)
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [show j = 69 by omega, htR_69]; norm_num

lemma htR_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 69) : htR i ≤ htR j := by
  rcases Nat.lt_or_ge j 69 with h | h
  · rw [htR_lt i (by omega), htR_lt j h]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    apply div_le_div_of_nonneg_right _ (by norm_num); linarith
  · rw [show j = 69 by omega, htR_69]
    rcases Nat.lt_or_ge i 69 with h' | h'
    · rw [htR_lt i h']
      have : (i : ℝ) ≤ 68 := by exact_mod_cast (by omega : i ≤ 68)
      rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [show i = 69 by omega, htR_69]

/-! ## 共轭范数 -/

lemma conj_exp {a : ℕ} (ha : 1 < a) : ((a - 1 : ℕ) : ℝ) * ((a : ℝ) / ((a : ℝ) - 1)) = a := by
  have : (1 : ℝ) < a := by exact_mod_cast ha
  rw [Nat.cast_sub ha.le]; push_cast
  field_simp

lemma pow_conj1 {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 < a) :
    (x ^ (a - 1)) ^ ((a : ℝ) / ((a : ℝ) - 1)) = x ^ a := by
  rw [← Real.rpow_natCast x (a - 1), ← Real.rpow_mul hx, conj_exp ha, Real.rpow_natCast]

lemma pow_conj2 {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 < a) :
    (x ^ a) ^ (1 / ((a : ℝ) / ((a : ℝ) - 1))) = x ^ (a - 1) := by
  rw [← Real.rpow_natCast x a, ← Real.rpow_mul hx, ← Real.rpow_natCast x (a - 1)]
  congr 1
  have : (1 : ℝ) < a := by exact_mod_cast ha
  rw [Nat.cast_sub ha.le]; push_cast
  field_simp

lemma yR_le (d : Bd) (a : ℕ) (g : Fin 18) : yR d a g ≤ ((qOf d g : ℝ) / 2 ^ d.p) ^ (a - 1) := by
  unfold yR yN
  rw [shr_eq, shl_eq]
  simp only [Nat.pow_eq, Nat.sub_eq, Nat.mul_eq]
  rw [div_le_iff₀ (by positivity)]
  calc (((qOf d g ^ (a - 1) * 2 ^ 64 / 2 ^ (d.p * (a - 1)) : ℕ) : ℕ) : ℝ)
      ≤ ((qOf d g ^ (a - 1) * 2 ^ 64 : ℕ) : ℝ) / ((2 ^ (d.p * (a - 1)) : ℕ) : ℝ) := Nat.cast_div_le
    _ = ((qOf d g : ℝ) / 2 ^ d.p) ^ (a - 1) * 2 ^ 64 := by
      rw [div_pow, ← pow_mul, mul_comm d.p]; push_cast; ring

/-- 范数核对给出 M430 的共轭范数界。 -/
lemma beta_bound {a : ℕ} (ha : 1 < a) (d : Bd) (hu : 0 < d.u)
    (hnrm : (d.u : ℝ) ^ a * (∑ g, wR g * ((qOf d g : ℝ) ^ (a - 1) * qOf d g)) ≤ 2 ^ ((44 + d.p) * a))
    {β : ℝ} (hβ : (2 ^ 44 / (d.u : ℝ)) ^ (a - 1) ≤ β) :
    (∑ e : Fin 28, (yR d a (eg e)) ^ ((a : ℝ) / ((a : ℝ) - 1))) ^ (1 / ((a : ℝ) / ((a : ℝ) - 1))) ≤ β := by
  have ha1 : (1 : ℝ) < a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ) / ((a : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have huR : (0 : ℝ) < d.u := by exact_mod_cast hu
  have hw : ∀ g, 0 ≤ wR g := fun g => by unfold wR; positivity
  rw [sum_edges (fun g => (yR d a g) ^ ((a : ℝ) / ((a : ℝ) - 1)))]
  have hle : ∑ g, wR g * (yR d a g) ^ ((a : ℝ) / ((a : ℝ) - 1)) ≤
      ∑ g, wR g * (((qOf d g : ℝ) / 2 ^ d.p) ^ a) := by
    apply Finset.sum_le_sum; intro g _
    apply mul_le_mul_of_nonneg_left _ (hw g)
    rw [← pow_conj1 (by positivity) ha]
    exact Real.rpow_le_rpow (yR_nonneg d a g) (yR_le d a g) hp.le
  have hsum : ∑ g, wR g * (((qOf d g : ℝ) / 2 ^ d.p) ^ a) =
      (∑ g, wR g * ((qOf d g : ℝ) ^ (a - 1) * qOf d g)) / 2 ^ (d.p * a) := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro g _
    rw [div_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]; ring
  have hX : ∑ g, wR g * (((qOf d g : ℝ) / 2 ^ d.p) ^ a) ≤ (2 ^ 44 / (d.u : ℝ)) ^ a := by
    rw [hsum, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (2 : ℝ) ^ ((44 + d.p) * a) = (2 ^ 44) ^ a * 2 ^ (d.p * a) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e] at hnrm
    linarith [hnrm]
  have h0 : 0 ≤ ∑ g, wR g * (yR d a g) ^ ((a : ℝ) / ((a : ℝ) - 1)) :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hw g) (Real.rpow_nonneg (yR_nonneg d a g) _))
  calc _ ≤ ((2 ^ 44 / (d.u : ℝ)) ^ a) ^ (1 / ((a : ℝ) / ((a : ℝ) - 1))) :=
        Real.rpow_le_rpow h0 (hle.trans hX) (by positivity)
    _ = (2 ^ 44 / (d.u : ℝ)) ^ (a - 1) := pow_conj2 (by positivity) ha
    _ ≤ β := hβ

/-! ## 割判据 -/

/-- 一个 `r` 端点：`ψ(v) - σL ≤ max (lo - sl) (hi - sh) + c`。 -/
lemma endpoint_cut (hM431 : M431) {a : ℕ} (ha : 1 < a) {S β : ℝ} (hβ : 0 ≤ β) {re : ℝ}
    (hre : re ∈ Set.Icc (0 : ℝ) 1) {hl hh v L σ sl sh c lo hi : ℝ}
    (hhl : 0.265 ≤ hl) (hlh : hl ≤ hh) (hh3 : hh ≤ 1 / 3) (hv : hl ≤ v ∧ v ≤ hh)
    (hlo : supportPower a S β hl re ≤ lo) (hhi : supportPower a S β hh re ≤ hi)
    (hsl : sl ≤ σ * hl) (hsh : sh ≤ σ * hh) (hc0 : 0 ≤ c)
    (hcase : σ * (v - L) ≤ c ∨ (v = hl ∧ sl ≤ σ * L)) :
    supportPower a S β v re - σ * L ≤ max (lo - sl) (hi - sh) + c := by
  have hconv : ConvexOn ℝ (Set.Icc hl hh) (fun w => supportPower a S β w re) :=
    ((hM431 a S β ha hβ).1 re hre).subset (Set.Icc_subset_Icc hhl hh3) (convex_Icc hl hh)
  rcases hcase with h1 | ⟨h1, h2⟩
  · have hci := conv_interp hconv hlh ⟨hv.1, hv.2⟩ σ lo hi hlo hhi
    have hm : max (lo - σ * hl) (hi - σ * hh) ≤ max (lo - sl) (hi - sh) :=
      max_le_max (by linarith) (by linarith)
    linarith
  · rw [h1]
    have : lo - sl ≤ max (lo - sl) (hi - sh) := le_max_left _ _
    linarith

/-- 比较失败时割的最小值不超过端点式的最大值加修正。 -/
theorem cut_real (hM431 : M431) {a : ℕ} (ha : 1 < a) {S β : ℝ} (hβ : 0 ≤ β)
    {hl hh v L σ sl sh c rlo r lo0 hi0 lo1 hi1 Cmin W : ℝ}
    (hhl : 0.265 ≤ hl) (hlh : hl ≤ hh) (hh3 : hh ≤ 1 / 3) (hv : hl ≤ v ∧ v ≤ hh)
    (hr0 : 0 ≤ rlo) (hrr : rlo ≤ r) (hr1 : r ≤ 1)
    (hlo0 : supportPower a S β hl 1 ≤ lo0) (hhi0 : supportPower a S β hh 1 ≤ hi0)
    (hlo1 : supportPower a S β hl rlo ≤ lo1) (hhi1 : supportPower a S β hh rlo ≤ hi1)
    (hsl : sl ≤ σ * hl) (hsh : sh ≤ σ * hh) (hc0 : 0 ≤ c)
    (hcase : σ * (v - L) ≤ c ∨ (v = hl ∧ sl ≤ σ * L))
    (hW : Cmin + σ * L ≤ W) (hfail : W ≤ supportPower a S β v r) :
    Cmin - c ≤ max (max (lo0 - sl) (hi0 - sh)) (max (lo1 - sl) (hi1 - sh)) := by
  have hv' : v ∈ Set.Icc (0.265 : ℝ) (1 / 3) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcr := (hM431 a S β ha hβ).2 v hv'
  have hseg : r ∈ segment ℝ rlo 1 := by
    rw [segment_eq_Icc (by linarith)]; exact ⟨hrr, hr1⟩
  have hmax := hcr.le_on_segment ⟨hr0, by linarith⟩ ⟨by norm_num, le_refl _⟩ hseg
  have e0 := endpoint_cut hM431 ha hβ ⟨by norm_num, le_refl _⟩ hhl hlh hh3 hv hlo0 hhi0 hsl hsh hc0 hcase
  have e1 := endpoint_cut hM431 ha hβ ⟨hr0, by linarith⟩ hhl hlh hh3 hv hlo1 hhi1 hsl hsh hc0 hcase
  have m0 := le_max_left (max (lo0 - sl) (hi0 - sh)) (max (lo1 - sl) (hi1 - sh))
  have m1 := le_max_right (max (lo0 - sl) (hi0 - sh)) (max (lo1 - sl) (hi1 - sh))
  rcases le_total (supportPower a S β v rlo) (supportPower a S β v 1) with hc | hc
  · rw [max_eq_right hc] at hmax; linarith
  · rw [max_eq_left hc] at hmax; linarith

/-! ## 端点的网格上界 -/

lemma sqE_root {a : ℕ} (ha : 0 < a) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1 + h) * (sqE a h / (1 + h) ^ a) ^ ((1 : ℝ) / a) = sqE a h ^ ((1 : ℝ) / a) := by
  have hq := sqE_nonneg a h0 h1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.div_rpow hq (by positivity), ← Real.rpow_natCast (1 + h) a, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel haR.ne', Real.rpow_one]
  field_simp

/-- `r = 1`。 -/
lemma end_one {a j : ℕ} (ha : 5 ≤ a) (ha64 : a ≤ 64) (hj1 : 17 ≤ j) (hj2 : j ≤ 69) {S β : ℝ} (hβ : 0 ≤ β) :
    supportPower a S β (htR j) 1 ≤ -S + β * ((gridAt j a a : ℕ) : ℝ) / 2 ^ 44 := by
  have hb := htR_bounds hj1 hj2
  have h0 : 0 ≤ htR j := by linarith [hb.1]
  have h1 : htR j ≤ 1 := by linarith [hb.2]
  rw [sp_one (by omega) S β h0 h1]
  have hg := grid_bound hj1 hj2 ha le_rfl ha64
  rw [← htR, sqE_root (by omega) h0 h1] at hg
  have := mul_le_mul_of_nonneg_left hg hβ
  rw [mul_div_assoc]; linarith

/-- `r = a/b`。 -/
lemma end_ratio {a b j : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) (hb64 : b ≤ 64) (hj1 : 17 ≤ j) (hj2 : j ≤ 69)
    {S β : ℝ} (hβ : 0 ≤ β) :
    supportPower a S β (htR j) ((a : ℝ) / b) ≤
      S * (htR j - (a : ℝ) / b * (1 + htR j)) + β * ((a : ℝ) / b) * ((gridAt j a b : ℕ) : ℝ) / 2 ^ 44 := by
  have hb := htR_bounds hj1 hj2
  have h0 : 0 ≤ htR j := by linarith [hb.1]
  rw [sp_ratio (by omega) (by omega) S β h0]
  have hg := grid_bound hj1 hj2 ha hab hb64
  rw [← htR] at hg
  have hab0 : (0 : ℝ) ≤ β * ((a : ℝ) / b) := mul_nonneg hβ (by positivity)
  have := mul_le_mul_of_nonneg_left hg hab0
  rw [mul_div_assoc]; linarith

/-- `r = 0`。 -/
lemma end_zero {a : ℕ} {S β h : ℝ} : supportPower a S β h 0 = S * h := sp_zero a S β h

end Sphere.Work.M723
