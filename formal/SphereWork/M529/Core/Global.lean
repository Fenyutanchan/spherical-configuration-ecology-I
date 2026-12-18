import SphereWork.M529.Core.Penalty
import Mathlib.Topology.Sequences

/-!
# M529：全局极小者的存在、无碰撞与定位

单位八点组成紧集，带罚项势的能量在其上取到最小值。罚项指数足够大时碰撞构型的能量
超过约束极小者，故最小点是构型。把八点编码为 `Vec 21`，由 M507 与约束极小者的唯一性
（M539）推出：罚项指数增大时，全局最低构型的某个全等拷贝任意接近约束极小者 `Z`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-! ## 坐标编码 -/

def fp : Fin 7 × Fin 3 ≃ Fin 21 := finProdFinEquiv (m := 7) (n := 3)

def decL : Vec 21 →ₗ[ℝ] Points 7 where
  toFun x i := xyz (x (fp (i, 0))) (x (fp (i, 1))) (x (fp (i, 2)))
  map_add' x y := by
    funext i; apply PiLp.ext; intro a; fin_cases a <;> rfl
  map_smul' r x := by
    funext i; apply PiLp.ext; intro a; fin_cases a <;> rfl

def encL : Points 7 →ₗ[ℝ] Vec 21 where
  toFun Y k := Y (fp.symm k).1 (fp.symm k).2
  map_add' Y Y' := by funext k; rfl
  map_smul' r Y := by funext k; rfl

theorem dec_enc (Y : Points 7) : decL (encL Y) = Y := by
  funext i; apply PiLp.ext; intro a
  fin_cases a <;> simp [decL, encL, xyz]

theorem decL_continuous : Continuous decL := decL.continuous_of_finiteDimensional
theorem encL_continuous : Continuous encL := encL.continuous_of_finiteDimensional

/-- 单位八点。 -/
def KP : Set (Points 7) := {Y | ∀ i, ‖Y i‖ = 1}

theorem isCompact_KP : IsCompact KP := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : KP = ⋂ i, {Y : Points 7 | ‖Y i‖ = 1} := by ext Y; simp [KP]
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun Y hY => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hY i).le

/-- 编码后的紧集。 -/
def KV : Set (Vec 21) := encL '' KP

theorem isCompact_KV : IsCompact KV := isCompact_KP.image encL_continuous

theorem mem_KV {x : Vec 21} (hx : x ∈ KV) : decL x ∈ KP ∧ encL (decL x) = x := by
  obtain ⟨Y, hY, rfl⟩ := hx
  rw [dec_enc]
  exact ⟨hY, rfl⟩

/-! ## 能量 -/

variable {f : ℝ → ℝ} {M c : ℝ}

/-- 带罚项势的能量。 -/
abbrev EH (f : ℝ → ℝ) (M c H : ℝ) (Y : Points 7) : ℝ := Energy (dot (cappedPot f M c H)) Y

theorem energy_continuous (hf : Continuous f) :
    Continuous (fun Y : Points 7 => Energy (dot f) Y) := by
  unfold Energy dot
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact hf.comp ((continuous_apply (A := fun _ : Fin 7 => E) i).inner
    (continuous_apply (A := fun _ : Fin 7 => E) j))

theorem capped_continuous (hf : Continuous f) (M c H : ℝ) : Continuous (cappedPot f M c H) := by
  unfold cappedPot; fun_prop

theorem EH_split (f : ℝ → ℝ) (M c H : ℝ) (Y : Points 7) :
    EH f M c H Y = Energy (dot f) Y + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
  simp only [EH, Energy, dot, cappedPot, ← sum_add_distrib]

theorem inner_mem_Icc {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at h
  exact abs_le.mp h

/-- 罚项指数足够大时，能量不超过 `Z` 的单位八点没有碰撞。 -/
theorem collision_free (hf : Continuous f) (hc : 0 < c) (hM : M < 1) {Z : Points 7}
    (hZ : MaxLe Z M) :
    ∀ᶠ H in atTop, ∀ Y ∈ KP, EH f M c H Y ≤ EH f M c H Z → Function.Injective Y := by
  obtain ⟨m0, hm0⟩ : ∃ m0, ∀ t ∈ Set.Icc (-1 : ℝ) 1, m0 ≤ f t := by
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hf.continuousOn
    exact ⟨f t0, fun t ht => ht0 ht⟩
  set N : ℝ := ∑ i : Fin 7, ∑ j ∈ univ.filter (fun j => i < j), (1 : ℝ) with hN
  set B := Energy (dot f) Z - N * m0 + c * N with hB
  have h1M : 0 < 1 - M := by linarith
  have hk : 0 < c * (1 - M) ^ 2 / 2 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (B / (c * (1 - M) ^ 2 / 2))] with H hH1 hHB Y hY hle
  rw [div_lt_iff₀ hk] at hHB
  by_contra hninj
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, Y a = Y b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨a, b, h1, h2⟩ := hninj
    exact ⟨a, b, h1, h2⟩
  obtain ⟨p, q, hpq, hYpq⟩ : ∃ p q, p < q ∧ Y p = Y q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  have hHpos : 0 < H := by linarith
  -- `Y` 的能量下界
  have hfY : N * m0 ≤ Energy (dot f) Y := by
    rw [hN, sum_mul]
    unfold Energy dot
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [one_mul]
    exact hm0 _ (by have := inner_mem_Icc (hY i) (hY j); exact ⟨this.1, this.2⟩)
  have hpen : c * H * (1 - M) ^ 2 / 2 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
    have hterm : c / H * Real.exp (H * (⟪Y p, Y q⟫ - M)) ≤
        ∑ j ∈ univ.filter (fun j => p < j), c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)) :=
      single_le_sum (f := fun j => c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)))
        (fun j _ => by positivity) (mem_filter.mpr ⟨mem_univ _, hpq⟩)
    have hrow : ∑ j ∈ univ.filter (fun j => p < j), c / H * Real.exp (H * (⟪Y p, Y j⟫ - M)) ≤
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j), c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) :=
      single_le_sum (f := fun i => ∑ j ∈ univ.filter (fun j => i < j),
        c / H * Real.exp (H * (⟪Y i, Y j⟫ - M))) (fun i _ => sum_nonneg fun j _ => by positivity)
        (mem_univ p)
    have hval : ⟪Y p, Y q⟫ = 1 := by
      rw [← hYpq, real_inner_self_eq_norm_sq, hY p, one_pow]
    have hexp : (H * (1 - M)) ^ 2 / 2 ≤ Real.exp (H * (⟪Y p, Y q⟫ - M)) := by
      rw [hval]
      have := Real.quadratic_le_exp_of_nonneg (x := H * (1 - M)) (by positivity)
      nlinarith [mul_pos hHpos h1M]
    have hmul : c * H * (1 - M) ^ 2 / 2 ≤ c / H * Real.exp (H * (⟪Y p, Y q⟫ - M)) := by
      have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ c / H)
      have he : c / H * ((H * (1 - M)) ^ 2 / 2) = c * H * (1 - M) ^ 2 / 2 := by
        field_simp
      linarith
    linarith
  -- `Z` 的能量上界
  have hZpen : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c * N := by
    rw [hN, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hij := (mem_filter.mp hj).2
    have he : Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hHpos.le (by linarith [hZ i j hij])
    have hcH : c / H ≤ c := div_le_self hc.le hH1
    calc c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c / H * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ c * 1 := by linarith
  rw [EH_split, EH_split] at hle
  linarith

/-! ## 最低点的存在 -/

/-- 无碰撞时，构型上的最低点就是单位八点上的最低点，且存在。 -/
theorem min_of_free (hf : Continuous f) {H : ℝ} {Z : Points 7} (hZ : Configuration Z)
    (hfree : ∀ Y ∈ KP, EH f M c H Y ≤ EH f M c H Z → Function.Injective Y) :
    (∃ Y : Points 7, Minimum (dot (cappedPot f M c H)) Y) ∧
      ∀ Y : Points 7, Minimum (dot (cappedPot f M c H)) Y →
        Y ∈ KP ∧ ∀ Y' ∈ KP, EH f M c H Y ≤ EH f M c H Y' := by
  have hZK : Z ∈ KP := hZ.2
  obtain ⟨Y0, hY0, hmin⟩ := isCompact_KP.exists_isMinOn ⟨Z, hZK⟩
    (energy_continuous (capped_continuous hf M c H)).continuousOn
  have hY0c : Configuration Y0 := ⟨hfree Y0 hY0 (hmin hZK), hY0⟩
  refine ⟨⟨Y0, hY0c, fun Y' hY' => hmin hY'.2⟩, fun Y hY => ⟨hY.1.2, fun Y' hY' => ?_⟩⟩
  exact (hY.2 Y0 hY0c).trans (hmin hY')

/-! ## 定位 -/

theorem aOf_le_zero {x : Vec 21} {Y : Points 7} (hY : decL x = Y) (hmax : MaxLe Y M)
    (m : Fin 49) : aOf decL M m x ≤ 0 := by
  unfold aOf
  split_ifs with h
  · rw [hY]; linarith [hmax _ _ h]
  · norm_num

theorem aOf_continuous (M : ℝ) (m : Fin 49) : Continuous (aOf decL M m) := by
  unfold aOf
  split_ifs
  · have h1 : Continuous (fun x : Vec 21 => decL x (pairIdx m).1) :=
      (continuous_apply (A := fun _ : Fin 7 => E) (pairIdx m).1).comp decL_continuous
    have h2 : Continuous (fun x : Vec 21 => decL x (pairIdx m).2) :=
      (continuous_apply (A := fun _ : Fin 7 => E) (pairIdx m).2).comp decL_continuous
    exact (h1.inner h2).sub continuous_const
  · exact continuous_const

theorem penalty_min_enc (hf : Continuous f) {H : ℝ} {Z Y : Points 7} (hZ : Configuration Z)
    (hfree : ∀ Y ∈ KP, EH f M c H Y ≤ EH f M c H Z → Function.Injective Y)
    (hY : Minimum (dot (cappedPot f M c H)) Y) :
    ∀ z ∈ KV, highPenalty (fun x => Energy (dot f) (decL x)) (aOf decL M) c H (encL Y) ≤
      highPenalty (fun x => Energy (dot f) (decL x)) (aOf decL M) c H z := by
  intro z hz
  rw [highPenalty_eq, highPenalty_eq, dec_enc]
  have hK := ((min_of_free hf hZ hfree).2 _ hY).2 _ (mem_KV hz).1
  linarith

/-- M507 的极限点是约束极小者。 -/
theorem limit_capMin {x : Vec 21} (hxK : x ∈ KV) (hfeas : ∀ m, aOf decL M m x ≤ 0)
    (hopt : ∀ z ∈ KV, (∀ m, aOf decL M m z ≤ 0) →
      Energy (dot f) (decL x) ≤ Energy (dot f) (decL z)) (hM : M < 1) :
    capMin f M (decL x) := by
  have hYK : decL x ∈ KP := (mem_KV hxK).1
  have hmax : MaxLe (decL x) M := by
    intro i j hij
    have h := hfeas (pairIdx.symm (i, j))
    unfold aOf at h
    rw [Equiv.apply_symm_apply] at h
    simp only [hij, ite_true] at h
    linarith
  have hcfg : Configuration (decL x) := by
    refine ⟨fun i j hij => ?_, hYK⟩
    by_contra hne
    have hself (k : Fin 7) : ⟪decL x k, decL x k⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hYK k, one_pow]
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmax i j h
      rw [hij, hself] at this
      linarith
    · have := hmax j i h
      rw [hij, hself] at this
      linarith
  refine ⟨hcfg, hmax, fun Y' hY' hmax' => ?_⟩
  have h := hopt (encL Y') ⟨Y', hY'.2, rfl⟩ (aOf_le_zero (dec_enc Y') hmax')
  rwa [dec_enc] at h

/-- 与极限点接近的最低构型有接近 `Z` 的全等拷贝。 -/
theorem near_copy {Z Ys' Y : Points 7} (hY : Configuration Y) (Q : O) (σ : Equiv.Perm (Fin 7))
    (hQ : ∀ i, Ys' i = Q (Z (σ i))) :
    ∃ W : Points 7, shape W = shape Y ∧ Configuration W ∧ dist Z W ≤ dist Ys' Y := by
  have hZi (i : Fin 7) : Z i = Q.symm (Ys' (σ.symm i)) := by
    rw [hQ, Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨fun i => Q.symm (Y (σ.symm i)), (shape_eq_iff _ _).mpr ⟨Q.symm, σ.symm, fun i => rfl⟩,
    ⟨fun i j hij => σ.symm.injective (hY.1 (Q.symm.injective hij)), fun i => ?_⟩, ?_⟩
  · simp only [LinearIsometryEquiv.norm_map]
    exact hY.2 _
  · refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    rw [hZi]
    simp only [LinearIsometryEquiv.dist_map]
    exact dist_le_pi_dist _ _ _

/-- 全局最低构型的某个全等拷贝任意接近约束极小者。 -/
theorem localize (hM507 : M507) (hf : Continuous f) (hc : 0 < c) (hM : M < 1)
    {Z : Points 7} (hZ : capMin f M Z)
    (huniq : ∀ X : Points 7, Configuration X → capMin f M X → shape X = shape Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H in atTop, ∀ Y, Minimum (dot (cappedPot f M c H)) Y →
      ∃ W : Points 7, shape W = shape Y ∧ Configuration W ∧ dist Z W < ε := by
  have hfree := collision_free hf hc hM hZ.2.1
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfr := hcon.and_eventually hfree
  have hseq : ∀ k : ℕ, ∃ H : ℝ, (k : ℝ) ≤ H ∧ (∃ Y, Minimum (dot (cappedPot f M c H)) Y ∧
      ∀ W : Points 7, shape W = shape Y → Configuration W → ε ≤ dist Z W) ∧
      ∀ Y ∈ KP, EH f M c H Y ≤ EH f M c H Z → Function.Injective Y := by
    intro k
    obtain ⟨H, hH, hbad, hgood⟩ := frequently_atTop.mp hfr k
    simp only [not_forall, not_exists, not_and, not_lt, exists_prop] at hbad
    exact ⟨H, hH, hbad, hgood⟩
  choose Hs hHs hbad hgood using hseq
  choose Ys hYmin hYfar using hbad
  set p : ℕ → Vec 21 := fun k => encL (Ys k) with hp
  have hpK : ∀ k, p k ∈ KV := fun k => ⟨Ys k, (hYmin k).1.2, rfl⟩
  obtain ⟨x, hxK, φ, hφ, hlim⟩ := isCompact_KV.tendsto_subseq hpK
  have hHt : Tendsto (fun k => Hs (φ k)) atTop atTop :=
    (tendsto_atTop_mono hHs tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  set g : Vec 21 → ℝ := fun x => Energy (dot f) (decL x) with hg
  have hgc : Continuous g := (energy_continuous hf).comp decL_continuous
  have hfeasZ : ∃ z ∈ KV, ∀ m, aOf decL M m z ≤ 0 :=
    ⟨encL Z, ⟨Z, hZ.1.2, rfl⟩, aOf_le_zero (dec_enc Z) hZ.2.1⟩
  have hminp : ∀ k, p (φ k) ∈ KV ∧ ∀ z ∈ KV, highPenalty g (aOf decL M) c (Hs (φ k)) (p (φ k)) ≤
      highPenalty g (aOf decL M) c (Hs (φ k)) z :=
    fun k => ⟨hpK _, penalty_min_enc hf hZ.1 (hgood (φ k)) (hYmin (φ k))⟩
  obtain ⟨hxK', hfeas, hopt⟩ := hM507 21 49 KV g (aOf decL M) c (fun k => Hs (φ k))
    (fun k => p (φ k)) x isCompact_KV (hgc.lowerSemicontinuous.lowerSemicontinuousOn KV)
    (fun m => (aOf_continuous M m).continuousOn) hfeasZ hc hHt hminp hlim
  have hcap := limit_capMin hxK' hfeas hopt hM
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff (decL x) Z).mp (huniq _ hcap.1 hcap)
  have hconv : Tendsto (fun k => Ys (φ k)) atTop (𝓝 (decL x)) := by
    have h := (decL_continuous.tendsto x).comp hlim
    simpa [Function.comp_def, hp, dec_enc] using h
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hconv ε hε
  have hk' := hk k le_rfl
  obtain ⟨W, hWs, hWc, hdist⟩ := near_copy (hYmin (φ k)).1 Q σ hQ
  have := hYfar (φ k) W hWs hWc
  rw [dist_comm] at hk'
  linarith

end Sphere.Work.M529
