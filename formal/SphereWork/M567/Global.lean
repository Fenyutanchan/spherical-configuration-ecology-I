import SphereWork.M567.Symmetry

/-!
# M567：紧性定位与总装（固定 `H`）

单位点组构成紧集，能量在其上取得最小值（闭极小者）。与参照比较并用能量分解：
强罚项坐标的平方和不超过 `O(1/M)`，设计势能量不超过参照值加 `O(1/M)`；
故闭极小者的任一聚点是二设计且设计势能量不超过参照，由 M566 与参照全等。
因此 `M` 充分大时闭极小者都靠近参照，从而是互异构型、即全局最低者；把它移入截面后，
局部结论给出唯一性与非退化性，固定截面论证给出完整群 `C2v [1,2,4]`（M501），
`fixed_rank` 给出分组秩 3。总装改编自已合并的 `SphereWork/M564/Global.lean`
（@inertia42，PR #853，CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- 单位点组构成紧集。 -/
lemma unit_compact : IsCompact {Z : Points 7 | UnitPoints Z} := by
  have h1 : IsClosed {Z : Points 7 | UnitPoints Z} := by
    simp only [UnitPoints,Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq ((continuous_apply i).norm) continuous_const
  refine (isCompact_closedBall (0 : Points 7) 1).of_isClosed_subset h1 ?_
  intro Z hZ
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [hZ i]

/-- 闭极小者存在。 -/
lemma exists_closed_min {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {Y0 : Points 7}
    (u0 : UnitPoints Y0) : ∃ Y : Points 7, UnitPoints Y ∧
      ∀ Z : Points 7, UnitPoints Z → Energy (dot f) Y ≤ Energy (dot f) Z := by
  obtain ⟨Y,hY,hmin⟩ := unit_compact.exists_isMinOn ⟨Y0,u0⟩
    (energy_smooth hf).continuous.continuousOn
  exact ⟨Y,hY,fun Z hZ => hmin hZ⟩

lemma kpot_nonneg {H : ℝ} (hH : 0 < H) (X : Points 7) : 0 ≤ kpot H X := by
  unfold kpot Energy dot designForce cappedPot
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  positivity

lemma D_ge {M : ℝ} (hM : 1 ≤ M) (i : Fin 8) : M ≤ D M i := by
  have hM0 : 0 < M := by linarith
  unfold D weights eps
  split
  · rw [div_div_eq_mul_div,div_one]
    nlinarith [mul_le_mul hM hM zero_le_one hM0.le]
  · exact le_rfl

section loc
variable (h122 : M122) (h124 : M124) (h320 : M320) {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
  (grow : ∀ X : Points 7, design7 X → kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X)
include h122 h124 h320 hH hc grow

/-- `M` 充分大时闭极小者靠近参照。 -/
theorem localize {d : ℝ} (hd : 0 < d) :
    ∀ᶠ M in atTop, ∀ Y : Points 7, UnitPoints Y →
      (∀ Z : Points 7, UnitPoints Z →
        Energy (dot (designMix H M)) Y ≤ Energy (dot (designMix H M)) Z) →
      dist (shape Y) (shape B) < d := by
  obtain ⟨C,hC,rb⟩ := rem_bound h124 0
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have pick (N : ℕ) : ∃ M : ℝ, (N:ℝ) + 1 ≤ M ∧ ∃ Y : Points 7, UnitPoints Y ∧
      (∀ Z : Points 7, UnitPoints Z →
        Energy (dot (designMix H M)) Y ≤ Energy (dot (designMix H M)) Z) ∧
      d ≤ dist (shape Y) (shape B) := by
    obtain ⟨M,hM,hb⟩ := (hcon.and_eventually (eventually_ge_atTop ((N:ℝ)+1))).exists
    push Not at hM
    obtain ⟨Y,u,m,far⟩ := hM
    exact ⟨M,hb,Y,u,m,far⟩
  choose M hM Y uY mY far using pick
  have hM1 (j : ℕ) : 1 ≤ M j := by linarith [hM j,(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hM0 (j : ℕ) : 0 < M j := by linarith [hM1 j]
  have tM : Tendsto M atTop atTop :=
    tendsto_atTop_mono hM (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨Yl,ul,φ,mono,tl⟩ := unit_compact.tendsto_subseq uY
  have uB := (configured h320).2
  have sB : strong B = 0 := design_strong (design_B h320)
  -- 与参照比较
  have cmp (j : ℕ) : (∑ i, D (M j) i * (strong (Y j) i)^2) / 2 + kpot H (Y j) ≤
      kpot H B + 4 * C / M j := by
    have e := mY j B uB
    rw [energy_split h122 (hM0 j).ne' (uY j),energy_split h122 (hM0 j).ne' uB,sB] at e
    have r1 := rb (M j) (hM1 j) (Y j) (uY j)
    have r2 := rb (M j) (hM1 j) B uB
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at r1 r2
    simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
      Finset.sum_const_zero,zero_div,add_zero] at e
    have := (abs_le.mp r1).1
    have := (abs_le.mp r2).2
    have : 2 * C / M j + 2 * C / M j = 4 * C / M j := by ring
    linarith
  have sq_small (j : ℕ) : ∑ i, (strong (Y j) i)^2 ≤ 2 * (kpot H B + 4 * C) / M j := by
    have k := kpot_nonneg hH (Y j)
    have c4 : 4 * C / M j ≤ 4 * C := div_le_self (by positivity) (hM1 j)
    have w : M j * ∑ i, (strong (Y j) i)^2 ≤ ∑ i, D (M j) i * (strong (Y j) i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (D_ge (hM1 j) i) (sq_nonneg _)
    rw [le_div_iff₀ (hM0 j)]
    linarith [cmp j]
  have kp (j : ℕ) : kpot H (Y j) ≤ kpot H B + 4 * C / M j := by
    have : 0 ≤ (∑ i, D (M j) i * (strong (Y j) i)^2) / 2 := by
      have := Finset.sum_nonneg (s := Finset.univ)
        fun i _ => mul_nonneg (D_pos (hM0 j) i).le (sq_nonneg (strong (Y j) i))
      positivity
    linarith [cmp j]
  -- 极限
  have tinv : Tendsto (fun j => (M j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tM
  have tsq : Tendsto (fun j => ∑ i, (strong (Y (φ j)) i)^2) atTop (𝓝 0) := by
    have t1 : Tendsto (fun j => 2 * (kpot H B + 4 * C) / M j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tinv.const_mul (2 * (kpot H B + 4 * C))
    exact squeeze_zero (fun j => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (fun j => sq_small (φ j)) (t1.comp mono.tendsto_atTop)
  have csq : Continuous (fun X : Points 7 => ∑ i, (strong X i)^2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp strong_reg.continuous).pow 2
  have lim1 := (csq.tendsto Yl).comp tl
  have s0 : ∑ i, (strong Yl i)^2 = 0 := tendsto_nhds_unique lim1 tsq
  have strong0 : strong Yl = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (strong Yl i))).mp s0 i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have des : design7 Yl := strong_design ul strong0
  have kl : kpot H Yl ≤ kpot H B := by
    have lim2 := ((kpot_smooth (k := 2) H).continuous.tendsto Yl).comp tl
    have t2 : Tendsto (fun j => kpot H B + 4 * C / M (φ j)) atTop (𝓝 (kpot H B)) := by
      have := (tinv.const_mul (4 * C)).const_add (kpot H B)
      simpa [div_eq_mul_inv,Function.comp_def] using this.comp mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto lim2 t2 (Eventually.of_forall fun j => kp (φ j))
  have g := grow Yl des
  have dz : dist (shape Yl) (shape B) = 0 := by
    have : c * dist (shape Yl) (shape B)^2 ≤ 0 := by linarith
    have hsq : dist (shape Yl) (shape B)^2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (dist (shape Yl) (shape B))]) (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have td : Tendsto (fun j => dist (Y (φ j)) Yl) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp tl)
  obtain ⟨j,hj⟩ := (td.eventually (gt_mem_nhds hd)).exists
  have l1 : dist (shape (Y (φ j))) (shape Yl) ≤ dist (Y (φ j)) Yl :=
    shape_lipschitz.dist_le_mul _ _ |>.trans (by simp)
  have l2 := dist_triangle (shape (Y (φ j))) (shape Yl) (shape B)
  have := far (φ j)
  linarith

end loc

/-- 靠近参照的单位点组是互异构型。 -/
lemma config_near (h320 : M320) : ∃ d0 > 0, ∀ Y : Points 7, UnitPoints Y →
    dist (shape Y) (shape B) < d0 → Configuration Y := by
  have conf := configured h320
  obtain ⟨p,hp,hmin⟩ := (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 ≠ p.2)).exists_min_image
    (fun p => ‖B p.1 - B p.2‖) ⟨(0,1),by simp⟩
  have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have pos : 0 < ‖B p.1 - B p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (conf.1.ne hp'))
  refine ⟨‖B p.1 - B p.2‖ / 2,by positivity,fun Y u hY => ⟨?_,u⟩⟩
  intro i j e
  by_contra hij
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff Y B dist_nonneg).mp le_rfl
  have ne : σ i ≠ σ j := fun h' => hij (σ.injective h')
  have m := hmin (σ i,σ j) (by simp [ne])
  simp only at m
  have a := h i
  have b := h j
  rw [e] at a
  have tri : ‖B (σ i) - B (σ j)‖ ≤ ‖Y j - Q (B (σ i))‖ + ‖Y j - Q (B (σ j))‖ := by
    rw [← Q.norm_map,map_sub]
    calc ‖Q (B (σ i)) - Q (B (σ j))‖ = ‖(Y j - Q (B (σ j))) - (Y j - Q (B (σ i)))‖ := by
          congr 1; abel
      _ ≤ ‖Y j - Q (B (σ j))‖ + ‖Y j - Q (B (σ i))‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

private lemma transfer {f : ℝ → ℝ} {X Y : Points 7} (m : Minimum (dot f) X)
    (c : Configuration Y) (e : shape X = shape Y) : Minimum (dot f) Y :=
  ⟨c,fun _ cz => (energy_shape f e).symm.trans_le (m.2 _ cz)⟩

private lemma fixed {H M s : ℝ} {v : V} (small : ‖v‖ < s)
    (m : Minimum (dot (designMix H M)) (sliceMap B v)) (l : localConclusion s H M) :
    fixedSlice B v.val := by
  have nv : normalSlice B v.val := v.property
  refine ⟨nv,?_⟩
  intro Q σ h i
  obtain ⟨nw,ew,e⟩ := act nv h
  let w : V := ⟨_,nw⟩
  have eq : shape (sliceMap B w) = shape (sliceMap B v) :=
    (shape_eq_iff _ _).mpr ⟨Q.symm,σ,e⟩
  have c : Configuration (sliceMap B w) := by
    rw [show sliceMap B w = fun j => Q.symm (sliceMap B v (σ j)) from funext e]
    exact config_move m.1 _ _
  have z : w = v := (l v small m).2 w (ew.trans_lt small) (transfer m c eq.symm)
  exact Q.symm_apply_eq.mp (congrArg (fun u : V => u.val i) z)

/-- 固定 `H` 后，`M` 充分大时得到所需的全局最低者。 -/
theorem global_minima (h122 : M122) (h124 : M124) (h309 : M309) (h320 : M320) (h501 : M501)
    (h514 : M514) {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    (grow : ∀ X : Points 7, design7 X → kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X) :
    ∀ᶠ M in atTop, attainedRank 7 (designMix H M) C2v [1,2,4] 3 := by
  obtain ⟨C⟩ := exist_coords h122 h309 h320
  obtain ⟨r,s,hr,hr1,hs,loc⟩ := local_minima C h320 hc grow h122 h124 h514
  obtain ⟨r1,δ1,hr1',hδ1,group,_⟩ := h501 7 B C2v [1,2,4] (configured h320) (full h320)
    (base_type h320)
  obtain ⟨ε,hε,rank⟩ := Metric.eventually_nhds_iff.mp (fixed_rank h320)
  set s' := min s (min r1 ε) with hs'
  have hs'0 : 0 < s' := lt_min hs (lt_min hr1' hε)
  obtain ⟨d1,hd1,rep⟩ := align (configured h320) hs'0
  obtain ⟨d0,hd0,cn⟩ := config_near h320
  have hd : 0 < min d0 d1 := lt_min hd0 hd1
  filter_upwards [localize h122 h124 h320 hH hc grow hd,eventually_ge_atTop (1/r)]
    with M near hM
  have l := loc M hM
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨Y,uY,mY⟩ := exists_closed_min (Coords.mix_smooth H M) (configured h320).2
  have dY := near Y uY mY
  have cY : Configuration Y := cn Y uY (lt_of_lt_of_le dY (min_le_left _ _))
  have MY : Minimum (dot (designMix H M)) Y := ⟨cY,fun Z cz => mY Z cz.2⟩
  obtain ⟨v,hv,eq⟩ := rep Y cY (by rw [dist_comm]; exact lt_of_lt_of_le dY (min_le_right _ _))
  have cv : Configuration (sliceMap B v) := by
    obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp eq.symm
    rw [show sliceMap B v = fun i => Q (Y (σ i)) from funext h]
    exact config_move cY _ _
  have mv := transfer MY cv eq
  have vs : ‖v‖ < s := lt_of_lt_of_le hv (min_le_left _ _)
  have vr1 : ‖v‖ < r1 := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have vε : ‖v‖ < ε := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨nondeg,uniq⟩ := l v vs mv
  have fix := fixed vs mv l
  have ty := (group v.val fix vr1).2
  have er := rank (y := v) (by rwa [dist_zero_right]) fix
  refine ⟨sliceMap B v,⟨⟨mv,fun Z mZ => ?_⟩,nondeg⟩,ty,er⟩
  -- 任一全局最低者都是闭极小者
  have eZ : Energy (dot (designMix H M)) Z = Energy (dot (designMix H M)) Y :=
    le_antisymm (mZ.2 Y cY) (mY Z mZ.1.2)
  have mZc : ∀ W : Points 7, UnitPoints W →
      Energy (dot (designMix H M)) Z ≤ Energy (dot (designMix H M)) W :=
    fun W uW => eZ.trans_le (mY W uW)
  have dZ := near Z mZ.1.2 mZc
  obtain ⟨w,hw,ew⟩ := rep Z mZ.1 (by rw [dist_comm]; exact lt_of_lt_of_le dZ (min_le_right _ _))
  have cw : Configuration (sliceMap B w) := by
    obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp ew.symm
    rw [show sliceMap B w = fun i => Q (Z (σ i)) from funext h]
    exact config_move mZ.1 _ _
  have mw := transfer mZ cw ew
  have := uniq w (lt_of_lt_of_le hw (min_le_left _ _)) mw
  rw [ew,this]

end Sphere.Work.M567
