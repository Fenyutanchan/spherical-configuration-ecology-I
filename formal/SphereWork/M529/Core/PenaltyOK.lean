import SphereWork.M529.Core.Penalty

/-!
# M529：截面坐标中的罚项条件

在约束极小者 `Z` 的截面坐标图 `chartMap Z L` 中，能量与二十八个约束函数满足 `penaltyOK`，
只要给定的权重 `wP` 使一阶条件成立，并在活跃约束微分的公共核上使拉格朗日函数的二阶变分为正。
拉格朗日函数沿过原点的直线就是各点沿大圆运动时的配对和，由此算出其导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- 能量对构型二阶连续可微。 -/
theorem energy_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun X : Points 7 => Energy (dot f) X) := by
  unfold Energy dot
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact hf.comp ((contDiff_apply ℝ (fun _ : Fin 7 => E) i).inner ℝ
    (contDiff_apply ℝ (fun _ : Fin 7 => E) j))

theorem deriv_of {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) : deriv f = f1 :=
  funext fun t => (hf t).deriv

theorem deriv2_of {f f1 f2 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) : iteratedDeriv 2 f = f2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_of hf, deriv_of hf1]

variable {d : ℕ}

open Classical in
/-- 乘子权重：活跃边取 `c · exp (edgeD Z (L y))`，其余为零。 -/
def wP (Z : Points 7) (L : Vec d →ₗ[ℝ] Points 7) (M c : ℝ) (y : Vec d) (i j : Fin 7) : ℝ :=
  if i < j ∧ ⟪Z i, Z j⟫ = M then c * Real.exp (edgeD Z (L y) i j) else 0

theorem wP_of_not {Z : Points 7} {L : Vec d →ₗ[ℝ] Points 7} {M c : ℝ} {y : Vec d} {i j : Fin 7}
    (h : ¬ (i < j ∧ ⟪Z i, Z j⟫ = M)) : wP Z L M c y i j = 0 := by
  unfold wP; rw [ite_eq_right h]

theorem sum_w (G w : Fin 7 → Fin 7 → ℝ) (hw : ∀ i j, ¬ i < j → w i j = 0) :
    ∑ i : Fin 7, ∑ j : Fin 7, w i j * (if i < j then G i j else -1) =
      ∑ i : Fin 7, ∑ j ∈ univ.filter (fun j : Fin 7 => i < j), w i j * G i j := by
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite]
  rw [sum_ite]
  have h0 : ∑ j ∈ univ.filter (fun j : Fin 7 => ¬ i < j), w i j * -1 = 0 :=
    sum_eq_zero fun j hj => by rw [hw i j (mem_filter.mp hj).2, zero_mul]
  rw [h0, add_zero]

/-- 加权配对势。 -/
def Fw (f : ℝ → ℝ) (w : Fin 7 → Fin 7 → ℝ) (M : ℝ) (i j : Fin 7) (t : ℝ) : ℝ :=
  f t + w i j * (t - M)

section alg
variable {f f1 f2 : ℝ → ℝ} (w : Fin 7 → Fin 7 → ℝ) (X V : Points 7)

theorem firstTerm_eq (hf : ∀ t, HasDerivAt f (f1 t) t) :
    firstTerm (fun i j t => f1 t + w i j) X V =
      firstVar f X V + ∑ i, ∑ j ∈ univ.filter (fun j => i < j), w i j * edgeD X V i j := by
  unfold firstTerm firstVar edgeD
  rw [deriv_of hf, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem secondTerm_eq (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) :
    secondTerm (fun i j t => f1 t + w i j) (fun _ _ t => f2 t) X V (gc2 X V) =
      secondVar f X V + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        w i j * (2 * ⟪V i, V j⟫ - ⟪X i, X j⟫ * (‖V i‖ ^ 2 + ‖V j‖ ^ 2)) := by
  unfold secondTerm secondVar edgeD gc2
  rw [deriv_of hf, deriv2_of hf hf1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

end alg

/-- 截面坐标中的罚项条件。 -/
theorem penaltyOK_of {f f1 f2 : ℝ → ℝ} (hfc : ContDiff ℝ 2 f)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    {Z : Points 7} {M c : ℝ} (hc : 0 < c) (hmax : MaxLe Z M)
    {L : Vec d →ₗ[ℝ] Points 7} {y : Vec d}
    (h1 : ∀ x, firstVar f Z (L x) + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      wP Z L M c y i j * edgeD Z (L x) i j = 0)
    (h2 : ∀ x, x ≠ 0 → (∀ i j, i < j → ⟪Z i, Z j⟫ = M → edgeD Z (L x) i j = 0) →
      0 < secondVar f Z (L x) + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        wP Z L M c y i j * (2 * ⟪L x i, L x j⟫ - M * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2))) :
    penaltyOK (fun x => Energy (dot f) (chartMap Z L x)) (aOf (chartMap Z L) M) c y := by
  set P := chartMap Z L with hPdef
  set W := wP Z L M c y with hW
  have hP0 : P 0 = Z := chartMap_zero Z L
  have hPc : ContDiffAt ℝ 2 P 0 :=
    chartMap_contDiffAt Z L (fun i => by simp)
  have hline (x : Vec d) (s : ℝ) : P (0 + s • x) = gc Z (L x) s := by
    rw [zero_add, hPdef, chartMap, map_smul, gc_eq]
  -- 各点坐标二阶连续可微
  have hPi (i : Fin 7) : ContDiffAt ℝ 2 (fun x => P x i) 0 :=
    (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp (0 : Vec d) hPc
  have hgc : ContDiffAt ℝ 2 (fun x => Energy (dot f) (P x)) 0 :=
    (energy_contDiff hfc).contDiffAt.comp (0 : Vec d) hPc
  have hac (m : Fin 49) : ContDiffAt ℝ 2 (aOf P M m) 0 := by
    unfold aOf
    split_ifs
    · exact ((hPi _).inner ℝ (hPi _)).sub contDiffAt_const
    · exact contDiffAt_const
  -- 约束在原点的值
  have ha0 (m : Fin 49) : aOf P M m 0 = 0 ↔
      ((pairIdx m).1 < (pairIdx m).2 ∧ ⟪Z (pairIdx m).1, Z (pairIdx m).2⟫ = M) := by
    unfold aOf
    rw [hP0]
    split_ifs with h
    · constructor
      · intro e; exact ⟨h, by linarith⟩
      · rintro ⟨-, e⟩; rw [e, sub_self]
    · constructor
      · intro e; norm_num at e
      · rintro ⟨e, -⟩; exact absurd e h
  -- 约束的一阶导数
  have hda (m : Fin 49) (x : Vec d) (h : (pairIdx m).1 < (pairIdx m).2) :
      fderiv ℝ (aOf P M m) 0 x = edgeD Z (L x) (pairIdx m).1 (pairIdx m).2 := by
    apply fderiv_eq ((hac m).differentiableAt (by norm_num))
    have hfun : (fun s : ℝ => aOf P M m (0 + s • x)) = fun s =>
        ⟪gc Z (L x) s (pairIdx m).1, gc Z (L x) s (pairIdx m).2⟫ - M := by
      funext s; unfold aOf; rw [ite_eq_left h, hline]
    rw [hfun]
    have hd := gc_deriv Z (L x) 0
    have hin := ((hasDerivAt_point hd (pairIdx m).1).inner ℝ
      (hasDerivAt_point hd (pairIdx m).2)).sub_const M
    refine hin.congr_deriv ?_
    rw [gc_zero, gc1_zero, edgeD, add_comm]
  -- 权重
  have hw (m : Fin 49) : (if aOf P M m 0 = 0 then c * Real.exp (fderiv ℝ (aOf P M m) 0 y)
      else 0) = W (pairIdx m).1 (pairIdx m).2 := by
    by_cases h : (pairIdx m).1 < (pairIdx m).2 ∧ ⟪Z (pairIdx m).1, Z (pairIdx m).2⟫ = M
    · rw [ite_eq_left ((ha0 m).mpr h), hda m y h.1, hW, wP, ite_eq_left h]
    · rw [ite_eq_right (fun e => h ((ha0 m).mp e)), hW, wP_of_not h]
  have hWz : ∀ i j, ¬ i < j → W i j = 0 := fun i j h => wP_of_not (fun e => h e.1)
  -- 拉格朗日函数
  have hLag (x : Vec d) : Energy (dot f) (P x) + ∑ m, (if aOf P M m 0 = 0 then
      c * Real.exp (fderiv ℝ (aOf P M m) 0 y) else 0) * aOf P M m x =
      pairSum (Fw f W M) (P x) := by
    simp only [hw]
    have hs := sum_pairIdx (fun i j => W i j * (if i < j then ⟪P x i, P x j⟫ - M else -1))
    have hs' : ∑ m : Fin 49, W (pairIdx m).1 (pairIdx m).2 * aOf P M m x =
        ∑ m : Fin 49, W (pairIdx m).1 (pairIdx m).2 * (if (pairIdx m).1 < (pairIdx m).2 then
          ⟪P x (pairIdx m).1, P x (pairIdx m).2⟫ - M else -1) := rfl
    rw [hs', hs, sum_w _ _ hWz]
    unfold pairSum Fw Energy dot
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
  have hFw (i j : Fin 7) (t : ℝ) :
      HasDerivAt (Fw f W M i j) ((fun i j t => f1 t + W i j) i j t) t := by
    have h := (hf t).add (((hasDerivAt_id t).sub_const M).const_mul (W i j))
    refine h.congr_deriv ?_
    simp
  have hF1w (i j : Fin 7) (t : ℝ) :
      HasDerivAt ((fun i j t => f1 t + W i j) i j) ((fun (_ _ : Fin 7) t => f2 t) i j t) t :=
    (hf1 t).add_const _
  -- 拉格朗日函数二阶连续可微
  have hLc : ContDiffAt ℝ 2 (fun x => pairSum (Fw f W M) (P x)) 0 := by
    have he : (fun x => pairSum (Fw f W M) (P x)) = fun x => Energy (dot f) (P x) +
        ∑ m, (if aOf P M m 0 = 0 then c * Real.exp (fderiv ℝ (aOf P M m) 0 y) else 0) *
          aOf P M m x := by
      funext x; rw [hLag]
    rw [he]
    exact hgc.add (ContDiffAt.sum fun m _ => contDiffAt_const.mul (hac m))
  -- 沿直线的导数
  have hcurve (x : Vec d) (s : ℝ) : HasDerivAt (fun s => pairSum (Fw f W M) (P (0 + s • x)))
      (firstTerm (fun i j t => f1 t + W i j) (gc Z (L x) s) (gc1 Z (L x) s)) s := by
    have hfun : (fun s => pairSum (Fw f W M) (P (0 + s • x))) =
        fun s => pairSum (Fw f W M) (gc Z (L x) s) := by
      funext s; rw [hline]
    rw [hfun]
    exact hasDerivAt_pairSum hFw (gc_deriv Z (L x) s)
  unfold penaltyOK
  intro w Lg
  have hLg : Lg = fun x => pairSum (Fw f W M) (P x) := funext hLag
  refine ⟨hc, hgc, fun m => ⟨hac m, ?_⟩, ?_, ?_⟩
  · unfold aOf
    rw [hP0]
    split_ifs with h
    · linarith [hmax _ _ h]
    · norm_num
  · rw [hLg]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [fderiv_eq (hLc.differentiableAt (by norm_num)) (hcurve x 0), gc_zero, gc1_zero,
      firstTerm_eq W Z (L x) hf]
    exact h1 x
  · intro x hx hker
    rw [hLg]
    have hh := hess_eq hLc (Eventually.of_forall (hcurve x))
      (hasDerivAt_firstTerm hF1w (by simpa [gc1_zero] using gc_deriv Z (L x) 0)
        (gc1_deriv Z (L x)))
    rw [hh, gc_zero, gc1_zero, secondTerm_eq W Z (L x) hf hf1]
    have hact : ∀ i j, i < j → ⟪Z i, Z j⟫ = M → edgeD Z (L x) i j = 0 := by
      intro i j hij he
      have hm := hker (pairIdx.symm (i, j)) ((ha0 _).mpr (by simpa using ⟨hij, he⟩))
      rwa [hda _ x (by simpa using hij), Equiv.apply_symm_apply] at hm
    have hpos := h2 x hx hact
    have hsum : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        W i j * (2 * ⟪L x i, L x j⟫ - ⟪Z i, Z j⟫ * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2)) =
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        W i j * (2 * ⟪L x i, L x j⟫ - M * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i < j ∧ ⟪Z i, Z j⟫ = M
      · rw [h.2]
      · rw [hW, wP_of_not h, zero_mul, zero_mul]
    rw [hsum]
    exact hpos

end Sphere.Work.M529
