import SphereWork.M542.Odd

/-!
# M542：奇方向二次型的强制性

由 M535，编码处奇、切向、`w_0 = 0` 且步距二行为零的非零方向上 `Qf > 0`（`w_0 = 0` 与
奇性排除了旋转）。在六维系数单位球上用紧性取 `K`，使 `Qf + K·LA` 在编码处一致为正；
再由管引理推广到编码附近的点组，并按齐次性推广到所有系数。最后把对称点组处任意奇、
`w_0 = 0` 的切向场写成系数形式，得到 `c₀ ∑‖w_i‖² ≤ Qf + K·LA`。
本文件复制自本人已合并的 `SphereWork/M545/Coerc.lean`（PR #846）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 连续性 -/

section cont
variable {F : Type*} [TopologicalSpace F]

@[fun_prop]
theorem cont_coord {g : F → E} (hg : Continuous g) (k : Fin 3) : Continuous (fun x => g x k) :=
  (EuclideanSpace.proj k : StrongDual ℝ E).continuous.comp hg

@[fun_prop]
theorem cont_xyz {a b c : F → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => xyz (a x) (b x) (c x)) := by
  have e : (fun x => xyz (a x) (b x) (c x)) =
      fun x => a x • xyz 1 0 0 + b x • xyz 0 1 0 + c x • xyz 0 0 1 :=
    funext fun x => xyz_split _ _ _
  rw [e]
  fun_prop

end cont

section Qcont
variable {k : ℕ} (w lam : Fin k → ℝ) (β : ℝ)

theorem cont_fd : Continuous (fd w lam) := by unfold fd; fun_prop
theorem cont_fdd : Continuous (fdd w lam) := by unfold fdd; fun_prop

theorem cont_Qf : Continuous (fun p : Points 8 × Points 8 => Qf w lam β p.1 p.2) := by
  have h1 := cont_fd w lam
  have h2 := cont_fdd w lam
  unfold Qf edgeD
  fun_prop

theorem cont_LA : Continuous (fun p : Points 8 × Points 8 => LA p.1 p.2) := by
  unfold LA edgeD
  fun_prop

theorem cont_tau : Continuous tau := by unfold tau; fun_prop

theorem cont_wc : Continuous (fun p : Points 8 × (Fin 6 → ℝ) => wc p.1 p.2) := by
  have ht := cont_tau
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [wc, V1, V2, V3, Zv, Fv, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

end Qcont

/-! ## 正性的紧性引理 -/

theorem pd_of_kernel {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsCompact S)
    {Q L : α → ℝ} (hQ : Continuous Q) (hL : Continuous L) (hL0 : ∀ x, 0 ≤ L x)
    (hpos : ∀ x ∈ S, L x = 0 → 0 < Q x) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ x ∈ S, c ≤ Q x + K * L x := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨0, 1, le_rfl, one_pos, fun x hx => by rw [hE] at hx; exact absurd hx (by simp)⟩
  obtain ⟨xB, -, hxB⟩ := hS.exists_isMinOn hne hQ.continuousOn
  set B := |Q xB| with hB
  have hQB : ∀ x ∈ S, -B ≤ Q x := fun x hx => (neg_abs_le _).trans (hxB hx)
  -- 零点集上的正下界
  set S0 := S ∩ {x | L x = 0} with hS0
  have hS0c : IsCompact S0 := hS.inter_right (isClosed_eq hL continuous_const)
  obtain ⟨m0, hm0, hm0Q⟩ : ∃ m0 : ℝ, 0 < m0 ∧ ∀ x ∈ S0, 2 * m0 ≤ Q x := by
    rcases S0.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact absurd hx (by simp)⟩
    · obtain ⟨x0, hx0, hmin⟩ := hS0c.exists_isMinOn h0 hQ.continuousOn
      have hq := hpos x0 hx0.1 hx0.2
      exact ⟨Q x0 / 2, by positivity, fun x hx => by have := hmin hx; simp at this; linarith⟩
  -- 其余部分上 `L` 的正下界
  set T := S ∩ {x | Q x ≤ m0} with hT
  have hTc : IsCompact T := hS.inter_right (isClosed_le hQ continuous_const)
  obtain ⟨ε, hε, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T, ε ≤ L x := by
    rcases T.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact absurd hx (by simp)⟩
    · obtain ⟨x0, hx0, hmin⟩ := hTc.exists_isMinOn h0 hL.continuousOn
      have hL0' : 0 < L x0 := by
        rcases (hL0 x0).lt_or_eq with h | h
        · exact h
        · have := hm0Q x0 ⟨hx0.1, h.symm⟩
          have := hx0.2
          simp only [Set.mem_ofPred_eq] at this
          linarith
      exact ⟨L x0, hL0', fun x hx => hmin hx⟩
  refine ⟨(B + m0) / ε, m0, by positivity, hm0, fun x hx => ?_⟩
  by_cases hq : m0 < Q x
  · have : 0 ≤ (B + m0) / ε * L x := mul_nonneg (by positivity) (hL0 x)
    linarith
  · have hxT : x ∈ T := ⟨hx, by simp only [Set.mem_ofPred_eq]; linarith⟩
    have h1 := hεL x hxT
    have h2 : (B + m0) / ε * ε ≤ (B + m0) / ε * L x :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [div_mul_cancel₀ _ hε.ne'] at h2
    linarith [hQB x hx]

end Sphere.Work.M542
