import SphereWork.M542.Second

/-!
# M542：奇方向上二次型的正性

单个原子 `softExp s` 是有限正谱，由 M545 的强制性（经 M535）得到：编码附近的对称点组上，
奇、零起点且步距二边微分为零的切向场满足 `c₀∑‖u_i‖² ≤ secondVar + β_s ∑(2⟪u_k,u_{k+2}⟫ - G(…))`。
两原子势按权相加。乘子矩阵的步距二值接近 `β = β_{s₁} + w β_{s₂}`、近端值接近零时，
二次型与上式之差至多 `28η ∑‖u_i‖²`，故二次型为正或场为零。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 单个原子的强制性 -/

/-- 步距二边上的二阶项和。 -/
def SA (m u : Points 8) : ℝ :=
  ∑ k, (2 * ⟪u k, u (k + 2)⟫ - ⟪m k, m (k + 2)⟫ * (‖u k‖ ^ 2 + ‖u (k + 2)‖ ^ 2))

theorem fd_one (s t : ℝ) (hs : s ≠ 0) : fd ![1 / s] ![s] t = deriv (softExp s) t := by
  rw [deriv_softExp hs]; simp [fd]; field_simp

theorem fdd_one (s t : ℝ) (hs : s ≠ 0) : fdd ![1 / s] ![s] t = iteratedDeriv 2 (softExp s) t := by
  rw [deriv2_softExp hs]; simp [fdd]; field_simp

theorem coerc_atom (hM535 : M535) {s : ℝ} (hs : 0 < s) :
    ∃ c0 ρ : ℝ, 0 < c0 ∧ 0 < ρ ∧ ∀ m : Points 8, dist m optEight < ρ → (∀ i, ‖m i‖ = 1) →
      (∀ i, m (i + 4) = tau (m i)) → ∀ u : Points 8, Tangent m u →
      (∀ i, u (i + 4) = -tau (u i)) → u 0 = 0 → (∀ k, edgeD m u k (k + 2) = 0) →
      c0 * ∑ i, ‖u i‖ ^ 2 ≤ secondVar (softExp s) m u + eightBeta s * SA m u := by
  have hf : ∀ t : ℝ, t < 1 → softExp s t = -(1 / s) + ∑ j, ![1 / s] j * expPot (![s] j) t := by
    intro t _
    simp [softExp, expPot]; field_simp; ring
  obtain ⟨K, c0, ρ, -, hc0, hρ, hco⟩ := coerc hM535 hf (fun j => by fin_cases j; simp [hs]) one_pos
  refine ⟨c0, ρ, hc0, hρ, fun m hm hmn hsym u hu hodd hu0 hA => ?_⟩
  have h := hco m hm hmn hsym u hu hodd hu0
  have hLA : LA m u = 0 := by unfold LA; simp [hA]
  have hβ : betaF ![1 / s] ![s] = eightBeta s := by simp [betaF]; field_simp
  have hQ : Qf ![1 / s] ![s] (betaF ![1 / s] ![s]) m u =
      secondVar (softExp s) m u + eightBeta s * SA m u := by
    unfold Qf secondVar SA
    rw [hβ]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [fd_one s _ hs.ne', fdd_one s _ hs.ne']
  rw [hLA, mul_zero, add_zero, hQ] at h
  exact h

/-! ## 二次型的展开 -/

theorem qform_eq (f : ℝ → ℝ) (Z : Points 8) (W : Fin 8 → Fin 8 → ℝ) (u : Points 8) :
    qform f Z W u = secondVar f Z u + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      W i j * (2 * ⟪u i, u j⟫ - ⟪Z i, Z j⟫ * (‖u i‖ ^ 2 + ‖u j‖ ^ 2)) := by
  unfold qform bform secondVar cc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem secondVar_pot {s1 s2 w : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (Z u : Points 8) :
    secondVar (pot s1 s2 w) Z u = secondVar (softExp s1) Z u + w * secondVar (softExp s2) Z u := by
  have d0 : ∀ t, deriv (pot s1 s2 w) t = deriv (softExp s1) t + w * deriv (softExp s2) t := by
    intro t
    rw [(pot_hasDerivAt w hs1 hs2 t).deriv, deriv_softExp hs1, deriv_softExp hs2]; rfl
  have d2 : ∀ t, iteratedDeriv 2 (pot s1 s2 w) t =
      iteratedDeriv 2 (softExp s1) t + w * iteratedDeriv 2 (softExp s2) t := by
    intro t
    have hd : deriv (pot s1 s2 w) = pot1 s1 s2 w :=
      funext fun t => (pot_hasDerivAt w hs1 hs2 t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (pot1_hasDerivAt w t).deriv,
      deriv2_softExp hs1, deriv2_softExp hs2]
    rfl
  unfold secondVar
  simp only [d0, d2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- 单个二阶项的界。 -/
theorem S_bound {x y u v : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |2 * ⟪u, v⟫ - ⟪x, y⟫ * (‖u‖ ^ 2 + ‖v‖ ^ 2)| ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 : |⟪x, y⟫| ≤ 1 := by
    have := abs_real_inner_le_norm x y; rw [hx, hy, one_mul] at this; exact this
  have h2 : |2 * ⟪u, v⟫| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm u v
    rw [abs_mul, abs_two]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]
  have h3 : |⟪x, y⟫ * (‖u‖ ^ 2 + ‖v‖ ^ 2)| ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2)]
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  calc |2 * ⟪u, v⟫ - ⟪x, y⟫ * (‖u‖ ^ 2 + ‖v‖ ^ 2)|
      ≤ |2 * ⟪u, v⟫| + |⟪x, y⟫ * (‖u‖ ^ 2 + ‖v‖ ^ 2)| := abs_sub _ _
    _ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by linarith

theorem pair_le_sum (n : Fin 8 → ℝ) (hn : ∀ k, 0 ≤ n k) {i j : Fin 8} (hij : i ≠ j) :
    n i + n j ≤ ∑ k, n k := by
  have h : ∑ k ∈ ({i, j} : Finset (Fin 8)), n k ≤ ∑ k, n k :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hn k)
  rwa [Finset.sum_pair hij] at h

/-- 步距二边上的二阶项和按边展开。 -/
theorem SA_eq (m u : Points 8) :
    SA m u = (2 * ⟪u 0, u 2⟫ - ⟪m 0, m 2⟫ * (‖u 0‖ ^ 2 + ‖u 2‖ ^ 2)) +
      (2 * ⟪u 1, u 3⟫ - ⟪m 1, m 3⟫ * (‖u 1‖ ^ 2 + ‖u 3‖ ^ 2)) +
      (2 * ⟪u 2, u 4⟫ - ⟪m 2, m 4⟫ * (‖u 2‖ ^ 2 + ‖u 4‖ ^ 2)) +
      (2 * ⟪u 3, u 5⟫ - ⟪m 3, m 5⟫ * (‖u 3‖ ^ 2 + ‖u 5‖ ^ 2)) +
      (2 * ⟪u 4, u 6⟫ - ⟪m 4, m 6⟫ * (‖u 4‖ ^ 2 + ‖u 6‖ ^ 2)) +
      (2 * ⟪u 5, u 7⟫ - ⟪m 5, m 7⟫ * (‖u 5‖ ^ 2 + ‖u 7‖ ^ 2)) +
      (2 * ⟪u 0, u 6⟫ - ⟪m 0, m 6⟫ * (‖u 0‖ ^ 2 + ‖u 6‖ ^ 2)) +
      (2 * ⟪u 1, u 7⟫ - ⟪m 1, m 7⟫ * (‖u 1‖ ^ 2 + ‖u 7‖ ^ 2)) := by
  unfold SA
  rw [Fin.sum_univ_eight]
  simp only [show (0 : Fin 8) + 2 = 2 from rfl, show (1 : Fin 8) + 2 = 3 from rfl,
    show (2 : Fin 8) + 2 = 4 from rfl, show (3 : Fin 8) + 2 = 5 from rfl,
    show (4 : Fin 8) + 2 = 6 from rfl, show (5 : Fin 8) + 2 = 7 from rfl,
    show (6 : Fin 8) + 2 = 0 from rfl, show (7 : Fin 8) + 2 = 1 from rfl]
  rw [real_inner_comm (u 6) (u 0), real_inner_comm (m 6) (m 0), real_inner_comm (u 7) (u 1),
    real_inner_comm (m 7) (m 1)]
  ring

/-! ## 奇方向的正性 -/

/-- 奇、零起点、步距二核中的切向场上二次型为正或场为零。 -/
theorem odd_pos (hM535 : M535) {s1 s2 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ ∀ (Z : Points 8) (w A0 A1 B0 B1 m12 m23 m34 : ℝ),
      dist Z optEight < ρ → (∀ i, ‖Z i‖ = 1) → (∀ i, Z (i + 4) = tau (Z i)) → 0 ≤ w →
      |A0 - (eightBeta s1 + w * eightBeta s2)| < η →
      |A1 - (eightBeta s1 + w * eightBeta s2)| < η →
      |B0 - (eightBeta s1 + w * eightBeta s2)| < η →
      |B1 - (eightBeta s1 + w * eightBeta s2)| < η → |m12| < η → |m23| < η → |m34| < η →
      ∀ u : Points 8, Tangent Z u → (∀ i, u (i + 4) = -tau (u i)) → u 0 = 0 →
      (∀ k, edgeD Z u k (k + 2) = 0) →
      u = 0 ∨ 0 < qform (pot s1 s2 w) Z (wmat A0 A1 B0 B1 m12 m23 m34) u := by
  obtain ⟨c1, ρ1, hc1, hρ1, h1⟩ := coerc_atom hM535 hs1
  obtain ⟨c2, ρ2, hc2, hρ2, h2⟩ := coerc_atom hM535 hs2
  refine ⟨min ρ1 ρ2, c1 / 64, lt_min hρ1 hρ2, by positivity,
    fun Z w A0 A1 B0 B1 m12 m23 m34 hZ hn hsym hw e0 e1 e2 e3 e4 e5 e6 u hu hodd hu0 hA => ?_⟩
  by_cases hz : u = 0
  · exact Or.inl hz
  right
  set N := ∑ i, ‖u i‖ ^ 2 with hN
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hz
    have := pair_le_sum (fun k => ‖u k‖ ^ 2) (fun k => sq_nonneg _)
      (show (i : Fin 8) ≠ i + 1 by intro h; have := congrArg (· - i) h; simp at this)
    have hp : 0 < ‖u i‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖u (i + 1)‖]
  have k1 := h1 Z (lt_of_lt_of_le hZ (min_le_left _ _)) hn hsym u hu hodd hu0 hA
  have k2 := h2 Z (lt_of_lt_of_le hZ (min_le_right _ _)) hn hsym u hu hodd hu0 hA
  set S : Fin 8 → Fin 8 → ℝ := fun i j => 2 * ⟪u i, u j⟫ - ⟪Z i, Z j⟫ * (‖u i‖ ^ 2 + ‖u j‖ ^ 2)
    with hSdef
  have hSb : ∀ i j, i ≠ j → |S i j| ≤ 2 * N := fun i j hij =>
    (S_bound (hn i) (hn j)).trans (by
      have := pair_le_sum (fun k => ‖u k‖ ^ 2) (fun k => sq_nonneg _) hij; linarith)
  have hq : qform (pot s1 s2 w) Z (wmat A0 A1 B0 B1 m12 m23 m34) u =
      (secondVar (softExp s1) Z u + eightBeta s1 * SA Z u) +
        w * (secondVar (softExp s2) Z u + eightBeta s2 * SA Z u) +
      ((A0 - (eightBeta s1 + w * eightBeta s2)) * (S 0 2 + S 4 6) +
        (A1 - (eightBeta s1 + w * eightBeta s2)) * (S 0 6 + S 2 4) +
        (B0 - (eightBeta s1 + w * eightBeta s2)) * (S 1 3 + S 5 7) +
        (B1 - (eightBeta s1 + w * eightBeta s2)) * (S 1 7 + S 3 5) +
        m12 * (S 1 2 + S 5 6) + m23 * (S 2 3 + S 6 7) + m34 * (S 3 4 + S 0 7)) := by
    rw [qform_eq, secondVar_pot hs1.ne' hs2.ne', wmat_sum, SA_eq]
    simp only [hSdef]
    ring
  have tb : ∀ (x : ℝ) (i j k l : Fin 8), |x| < c1 / 64 → i ≠ j → k ≠ l →
      -(c1 / 64 * (4 * N)) ≤ x * (S i j + S k l) := by
    intro x i j k l hx hij hkl
    have hs : |S i j + S k l| ≤ 4 * N := by
      have := abs_add_le (S i j) (S k l)
      linarith [hSb i j hij, hSb k l hkl]
    have : |x * (S i j + S k l)| ≤ c1 / 64 * (4 * N) := by
      rw [abs_mul]
      exact mul_le_mul hx.le hs (abs_nonneg _) (by positivity)
    linarith [neg_abs_le (x * (S i j + S k l))]
  have t0 := tb _ 0 2 4 6 e0 (by decide) (by decide)
  have t1 := tb _ 0 6 2 4 e1 (by decide) (by decide)
  have t2 := tb _ 1 3 5 7 e2 (by decide) (by decide)
  have t3 := tb _ 1 7 3 5 e3 (by decide) (by decide)
  have t4 := tb _ 1 2 5 6 e4 (by decide) (by decide)
  have t5 := tb _ 2 3 6 7 e5 (by decide) (by decide)
  have t6 := tb _ 3 4 0 7 e6 (by decide) (by decide)
  have hw2 : 0 ≤ w * (secondVar (softExp s2) Z u + eightBeta s2 * SA Z u) :=
    mul_nonneg hw (le_trans (by positivity) k2)
  have hcN : 0 < c1 * N := mul_pos hc1 hNpos
  rw [hq]
  linarith only [k1, hw2, t0, t1, t2, t3, t4, t5, t6, hcN]

end Sphere.Work.M542
