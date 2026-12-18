import SphereWork.M542.OddPos

/-!
# M542：沿截面曲线的二次型

`inHalf M (u t) (v t) (ψ t)` 在参数二阶光滑时关于 `t` 二阶光滑。沿这样的单位点组曲线，
在驻点处加权能量的二阶导数等于速度上的二次型。乘子矩阵下的加权能量等于能量加上
各边乘子乘内积；若曲线上所有带乘子的边的内积都不变，则二次型等于能量本身的二阶导数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 光滑性 -/

theorem contDiffAt_xyz {x y z : ℝ → ℝ} {t0 : ℝ} {n : WithTop ℕ∞} (hx : ContDiffAt ℝ n x t0)
    (hy : ContDiffAt ℝ n y t0) (hz : ContDiffAt ℝ n z t0) :
    ContDiffAt ℝ n (fun t => xyz (x t) (y t) (z t)) t0 := by
  have e : (fun t => xyz (x t) (y t) (z t)) =
      fun t => x t • xyz 1 0 0 + y t • xyz 0 1 0 + z t • xyz 0 0 1 :=
    funext fun t => xyz_split _ _ _
  rw [e]
  exact ((hx.smul contDiffAt_const).add (hy.smul contDiffAt_const)).add (hz.smul contDiffAt_const)

theorem polar_contDiffAt {z φ : ℝ → ℝ} {t0 : ℝ} {n : WithTop ℕ∞} (hz : ContDiffAt ℝ n z t0)
    (hφ : ContDiffAt ℝ n φ t0) (h1 : z t0 ^ 2 < 1) :
    ContDiffAt ℝ n (fun t => polar (z t) (φ t)) t0 := by
  have hR : ContDiffAt ℝ n (fun t => R (z t)) t0 := by
    unfold R
    exact (contDiffAt_const.sub (hz.pow 2)).sqrt (by linarith)
  simp only [polar_coords]
  exact contDiffAt_xyz (hR.mul hφ.cos) (hR.mul hφ.sin) hz

theorem inHalf_contDiffAt {M : ℝ} {u v ψ : ℝ → ℝ} {t0 : ℝ} {n : WithTop ℕ∞}
    (hu : ContDiffAt ℝ n u t0) (hv : ContDiffAt ℝ n v t0) (hψ : ContDiffAt ℝ n ψ t0)
    (hG : Good (hA (M, u t0, v t0, ψ t0)) (hB (M, u t0, v t0, ψ t0)) (hH (M, u t0, v t0, ψ t0))
      (hE (M, u t0, v t0, ψ t0)) (hC (M, u t0, v t0, ψ t0)) (hS (M, u t0, v t0, ψ t0))) :
    ContDiffAt ℝ n (fun t => inHalf M (u t) (v t) (ψ t)) t0 := by
  have ha1 : (Real.sqrt M * Real.exp (u t0)) ^ 2 < 1 := by
    have := hG.ua; simp only [hA] at this; linarith
  have hb1 : (-(Real.sqrt M * Real.exp (v t0))) ^ 2 < 1 := by
    have := hG.ub; simp only [hB] at this; rw [neg_sq]; linarith
  have hh1 : (Real.sqrt M * Real.exp (-u t0)) ^ 2 < 1 := by
    have := hG.uh; simp only [hH] at this; linarith
  have he1 : (-(Real.sqrt M * Real.exp (-v t0))) ^ 2 < 1 := by
    have := hG.ue; simp only [hE] at this; rw [neg_sq]; linarith
  have cA : ContDiffAt ℝ n (fun t => Real.sqrt M * Real.exp (u t)) t0 :=
    contDiffAt_const.mul hu.exp
  have cB : ContDiffAt ℝ n (fun t => -(Real.sqrt M * Real.exp (v t))) t0 :=
    (contDiffAt_const.mul hv.exp).neg
  have cH : ContDiffAt ℝ n (fun t => Real.sqrt M * Real.exp (-u t)) t0 :=
    contDiffAt_const.mul hu.neg.exp
  have cE : ContDiffAt ℝ n (fun t => -(Real.sqrt M * Real.exp (-v t))) t0 :=
    (contDiffAt_const.mul hv.neg.exp).neg
  have cθ : ∀ k : ℝ, ContDiffAt ℝ n (fun t => Real.pi / 4 + ψ t + k) t0 :=
    fun k => (contDiffAt_const.add hψ).add contDiffAt_const
  have cθ0 : ContDiffAt ℝ n (fun t => Real.pi / 4 + ψ t) t0 := contDiffAt_const.add hψ
  rw [contDiffAt_pi]
  intro k
  simp only [inHalf_pt]
  fin_cases k
  · exact polar_contDiffAt cA contDiffAt_const ha1
  · exact polar_contDiffAt cB cθ0 hb1
  · exact polar_contDiffAt cH contDiffAt_const hh1
  · exact polar_contDiffAt cE (cθ _) he1
  · exact polar_contDiffAt cA contDiffAt_const ha1
  · exact polar_contDiffAt cB (cθ _) hb1
  · exact polar_contDiffAt cH contDiffAt_const hh1
  · exact polar_contDiffAt cE (cθ _) he1

theorem deriv_differentiableAt' {γ : ℝ → Points 8} {t0 : ℝ} (hγ : ContDiffAt ℝ 2 γ t0) :
    DifferentiableAt ℝ (deriv γ) t0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) t0 := hγ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ γ t 1) t0 := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt (by norm_num)

/-! ## 沿曲线的二次型 -/

/-- 沿二阶光滑的单位点组曲线，驻点处二次型等于加权能量的二阶导数。 -/
theorem qform_along {f f1 f2 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) {W : Fin 8 → Fin 8 → ℝ} (hW : ∀ i j, W i j = W j i)
    {Γ : ℝ → Points 8} {t0 : ℝ} (hΓc : ContDiffAt ℝ 2 Γ t0)
    (hunit : ∀ᶠ t in 𝓝 t0, ∀ i, ‖Γ t i‖ = 1)
    (hpar : ∀ i, force (Γ t0) (cc f (Γ t0) W) i =
      ⟪force (Γ t0) (cc f (Γ t0) W) i, Γ t0 i⟫ • Γ t0 i)
    {g : ℝ → ℝ} {K : ℝ} (hg : ∀ᶠ t in 𝓝 t0, lam W f (Γ t) = g t + K) :
    iteratedDeriv 2 g t0 = qform f (Γ t0) W (deriv Γ t0) := by
  have hΓ : ∀ᶠ t in 𝓝 t0, HasDerivAt Γ (deriv Γ t) t := by
    filter_upwards [hΓc.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have hΓ1 : HasDerivAt (deriv Γ) (deriv (deriv Γ) t0) t0 :=
    (deriv_differentiableAt' hΓc).hasDerivAt
  exact iter2_lam hf hf1 hW hΓ hΓ1 hunit hpar hg

/-- 乘子矩阵下的加权能量。 -/
theorem lam_wmat (f : ℝ → ℝ) (A0 A1 B0 B1 m12 m23 m34 : ℝ) (Y : Points 8) :
    lam (wmat A0 A1 B0 B1 m12 m23 m34) f Y = Energy (dot f) Y +
      (A0 * (⟪Y 0, Y 2⟫ + ⟪Y 4, Y 6⟫) + A1 * (⟪Y 0, Y 6⟫ + ⟪Y 2, Y 4⟫) +
        B0 * (⟪Y 1, Y 3⟫ + ⟪Y 5, Y 7⟫) + B1 * (⟪Y 1, Y 7⟫ + ⟪Y 3, Y 5⟫) +
        m12 * (⟪Y 1, Y 2⟫ + ⟪Y 5, Y 6⟫) + m23 * (⟪Y 2, Y 3⟫ + ⟪Y 6, Y 7⟫) +
        m34 * (⟪Y 3, Y 4⟫ + ⟪Y 0, Y 7⟫)) := by
  unfold lam Energy dot
  rw [sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib, wmat_sum]

/-- `inHalf` 点组的步距二内积都等于 `M`，三对近端边各自相等。 -/
theorem inHalf_pairs {p : P4} (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (hM : 0 ≤ p.1) :
    let Y := inHalf p.1 p.2.1 p.2.2.1 p.2.2.2
    ⟪Y 0, Y 2⟫ = p.1 ∧ ⟪Y 4, Y 6⟫ = p.1 ∧ ⟪Y 0, Y 6⟫ = p.1 ∧ ⟪Y 2, Y 4⟫ = p.1 ∧
      ⟪Y 1, Y 3⟫ = p.1 ∧ ⟪Y 5, Y 7⟫ = p.1 ∧ ⟪Y 1, Y 7⟫ = p.1 ∧ ⟪Y 3, Y 5⟫ = p.1 ∧
      ⟪Y 5, Y 6⟫ = ⟪Y 1, Y 2⟫ ∧ ⟪Y 6, Y 7⟫ = ⟪Y 2, Y 3⟫ ∧ ⟪Y 0, Y 7⟫ = ⟪Y 3, Y 4⟫ := by
  intro Y
  have hY : Y = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := inHalf_hgt p
  have hah := hAH p hM
  have hbe := hBE p hM
  rw [hY]
  simp only [hG.ip, tab]
  simp [hah, hbe]

end Sphere.Work.M542
