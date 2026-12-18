import SphereWork.M542.SliceLim

/-!
# M542：两条近端约束活跃的曲线点（固定放宽量）

曲线点 `p = cpt M v₀` 处两条近端边 `(1,2), (2,3)` 取 `M`。由能量沿 `x, y` 方向的偏导数为负，
克拉默法则给出两个正的近端乘子，满足 `x, y` 两个驻点式；沿曲线求导且曲线能量在 `v₀` 处驻定，
给出 `ψ` 方向的驻点式。偶部的核是曲线切向，其上二次型等于曲线能量的二阶导数；
奇部由强制性控制。于是得到正接触。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 截面能量沿 `x, y, ψ` 方向的导数（两原子势）。 -/
def Fd (s1 s2 w : ℝ) (p d : P4) : ℝ :=
  fderiv ℝ (F (softExp s1)) p d + w * fderiv ℝ (F (softExp s2)) p d

/-- 两条近端约束的乘子。 -/
def muA (s1 s2 w : ℝ) (p : P4) : ℝ :=
  mu1 (Fd s1 s2 w p wx) (Fd s1 s2 w p wy) (d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (1 / 2) 0)
    (d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0)
    (d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0)
    (d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0)

def muB (s1 s2 w : ℝ) (p : P4) : ℝ :=
  mu2 (Fd s1 s2 w p wx) (Fd s1 s2 w p wy) (d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (1 / 2) 0)
    (d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0)
    (d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0)
    (d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0)

theorem vel_ring (p w : P4) : vel p w = phi (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (dzv (hA p) (hB p) (hH p) (hE p) w.2.1 w.2.2.1) (dφv w.2.2.2) := by
  unfold vel; rw [inHalf_hgt]

theorem softExp_hasDerivAt' {s : ℝ} (hs : s ≠ 0) :
    ∀ t, HasDerivAt (softExp s) (pot1 s s 0 t) t := by
  intro t
  have := hasDerivAt_softExp hs t
  simpa [pot1] using this

/-- 截面速度上两原子势的一阶变分是截面能量的方向导数。 -/
theorem firstVar_vel {s1 s2 w : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) {p d : P4} (hd : d.1 = 0)
    (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (h1 : DifferentiableAt ℝ (F (softExp s1)) p) (h2 : DifferentiableAt ℝ (F (softExp s2)) p) :
    firstVar (pot s1 s2 w) (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (vel p d) = Fd s1 s2 w p d := by
  rw [firstVar_pot hs1 hs2, Fd, fderiv_F_eq (softExp_hasDerivAt' hs1) hd hG h1,
    fderiv_F_eq (softExp_hasDerivAt' hs2) hd hG h2]

/-! ## 一阶条件 -/

section first
variable {s1 s2 w M v0 r : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
  (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r)
  (hd1 : DifferentiableAt ℝ (F (softExp s1)) (cpt M v0))
  (hd2 : DifferentiableAt ℝ (F (softExp s2)) (cpt M v0))
include hs1 hs2 hball hp hd1 hd2

/-- 两条近端约束时截面上的三个驻点式。 -/
theorem two_first
    (hdet : d23 (hH (cpt M v0)) (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (1 / 2) (1 / 2) 0 *
        d12 (hB (cpt M v0)) (hH (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (1 / 2) (-(1 / 2)) 0 -
      d12 (hB (cpt M v0)) (hH (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (1 / 2) (1 / 2) 0 *
        d23 (hH (cpt M v0)) (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (1 / 2) (-(1 / 2)) 0
        ≠ 0)
    (hΨ : vd cΨ (M, v0) ≠ 0) (hdE : deriv (curveEnergy (pot s1 s2 w) M) v0 = 0) :
    let p := cpt M v0
    let Z := ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)
    let W := wfull (pot s1 s2 w) Z M (muB s1 s2 w p / 2) (muA s1 s2 w p / 2) 0
    lagr1 (pot s1 s2 w) Z W (phi Z (dzv (hA p) (hB p) (hH p) (hE p) (1 / 2) (1 / 2)) (dφv 0)) = 0 ∧
      lagr1 (pot s1 s2 w) Z W
        (phi Z (dzv (hA p) (hB p) (hH p) (hE p) (1 / 2) (-(1 / 2))) (dφv 0)) = 0 ∧
      lagr1 (pot s1 s2 w) Z W (phi Z (dzv (hA p) (hB p) (hH p) (hE p) 0 0) (dφv 1)) = 0 := by
  intro p Z W
  obtain ⟨hD, hG⟩ := hball _ hp
  have ha1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hb1 : hB p ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : hH p ^ 2 < 1 := by linarith [hG.uh]
  have he1 : hE p ^ 2 < 1 := by linarith [hG.ue]
  have hZ : inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 = Z := inHalf_hgt p
  have hFv : ∀ d : P4, d.1 = 0 → firstVar (pot s1 s2 w) Z (vel p d) = Fd s1 s2 w p d := by
    intro d hd; rw [← hZ]; exact firstVar_vel hs1 hs2 hd hG hd1 hd2
  have hslice : ∀ d : P4, lagr1 (pot s1 s2 w) Z W (vel p d) = firstVar (pot s1 s2 w) Z (vel p d) +
      2 * (muB s1 s2 w p / 2 * d12 (hB p) (hH p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2 +
        muA s1 s2 w p / 2 * d23 (hH p) (hE p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2 +
        0 * d34 (hA p) (hE p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2) := by
    intro d; rw [vel_ring]; exact lagr1_slice ha1 hb1 hh1 he1
  have ex : lagr1 (pot s1 s2 w) Z W (vel p wx) = 0 := by
    rw [hslice, hFv wx rfl]
    have := cramer_x (Fx := Fd s1 s2 w p wx) (Fy := Fd s1 s2 w p wy) hdet
    unfold muA muB
    simp only [wx, wy] at this ⊢
    linear_combination this
  have ey : lagr1 (pot s1 s2 w) Z W (vel p wy) = 0 := by
    rw [hslice, hFv wy rfl]
    have := cramer_y (Fx := Fd s1 s2 w p wx) (Fy := Fd s1 s2 w p wy) hdet
    unfold muA muB
    simp only [wx, wy] at this ⊢
    linear_combination this
  -- 沿曲线
  set U1 := vd cU (M, v0)
  set Ψ1 := vd cΨ (M, v0)
  have hV0 : lagr1 (pot s1 s2 w) Z W (vel p (0, U1, 1, Ψ1)) = 0 := by
    have e0 := curve_edge0 hball hp
    have hc : alongCurve M v0 = Z := by rw [along_eq]
    rw [hc] at e0
    rw [hslice]
    simp only
    rw [vel_ring] at e0
    rw [edge12 hb1 hh1] at e0
    rw [edge23 hh1 he1] at e0
    rw [e0.1, e0.2]
    have h1 := curve_first hball (fun t => pot_hasDerivAt w hs1 hs2 t) hp
    rw [hc] at h1
    rw [← h1.deriv, hdE]
    ring
  have hlin : lagr1 (pot s1 s2 w) Z W (vel p (0, U1, 1, Ψ1)) =
      (U1 + 1) * lagr1 (pot s1 s2 w) Z W (vel p wx) +
        (U1 - 1) * lagr1 (pot s1 s2 w) Z W (vel p wy) +
        Ψ1 * lagr1 (pot s1 s2 w) Z W (vel p wψ) := by
    rw [vel_curve, lagr1_add, lagr1_add, lagr1_smul, lagr1_smul, lagr1_smul]
  rw [hV0, ex, ey] at hlin
  have eψ : lagr1 (pot s1 s2 w) Z W (vel p wψ) = 0 := by
    have : Ψ1 * lagr1 (pot s1 s2 w) Z W (vel p wψ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hΨ
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · have := ex; rw [vel_ring] at this; exact this
  · have := ey; rw [vel_ring] at this; exact this
  · have := eψ; rw [vel_ring] at this; exact this

end first

/-! ## 偶部的核 -/

section even
variable {f : ℝ → ℝ} {a b h e c s M U Ψ : ℝ} {W : Fin 8 → Fin 8 → ℝ}

/-- 两个近端微分为零的截面方向是曲线切向的倍数。 -/
theorem slice_ker (hΨ : Ψ ≠ 0)
    (hdet : d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 -
      d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0 ≠ 0)
    (h12U : d12 b h c s U 1 Ψ = 0) (h23U : d23 h e c s U 1 Ψ = 0) {wu wv wψ : ℝ}
    (k12 : d12 b h c s wu wv wψ = 0) (k23 : d23 h e c s wu wv wψ = 0) :
    phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) =
      (wψ / Ψ) • phi (ring8 a b h e c s) (dzv a b h e U 1) (dφv Ψ) := by
  rw [d23_lin] at h23U k23
  rw [d12_lin] at h12U k12
  have hdet' := hdet
  rw [d23_lin h e c s (1 / 2), d23_lin h e c s (1 / 2), d12_lin b h c s (1 / 2),
    d12_lin b h c s (1 / 2)] at hdet'
  obtain ⟨eu, ev, eψ⟩ := ker_line (A1 := d23 h e c s 1 0 0) (B1 := d23 h e c s 0 1 0)
    (C1 := d23 h e c s 0 0 1) (A2 := d12 b h c s 1 0 0) (B2 := d12 b h c s 0 1 0)
    (C2 := d12 b h c s 0 0 1) (by
      intro h0; apply hdet'; linear_combination h0) hΨ h23U h12U k23 k12
  rw [← phi_smul, ← dzv_smul, ← dφv_smul, ← eu, ← ev, ← eψ]

/-- 两条近端约束：偶部截面方向上二次型为正或速度为零。 -/
theorem two_even (hΨ : Ψ ≠ 0)
    (hdet : d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 -
      d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0 ≠ 0)
    (h12U : d12 b h c s U 1 Ψ = 0) (h23U : d23 h e c s U 1 Ψ = 0)
    (h12 : ⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M)
    (h23 : ⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M)
    (hQ : 0 < qform f (ring8 a b h e c s) W (phi (ring8 a b h e c s) (dzv a b h e U 1) (dφv Ψ))) :
    ∀ wu wv wψ : ℝ,
      (⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M → d12 b h c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M → d23 h e c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 3, ring8 a b h e c s 4⟫ = M → d34 a e c s wu wv wψ = 0) →
      phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) = 0 ∨
        0 < qform f (ring8 a b h e c s) W
          (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) := by
  intro wu wv wψ k12 k23 _
  rw [slice_ker hΨ hdet h12U h23U (k12 h12) (k23 h23)]
  by_cases hl : wψ / Ψ = 0
  · left; rw [hl, zero_smul]
  · right
    have hsq : (0 : ℝ) < (wψ / Ψ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hl))
    rw [qform_smul]
    exact mul_pos hsq hQ

/-- 三条近端约束：偶部截面方向上速度为零。 -/
theorem three_even (hΨ : Ψ ≠ 0)
    (hdet : d23 h e c s (1 / 2) (1 / 2) 0 * d12 b h c s (1 / 2) (-(1 / 2)) 0 -
      d12 b h c s (1 / 2) (1 / 2) 0 * d23 h e c s (1 / 2) (-(1 / 2)) 0 ≠ 0)
    (h12U : d12 b h c s U 1 Ψ = 0) (h23U : d23 h e c s U 1 Ψ = 0) (h34U : d34 a e c s U 1 Ψ ≠ 0)
    (h12 : ⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M)
    (h23 : ⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M)
    (h34 : ⟪ring8 a b h e c s 3, ring8 a b h e c s 4⟫ = M) :
    ∀ wu wv wψ : ℝ,
      (⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M → d12 b h c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M → d23 h e c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 3, ring8 a b h e c s 4⟫ = M → d34 a e c s wu wv wψ = 0) →
      phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) = 0 ∨
        0 < qform f (ring8 a b h e c s) W
          (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) := by
  intro wu wv wψ k12 k23 k34
  have hk := slice_ker (a := a) hΨ hdet h12U h23U (k12 h12) (k23 h23)
  left
  rw [hk]
  have hl : wψ / Ψ = 0 := by
    have e34 := k34 h34
    rw [d23_lin] at h23U
    rw [d12_lin] at h12U
    have hdet' := hdet
    rw [d23_lin h e c s (1 / 2), d23_lin h e c s (1 / 2), d12_lin b h c s (1 / 2),
      d12_lin b h c s (1 / 2)] at hdet'
    have k12' := k12 h12; have k23' := k23 h23
    rw [d12_lin] at k12'; rw [d23_lin] at k23'
    obtain ⟨eu, ev, eψ⟩ := ker_line (A1 := d23 h e c s 1 0 0) (B1 := d23 h e c s 0 1 0)
      (C1 := d23 h e c s 0 0 1) (A2 := d12 b h c s 1 0 0) (B2 := d12 b h c s 0 1 0)
      (C2 := d12 b h c s 0 0 1) (by
        intro h0; apply hdet'; linear_combination h0) hΨ h23U h12U k23' k12'
    rw [d34_lin] at e34
    have e' : wψ / Ψ * d34 a e c s U 1 Ψ = 0 := by
      rw [d34_lin]
      linear_combination e34 - d34 a e c s 1 0 0 * eu - d34 a e c s 0 1 0 * ev -
        d34 a e c s 0 0 1 * eψ
    rcases mul_eq_zero.mp e' with h0 | h0
    · exact h0
    · exact absurd h0 h34U
  rw [hl, zero_smul]

end even

end Sphere.Work.M542
