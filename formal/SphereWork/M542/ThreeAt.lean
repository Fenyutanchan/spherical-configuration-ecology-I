import SphereWork.M542.CaseMid

/-!
# M542：三条近端约束活跃的曲线端点（固定放宽量）

右端点 `u = v` 处 `a = b, h = e`：边 `(3,4)` 也取 `M`。`G₁ᵧ = 0`、`G₃ₓ = G₂ₓ`、`G₃ᵧ = -G₂ᵧ`、
能量关于 `y` 为偶函数故 `Fᵧ = 0`。取 `μ = -E'/G₃'`（`E'` 为曲线能量的导数，`G₃'` 为边 `(3,4)` 沿曲线的导数），
边 `(1,2), (3,4)` 的乘子为 `μ/2`，边 `(2,3)` 的乘子由 `x` 方向的驻点式解出。
`y` 方向的驻点式由对称自动成立，`ψ` 方向的驻点式由沿曲线求导得到。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 第三条约束的乘子（边 `(1,2), (3,4)` 各取一半）。 -/
def muC (s1 s2 w M V : ℝ) : ℝ :=
  -(deriv (curveEnergy (pot s1 s2 w) M) V) /
    d34 (hA (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (vd cU (M, V)) 1 (vd cΨ (M, V))

/-- 边 `(2,3)` 的乘子。 -/
def muD (s1 s2 w M V : ℝ) : ℝ :=
  -(Fd s1 s2 w (cpt M V) wx + 2 * muC s1 s2 w M V *
      d12 (hB (cpt M V)) (hH (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (1 / 2) (1 / 2) 0) /
    d23 (hH (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (1 / 2) (1 / 2) 0

section sym
variable (a h c s : ℝ)

theorem d34_x_sym : d34 a h c s (1 / 2) (1 / 2) 0 = d12 a h c s (1 / 2) (1 / 2) 0 := by
  unfold d34 d12; ring

theorem d34_y_sym : d34 a h c s (1 / 2) (-(1 / 2)) 0 = -d12 a h c s (1 / 2) (-(1 / 2)) 0 := by
  unfold d34 d12; ring

theorem d23_y_sym : d23 h h c s (1 / 2) (-(1 / 2)) 0 = 0 := by
  unfold d23; ring

end sym

section three
variable {s1 s2 w M V r : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
  (hp : ((M, V) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r)
  (hd1 : DifferentiableAt ℝ (F (softExp s1)) (cpt M V))
  (hd2 : DifferentiableAt ℝ (F (softExp s2)) (cpt M V))
  (hUV : curveU M V = V)
include hs1 hs2 hball hp hd1 hd2 hUV

/-- 三条近端约束时截面上的三个驻点式。 -/
theorem three_first
    (hx1 : d23 (hH (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (1 / 2) (1 / 2) 0 ≠ 0)
    (h34 : d34 (hA (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (vd cU (M, V)) 1
      (vd cΨ (M, V)) ≠ 0)
    (hΨ : vd cΨ (M, V) ≠ 0) :
    let p := cpt M V
    let Z := ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)
    let W := wfull (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) (muD s1 s2 w M V / 2)
      (muC s1 s2 w M V / 2)
    lagr1 (pot s1 s2 w) Z W (phi Z (dzv (hA p) (hB p) (hH p) (hE p) (1 / 2) (1 / 2)) (dφv 0)) = 0 ∧
      lagr1 (pot s1 s2 w) Z W
        (phi Z (dzv (hA p) (hB p) (hH p) (hE p) (1 / 2) (-(1 / 2))) (dφv 0)) = 0 ∧
      lagr1 (pot s1 s2 w) Z W (phi Z (dzv (hA p) (hB p) (hH p) (hE p) 0 0) (dφv 1)) = 0 := by
  intro p Z W
  obtain ⟨hD, hG⟩ := hball _ hp
  replace hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := hG
  have ha1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hb1 : hB p ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : hH p ^ 2 < 1 := by linarith [hG.uh]
  have he1 : hE p ^ 2 < 1 := by linarith [hG.ue]
  have hAB : hA p = hB p := by simp only [p, hA, hB, cpt]; rw [hUV]
  have hHE : hH p = hE p := by simp only [p, hH, hE, cpt]; rw [hUV]
  have hZ : inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 = Z := inHalf_hgt p
  have hFv : ∀ d : P4, d.1 = 0 → firstVar (pot s1 s2 w) Z (vel p d) = Fd s1 s2 w p d := by
    intro d hd; rw [← hZ]; exact firstVar_vel hs1 hs2 hd hG hd1 hd2
  have hslice : ∀ d : P4, lagr1 (pot s1 s2 w) Z W (vel p d) = firstVar (pot s1 s2 w) Z (vel p d) +
      2 * (muC s1 s2 w M V / 2 * d12 (hB p) (hH p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2 +
        muD s1 s2 w M V / 2 * d23 (hH p) (hE p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2 +
        muC s1 s2 w M V / 2 * d34 (hA p) (hE p) (hC p) (hS p) d.2.1 d.2.2.1 d.2.2.2) := by
    intro d; rw [vel_ring]; exact lagr1_slice ha1 hb1 hh1 he1
  -- `y = 0` 处能量的 `y` 方向导数为零
  have hFy0 : Fd s1 s2 w p wy = 0 := by
    have hpe : cpt M V = (M, V, V, curvePsi M V) := by simp only [cpt, hUV]
    show fderiv ℝ (F (softExp s1)) (cpt M V) wy + w * fderiv ℝ (F (softExp s2)) (cpt M V) wy = 0
    rw [hpe] at hd1 hd2 ⊢
    rw [Fy_zero (F_swap _) hd1, Fy_zero (F_swap _) hd2]; ring
  have px : wx.2.1 = (1 / 2 : ℝ) ∧ wx.2.2.1 = (1 / 2 : ℝ) ∧ wx.2.2.2 = (0 : ℝ) := ⟨rfl, rfl, rfl⟩
  have py : wy.2.1 = (1 / 2 : ℝ) ∧ wy.2.2.1 = -(1 / 2 : ℝ) ∧ wy.2.2.2 = (0 : ℝ) := ⟨rfl, rfl, rfl⟩
  have s34x : d34 (hA p) (hE p) (hC p) (hS p) (1 / 2) (1 / 2) 0 =
      d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0 := by
    rw [hAB, ← hHE]; exact d34_x_sym _ _ _ _
  have s34y : d34 (hA p) (hE p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0 =
      -d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0 := by
    rw [hAB, ← hHE]; exact d34_y_sym _ _ _ _
  have s23y : d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (-(1 / 2)) 0 = 0 := by
    rw [← hHE]; exact d23_y_sym _ _ _
  have ex : lagr1 (pot s1 s2 w) Z W (vel p wx) = 0 := by
    rw [hslice, hFv wx rfl, px.1, px.2.1, px.2.2, s34x]
    unfold muD
    field_simp
    ring
  have ey : lagr1 (pot s1 s2 w) Z W (vel p wy) = 0 := by
    rw [hslice, hFv wy rfl, hFy0, py.1, py.2.1, py.2.2, s34y, s23y]
    ring
  have hV0 : lagr1 (pot s1 s2 w) Z W (vel p (0, vd cU (M, V), 1, vd cΨ (M, V))) = 0 := by
    obtain ⟨e12, e23⟩ := curve_d0 hball hp
    rw [hslice]
    simp only
    rw [e12, e23]
    have hc : alongCurve M V = Z := by rw [along_eq]
    have h1 := curve_first hball (fun t => pot_hasDerivAt w hs1 hs2 t) hp
    rw [hc] at h1
    rw [← h1.deriv]
    have hpc : p = cpt M V := rfl
    unfold muC
    rw [hpc]
    field_simp
    ring
  have hlin : lagr1 (pot s1 s2 w) Z W (vel p (0, vd cU (M, V), 1, vd cΨ (M, V))) =
      (vd cU (M, V) + 1) * lagr1 (pot s1 s2 w) Z W (vel p wx) +
        (vd cU (M, V) - 1) * lagr1 (pot s1 s2 w) Z W (vel p wy) +
        vd cΨ (M, V) * lagr1 (pot s1 s2 w) Z W (vel p wψ) := by
    rw [vel_curve, lagr1_add, lagr1_add, lagr1_smul, lagr1_smul, lagr1_smul]
  rw [hV0, ex, ey] at hlin
  have eψ : lagr1 (pot s1 s2 w) Z W (vel p wψ) = 0 := by
    have : vd cΨ (M, V) * lagr1 (pot s1 s2 w) Z W (vel p wψ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hΨ
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · have := ex; rw [vel_ring] at this; exact this
  · have := ey; rw [vel_ring] at this; exact this
  · have := eψ; rw [vel_ring] at this; exact this

end three

section threeAt
variable {s1 s2 w M V r ρO η : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hw : 0 ≤ w)
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
  (hp : ((M, V) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r)
  (hodd : OddOK s1 s2 ρO η)
include hs1 hs2 hw hball hp hodd

set_option maxHeartbeats 1000000 in
/-- 三条近端约束活跃的曲线端点处的正接触。 -/
theorem three_at
    (hd1 : DifferentiableAt ℝ (F (softExp s1)) (cpt M V))
    (hd2 : DifferentiableAt ℝ (F (softExp s2)) (cpt M V)) (hUV : curveU M V = V)
    (hFx : Fd s1 s2 w (cpt M V) wx < 0) (hΨ : vd cΨ (M, V) ≠ 0)
    (hdE : deriv (curveEnergy (pot s1 s2 w) M) V < 0)
    (hG34 : 0 < d34 (hA (cpt M V)) (hE (cpt M V)) (hC (cpt M V)) (hS (cpt M V)) (vd cU (M, V)) 1
      (vd cΨ (M, V)))
    (h0 : Qp (hA (cpt M V)) (hB (cpt M V)) (hC (cpt M V)) < M)
    (hhb : hH (cpt M V) ≤ hB (cpt M V))
    (hZO : dist (alongCurve M V) optEight < ρO)
    (hAη : let Z := alongCurve M V
      let β := eightBeta s1 + w * eightBeta s2
      |wA0 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) - β| < η ∧
      |wA1 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) - β| < η ∧
      |wB0 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) - β| < η ∧
      |wB1 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) - β| < η)
    (hmη : |muC s1 s2 w M V / 2| < η ∧ |muD s1 s2 w M V / 2| < η)
    (hApos : let Z := alongCurve M V
      0 < wA0 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) ∧
      0 < wA1 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) ∧
      0 < wB0 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2) ∧
      0 < wB1 (pot s1 s2 w) Z M (muC s1 s2 w M V / 2)) :
    positiveContact (alongCurve M V) M (pot s1 s2 w) := by
  set p := cpt M V with hpdef
  obtain ⟨hD, hG⟩ := hball _ hp
  replace hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := hG
  have hM : 0 < M := hD.1
  have hZ : alongCurve M V = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := along_eq M V
  rw [hZ] at hZO hAη hApos ⊢
  obtain ⟨c1, c2⟩ := curve_contacts hG hM hD.2.1 hD.2.2.1
  have hAB : hA p = hB p := by simp only [hpdef, hA, hB, cpt]; rw [hUV]
  have hHE : hH p = hE p := by simp only [hpdef, hH, hE, cpt]; rw [hUV]
  have c3 : Qp (hA p) (hE p) (hS p) = M := by
    rw [hAB, ← hHE, Qp_symm]; exact c2
  have hah : hA p * hH p = M := hAH p hM.le
  have hbe : hB p * hE p = M := hBE p hM.le
  have hdpos := det_pos hG
  have hx1 : 0 < d23 (hH p) (hE p) (hC p) (hS p) (1 / 2) (1 / 2) 0 :=
    lt_of_lt_of_le (mul_pos hG.ph hG.pe) (d23_x_ge hG)
  have hmC : 0 < muC s1 s2 w M V := by
    unfold muC; exact div_pos (by linarith) hG34
  have hG2x := d12_x_nonpos hG hhb
  have hmD : 0 < muD s1 s2 w M V := by
    unfold muD
    apply div_pos _ hx1
    have : muC s1 s2 w M V * d12 (hB p) (hH p) (hC p) (hS p) (1 / 2) (1 / 2) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmC.le hG2x
    linarith
  obtain ⟨hx, hy, hψ⟩ := three_first hs1.ne' hs2.ne' hball hp hd1 hd2 hUV hx1.ne' hG34.ne' hΨ
  set W := wfull (pot s1 s2 w) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M
    (muC s1 s2 w M V / 2) (muD s1 s2 w M V / 2) (muC s1 s2 w M V / 2) with hWdef
  obtain ⟨e12, e23⟩ := curve_d0 hball hp
  have g12 : ⟪ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 1,
      ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 2⟫ = M := by
    rw [hG.ip]; simpa [tab] using c2
  have g23 : ⟪ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 2,
      ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 3⟫ = M := by
    rw [hG.ip]; simpa [tab] using c1
  have g34 : ⟪ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 3,
      ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 4⟫ = M := by
    rw [hG.ip]; simpa [tab] using c3
  have hEv := three_even (f := pot s1 s2 w) (a := hA p) (b := hB p) (h := hH p) (e := hE p)
    (c := hC p) (s := hS p) (M := M) (U := vd cU (M, V)) (Ψ := vd cΨ (M, V)) (W := W)
    hΨ hdpos.ne' e12 e23 hG34.ne' g12 g23 g34
  have hO := hodd (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) w _ _ _ _
    (muC s1 s2 w M V / 2) (muD s1 s2 w M V / 2) (muC s1 s2 w M V / 2) hZO hG.norm
    (ring8_sym _ _ _ _ _ _) hw hAη.1 hAη.2.1 hAη.2.2.1 hAη.2.2.2 hmη.1 hmη.2 hmη.1
  exact contact_of hG hah hbe h0 (Or.inl ⟨c2, by linarith⟩) (Or.inl ⟨c1, by linarith⟩)
    (Or.inl ⟨c3, by linarith⟩) hx hy hψ hApos hEv hO

end threeAt

end Sphere.Work.M542
