import SphereWork.M542.CurveQV

/-!
# M542：两条近端约束活跃时的正接触（固定放宽量）

把截面上的符号、曲线上的驻定与二阶导数、步距二乘子的大小以及奇方向的强制性
代入组装定理 `contact_of`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 奇方向强制性的结论形式。 -/
def OddOK (s1 s2 ρ η : ℝ) : Prop :=
  ∀ (Z : Points 8) (w A0 A1 B0 B1 m12 m23 m34 : ℝ),
    dist Z optEight < ρ → (∀ i, ‖Z i‖ = 1) → (∀ i, Z (i + 4) = tau (Z i)) → 0 ≤ w →
    |A0 - (eightBeta s1 + w * eightBeta s2)| < η →
    |A1 - (eightBeta s1 + w * eightBeta s2)| < η →
    |B0 - (eightBeta s1 + w * eightBeta s2)| < η →
    |B1 - (eightBeta s1 + w * eightBeta s2)| < η → |m12| < η → |m23| < η → |m34| < η →
    ∀ u : Points 8, Tangent Z u → (∀ i, u (i + 4) = -tau (u i)) → u 0 = 0 →
    (∀ k, edgeD Z u k (k + 2) = 0) →
    u = 0 ∨ 0 < qform (pot s1 s2 w) Z (wmat A0 A1 B0 B1 m12 m23 m34) u

section two
variable {s1 s2 w M v0 r ρO η : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hw : 0 ≤ w)
  (hball : ∀ p ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r, CDom p ∧
    Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
      (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)))
  (hp : ((M, v0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r)
  (hodd : OddOK s1 s2 ρO η)
include hs1 hs2 hw hball hp hodd

omit hs1 hs2 hw hodd in
/-- 曲线速度上的二次型为正。 -/
theorem two_Q {f f1 f2 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) {m12 m23 : ℝ}
    (hpar : ∀ i, force (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
      (hC (cpt M v0)) (hS (cpt M v0))) (cc f (ring8 (hA (cpt M v0)) (hB (cpt M v0))
        (hH (cpt M v0)) (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)))
        (wfull f (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
          (hC (cpt M v0)) (hS (cpt M v0))) M m12 m23 0)) i =
      ⟪force (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
        (hC (cpt M v0)) (hS (cpt M v0))) (cc f (ring8 (hA (cpt M v0)) (hB (cpt M v0))
          (hH (cpt M v0)) (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)))
          (wfull f (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
            (hC (cpt M v0)) (hS (cpt M v0))) M m12 m23 0)) i,
        ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
          (hC (cpt M v0)) (hS (cpt M v0)) i⟫ •
        ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
          (hC (cpt M v0)) (hS (cpt M v0)) i)
    (hE2 : 0 < iteratedDeriv 2 (curveEnergy f M) v0) :
    0 < qform f (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
      (hC (cpt M v0)) (hS (cpt M v0)))
      (wfull f (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
        (hC (cpt M v0)) (hS (cpt M v0))) M m12 m23 0)
      (phi (ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
        (hC (cpt M v0)) (hS (cpt M v0)))
        (dzv (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0)) (vd cU (M, v0)) 1)
        (dφv (vd cΨ (M, v0)))) := by
  obtain ⟨hD, -⟩ := hball _ hp
  have hZ : alongCurve M v0 = ring8 (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0))
      (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) := along_eq M v0
  have hq := qform_curve hball hp hf hf1 hD.1.le (by rw [hZ]; exact hpar)
  rw [hZ, vel_ring] at hq
  unfold wfull
  rw [hq]
  exact hE2

omit hs1 hs2 hw hodd in
/-- 曲线切向在两条近端边上的微分为零（坐标形式）。 -/
theorem curve_d0 :
    d12 (hB (cpt M v0)) (hH (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (vd cU (M, v0)) 1
      (vd cΨ (M, v0)) = 0 ∧
    d23 (hH (cpt M v0)) (hE (cpt M v0)) (hC (cpt M v0)) (hS (cpt M v0)) (vd cU (M, v0)) 1
      (vd cΨ (M, v0)) = 0 := by
  obtain ⟨-, hG⟩ := hball _ hp
  have hb1 : hB (cpt M v0) ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : hH (cpt M v0) ^ 2 < 1 := by linarith [hG.uh]
  have he1 : hE (cpt M v0) ^ 2 < 1 := by linarith [hG.ue]
  obtain ⟨e12, e23⟩ := curve_edge0 hball hp
  rw [along_eq, vel_ring, edge12 hb1 hh1] at e12
  rw [along_eq, vel_ring, edge23 hh1 he1] at e23
  exact ⟨e12, e23⟩

set_option maxHeartbeats 1000000 in
/-- 两条近端约束活跃的曲线点处的正接触。 -/
theorem two_at
    (hd1 : DifferentiableAt ℝ (F (softExp s1)) (cpt M v0))
    (hd2 : DifferentiableAt ℝ (F (softExp s2)) (cpt M v0))
    (hFx : Fd s1 s2 w (cpt M v0) wx < 0) (hFy : Fd s1 s2 w (cpt M v0) wy < 0)
    (hΨ : vd cΨ (M, v0) ≠ 0) (hdE : deriv (curveEnergy (pot s1 s2 w) M) v0 = 0)
    (hE2 : 0 < iteratedDeriv 2 (curveEnergy (pot s1 s2 w) M) v0)
    (h0 : Qp (hA (cpt M v0)) (hB (cpt M v0)) (hC (cpt M v0)) < M)
    (h3 : Qp (hA (cpt M v0)) (hE (cpt M v0)) (hS (cpt M v0)) < M)
    (hhe : hH (cpt M v0) ≤ hE (cpt M v0)) (hhb : hH (cpt M v0) ≤ hB (cpt M v0))
    (hZO : dist (alongCurve M v0) optEight < ρO)
    (hAη : let Z := alongCurve M v0
      let β := eightBeta s1 + w * eightBeta s2
      |wA0 (pot s1 s2 w) Z M 0 - β| < η ∧ |wA1 (pot s1 s2 w) Z M 0 - β| < η ∧
      |wB0 (pot s1 s2 w) Z M (muB s1 s2 w (cpt M v0) / 2) - β| < η ∧
      |wB1 (pot s1 s2 w) Z M (muB s1 s2 w (cpt M v0) / 2) - β| < η)
    (hmη : |muB s1 s2 w (cpt M v0) / 2| < η ∧ |muA s1 s2 w (cpt M v0) / 2| < η)
    (hApos : let Z := alongCurve M v0
      0 < wA0 (pot s1 s2 w) Z M 0 ∧ 0 < wA1 (pot s1 s2 w) Z M 0 ∧
      0 < wB0 (pot s1 s2 w) Z M (muB s1 s2 w (cpt M v0) / 2) ∧
      0 < wB1 (pot s1 s2 w) Z M (muB s1 s2 w (cpt M v0) / 2)) :
    positiveContact (alongCurve M v0) M (pot s1 s2 w) := by
  set p := cpt M v0 with hpdef
  obtain ⟨hD, hG⟩ := hball _ hp
  replace hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := hG
  have hM : 0 < M := hD.1
  have hZ : alongCurve M v0 = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := along_eq M v0
  rw [hZ] at hZO hAη hApos ⊢
  obtain ⟨c1, c2⟩ := curve_contacts hG hM hD.2.1 hD.2.2.1
  have hah : hA p * hH p = M := hAH p hM.le
  have hbe : hB p * hE p = M := hBE p hM.le
  have hdpos := det_pos hG
  have hmu := mu_pos hFx hFy (lt_of_lt_of_le (mul_pos hG.ph hG.pe) (d23_x_ge hG))
    (lt_of_lt_of_le (mul_pos hG.ph hG.pb) (d12_y_ge hG)) (d23_y_nonpos hG hhe)
    (d12_x_nonpos hG hhb) hdpos
  obtain ⟨hx, hy, hψ⟩ := two_first hs1.ne' hs2.ne' hball hp hd1 hd2 hdpos.ne' hΨ hdE
  set W := wfull (pot s1 s2 w) (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) M
    (muB s1 s2 w p / 2) (muA s1 s2 w p / 2) 0 with hWdef
  have hpar := stat_ring hG hah hbe hx hy hψ
  -- 曲线速度上的二次型
  have hQ := two_Q hball hp (fun t => pot_hasDerivAt w hs1.ne' hs2.ne' t) (pot1_hasDerivAt w)
    hpar hE2
  -- 曲线切向在两条近端边上的微分为零
  obtain ⟨e12, e23⟩ := curve_d0 hball hp
  have g12 : ⟪ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 1,
      ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 2⟫ = M := by
    rw [hG.ip]; simpa [tab] using c2
  have g23 : ⟪ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 2,
      ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) 3⟫ = M := by
    rw [hG.ip]; simpa [tab] using c1
  have hEv := two_even (f := pot s1 s2 w) (a := hA p) (b := hB p) (h := hH p) (e := hE p)
    (c := hC p) (s := hS p) (M := M) (U := vd cU (M, v0)) (Ψ := vd cΨ (M, v0)) (W := W)
    hΨ hdpos.ne' e12 e23 g12 g23 hQ
  -- 奇部
  have hO := hodd (ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) w _ _ _ _
    (muB s1 s2 w p / 2) (muA s1 s2 w p / 2) 0 hZO hG.norm (ring8_sym _ _ _ _ _ _) hw
    hAη.1 hAη.2.1 hAη.2.2.1 hAη.2.2.2 hmη.1 hmη.2
    (by simp; linarith [abs_nonneg (muB s1 s2 w p / 2), hmη.1])
  have hmB : 0 < muB s1 s2 w p / 2 := by unfold muB; linarith [hmu.2]
  have hmA : 0 < muA s1 s2 w p / 2 := by unfold muA; linarith [hmu.1]
  exact contact_of hG hah hbe h0 (Or.inl ⟨c2, hmB⟩) (Or.inl ⟨c1, hmA⟩) (Or.inr ⟨h3, rfl⟩)
    hx hy hψ hApos hEv hO

end two

end Sphere.Work.M542
