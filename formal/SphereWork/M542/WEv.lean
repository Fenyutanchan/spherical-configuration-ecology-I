import SphereWork.M542.TwoAt

/-!
# M542：步距二乘子的极限

点组趋于编码点、近端乘子趋于零、权趋于 `w₀` 时，`wA₀, wA₁, wB₀, wB₁` 都趋于
`β = β_{s₁} + w₀ β_{s₂} > 0`，故最终为正且与 `β_{s₁} + w β_{s₂}` 之差任意小。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section ev
variable {s1 s2 w0 η : ℝ} {w : ℝ → ℝ} {Z : ℝ → Points 8} {m : ℝ → ℝ}
  (hM535 : M535) (hs1 : 0 < s1) (hs2 : 0 < s2) (hw0 : 0 ≤ w0)
  (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w0)) (hZ : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 optEight))
  (hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 0)) (hη : 0 < η)
include hM535 hs1 hs2 hw0 hw hZ hm hη

omit hM535 hs1 hs2 hw0 hη in
theorem tuple_tendsto :
    Tendsto (fun δ => (w δ, Z δ, codeQ + δ, m δ)) (𝓝[>] (0 : ℝ)) (𝓝 (w0, optEight, codeQ, 0)) := by
  have h1 : Tendsto (fun δ : ℝ => codeQ + δ) (𝓝[>] (0 : ℝ)) (𝓝 codeQ) := by
    have hc : Continuous (fun δ : ℝ => codeQ + δ) := continuous_const.add continuous_id
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact hw.prodMk_nhds (hZ.prodMk_nhds (h1.prodMk_nhds hm))

omit hw hZ hm hη in
theorem beta_pos : 0 < eightBeta s1 + w0 * eightBeta s2 := by
  have h1 := (hM535 s1 hs1).1
  have h2 := (hM535 s2 hs2).1
  positivity

omit hM535 hs1 hs2 hw0 hZ hm hη in
theorem beta_tendsto : Tendsto (fun δ => eightBeta s1 + w δ * eightBeta s2) (𝓝[>] (0 : ℝ))
    (𝓝 (eightBeta s1 + w0 * eightBeta s2)) :=
  tendsto_const_nhds.add (hw.mul_const _)

omit hZ hm in
theorem close_ev {a : ℝ → ℝ}
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (eightBeta s1 + w0 * eightBeta s2))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), |a δ - (eightBeta s1 + w δ * eightBeta s2)| < η ∧ 0 < a δ := by
  have hd : Tendsto (fun δ => a δ - (eightBeta s1 + w δ * eightBeta s2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := ha.sub (beta_tendsto (s1 := s1) (s2 := s2) hw)
    simpa using this
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |a δ - (eightBeta s1 + w δ * eightBeta s2)| < η := by
    have := hd.eventually (Metric.ball_mem_nhds (0 : ℝ) hη)
    filter_upwards [this] with δ hδ
    simpa [Real.dist_eq] using hδ
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < a δ :=
    ha.eventually (lt_mem_nhds (beta_pos hM535 hs1 hs2 hw0))
  filter_upwards [e1, e2] with δ h1 h2
  exact ⟨h1, h2⟩

theorem wA_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (|wA0 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ) - (eightBeta s1 + w δ * eightBeta s2)| < η ∧
      0 < wA0 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ)) ∧
    (|wA1 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ) - (eightBeta s1 + w δ * eightBeta s2)| < η ∧
      0 < wA1 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ)) := by
  have ht := tuple_tendsto hw hZ hm
  obtain ⟨c0, c1⟩ := wA_contAt (w0 := w0) hs1.ne' hs2.ne'
  obtain ⟨v0, v1⟩ := wA_code hM535 hs1 hs2 (w := w0)
  have t0 := c0.tendsto.comp ht
  have t1 := c1.tendsto.comp ht
  simp only [Function.comp_def] at t0 t1
  rw [v0] at t0; rw [v1] at t1
  filter_upwards [close_ev hM535 hs1 hs2 hw0 hw hη t0,
    close_ev hM535 hs1 hs2 hw0 hw hη t1] with δ h0 h1
  exact ⟨h0, h1⟩

theorem wB_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (|wB0 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ) - (eightBeta s1 + w δ * eightBeta s2)| < η ∧
      0 < wB0 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ)) ∧
    (|wB1 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ) - (eightBeta s1 + w δ * eightBeta s2)| < η ∧
      0 < wB1 (pot s1 s2 (w δ)) (Z δ) (codeQ + δ) (m δ)) := by
  have ht := tuple_tendsto hw hZ hm
  obtain ⟨c0, c1⟩ := wB_contAt (w0 := w0) hs1.ne' hs2.ne'
  obtain ⟨v0, v1⟩ := wB_code hM535 hs1 hs2 (w := w0)
  have t0 := c0.tendsto.comp ht
  have t1 := c1.tendsto.comp ht
  simp only [Function.comp_def] at t0 t1
  rw [v0] at t0; rw [v1] at t1
  filter_upwards [close_ev hM535 hs1 hs2 hw0 hw hη t0,
    close_ev hM535 hs1 hs2 hw0 hw hη t1] with δ h0 h1
  exact ⟨h0, h1⟩

end ev

end Sphere.Work.M542
