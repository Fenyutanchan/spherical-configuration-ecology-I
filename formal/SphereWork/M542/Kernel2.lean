import SphereWork.M542.CurveLim

/-!
# M542：截面上近端约束的核

两条近端边的微分是 `(w_u, w_v, w_ψ)` 的线性型。若二者在 `(u, v)` 平面上的行列式非零，
曲线切向 `(U₁, 1, Ψ₁)` 在两者的核中且 `Ψ₁ ≠ 0`，则两者的公共核就是曲线切向张成的直线；
若第三条边在曲线切向上的微分非零，则三者的公共核为零。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem d23_lin (h e c s wu wv wψ : ℝ) :
    d23 h e c s wu wv wψ = wu * d23 h e c s 1 0 0 + wv * d23 h e c s 0 1 0 +
      wψ * d23 h e c s 0 0 1 := by unfold d23; ring

theorem d12_lin (b h c s wu wv wψ : ℝ) :
    d12 b h c s wu wv wψ = wu * d12 b h c s 1 0 0 + wv * d12 b h c s 0 1 0 +
      wψ * d12 b h c s 0 0 1 := by unfold d12; ring

theorem d34_lin (a e c s wu wv wψ : ℝ) :
    d34 a e c s wu wv wψ = wu * d34 a e c s 1 0 0 + wv * d34 a e c s 0 1 0 +
      wψ * d34 a e c s 0 0 1 := by unfold d34; ring

/-- 两个线性型的公共核是曲线切向张成的直线。 -/
theorem ker_line {A1 B1 C1 A2 B2 C2 U Ψ wu wv wψ : ℝ}
    (hdet : (A1 + B1) / 2 * ((A2 - B2) / 2) - (A2 + B2) / 2 * ((A1 - B1) / 2) ≠ 0)
    (hΨ : Ψ ≠ 0) (h1 : U * A1 + 1 * B1 + Ψ * C1 = 0) (h2 : U * A2 + 1 * B2 + Ψ * C2 = 0)
    (k1 : wu * A1 + wv * B1 + wψ * C1 = 0) (k2 : wu * A2 + wv * B2 + wψ * C2 = 0) :
    wu = wψ / Ψ * U ∧ wv = wψ / Ψ * 1 ∧ wψ = wψ / Ψ * Ψ := by
  set l := wψ / Ψ with hl
  have hlψ : wψ = l * Ψ := by rw [hl]; field_simp
  set x := wu - l * U
  set y := wv - l * 1
  have e1 : x * A1 + y * B1 = 0 := by
    have : x * A1 + y * B1 = (wu * A1 + wv * B1 + wψ * C1) - l * (U * A1 + 1 * B1 + Ψ * C1) := by
      simp only [x, y]; rw [hlψ]; ring
    rw [this, k1, h1]; ring
  have e2 : x * A2 + y * B2 = 0 := by
    have : x * A2 + y * B2 = (wu * A2 + wv * B2 + wψ * C2) - l * (U * A2 + 1 * B2 + Ψ * C2) := by
      simp only [x, y]; rw [hlψ]; ring
    rw [this, k2, h2]; ring
  have hd' : A1 * B2 - B1 * A2 ≠ 0 := by
    intro h0; apply hdet; linear_combination (-1 / 2 : ℝ) * h0
  have hx : x = 0 := by
    have : x * (A1 * B2 - B1 * A2) = 0 := by linear_combination B2 * e1 - B1 * e2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hd'
  have hy : y = 0 := by
    have : y * (A1 * B2 - B1 * A2) = 0 := by linear_combination A1 * e2 - A2 * e1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hd'
  refine ⟨?_, ?_, hlψ⟩
  · simp only [x] at hx; linarith
  · simp only [y] at hy; linarith

end Sphere.Work.M542
