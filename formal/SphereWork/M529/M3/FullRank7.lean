import SphereWork.M529.Geo.GapEdges
import SphereWork.M529.Geo.SlackChart
import SphereWork.M529.Numeric.M517
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere Sphere.Tasks Sphere.Proofs.M529Work.Geo

lemma inner_xyz3 (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

/-- Three explicit points on a common latitude with two distinct azimuths span `E`. -/
lemma fullRank_of_north_polar {X : Points 7} {a θ : ℝ}
    (h0 : X 0 = xyz 0 0 1) (h1 : X 1 = polar a 0) (h3 : X 3 = polar a θ)
    (ha : a ^ 2 < 1) (hsin : Real.sin θ ≠ 0) : FullRank X := by
  let s := Real.sqrt (1 - a ^ 2)
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hs : 0 < s := by
    have : 0 < 1 - a ^ 2 := by linarith
    exact Real.sqrt_pos.mpr this
  have hcoord0 : ∀ i : Fin 3, (xyz 0 0 1 : E) i = ![0, 0, 1] i := by
    intro i; fin_cases i <;> simp [xyz]
  have hcoord1 : (polar a 0 : E) = xyz s 0 a := by
    ext i; fin_cases i <;> simp [polar, xyz, s, Real.sin_zero, Real.cos_zero]
  have hcoord3 : (polar a θ : E) = xyz (s * Real.cos θ) (s * Real.sin θ) a := by
    ext i; fin_cases i <;> simp [polar, xyz, s]
  -- Show the three points are linearly independent via their Gram/coordinate pairings.
  have hli : LinearIndependent ℝ (fun i : Fin 3 => X (![0, 1, 3] i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e0 : c 0 • X 0 + c 1 • X 1 + c 2 • X 3 = 0 := by
      simpa [Fin.sum_univ_three, Fin.succ] using hc
    have h2c : c 0 + c 1 * a + c 2 * a = 0 := by
      have h := congrArg (fun v : E => ⟪v, xyz 0 0 1⟫) e0
      rw [h0, h1, h3, hcoord1, hcoord3] at h
      simp only [inner_add_left, real_inner_smul_left, inner_xyz3,
        inner_zero_left] at h
      norm_num at h
      linarith
    have h0c : c 1 * s + c 2 * (s * Real.cos θ) = 0 := by
      have h := congrArg (fun v : E => ⟪v, xyz 1 0 0⟫) e0
      rw [h0, h1, h3, hcoord1, hcoord3] at h
      simp only [inner_add_left, real_inner_smul_left, inner_xyz3,
        inner_zero_left] at h
      linarith
    have h1c : c 2 * (s * Real.sin θ) = 0 := by
      have h := congrArg (fun v : E => ⟪v, xyz 0 1 0⟫) e0
      rw [h0, h1, h3, hcoord1, hcoord3] at h
      simp only [inner_add_left, real_inner_smul_left, inner_xyz3,
        inner_zero_left] at h
      ring_nf at h ⊢
      exact h
    have hc2 : c 2 = 0 := by
      rcases mul_eq_zero.mp h1c with h | h
      · exact h
      · exact absurd h (mul_ne_zero hs.ne' hsin)
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_mul, add_zero] at h0c
      exact (mul_eq_zero.mp h0c).resolve_right hs.ne'
    have hc0 : c 0 = 0 := by
      rw [hc1, hc2] at h2c
      simpa using h2c
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin 3 => X (![0, 1, 3] i))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    simp [Module.finrank_fin_fun]
  unfold FullRank
  refine top_le_iff.mp (hspan ▸ ?_)
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, by simp⟩

lemma centerZ_gapAngle_zero (δ : ℝ) : gapAngle (0 : Vec 3) 0 = 2 * Real.pi / 3 := by
  simp [gapAngle]

def centerZ (δ : ℝ) : Points 7 := gapLine (codeM + δ) 0
def vertexZ (δ : ℝ) : Points 7 := gapLine (codeM + δ) (-(vertexWidth δ))

lemma centerZ_coords (δ : ℝ) :
    centerZ δ 0 = xyz 0 0 1 ∧ centerZ δ 1 = polar (codeM + δ) 0 ∧
      centerZ δ 3 = polar (codeM + δ) (2 * Real.pi / 3) := by
  constructor
  · simp [centerZ, gapLine, gapPoints]
  constructor
  · simp [centerZ, gapLine, gapPoints]
  · simp [centerZ, gapLine, gapPoints]

lemma vertexZ_coords (δ : ℝ) :
    vertexZ δ 0 = xyz 0 0 1 ∧ vertexZ δ 1 = polar (codeM + δ) 0 ∧
      vertexZ δ 3 = polar (codeM + δ) (2 * Real.pi / 3 - 2 * vertexWidth δ) := by
  constructor
  · simp [vertexZ, gapLine, gapPoints]
  constructor
  · simp [vertexZ, gapLine, gapPoints]
  · simp [vertexZ, gapLine, gapPoints, gapAngle, facetPoint]
    ring_nf

lemma fullRank_centerZ {δ : ℝ} (hδ : |δ| < 0.03) : FullRank (centerZ δ) := by
  obtain ⟨h0, h1, h3⟩ := centerZ_coords δ
  apply fullRank_of_north_polar h0 h1 h3
  · have hm : codeM + δ < 0.211 + 0.03 := by
      have hc : codeM < 0.211 := by
        have := codeM_isRoot
        linarith [this.1, this.2.1]
      linarith [(abs_lt.mp hδ).1, (abs_lt.mp hδ).2]
    have hm0 : -0.01 < codeM + δ := by
      have hc : 0.21 < codeM := by
        have := codeM_isRoot
        linarith [this.1, this.2.1]
      linarith [(abs_lt.mp hδ).1, (abs_lt.mp hδ).2]
    nlinarith
  · rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    positivity

lemma fullRank_vertexZ_eventually :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), FullRank (vertexZ δ) := by
  have hw : Tendsto (fun δ => vertexWidth δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hproj : Continuous (fun p : Facet => p.2.1) := by fun_prop
    have h := hproj.continuousAt.tendsto.comp (rootParam_lim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
    simpa [vertexWidth, Function.comp_def] using h
  have hδ0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ| < 0.03 := by
    have hball : Set.Ioo (-(0.03 : ℝ)) 0.03 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hball' : Set.Ioo (-(0.03 : ℝ)) 0.03 ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds hball
    filter_upwards [hball'] with δ hδ
    exact abs_lt.mpr hδ
  have hsin : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Real.sin (2 * Real.pi / 3 - 2 * vertexWidth δ) ≠ 0 := by
    have hval : Real.sin (2 * Real.pi / 3 - 2 * (0 : ℝ)) ≠ 0 := by
      have h0 : 2 * Real.pi / 3 - 2 * (0 : ℝ) = 2 * Real.pi / 3 := by ring
      rw [h0, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
      positivity
    have hcont : Continuous (fun p : ℝ => Real.sin (2 * Real.pi / 3 - 2 * p)) := by fun_prop
    have ht := (hcont.tendsto 0).comp hw
    exact ht.eventually_ne hval
  filter_upwards [hδ0, hsin] with δ hδ hsin
  obtain ⟨h0, h1, h3⟩ := vertexZ_coords δ
  apply fullRank_of_north_polar h0 h1 h3
  · have hm : codeM + δ < 0.211 + 0.03 := by
      have hc : codeM < 0.211 := by
        have := codeM_isRoot
        linarith [this.1, this.2.1]
      linarith [(abs_lt.mp hδ).2]
    have hm0 : -0.01 < codeM + δ := by
      have hc : 0.21 < codeM := by
        have := codeM_isRoot
        linarith [this.1, this.2.1]
      linarith [(abs_lt.mp hδ).1]
    nlinarith
  · exact hsin

end Sphere.Proofs.M529Work.M3
