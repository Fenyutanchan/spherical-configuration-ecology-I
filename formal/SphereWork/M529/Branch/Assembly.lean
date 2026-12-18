import SphereWork.M529.Core.Generic
import SphereWork.M529.Branch.RowFull
import SphereWork.M529.Branch.Cap
import SphereWork.M529.Numeric.M523Proof
import SphereWork.M529.Numeric.M525

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Work.M529

theorem softExp_deriv' {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  have h := (((hasDerivAt_id t).const_mul s).exp.sub_const 1).div_const s
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  field_simp

theorem softExp_deriv2' (s t : ℝ) :
    HasDerivAt (fun t => Real.exp (s * t)) (s * Real.exp (s * t)) t := by
  have h := ((hasDerivAt_id t).const_mul s).exp
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  ring

theorem softExp_contDiff' (s : ℝ) : ContDiff ℝ 2 (softExp s) := by
  unfold softExp
  fun_prop

/-- Generic finite-penalty branch result from eventual branch facts. -/
lemma branch_finite
    (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512)
    {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    {Z : ℝ → Points 7} {G : Set (E → E)} {Ls : List ℕ}
    (hcap : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      capMin (softExp s) (codeM + δ) (Z δ) ∧
      (∀ X : Points 7, Configuration X → capMin (softExp s) (codeM + δ) X →
        shape X = shape (Z δ)))
    (hfull : ∀ᶠ δ in 𝓝[>] (0 : ℝ), FullRank (Z δ))
    (hpc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), positiveContact7 (Z δ) (codeM + δ) (softExp s))
    (hrank : ∀ᶠ δ in 𝓝[>] (0 : ℝ), RowFull (Z δ) (codeM + δ) ∨ ColFull (Z δ) (codeM + δ))
    (htype : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasType (Z δ) G Ls) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
      ∃ X : Points 7, regularMin (cappedPot (softExp s) (codeM + δ) c H) X ∧
        HasType X G Ls := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local]))
  filter_upwards [hcap, hfull, hpc, hrank, htype, hsmall, self_mem_nhdsWithin]
    with δ hcapδ hfullδ hpcδ hrankδ htypeδ hsmallδ hδpos
  have hδ0 : 0 < δ := hδpos
  have hM : codeM + δ < 1 := by linarith [codeM_quarter_local]
  exact finite_penalty hM501 hM507 hM509 hM512 (softExp_contDiff' s)
    (softExp_deriv' hs.ne') (softExp_deriv2' s) hM hc hcapδ.1 hfullδ hcapδ.2
    hpcδ (hrankδ) htypeδ

/-- Assembly of M529 from the two branch facts. -/
theorem m529_of_branch_data (hM501 : M501) (hM507 : M507) (hM509 : M509)
    (hM512 : M512) (hM521 : M521) (hM526 : M526) (hM527 : M527)
    (hpcCenter : ∀ s : ℝ, sevenThreshold ≤ s →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        positiveContact7 (centerZ δ) (codeM + δ) (softExp s))
    (htypeCenter : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (centerZ δ) C3v [1,3,3])
    (hpcVertex : ∀ s : ℝ, 0 < s → s < sevenThreshold →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        positiveContact7 (vertexZ δ) (codeM + δ) (softExp s))
    (htypeVertex : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (vertexZ δ) Cs [1,1,1,2,2]) :
    M529 := by
  intro s c hs hc
  have hM523 : M523 := Sphere.Proofs.M529Work.Numeric.M523_proved
  by_cases hslt : s < sevenThreshold
  · have h1 := branch_finite hM501 hM507 hM509 hM512 hs hc
      (Z := vertexZ) (G := Cs) (Ls := [1,1,1,2,2])
      (vertexWidth_capMin hM523 hM527 hs hslt)
      vertexZ_fullRank
      (hpcVertex s hs hslt)
      (vertexZ_RowFull.mono fun δ h => Or.inl h)
      htypeVertex
    filter_upwards [h1] with δ hδ
    filter_upwards [hδ] with H hH
    rcases hH with ⟨X, hX, htypeX⟩
    refine ⟨X, hX, ?_⟩
    simpa [hslt] using htypeX
  · have hge : sevenThreshold ≤ s := le_of_not_gt hslt
    have h1 := branch_finite hM501 hM507 hM509 hM512 hs hc
      (Z := centerZ) (G := C3v) (Ls := [1,3,3])
      (centerZ_capMin hM526 hge)
      centerZ_fullRank
      (hpcCenter s hge)
      (centerZ_RowFull.mono fun δ h => Or.inl h)
      htypeCenter
    filter_upwards [h1] with δ hδ
    filter_upwards [hδ] with H hH
    rcases hH with ⟨X, hX, htypeX⟩
    refine ⟨X, hX, ?_⟩
    simpa [hslt] using htypeX

end Sphere.Work.M529
