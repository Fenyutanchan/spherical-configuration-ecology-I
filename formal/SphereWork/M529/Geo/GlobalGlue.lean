import SphereWork.M529.Geo.GapSymmetry
import SphereWork.M529.Geo.QuadLimit

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter Set
open scoped BigOperators Topology

noncomputable section

lemma recenter_ideal_detection {m δ η : ℝ} {z : Vec 3}
    (hz : (∑ i, z i) = 0)
    (hn : ∃ i, ‖δ⁻¹ • z-idealVertex sevenL i‖ < η) :
    ∃ z' : Vec 3, (∑ i, z' i) = 0 ∧
      shape (gapPoints m z) = shape (gapPoints m z') ∧
      ‖δ⁻¹ • z'-idealVertex sevenL 0‖ < η := by
  obtain ⟨i,hi⟩ := hn
  have hrot := shape_gap_cycle m z hz
  have hsum := cycleGap_sum z hz
  fin_cases i
  · exact ⟨z,hz,rfl,hi⟩
  · refine ⟨cycleGap z,hsum,hrot.symm,?_⟩
    rw [← cycleGap_scale,← cycleGap_ideal_one]
    exact (cycleGap_dist_le _ _).trans_lt hi
  · refine ⟨cycleGap (cycleGap z),cycleGap_sum _ hsum,
      hrot.symm.trans (shape_gap_cycle m (cycleGap z) hsum).symm,?_⟩
    rw [← cycleGap_scale,← cycleGap_scale,← cycleGap_ideal_two]
    exact (cycleGap_dist_le _ _).trans_lt ((cycleGap_dist_le _ _).trans_lt hi)

/-- All global minima eventually lie in a mirror facet. It suffices to
    identify minima in the chosen facet; the other two are actual rotated
    orbits, so they require no separate minimization argument. -/
lemma global_of_local_mirror (h522 : M522) (h523 : M523)
    {s : ℝ} (hs : 0 < s) (hslow : s < sevenThreshold)
    {η : ℝ} (hη : 0 < η)
    (hloc :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ i, z i) = 0 →
        ‖δ⁻¹ • z-idealVertex sevenL 0‖ < η →
        capMin (softExp s) (codeM+δ) (gapPoints (codeM+δ) z) →
        z = vertexGaps δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 7,
      capMin (softExp s) (codeM+δ) X ↔
        shape X = shape (gapLine (codeM+δ) (-vertexWidth δ)) := by
  obtain ⟨C,hC,hrep⟩ := h522 s hs
  have hnorm := normalized_near_ideal h523 hs hslow hC.le hη
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1-codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith only [codeM_quarter]))
  filter_upwards [hrep,hnorm,hloc,vertex_true_cap,hsmall] with δ hr hn hl hv hδ
  let m := codeM+δ
  have hm : m < 1 := by dsimp [m]; linarith only [hδ]
  have forward (X : Points 7) (hX : capMin (softExp s) m X) :
      shape X = shape (gapLine m (-vertexWidth δ)) := by
    obtain ⟨z,hz,hCz,hshape⟩ := hr X hX
    have hzM := capMin_of_shape hshape.symm hX
    have hcmp := hzM.2.2 (gapPoints m (vertexGaps δ)) hv.1 hv.2
    obtain ⟨z',hz',hsh',hn'⟩ := recenter_ideal_detection (m := m) hz
      (hn z hz hCz hzM.2.1 hcmp)
    have hz'M := capMin_of_shape hsh'.symm hzM
    have he := hl z' hz' hn' hz'M
    rw [he,vertexGaps_line] at hsh'
    exact hshape.trans hsh'
  obtain ⟨Y,hY⟩ := existsCapMin hm (continuous_softExp s) hv.1 hv.2
  intro X
  exact ⟨forward X,fun h => capMin_of_shape (h.trans (forward Y hY).symm) hY⟩

end

end Sphere.Proofs.M529Work.Geo
