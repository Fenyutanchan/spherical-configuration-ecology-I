import SphereWork.M529.Geo.FacetEnergy
import SphereWork.M529.Geo.QuadLimit

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter Set
open scoped Topology

noncomputable section

lemma vector_rescale {δ : ℝ} (hδ : 0 < δ) (p : Facet) :
    δ • (δ⁻¹ • p) = p := by
  rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]

lemma norm_of_scaled_close {δ : ℝ} (hδ : 0 < δ) {p v : Facet}
    (hp : ‖δ⁻¹ • p-v‖ ≤ 1) : ‖p‖ ≤ (‖v‖+1)*δ := by
  let q := δ⁻¹ • p
  have hn : ‖q‖ ≤ ‖v‖+1 := by
    have h := norm_add_le (q-v) v
    rw [sub_add_cancel] at h
    have h' : ‖q-v‖ ≤ 1 := hp
    linarith only [h,h']
  calc
    ‖p‖ = ‖δ • q‖ := by rw [show δ • q = p from vector_rescale hδ p]
    _ = δ*‖q‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn hδ.le

lemma uniform_scaled_linear {f : Facet → ℝ} {L : Facet →L[ℝ] ℝ}
    (hf : HasFDerivAt f L 0) (hzero : f 0 = 0) (v : Facet) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < r → ∀ p : Facet,
      ‖δ⁻¹ • p-v‖ < η → |f p-δ*L v| ≤ κ*δ := by
  let B := ‖v‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  let e := κ/(2*B)
  let a := κ/(2*(‖L‖+1))
  have he : 0 < e := div_pos hκ (mul_pos (by norm_num) hB)
  have hN : 0 < ‖L‖+1 := by positivity
  have ha : 0 < a := div_pos hκ (mul_pos (by norm_num) hN)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.isLittleO.bound he)
  refine ⟨r/B,min 1 a,div_pos hr hB,lt_min one_pos ha,?_⟩
  intro δ hδ hδr p hp
  let q := δ⁻¹ • p
  have hq : ‖q-v‖ < min 1 a := hp
  have hn : ‖p‖ ≤ B*δ := norm_of_scaled_close hδ (hq.le.trans (min_le_left _ _))
  have hb : p ∈ Metric.ball (0 : Facet) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hn.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hδr)
  have hd := hball p hb
  change ‖f p-f 0-L (p-0)‖ ≤ e*‖p-0‖ at hd
  simp only [hzero,sub_zero,Real.norm_eq_abs] at hd
  have hpErr : |f p-L p| ≤ (κ/2)*δ := by
    have h := hd.trans (mul_le_mul_of_nonneg_left hn he.le)
    have eq : e*(B*δ) = (κ/2)*δ := by dsimp only [e]; field_simp [hB.ne'] <;> ring
    rwa [eq] at h
  have hLA : ‖L (q-v)‖ ≤ κ/2 := by
    have hq' := hq.le.trans (min_le_right _ _)
    calc
      _ ≤ ‖L‖*‖q-v‖ := L.le_opNorm _
      _ ≤ (‖L‖+1)*a := mul_le_mul (by linarith) hq' (norm_nonneg _) hN.le
      _ = _ := by dsimp only [a]; field_simp [hN.ne'] <;> ring
  have hLAbs : |L p-δ*L v| ≤ (κ/2)*δ := by
    have hP : p = δ • q := (vector_rescale hδ p).symm
    rw [hP,map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos hδ]
    have hh : |L q-L v| ≤ κ/2 := by
      simpa only [map_sub,Real.norm_eq_abs] using hLA
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh hδ.le
  calc
    |f p-δ*L v| = |(f p-L p)+(L p-δ*L v)| := by congr 1; ring
    _ ≤ |f p-L p|+|L p-δ*L v| := abs_add_le _ _
    _ ≤ _ := by linarith only [hpErr,hLAbs]

lemma gradient_cone_near_mirror {s : ℝ} (hA : sevenCoef 2 s codeM < 0) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Facet, ‖δ⁻¹ • p-mirrorUnit‖ < η →
      DifferentiableAt ℝ (facetEnergy s) p ∧
      -(3*a/2)*δ ≤ gapDX s p ∧ gapDX s p ≤ -(a/2)*δ ∧
      -(3*a/2)*δ ≤ gapDY s p ∧ gapDY s p ≤ -(a/2)*δ := by
  let a := -sevenL*sevenCoef 2 s codeM
  have ha : 0 < a := mul_pos_of_neg_of_neg (neg_lt_zero.mpr sevenL_pos) hA
  have hx0 : gapDX s 0 = 0 :=
    gapDX_center s 0 (by simpa only [add_zero] using codeM_pos)
      (by simpa only [add_zero] using codeM_quarter)
  have hy0 : gapDY s 0 = 0 :=
    gapDY_center s 0 (by simpa only [add_zero] using codeM_pos)
      (by simpa only [add_zero] using codeM_quarter)
  obtain ⟨rx,ηx,hrx,hηx,hBx⟩ := uniform_scaled_linear
    (partialX_analytic_zero s).differentiableAt.hasFDerivAt hx0 mirrorUnit
      (show 0 < a/2 by positivity)
  obtain ⟨ry,ηy,hry,hηy,hBy⟩ := uniform_scaled_linear
    (partialY_analytic_zero s).differentiableAt.hasFDerivAt hy0 mirrorUnit
      (show 0 < a/2 by positivity)
  obtain ⟨r,hr,hN⟩ := Metric.eventually_nhds_iff_ball.mp (facetEnergy_analytic_zero s).eventually_analyticAt
  let B := ‖mirrorUnit‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  let d := min rx (min ry (r/B))
  have hd : 0 < d := lt_min hrx (lt_min hry (div_pos hr hB))
  let η := min 1 (min ηx ηy)
  refine ⟨a,η,ha,lt_min one_pos (lt_min hηx hηy),?_⟩
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < d := nhdsWithin_le_nhds (Iio_mem_nhds hd)
  filter_upwards [ht,self_mem_nhdsWithin] with δ hδr hδ
  have hδp : 0 < δ := hδ
  intro p hp
  have hp1 : ‖δ⁻¹ • p-mirrorUnit‖ ≤ 1 := hp.le.trans (min_le_left _ _)
  have hx : ‖δ⁻¹ • p-mirrorUnit‖ < ηx := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy : ‖δ⁻¹ • p-mirrorUnit‖ < ηy := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδx : δ < rx := hδr.trans_le (min_le_left _ _)
  have hδy : δ < ry := hδr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδN : δ < r/B := hδr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hn : p ∈ Metric.ball (0 : Facet) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_of_scaled_close hδp hp1).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hδN)
  have hEx := hBx δ hδp hδx p hx
  have hEy := hBy δ hδp hδy p hy
  rw [(partial_mirror_rates s).1] at hEx
  rw [(partial_mirror_rates s).2] at hEy
  have hEq : sevenL*sevenCoef 2 s codeM = -a := by dsimp only [a]; ring
  rw [hEq] at hEx hEy
  have hX := abs_le.mp hEx
  have hY := abs_le.mp hEy
  exact ⟨(hN p hn).differentiableAt,by linarith only [hX.1],by linarith only [hX.2],
    by linarith only [hY.1],by linarith only [hY.2]⟩

end

end Sphere.Proofs.M529Work.Geo
