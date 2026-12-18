import SphereWork.M529.Geo.TaylorCoeffs
import SphereWork.M529.Geo.VertexCap
import SphereWork.M529.Geo.Triangle
import SphereWork.M529.Geo.LowerSlopes
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter Set
open scoped BigOperators Topology

noncomputable section

lemma gapSquare_scale (t : ℝ) (z : Vec 3) :
    gapSquare (t • z) = t^2*gapSquare z := by
  simp only [gapSquare,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]

lemma gapProduct_norm_bound (z : Vec 3) : |gapProduct z| ≤ ‖z‖^3 := by
  rw [gapProduct,Finset.abs_prod]
  calc
    (∏ i : Fin 3, |z i|) ≤ ∏ _i : Fin 3, ‖z‖ := by
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg (z i)) (fun i _ => ?_)
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    _ = _ := by simp

lemma vertexGapSquare (δ : ℝ) : gapSquare (vertexGaps δ) = 6*(vertexWidth δ)^2 := by
  rw [gapSquare,Fin.sum_univ_three]
  simp [vertexGaps,facetPoint]
  ring

lemma vertexGap_norm_control :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖vertexGaps δ‖ ≤ (2*(sevenL+1))*δ := by
  have ht := vertexWidth_lim.eventually_lt tendsto_const_nhds (lt_add_of_pos_right sevenL zero_lt_one)
  filter_upwards [ht,vertexWidth_positive,self_mem_nhdsWithin] with δ hu hp hδ
  have hδ' : 0 < δ := hδ
  have hw := (div_lt_iff₀ hδ').mp hu
  have hn : 0 ≤ 2*(sevenL+1)*δ := mul_nonneg (by linarith only [sevenL_pos]) hδ'.le
  refine (pi_norm_le_iff_of_nonneg hn).mpr ?_
  intro i
  fin_cases i
  · change ‖-vertexWidth δ-vertexWidth δ‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonpos (by linarith only [hp])]
    linarith only [hw]
  · change ‖vertexWidth δ‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos hp]
    linarith only [hw,hp]
  · change ‖vertexWidth δ‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos hp]
    linarith only [hw,hp]

lemma capCoef_lim (n : ℕ) (s : ℝ) :
    Tendsto (fun δ => sevenCoef n s (codeM+δ)) (𝓝[>] 0) (𝓝 (sevenCoef n s codeM)) := by
  have hin : ContinuousAt (fun δ : ℝ => codeM+δ) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hs : Tendsto (fun δ : ℝ => codeM+δ) (𝓝[>] 0) (𝓝 codeM) := by
    have h : Tendsto (fun δ : ℝ => codeM+δ) (𝓝 0) (𝓝 (codeM+(0 : ℝ))) := hin
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ho : Tendsto (sevenCoef n s) (𝓝 codeM) (𝓝 (sevenCoef n s codeM)) :=
    (sevenCoef_differentiableAt n s).continuousAt
  exact ho.comp hs

def quadErrorCoeff (B₀ C C₀ : ℝ) : ℝ := (B₀/2)*C₀^3+(C/24)*C₀^4

lemma quadError_bound {A B C C₀ B₀ δ E₀ : ℝ} {z : Vec 3}
    (hC : 0 ≤ C) (hB : |B| ≤ B₀) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hz : ‖z‖ ≤ C₀*δ)
    (h : |E₀-A/6*gapSquare z-B/2*gapProduct z| ≤ C*‖z‖^4/24) :
    |E₀-A/6*gapSquare z| ≤ quadErrorCoeff B₀ C C₀*δ^3 := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg B).trans hB
  have hp3 := pow_le_pow_left₀ (norm_nonneg z) hz 3
  have hp4 := pow_le_pow_left₀ (norm_nonneg z) hz 4
  have hp : |gapProduct z| ≤ (C₀*δ)^3 := (gapProduct_norm_bound z).trans hp3
  have hterm : |B/2*gapProduct z| ≤ (B₀/2)*(C₀*δ)^3 := by
    rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right hB (by norm_num)) hp
      (abs_nonneg _) (div_nonneg hB₀ (by norm_num))
  have hstep : δ^4 ≤ δ^3 := by
    calc
      _ = δ^3*δ := by ring
      _ ≤ δ^3*1 := mul_le_mul_of_nonneg_left hδ₁ (pow_nonneg hδ.le _)
      _ = _ := mul_one _
  have hn : 0 ≤ (C/24)*C₀^4 :=
    mul_nonneg (div_nonneg hC (by norm_num)) (by positivity)
  have hR : C*‖z‖^4/24 ≤ ((C/24)*C₀^4)*δ^3 := by
    calc
      _ ≤ C*(C₀*δ)^4/24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 hC) (by norm_num)
      _ = ((C/24)*C₀^4)*δ^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep hn
  have hid : E₀-A/6*gapSquare z =
      (E₀-A/6*gapSquare z-B/2*gapProduct z)+(B/2*gapProduct z) := by ring
  rw [hid]
  calc
    _ ≤ |E₀-A/6*gapSquare z-B/2*gapProduct z|+|B/2*gapProduct z| := abs_add_le _ _
    _ ≤ ((C/24)*C₀^4)*δ^3 + (B₀/2)*(C₀*δ)^3 := add_le_add (h.trans hR) hterm
    _ = _ := by unfold quadErrorCoeff; ring

lemma energy_compare_sq {A a R q q' Ez Ev : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hA : A/6 ≤ -a) (hz : |Ez-A/6*q| ≤ R) (hv : |Ev-A/6*q'| ≤ R)
    (hc : Ez ≤ Ev) : q'-2*R/a ≤ q := by
  have he : A/6*(q-q') ≤ 2*R := by
    have h1 := (abs_le.mp hz).1
    have h2 := (abs_le.mp hv).2
    linarith only [h1,h2,hc]
  by_cases hq : q' ≤ q
  · exact (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hR) ha.le)).trans hq
  · have hp : 0 ≤ q'-q := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hq))
    have hm := mul_le_mul_of_nonneg_right (show a ≤ -(A/6) by linarith only [hA]) hp
    have hbound : (q'-q)*a ≤ 2*R := by linarith only [hm,he]
    have ht := (le_div_iff₀ ha).mpr hbound
    linarith only [ht]

lemma gapSquare_inv_scale (δ : ℝ) (z : Vec 3) :
    gapSquare (δ⁻¹ • z) = gapSquare z/δ^2 := by
  rw [gapSquare_scale,inv_pow]
  ring

/-- Any cap competitor no worse than the true vertex has almost its full
    squared gap after normalization. The estimate is uniform in the competitor. -/
lemma normalized_gap_lower (h523 : M523) {s C₀ : ℝ}
    (hs : 0 < s) (hslow : s < sevenThreshold) (hC₀ : 0 ≤ C₀) :
    ∃ J : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3,
      (∑ i, z i) = 0 → ‖z‖ ≤ C₀*δ →
      Energy (dot (softExp s)) (gapPoints (codeM+δ) z) ≤
        Energy (dot (softExp s)) (gapPoints (codeM+δ) (vertexGaps δ)) →
      6*(vertexWidth δ/δ)^2-J*δ ≤ gapSquare (δ⁻¹ • z) := by
  obtain ⟨r,C,hr,hC,hTaylor⟩ := trueEnergyTaylor s
  let A₀ := sevenCoef 2 s codeM
  let B₀ := |sevenCoef 3 s codeM|+1
  let a := -A₀/12
  let G := max C₀ (2*(sevenL+1))
  let K := quadErrorCoeff B₀ C G
  have hA₀ : A₀ < 0 := ((h523.2.2.2 s hs).1).mpr hslow
  have ha : 0 < a := by dsimp [a]; linarith only [hA₀]
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hG : 0 ≤ G := hC₀.trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    dsimp only [K,quadErrorCoeff]
    exact add_nonneg
      (mul_nonneg (div_nonneg hB₀ (by norm_num)) (pow_nonneg hG _))
      (mul_nonneg (div_nonneg hC (by norm_num)) (pow_nonneg hG _))
  refine ⟨2*K/a,?_⟩
  have hdiv : Tendsto (fun δ => sevenCoef 2 s (codeM+δ)/6) (𝓝[>] 0) (𝓝 (A₀/6)) :=
    (capCoef_lim 2 s).div_const 6
  have hA := hdiv.eventually_lt tendsto_const_nhds (show A₀/6 < -a by dsimp [a]; linarith only [hA₀])
  have hBlim : Tendsto (fun δ => |sevenCoef 3 s (codeM+δ)|)
      (𝓝[>] 0) (𝓝 |sevenCoef 3 s codeM|) :=
    (continuous_abs.tendsto _).comp (capCoef_lim 3 s)
  have hB := hBlim.eventually_lt tendsto_const_nhds
    (show |sevenCoef 3 s codeM| < B₀ by dsimp [B₀]; linarith)
  have hGp : 0 < G+1 := by linarith only [hG]
  let d : ℝ := min 1 (min (1/4-codeM) (min r (r/(G+1))))
  have hd : 0 < d := lt_min one_pos (lt_min (sub_pos.mpr codeM_quarter)
    (lt_min hr (div_pos hr hGp)))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < d := nhdsWithin_le_nhds (Iio_mem_nhds hd)
  filter_upwards [hsmall,self_mem_nhdsWithin,hA,hB,vertexGap_norm_control] with δ hsm hδ hAδ hBδ hv
  have hδp : 0 < δ := hδ
  have hd₁ : δ ≤ 1 := hsm.le.trans (min_le_left _ _)
  have hd₂ : δ < 1/4-codeM := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdx : δ < r := hsm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdz : δ < r/(G+1) :=
    hsm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let m := codeM+δ
  have hm : 0 < m := add_pos codeM_pos hδp
  have hm' : m < 1/4 := by dsimp [m]; linarith only [hd₂]
  have hnear : |m-codeM| < r := by
    dsimp [m]
    rwa [show codeM+δ-codeM=δ by ring,abs_of_pos hδp]
  intro z hz hzn hcmp
  let v := vertexGaps δ
  have hzB : ‖z‖ ≤ G*δ := hzn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδp.le)
  have hvB : ‖v‖ ≤ G*δ := hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδp.le)
  have hgn : G*δ < r := by
    have hf := (lt_div_iff₀ hGp).mp hdz
    nlinarith only [hf,hδp]
  let F (w : Vec 3) := Energy (dot (softExp s)) (gapPoints m w) -
    Energy (dot (softExp s)) (center m)
  have hzt := hTaylor m z hnear (hzB.trans_lt hgn) hm hm' hz
  have hvt := hTaylor m v hnear (hvB.trans_lt hgn) hm hm' (facetPoint_sum _ _)
  have ez : |F z-sevenCoef 2 s m/6*gapSquare z| ≤ K*δ^3 :=
    quadError_bound hC hBδ.le hδp hd₁ hzB hzt
  have ev : |F v-sevenCoef 2 s m/6*gapSquare v| ≤ K*δ^3 :=
    quadError_bound hC hBδ.le hδp hd₁ hvB hvt
  have hc : F z ≤ F v := sub_le_sub_right hcmp _
  have hb := energy_compare_sq ha (mul_nonneg hK (pow_nonneg hδp.le 3)) hAδ.le ez ev hc
  have hf := div_le_div_of_nonneg_right hb (sq_nonneg δ)
  have he : (gapSquare v-2*(K*δ^3)/a)/δ^2 = 6*(vertexWidth δ/δ)^2-(2*K/a)*δ := by
    dsimp only [v]
    rw [vertexGapSquare]
    field_simp [hδp.ne',ha.ne'] <;> ring
  rw [he] at hf
  rw [gapSquare_inv_scale]
  exact hf

lemma normalized_near_ideal (h523 : M523) {s C₀ ε : ℝ}
    (hs : 0 < s) (hslow : s < sevenThreshold) (hC₀ : 0 ≤ C₀) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : Vec 3, (∑ i, z i) = 0 → ‖z‖ ≤ C₀*δ →
      MaxLe (gapPoints (codeM+δ) z) (codeM+δ) →
      Energy (dot (softExp s)) (gapPoints (codeM+δ) z) ≤
        Energy (dot (softExp s)) (gapPoints (codeM+δ) (vertexGaps δ)) →
      ∃ i, ‖δ⁻¹ • z-idealVertex sevenL i‖ < ε := by
  obtain ⟨J,hlow⟩ := normalized_gap_lower h523 hs hslow hC₀
  have hzero : Tendsto (fun t : ℝ => 6*(sevenL+t)^2-6*sevenL^2)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 6*(sevenL+t)^2-6*sevenL^2) := by fun_prop
    simpa [sub_self] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlit : 0 < sevenL*ε/6 := by have hL := sevenL_pos; positivity
  have heav := hzero.eventually_lt tendsto_const_nhds hlit
  have hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε/6 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith only [hε]))
  obtain ⟨η,hη,hηsmall,hηvalue⟩ :
      ∃ η : ℝ, 0 < η ∧ η < ε/6 ∧ 6*(sevenL+η)^2-6*sevenL^2 < sevenL*ε/6 := by
    have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ t < ε/6 ∧ 6*(sevenL+t)^2-6*sevenL^2 < sevenL*ε/6 := by
      filter_upwards [self_mem_nhdsWithin,hsm,heav] with t ht ha hb
      exact ⟨ht,ha,hb⟩
    exact hh.exists
  have hnormlim : Tendsto (fun δ : ℝ => 6*(vertexWidth δ/δ)^2-J*δ)
      (𝓝[>] 0) (𝓝 (6*sevenL^2)) := by
    have hw := vertexWidth_lim.pow 2
    have hj : Tendsto (fun δ : ℝ => J*δ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => J*δ) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using
      ((tendsto_const_nhds.mul hw).sub hj :
        Tendsto (fun δ => 6*(vertexWidth δ/δ)^2-J*δ) _ (𝓝 (6*sevenL^2-0)))
  have happrox := tendsto_const_nhds.eventually_lt hnormlim
    (show 6*sevenL^2-sevenL*ε/6 < 6*sevenL^2 by linarith only [hlit])
  have htri := eventual_triangle hC₀ hη
  filter_upwards [hlow,happrox,htri,self_mem_nhdsWithin] with δ hlo hap htg hδ
  intro z hz hzn hc he
  have hδp : 0 < δ := hδ
  have hz0 : (∑ i, (δ⁻¹ • z) i) = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hz,mul_zero]
  have hzu (i : Fin 3) : (δ⁻¹ • z) i ≤ sevenL+η := by
    have h := (div_le_iff₀ hδp).mpr (htg z hz hzn hc i)
    simpa only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hd := hlo z hz hzn he
  have hdf : 6*(sevenL+η)^2-gapSquare (δ⁻¹ • z) < sevenL*ε/3 := by
    linarith only [hηvalue,hap,hd]
  exact close_ideal_of_deficit sevenL_pos hε (le_add_of_nonneg_right hη.le)
    (by linarith only [hηsmall]) hz0 hzu hdf

end

end Sphere.Proofs.M529Work.Geo
