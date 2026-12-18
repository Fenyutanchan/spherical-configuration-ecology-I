import SphereWork.M529.M3.CenterWeights

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M529Work.M3
open Sphere.Work.M529
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M1Rigidity
open Sphere.Proofs.M529Work.Numeric

lemma optSeven_data_b_eq (b x y r R : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (hr : 0 < r) (hR : 0 < R)
    (hr2 : r ^ 2 = 1 - codeM ^ 2) (hR2 : R ^ 2 = 1 - b ^ 2)
    (hcros : r * R = 2 * codeM * (1 + b)) (F : Frame optSeven codeM b r R) :
    b = centerB codeM := by
  have h2 := F.e
  have heq : xyz (R / 2) (R * Real.sqrt 3 / 2) (-b) =
      polar (-gapDepth codeM (2 * Real.pi / 3)) (Real.pi / 3) :=
    h2.symm.trans optSeven_2
  have hz := congrArg (fun z : E => z 2) heq
  simp [xyz, polar] at hz
  dsimp [centerB]
  linarith


lemma continuousAt_centerB_zero : ContinuousAt (fun δ : ℝ => centerB (codeM + δ)) 0 := by
  unfold centerB gapDepth
  have hM : ContinuousAt (fun δ : ℝ => codeM + δ) 0 := by fun_prop
  have hcos : Real.cos ((2 * Real.pi / 3) / 2) ^ 2 = 1 / 4 := by
    rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have hc : ContinuousAt (fun δ : ℝ => Real.cos ((2 * Real.pi / 3) / 2) ^ 2) 0 :=
    continuousAt_const
  have ht : ContinuousAt (fun δ : ℝ => (1 - (codeM + δ) ^ 2) *
      Real.cos ((2 * Real.pi / 3) / 2) ^ 2 - (codeM + δ) ^ 2) 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 - (codeM + δ) ^ 2) *
        Real.cos ((2 * Real.pi / 3) / 2) ^ 2) 0 :=
      (continuousAt_const.sub (hM.pow 2)).mul hc
    exact h1.sub (hM.pow 2)
  have hb : ContinuousAt (fun δ : ℝ => (1 - (codeM + δ) ^ 2) *
      Real.cos ((2 * Real.pi / 3) / 2) ^ 2 + (codeM + δ) ^ 2) 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 - (codeM + δ) ^ 2) *
        Real.cos ((2 * Real.pi / 3) / 2) ^ 2) 0 :=
      (continuousAt_const.sub (hM.pow 2)).mul hc
    exact h1.add (hM.pow 2)
  have hden : (1 - (codeM + (0 : ℝ)) ^ 2) *
      Real.cos ((2 * Real.pi / 3) / 2) ^ 2 + (codeM + (0 : ℝ)) ^ 2 ≠ 0 := by
    have hcpos : 0 < codeM := by
      have := M517_proved.1.1; linarith
    have hc4 : codeM < 1 / 4 := by
      have := M517_proved.1.2.1; linarith
    rw [add_zero, hcos]
    nlinarith [sq_pos_of_pos hcpos]
  exact ht.div hb hden

lemma optSeven_data_b_eq' {b x y r R : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hr : 0 < r) (hR : 0 < R) (hr2 : r ^ 2 = 1 - codeM ^ 2)
    (hR2 : R ^ 2 = 1 - b ^ 2) (hcros : r * R = 2 * codeM * (1 + b))
    (F : Frame optSeven codeM b r R) (hx : x = R / r) (hy : y = r / R) :
    b = centerB codeM ∧ r = Real.sqrt (1 - codeM ^ 2) ∧
      R = Real.sqrt (1 - centerB codeM ^ 2) ∧ x = Real.sqrt (1 - centerB codeM ^ 2) / Real.sqrt (1 - codeM ^ 2) ∧
      y = Real.sqrt (1 - codeM ^ 2) / Real.sqrt (1 - centerB codeM ^ 2) := by
  have hc0 : 0 < codeM := by
    have := M517_proved.1.1; linarith
  have hc4 : codeM < 1 / 4 := by
    have := M517_proved.1.2.1; linarith
  have hbeq : b = centerB codeM := optSeven_data_b_eq b x y r R hb hb1 hr hR hr2 hR2 hcros F
  have hr_eq : r = Real.sqrt (1 - codeM ^ 2) := by
    apply (sq_eq_sq₀ hr.le (Real.sqrt_nonneg _)).mp
    rw [hr2, Real.sq_sqrt]
    nlinarith
  have hR_eq : R = Real.sqrt (1 - centerB codeM ^ 2) := by
    apply (sq_eq_sq₀ hR.le (Real.sqrt_nonneg _)).mp
    rw [hR2, hbeq, Real.sq_sqrt]
    have hb1' : centerB codeM < 1 := by rw [← hbeq]; exact hb1
    nlinarith
  refine ⟨hbeq, hr_eq, hR_eq, ?_, ?_⟩
  · rw [hx, hR_eq, hr_eq]
  · rw [hy, hR_eq, hr_eq]


lemma continuousAt_cC_comp {s : ℝ} {M b y r R : ℝ → ℝ} {t0 : ℝ}
    (hM : ContinuousAt M t0) (hb : ContinuousAt b t0) (hy : ContinuousAt y t0)
    (hr : ContinuousAt r t0) (hR : ContinuousAt R t0)
    (hden : 2 * M t0 + b t0 * y t0 ≠ 0) :
    ContinuousAt (fun t => cC s (M t) (b t) (y t) (r t) (R t)) t0 := by
  unfold cC downC
  fun_prop

lemma continuousAt_aC_comp {s : ℝ} {M b x y r R : ℝ → ℝ} {t0 : ℝ}
    (hM : ContinuousAt M t0) (hb : ContinuousAt b t0) (hx : ContinuousAt x t0)
    (hy : ContinuousAt y t0) (hr : ContinuousAt r t0) (hR : ContinuousAt R t0)
    (hden : 2 * M t0 + b t0 * y t0 ≠ 0) :
    ContinuousAt (fun t => aC s (M t) (b t) (x t) (y t) (r t) (R t)) t0 := by
  unfold aC
  have h1 : ContinuousAt (fun t => cC s (M t) (b t) (y t) (r t) (R t)) t0 :=
    continuousAt_cC_comp hM hb hy hr hR hden
  have h2 : ContinuousAt (fun t => 2 * b t + M t * x t) t0 := by fun_prop
  have h3 : ContinuousAt (fun t => upC s (M t) (b t) (x t) (r t) (R t)) t0 := by
    unfold upC
    fun_prop
  exact h1.mul h2 |>.sub h3


lemma center_weights_pos_eventually (hM521 : M521) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < cC s (codeM + δ) (centerB (codeM + δ))
            (Real.sqrt (1 - (codeM + δ) ^ 2) /
              Real.sqrt (1 - centerB (codeM + δ) ^ 2))
            (Real.sqrt (1 - (codeM + δ) ^ 2))
            (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) ∧
      0 < aC s (codeM + δ) (centerB (codeM + δ))
            (Real.sqrt (1 - centerB (codeM + δ) ^ 2) /
              Real.sqrt (1 - (codeM + δ) ^ 2))
            (Real.sqrt (1 - (codeM + δ) ^ 2) /
              Real.sqrt (1 - centerB (codeM + δ) ^ 2))
            (Real.sqrt (1 - (codeM + δ) ^ 2))
            (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
  obtain ⟨b, x, y, r, R, hb, hb1, hr, hR, hr2, hR2, hcros, F, hx, hy, hcpos, hapos⟩ :=
    center_weights_pos_at_optSeven hM521 hs
  obtain ⟨hbx, hrx, hRx, hxx, hyx⟩ :=
    optSeven_data_b_eq' hb hb1 hr hR hr2 hR2 hcros F hx hy
  let Mδ : ℝ → ℝ := fun δ => codeM + δ
  let bδ : ℝ → ℝ := fun δ => centerB (codeM + δ)
  let rδ : ℝ → ℝ := fun δ => Real.sqrt (1 - (codeM + δ) ^ 2)
  let Rδ : ℝ → ℝ := fun δ => Real.sqrt (1 - centerB (codeM + δ) ^ 2)
  let xδ : ℝ → ℝ := fun δ => Rδ δ / rδ δ
  let yδ : ℝ → ℝ := fun δ => rδ δ / Rδ δ
  have hMc : ContinuousAt Mδ 0 := by fun_prop
  have hbc : ContinuousAt bδ 0 := continuousAt_centerB_zero
  have hrc : ContinuousAt rδ 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => 1 - (codeM + δ) ^ 2) 0 := by fun_prop
    simpa [rδ, Function.comp_def] using (Real.continuous_sqrt.continuousAt.comp h1)
  have hRc : ContinuousAt Rδ 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => 1 - (centerB (codeM + δ)) ^ 2) 0 := by
      exact continuousAt_const.sub (hbc.pow 2)
    simpa [Rδ, Function.comp_def] using (Real.continuous_sqrt.continuousAt.comp h1)
  have hr0 : 0 < rδ 0 := by
    have : rδ 0 = r := by
      simp only [rδ, add_zero]
      rw [← hrx]
    rw [this]; exact hr
  have hR0 : 0 < Rδ 0 := by
    have : Rδ 0 = R := by
      simp only [Rδ, add_zero]
      rw [← hRx]
    rw [this]; exact hR
  have hxc : ContinuousAt xδ 0 := hRc.div hrc (ne_of_gt hr0)
  have hyc : ContinuousAt yδ 0 := hrc.div hRc (ne_of_gt hR0)
  have hnumr : rδ 0 = r := by
    simp only [rδ, add_zero]; rw [← hrx]
  have hnumR : Rδ 0 = R := by
    simp only [Rδ, add_zero]; rw [← hRx]
  have hy0eq : yδ 0 = y := by
    dsimp [yδ]
    rw [hnumr, hnumR, hyx, hrx, hRx]
  have hx0eq : xδ 0 = x := by
    dsimp [xδ]
    rw [hnumR, hnumr, hxx, hRx, hrx]
  have hb0eq : centerB codeM = b := hbx.symm
  have hden0 : 2 * Mδ 0 + bδ 0 * yδ 0 ≠ 0 := by
    have hM0 : Mδ 0 = codeM := by simp [Mδ]
    have hb0 : bδ 0 = b := by simp [bδ, hb0eq]
    rw [hM0, hb0, hy0eq]
    have hypos : 0 < y := by rw [hyx]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
    have : 0 < 2 * codeM + b * y := by
      have hc0 : 0 < codeM := by have := M517_proved.1.1; linarith
      nlinarith
    exact ne_of_gt this
  have hf1c : ContinuousAt (fun δ => cC s (Mδ δ) (bδ δ) (yδ δ) (rδ δ) (Rδ δ)) 0 :=
    continuousAt_cC_comp hMc hbc hyc hrc hRc hden0
  have hf2c : ContinuousAt (fun δ => aC s (Mδ δ) (bδ δ) (xδ δ) (yδ δ) (rδ δ) (Rδ δ)) 0 :=
    continuousAt_aC_comp hMc hbc hxc hyc hrc hRc hden0
  have hf1c' : ContinuousAt (fun δ => cC s (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2))) 0 := by
    simpa [Mδ, bδ, rδ, Rδ, yδ] using hf1c
  have hf2c' : ContinuousAt (fun δ => aC s (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2) / Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2))) 0 := by
    simpa [Mδ, bδ, rδ, Rδ, xδ, yδ] using hf2c
  have hf1_0 : cC s (codeM + 0) (centerB (codeM + 0))
      (Real.sqrt (1 - (codeM + 0) ^ 2) / Real.sqrt (1 - centerB (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2)) = cC s codeM b y r R := by
    simp only [add_zero]
    rw [← hyx, ← hrx, ← hRx, ← hbx]
  have hf2_0 : aC s (codeM + 0) (centerB (codeM + 0))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2) / Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2) / Real.sqrt (1 - centerB (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2)) = aC s codeM b x y r R := by
    simp only [add_zero]
    rw [← hxx, ← hyx, ← hrx, ← hRx, ← hbx]
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < cC s (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
    apply (hf1c'.eventually (isOpen_Ioi.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    change 0 < cC s (codeM + 0) (centerB (codeM + 0))
      (Real.sqrt (1 - (codeM + 0) ^ 2) / Real.sqrt (1 - centerB (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2))
    rw [hf1_0]; exact hcpos
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < aC s (codeM + δ) (centerB (codeM + δ))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2) / Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
      (Real.sqrt (1 - (codeM + δ) ^ 2))
      (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) := by
    apply (hf2c'.eventually (isOpen_Ioi.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    change 0 < aC s (codeM + 0) (centerB (codeM + 0))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2) / Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2) / Real.sqrt (1 - centerB (codeM + 0) ^ 2))
      (Real.sqrt (1 - (codeM + 0) ^ 2))
      (Real.sqrt (1 - centerB (codeM + 0) ^ 2))
    rw [hf2_0]; exact hapos
  filter_upwards [hev1, hev2] with δ h1 h2
  exact ⟨h1, h2⟩

end Sphere.Proofs.M529Work.M3
