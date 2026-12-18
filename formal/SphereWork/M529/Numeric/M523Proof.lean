import SphereWork.M529.Numeric.M517
import SphereStatements
import SphereWork.M529.Numeric.M523.Tree
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs.M529Work.Numeric

open Sphere Sphere.Tasks Sphere.Work.M523

theorem M523_proved : M523 := by
  have hM517 : M517 := M517_proved
  have hf := isCodeRoot_facts hM517
  have hm_pos : 0 < codeM := by linarith only [hf.1]
  have hm_lt : codeM < 1 / 2 := by linarith only [hf.2.1]
  have hm_eq := hf.2.2
  have hc2_eq : ∀ s : ℝ, 0 < s → sevenCoef 2 s codeM = Real.exp (g0_0 codeM * s) * C2norm codeM s := by
    intro s hs
    rw [(sevenCoef_eq codeM hm_pos hm_lt hm_eq s hs.ne').1, C2formula_eq_mul_C2norm]
  have hc3_lt : ∀ s : ℝ, 0 < s → 3 * sevenCoef 2 s codeM < sevenCoef 3 s codeM := by
    intro s hs
    have hd := sevenCoef_eq codeM hm_pos hm_lt hm_eq s hs.ne'
    have hsub : sevenCoef 3 s codeM - 3 * sevenCoef 2 s codeM = Real.exp (g0_0 codeM * s) * D32norm codeM s := by
      rw [hd.1, hd.2, D32formula_eq_mul_D32norm]
    have hd_pos : 0 < D32norm codeM s := by
      rcases le_or_gt s 16 with hs16 | hs16
      · exact d32norm_pos_on_fin hM517 hs.le hs16
      · exact d32norm_tail_pos hM517 hs16.le
    have hmul : 0 < Real.exp (g0_0 codeM * s) * D32norm codeM s :=
      mul_pos (Real.exp_pos _) hd_pos
    linarith [hsub]
  have hcont : ContinuousOn (C2norm codeM) (Set.Icc 3.6015637 3.6015639) :=
    fun x _ => (hasDerivAt_C2norm codeM x).continuousAt.continuousWithinAt
  have hneg_l : C2norm codeM 3.6015637 < 0 := c2norm_neg_on_lo hM517 (by norm_num) (le_refl _)
  have hpos_r : 0 < C2norm codeM 3.6015639 := c2norm_pos_on_hi hM517 (le_refl _) (by norm_num)
  have hiv := intermediate_value_Icc (by norm_num : (3.6015637 : ℝ) ≤ 3.6015639) hcont
    ⟨hneg_l.le, hpos_r.le⟩
  rcases hiv with ⟨t, htIcc, ht0⟩
  have ht_lo : (3.6015637 : ℝ) < t := by
    rcases lt_or_eq_of_le htIcc.1 with h | h
    · exact h
    · rw [← h] at ht0; linarith only [ht0, hneg_l]
  have ht_hi : t < (3.6015639 : ℝ) := by
    rcases lt_or_eq_of_le htIcc.2 with h | h
    · exact h
    · rw [h] at ht0; linarith only [ht0, hpos_r]
  have ht_pos : 0 < t := by linarith only [ht_lo]
  have hmono : StrictMonoOn (C2norm codeM) (Set.Icc 3.6015637 3.6015639) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx =>
      (hasDerivAt_C2norm codeM x).deriv ▸ c2normDeriv_pos_on_win hM517 (interior_subset hx).1 (interior_subset hx).2
  have hc2_neg : ∀ s : ℝ, 0 < s → s < t → C2norm codeM s < 0 := by
    intro s hs hst
    rcases le_or_gt s 3.6015637 with hs1 | hs1
    · exact c2norm_neg_on_lo hM517 hs.le hs1
    · rw [← ht0]
      exact hmono ⟨hs1.le, (hst.trans ht_hi).le⟩ htIcc hst
  have hc2_pos : ∀ s : ℝ, t < s → 0 < C2norm codeM s := by
    intro s hts
    rcases lt_or_ge s 3.6015639 with hs1 | hs1
    · rw [← ht0]
      exact hmono htIcc ⟨(ht_lo.trans hts).le, hs1.le⟩ hts
    · rcases le_or_gt s 8 with hs8 | hs8
      · exact c2norm_pos_on_hi hM517 hs1 hs8
      · exact c2norm_tail_pos hM517 hs8.le
  have hset : {s : ℝ | 0 < s ∧ sevenCoef 2 s codeM = 0} = {t} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hzero⟩
      rw [hc2_eq s hs, mul_eq_zero] at hzero
      rcases hzero with hzero | hzero
      · exact absurd hzero (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t with hlt | heq | hgt
        · exact absurd hzero (hc2_neg s hs hlt).ne
        · exact heq
        · exact absurd hzero (hc2_pos s hgt).ne'
    · intro hs_eq
      rw [hs_eq]
      refine ⟨ht_pos, ?_⟩
      rw [hc2_eq t ht_pos, ht0, mul_zero]
  have hthresh : sevenThreshold = t := by
    unfold sevenThreshold
    rw [hset, csInf_singleton]
  have hderiv : 0 < deriv (fun s => sevenCoef 2 s codeM) sevenThreshold := by
    rw [hthresh]
    have hev : (fun s => sevenCoef 2 s codeM) =ᶠ[nhds t] (fun s => Real.exp (g0_0 codeM * s) * C2norm codeM s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (0 : ℝ) from ht_pos)) fun s (hs : 0 < s) => hc2_eq s hs
    have hd_exp : HasDerivAt (fun s => Real.exp (g0_0 codeM * s)) (g0_0 codeM * Real.exp (g0_0 codeM * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (g0_0 codeM)).exp
    have hd_prod := hd_exp.fun_mul (hasDerivAt_C2norm codeM t)
    have hd_val : (g0_0 codeM * Real.exp (g0_0 codeM * t) * C2norm codeM t +
        Real.exp (g0_0 codeM * t) * C2normDeriv codeM t) = Real.exp (g0_0 codeM * t) * C2normDeriv codeM t := by
      rw [ht0]; ring
    rw [hd_val] at hd_prod
    have hd_sc := hd_prod.congr_of_eventuallyEq hev
    rw [hd_sc.deriv]
    exact mul_pos (Real.exp_pos _) (c2normDeriv_pos_on_win hM517 ht_lo.le ht_hi.le)
  refine ⟨hthresh ▸ ht_lo, hthresh ▸ ht_hi, hderiv, ?_⟩
  intro s hs
  rw [hthresh]
  refine ⟨?_, ?_, hc3_lt s hs⟩
  · constructor
    · intro hneg
      rw [hc2_eq s hs] at hneg
      have hneg' : C2norm codeM s < 0 := by nlinarith only [hneg, Real.exp_pos (g0_0 codeM * s)]
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · linarith only [hneg', ht0]
      · linarith only [hneg', hc2_pos s hgt]
    · intro hst
      rw [hc2_eq s hs]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hc2_neg s hs hst)
  · constructor
    · intro hz
      rw [hc2_eq s hs, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd hz (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t with hlt | heq | hgt
        · exact absurd hz (hc2_neg s hs hlt).ne
        · exact heq
        · exact absurd hz (hc2_pos s hgt).ne'
    · intro hs_eq
      rw [hs_eq, hc2_eq t ht_pos, ht0, mul_zero]

end Sphere.Proofs.M529Work.Numeric
