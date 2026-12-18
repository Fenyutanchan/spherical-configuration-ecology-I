import SphereWork.M529.Numeric.M523Proof
import SphereStatements
import SphereWork.M529.Numeric.M524.Formula

namespace Sphere.Work.M524

noncomputable section
open Sphere.Tasks Sphere.Work.M524.Reused

def cover (l h : ℤ) (q : ℕ) : IV :=
  (idivDn (l*S_val) q, idivUp (h*S_val) q)

def boxM : IV := cover 21013831273060308 21013831273060309 100000000000000000
def win : IV := cover 36015637 36015639 10000000
def slo : IV := ivRat 1 10
def shi : IV := ivRat 20 1

/-- The normalized high-exponent factor cancels between its coefficient and cubic
contribution. Using the normalized factors avoids an unnecessarily wide enclosure. -/
def mixing : IV :=
  ivSub (xiIV boxM slo)
      (ivMul (ivMul (c2NormIV boxM slo) (xiIV boxM shi)) (ivRecip (c2NormIV boxM shi)))

private lemma interval_rat_lt {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : p*S_val < (q : ℤ)*I.1) :
    (p : ℝ)/q < x := by
  apply lt_of_iv_lo h
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hqR).2
  have hR : (p : ℝ)*(S_val : ℝ) < (q : ℝ)*(I.1 : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hR
  linarith only [hR]

private lemma interval_lt_rat {I : IV} {x : ℝ} {p : ℤ} {q : ℕ}
    (h : InIV I x) (hq : 0 < q) (hb : (q : ℤ)*I.2 < p*S_val) :
    x < (p : ℝ)/q := by
  apply lt_of_iv_hi h
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hqR).2
  have hR : (q : ℝ)*(I.2 : ℝ) < (p : ℝ)*(S_val : ℝ) := by exact_mod_cast hb
  rw [S_val_eq] at hR
  linarith only [hR]

private theorem code_box : InIV boxM codeM := by
  have h := codeM_isRoot
  unfold isCodeRoot at h
  rw [show (0.21013831273060308 : ℝ) =
      ((21013831273060308 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num,
    show (0.21013831273060309 : ℝ) =
      ((21013831273060309 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num] at h
  exact inIV_bounds (by decide : 0 < (100000000000000000:ℕ)) h.1.le h.2.1.le

private theorem signs (hM523 : M523) :
    sevenCoef 2 (1/10) codeM < 0 ∧ 0 < sevenCoef 2 20 codeM := by
  unfold M523 at hM523
  rcases hM523 with ⟨ha, hb, _, hspec⟩
  constructor
  · exact ((hspec (1/10) (by norm_num)).1).2 (by linarith)
  · have hh := hspec 20 (by norm_num)
    rcases lt_trichotomy (sevenCoef 2 20 codeM) 0 with hn | hz | hp
    · have ht := hh.1.1 hn
      linarith
    · have ht := hh.2.1.1 hz
      linarith
    · exact hp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem threshold_bound (hM523 : M523) :
    15.24681 < Real.exp (-codeM*sevenThreshold)*sevenXi sevenThreshold ∧
    Real.exp (-codeM*sevenThreshold)*sevenXi sevenThreshold < 15.24685 := by
  unfold M523 at hM523
  have hA : InIV win sevenThreshold := by
    have ha := hM523.1.le
    have hb := hM523.2.1.le
    rw [show (3.6015637 : ℝ) =
      ((36015637 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at ha
    rw [show (3.6015639 : ℝ) =
      ((36015639 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) by norm_num] at hb
    exact inIV_bounds (by decide : 0 < (10000000:ℕ)) ha hb
  have hp : 0 < sevenThreshold := by linarith only [hM523.1]
  have hx := sound_xi code_box hA hp.ne' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  constructor
  · rw [show (15.24681 : ℝ) = ((1524681 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact interval_rat_lt (p := 1524681) (q := 100000) hx (by decide) (by decide +kernel)
  · rw [show (15.24685 : ℝ) = ((1524685 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) by norm_num]
    exact interval_lt_rat (p := 1524685) (q := 100000) hx (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem mix_bound (hM523 : M523) :
    let w := -(sevenCoef 2 (1/10) codeM) / sevenCoef 2 20 codeM
    0 < w ∧ sevenCoef 2 (1/10) codeM + w * sevenCoef 2 20 codeM = 0 ∧
      Real.exp (-codeM/10) * (sevenXi (1/10) + w * sevenXi 20) < -97.8574 := by
  have hl : InIV slo (1/10 : ℝ) := inIV_ivRat (p := 1) (q := 10) (by decide)
  have hh : InIV shi (20 : ℝ) := by
    have h20 : (20 : ℝ) = ((20 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
    rw [h20]
    unfold shi
    exact inIV_ivRat (p := 20) (q := 1) (by decide)
  have al := sound_xi code_box hl (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ah := sound_xi code_box hh (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cl := sound_c2norm code_box hl (by norm_num) (by decide +kernel) (by decide +kernel)
  have ch := sound_c2norm code_box hh (by norm_num) (by decide +kernel) (by decide +kernel)
  have chR := inIV_recip ch (by decide +kernel) (by decide +kernel)
  have hfull := inIV_ivSub al (inIV_ivMul (inIV_ivMul cl ah) chR)
  have hBound := interval_lt_rat (p := -978574) (q := 10000) hfull (by decide)
    (show (10000 : ℤ)*mixing.2 < (-978574)*S_val by decide +kernel)
  obtain ⟨hneg,hpos⟩ := signs hM523
  dsimp only
  refine ⟨div_pos (neg_pos.mpr hneg) hpos, ?_, ?_⟩
  · field_simp [hpos.ne'] <;> ring
  · have heq :
        Real.exp (-codeM/10) * (sevenXi (1/10) +
          (-(sevenCoef 2 (1/10) codeM) / sevenCoef 2 20 codeM) * sevenXi 20) =
        Real.exp (-codeM*(1/10)) * sevenXi (1/10) -
          Real.exp (-codeM*(1/10)) * sevenCoef 2 (1/10) codeM *
            (Real.exp (-codeM*20) * sevenXi 20) *
              (Real.exp (-codeM*20) * sevenCoef 2 20 codeM)⁻¹ := by
      rw [show -codeM/10 = -codeM*(1/10) by ring]
      field_simp [hpos.ne', Real.exp_ne_zero]
      <;> ring
    rw [heq, show (-97.8574 : ℝ) = ((-978574 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) by norm_num]
    exact hBound

end
end Sphere.Work.M524

namespace Sphere.Proofs.M529Work.Numeric

open Sphere.Tasks Sphere.Work.M524

theorem M524_proved : M524 := by
  have hM523 : M523 := M523_proved
  unfold M524
  exact ⟨(threshold_bound hM523).1, (threshold_bound hM523).2, mix_bound hM523⟩

end Sphere.Proofs.M529Work.Numeric
