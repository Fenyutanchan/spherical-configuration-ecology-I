import SphereWork.M730.Panels

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


def weightB (v : ℝ) (n : ℕ) := (baseB v / baseA v)^(n-1)
def weightC (m : Mode) (v : ℝ) (n : ℕ) :=
  if m.short then (0:ℝ) else (1/2)*(baseC v / baseA v)^(n-1)
def weightD (m : Mode) (v : ℝ) (n : ℕ) :=
  if m.short then (0:ℝ) else (baseD v / baseA v)^(n-1)

namespace Panel

variable (p : Panel) (m : Mode)

def rlo : ℤ :=
  if p.b = 0 then 0 else
    ((Fr.fixed 8 170710678 * (1-fix5 p.hi) / (1+fix5 p.hi))^(p.b-1)).down 12

def rhi : ℤ :=
  ((Fr.fixed 8 170710679 * (1-fix5 p.lo) / (1+fix5 p.lo))^(p.a-1)).up 12

def slo : Fr :=
  if m.short then 0 else if p.b = 0 then 0 else
    Fr.fixed 12 ((1/2 * (2*fix5 p.lo/(1+fix5 p.lo))^(p.b-1)).down 12)

def shi : Fr :=
  if m.short then 0 else
    Fr.fixed 12 ((1/2 * (2*fix5 p.hi/(1+fix5 p.hi))^(p.a-1)).up 12)

def thi : Fr :=
  if m.short then 0 else
    Fr.fixed 12 (((Fr.fixed 8 29289322 * (1-fix5 p.lo) / (1+fix5 p.lo))^(p.a-1)).up 12)

variable {p m} {v : ℝ} {n : ℕ}

private theorem pow_lower {x y : ℝ} {a n : ℕ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hn : n ≤ a) : x^(a-1) ≤ y^(n-1) :=
  (pow_le_pow_left₀ hx hxy _).trans (pow_le_pow_of_le_one (hx.trans hxy) hy (by omega))

private theorem pow_upper {x y : ℝ} {a n : ℕ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hx' : x ≤ 1) (hn : a ≤ n) : x^(n-1) ≤ y^(a-1) :=
  (pow_le_pow_of_le_one hx hx' (by omega : a-1 ≤ n-1)).trans (pow_le_pow_left₀ hx hxy _)

private theorem back {x y r s : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (hr : 0 ≤ r) (hs : r ≤ s) :
    r*(1-y)/(1+y) ≤ s*(1-x)/(1+x) := by
  have := hx.trans hxy
  have := hr.trans hs
  have := hxy.trans hy
  gcongr

private theorem front {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2*x/(1+x) ≤ 2*y/(1+y) := by
  have hy := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem b_le (hv : Band v) : baseB v / baseA v ≤ 1 := by
  rw [div_le_iff₀ hv.a]
  unfold baseB baseA
  nlinarith only [hv.lo,hv.hi,qhi]

private theorem c_le (hv : Band v) : baseC v / baseA v ≤ 1 := by
  rw [div_le_iff₀ hv.a]
  unfold baseC baseA
  linarith [hv.hi]

private theorem d_le (hv : Band v) : baseD v / baseA v ≤ 1 := by
  rw [div_le_iff₀ hv.a]
  unfold baseD baseA
  nlinarith only [hv.lo,hv.hi,qlo]

private theorem bot (hp : p.Good v n) : 0 ≤ val5 p.lo := by linarith [hp.lo]
private theorem top (hp : p.Good v n) : val5 p.hi ≤ 1 := by linarith [hp.hi]

theorem r_bounds (hp : p.Good v n) (hv : Band v) :
    0 ≤ dec 12 p.rlo ∧ dec 12 p.rlo ≤ weightB v n ∧ weightB v n ≤ dec 12 p.rhi := by
  have ht := top hp
  have hb := bot hp
  have hx := hv.pos.le
  have hy := hp.vhi.trans ht
  have hz := hx.trans hp.vhi
  have h₁ : 0 ≤ 1.70710678*(1-val5 p.hi)/(1+val5 p.hi) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) (by positivity)
  have h₂ : 0 ≤ 1+q := by linarith [qlo]
  have h₃ := div_nonneg hv.b.le hv.a.le
  unfold rlo rhi weightB
  refine ⟨?_,?_,?_⟩
  · split
    · simp [dec]
    · apply div_nonneg _ (by positivity)
      apply Int.cast_nonneg
      apply Fr.down_nonneg
      rw [Fr.vpow,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vadd,Fr.vfixed]
      norm_num [dec]
      exact pow_nonneg (by convert h₁ using 1; norm_num) _
  · split
    · simpa [dec] using pow_nonneg h₃ (n-1)
    next h =>
      refine le_trans (Fr.down_le _ _) ?_
      rw [Fr.vpow,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vadd,Fr.vfixed]
      simp only [fix5_val,Fr.vnat,Nat.cast_one]
      apply pow_lower _ _ (b_le hv) (hp.nhi.resolve_left h)
      · convert h₁ using 1
        norm_num [dec]
      · exact back hx ht hp.vhi (by norm_num [dec])
          (by norm_num [dec]; linarith [qrange.1])
  · refine le_trans ?_ (Fr.le_up _ _)
    rw [Fr.vpow,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vadd,Fr.vfixed]
    simp only [fix5_val,Fr.vnat,Nat.cast_one]
    apply pow_upper h₃ _ (b_le hv) hp.nlo
    exact back hb hy hp.vlo h₂ (by norm_num [dec]; linarith [qrange.2])

theorem s_bounds (m : Mode) (hp : p.Good v n) (hv : Band v) :
    0 ≤ (p.slo m).val ∧ (p.slo m).val ≤ weightC m v n ∧
    weightC m v n ≤ (p.shi m).val := by
  have hb := bot hp
  have hx := hv.pos.le
  have h₁ := div_nonneg hv.c.le hv.a.le
  unfold weightC slo shi
  split
  · norm_num
  next h =>
    have h₂ := front hb hp.vlo
    have h₃ := front hx hp.vhi
    refine ⟨?_,?_,?_⟩
    · split
      · norm_num
      · rw [Fr.vfixed]
        apply div_nonneg _ (by positivity)
        apply Int.cast_nonneg
        apply Fr.down_nonneg
        norm_num
        positivity
    · split
      · norm_num
        exact pow_nonneg h₁ _
      next hn =>
        rw [Fr.vfixed]
        refine le_trans (Fr.down_le _ _) ?_
        norm_num
        exact pow_lower (by positivity) h₂ (c_le hv) (hp.nhi.resolve_left hn)
    · rw [Fr.vfixed]
      refine le_trans ?_ (Fr.le_up _ _)
      norm_num
      exact pow_upper h₁ h₃ (c_le hv) hp.nlo

theorem d_bounds (m : Mode) (hp : p.Good v n) (hv : Band v) :
    0 ≤ weightD m v n ∧ weightD m v n ≤ (p.thi m).val := by
  have h₁ := div_nonneg hv.d.le hv.a.le
  unfold weightD thi
  split
  · norm_num
  · refine ⟨pow_nonneg h₁ _,?_⟩
    rw [Fr.vfixed]
    refine le_trans ?_ (Fr.le_up _ _)
    rw [Fr.vpow,Fr.vdiv,Fr.vmul,Fr.vsub,Fr.vadd,Fr.vfixed]
    simp only [fix5_val,Fr.vnat,Nat.cast_one]
    apply pow_upper h₁ _ (d_le hv) hp.nlo
    exact back (bot hp) (hp.vhi.trans (top hp)) hp.vlo (by linarith [qhi])
      (by norm_num [dec]; linarith [qrange.1])

end Panel

end MatrixBound

end Sphere.Proofs.M730Work
