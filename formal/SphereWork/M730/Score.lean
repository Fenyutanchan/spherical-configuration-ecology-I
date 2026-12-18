import SphereWork.M730.Model

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


def score (g : Chart) (m : Mode) (v : ℝ) (n : ℕ) :=
  g.blockA (gain (m.degree n) (baseA v)) +
    weightB v n * g.blockB (gain (m.degree n) (baseB v)) +
    weightC m v n * g.blockC (gain (m.degree n) (baseC v)) +
    weightD m v n * g.blockD (gain (m.degree n) (baseD v))

variable {g : Chart} {v : ℝ} {n : ℕ}

theorem earned (hg : g.Valid) (v : ℝ) (n : ℕ) :
    g.blockA (gain n (baseA v)) = g.evalA v n - g.L + (g.H-v) := by
  have h := Chart.meanA hg
  unfold Chart.aMean at h
  unfold Chart.evalA Chart.blockA Chart.avg excess baseA
  linear_combination h

namespace Model
variable {b : Model}

private theorem lin_bound (h : b.Ready g v n) :
    b.lin (weightB v n) * (g.H-v) ≤
      (1 - (1+q)*weightB v n + 2*weightC b.m v n - (1-q)*weightD b.m v n) * (g.H-v) := by
  have hr := (Panel.r_bounds h.good h.band).1.trans (Panel.r_bounds h.good h.band).2.1
  have hs : b.sl.val ≤ weightC b.m v n ∧ weightC b.m v n ≤ b.sh.val :=
    (Panel.s_bounds b.m h.good h.band).2
  have ht : 0 ≤ weightD b.m v n ∧ weightD b.m v n ≤ b.th.val :=
    Panel.d_bounds b.m h.good h.band
  have he := h.sign
  unfold lin
  split_ifs at he ⊢
  · apply mul_le_mul_of_nonpos_right _ he
    linarith only [hs.2,mul_le_mul_of_nonneg_right qlo hr,
      mul_nonneg (show 0 ≤ 1-q by linarith [qhi]) ht.1]
  · apply mul_le_mul_of_nonneg_right _ he
    have hd := mul_le_mul (show 1-q ≤ 0.2929 by linarith [qlo]) ht.2 ht.1 (by norm_num)
    linarith only [hs.1,mul_le_mul_of_nonneg_right qhi hr,hd]

theorem line_le (h : b.Ready g v n) :
    b.line g v n (weightB v n) ≤ score g b.m v n := by
  have hr := (Panel.r_bounds h.good h.band).1.trans (Panel.r_bounds h.good h.band).2.1
  have hs : b.sl.val ≤ weightC b.m v n ∧ weightC b.m v n ≤ b.sh.val :=
    (Panel.s_bounds b.m h.good h.band).2
  have ht := (Panel.d_bounds b.m h.good h.band).1
  have h₁ := mul_le_mul_of_nonneg_left h.B hr
  have h₂ := mul_le_mul_of_nonneg_left h.C (h.sl_ge.trans hs.1)
  have h₃ := mul_le_mul_of_nonneg_left h.D ht
  have h₄ := mul_le_mul_of_nonneg_right hs.1 h.C_ge
  have h₅ := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg g.d)
  unfold score line
  rw [earned h.reg.valid]
  linear_combination (lin_bound h) + h₁ + h₂ + h₃ + h₄ + h₅

theorem interpolate (h : b.Ready g v n)
    (hl : 0 ≤ b.line g v n (dec 12 b.p.rlo)) (hu : 0 ≤ b.line g v n (dec 12 b.p.rhi)) :
    0 ≤ score g b.m v n := by
  refine le_trans ?_ (line_le h)
  have ⟨l,r⟩ := (Panel.r_bounds h.good h.band).2
  rcases eq_or_lt_of_le l with eq|lt
  · rwa [← eq]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (lt.trans_le r))
  have h₁ := mul_nonneg (sub_nonneg.mpr r) hl
  have h₂ := mul_nonneg (sub_nonneg.mpr l) hu
  unfold line lin at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢ <;> linear_combination h₁+h₂

end Model

end MatrixBound

end Sphere.Proofs.M730Work
