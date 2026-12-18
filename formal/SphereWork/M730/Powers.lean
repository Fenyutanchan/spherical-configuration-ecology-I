import SphereWork.M730.Score

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


variable {g : Chart} {v : ℝ} {n : ℕ}

def multiplier (b : ℝ) (n : ℕ) := (n:ℝ)*b^(n-1)
def moment (n : ℕ) (x : ℝ) := x^n

theorem mult_pos (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) : 0 < multiplier b n := by
  unfold multiplier
  have : 0 < n := hn
  positivity

theorem mult_eq (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    multiplier b n * gain n b x = moment n x - moment n b := by
  unfold gain moment
  exact mul_div_cancel₀ _ (mult_pos hn hb).ne'

theorem change_base (n : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    multiplier a n * (b/a)^(n-1) = multiplier b n := by
  unfold multiplier
  rw [div_pow]
  field_simp

namespace Model

theorem a_exact (hn : 1 ≤ n) (hv : Band v) :
    multiplier (baseA v) n * g.blockA (gain n (baseA v)) =
      g.blockA (moment n) - moment n (baseA v) := by
  unfold Chart.blockA Chart.avg
  linear_combination
    (mult_eq hn hv.a (g.A1+g.wA1))/4 + (mult_eq hn hv.a (g.A1-g.wA1))/4 +
    (mult_eq hn hv.a (g.A2+g.wA2))/8 + (mult_eq hn hv.a (g.A2-g.wA2))/8 +
    (mult_eq hn hv.a g.A3)/4

theorem b_exact (hn : 1 ≤ n) (hv : Band v) :
    multiplier (baseB v) n * g.blockB (gain n (baseB v)) =
      g.blockB (moment n) - moment n (baseB v) := by
  unfold Chart.blockB Chart.avg
  linear_combination
    (mult_eq hn hv.b (g.B1+g.wB1))/4 + (mult_eq hn hv.b (g.B1-g.wB1))/4 +
    (mult_eq hn hv.b (g.B2+g.wB2))/4 + (mult_eq hn hv.b (g.B2-g.wB2))/4

theorem c_exact (hn : 1 ≤ n) (hv : Band v) :
    multiplier (baseC v) n * g.blockC (gain n (baseC v)) =
      g.blockC (moment n) - moment n (baseC v) := by
  unfold Chart.blockC
  linear_combination
    (mult_eq hn hv.c g.C1)/4 + (mult_eq hn hv.c g.C2)/4 + (mult_eq hn hv.c g.C3)/2

theorem d_exact (hn : 1 ≤ n) (hv : Band v) :
    multiplier (baseD v) n * g.blockD (gain n (baseD v)) =
      g.blockD (moment n) - moment n (baseD v) := by
  unfold Chart.blockD Chart.avg
  linear_combination
    (mult_eq hn hv.d (g.D1+g.wD1))/4 + (mult_eq hn hv.d (g.D1-g.wD1))/4 +
    (mult_eq hn hv.d (g.D2+g.wD2))/4 + (mult_eq hn hv.d (g.D2-g.wD2))/4

end Model

theorem anti_shift (hv : Band v) (n : ℕ) :
    shiftSum (antiprism v) n = 8*moment n (baseA v) + 8*moment n (baseB v) +
      4*moment n (baseC v) + 8*moment n (baseD v) :=
  anti_grouped hv (moment n)

theorem grouped_shift (hg : g.Valid) (n : ℕ) :
    shiftSum g.pts n = 8*g.blockA (moment n) + 8*g.blockB (moment n) +
      4*g.blockC (moment n) + 8*g.blockD (moment n) :=
  Chart.grouped hg (moment n)

theorem full_score (hg : g.Valid) (hv : Band v) (hn : 1 ≤ n)
    {m : Mode} (hm : m.short = false) (hs : 0 ≤ score g m v n) :
    shiftSum (antiprism v) n ≤ shiftSum g.pts n := by
  rw [anti_shift hv,grouped_shift hg]
  simp only [score,Mode.degree,weightB,weightC,weightD,hm,Bool.false_eq_true,ite_false] at hs
  have hc := mul_nonneg (mult_pos hn hv.a).le hs
  linear_combination
    8*hc + 8*Model.a_exact (g := g) hn hv + 8*Model.b_exact (g := g) hn hv +
    4*Model.c_exact (g := g) hn hv + 8*Model.d_exact (g := g) hn hv +
    (8*g.blockB (gain n (baseB v))) * change_base n hv.a (baseB v) +
    (4*g.blockC (gain n (baseC v))) * change_base n hv.a (baseC v) +
    (8*g.blockD (gain n (baseD v))) * change_base n hv.a (baseD v)

end MatrixBound

end Sphere.Proofs.M730Work
