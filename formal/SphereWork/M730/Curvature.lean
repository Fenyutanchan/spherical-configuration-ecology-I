import SphereWork.M730.Limits

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


/-!
Bounds from the pair centres. In the B row we can also use the single-edge
estimate before averaging. The convex combination avoids losing the
variance term at large exponents.
-/

def kappa (a k : ℕ) (b : ℝ) := ((a:ℝ)-1)/(2*b) * mill k ^ (a-2)
def singleK (a k : ℕ) (b : ℝ) := curve (mill k) a / (a*b)
def mix (w x y : ℝ) := (1-w)*x + w*y

theorem kappa_nonneg {a : ℕ} (ha : 2 ≤ a) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    0 ≤ kappa a k b := by
  have h₁ : 0 ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ a by omega)
  unfold kappa mill
  positivity

namespace Chart

variable {g : Chart} {v : ℝ} {z : Levels} {a n k : ℕ} {b c : ℝ}

private theorem improve_pair (hb : 0 < b) (ha : 2 ≤ a)
    (hc : mill k*b ≤ c) (t : ℝ) :
    gain a b c + kappa a k b * t^2 ≤ avg (gain a b) c t := by
  have hk : 0 ≤ mill k := by unfold mill; positivity
  have hc' := (mul_nonneg hk hb.le).trans hc
  have ht := (le_div_iff₀ hb).mpr hc
  have h₁ : 0 ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ a by omega)
  refine le_trans ?_ (gain_pair hb hc' t ha)
  unfold kappa
  gcongr

private theorem merge_pair {s t : ℝ} (hb : 0 < b) (ha : 2 ≤ a)
    (hc : mill k*b ≤ (s+t)/2) :
    gain a b ((s+t)/2) + kappa a k b * ((s-t)/2)^2 ≤
      (gain a b s + gain a b t)/2 := by
  have h := improve_pair hb ha hc ((s-t)/2)
  unfold avg at h
  rwa [show (s+t)/2+(s-t)/2 = s by ring,show (s+t)/2-(s-t)/2 = t by ring] at h

private theorem end_pair (hb : 0 < b) (ha : 2 ≤ a) (hc : mill k*b ≤ c) :
    c - b ≤ gain a b c := by
  refine gain_tangent hb (le_trans ?_ hc) (by omega)
  unfold mill
  positivity

private theorem avg_mono (hb : 0 < b) (ha : 2 ≤ a) (han : a ≤ n)
    {s t : ℝ} (hp : 0 ≤ s+t) (hm : 0 ≤ s-t) :
    avg (gain a b) s t ≤ avg (gain n b) s t := by
  unfold avg
  exact div_le_div_of_nonneg_right (add_le_add (gain_mono hb hp (by omega) han)
    (gain_mono hb hm (by omega) han)) (by norm_num)

def Aweight (g : Chart) (h z j y : ℝ) :=
  h * ((g.s*g.h)^2/2) + z * (4*g.Z^2) + j * (2*g.j^2) + y * g.Y^2

theorem curveA (hg : g.Valid) (hv : Band v) (hp : g.Pos)
    (hz : g.ACRatios v z) (ha : 2 ≤ a) (han : a ≤ n) :
    g.Aweight (kappa a z.a₁ (baseA v)) (kappa a z.a₂ (baseA v))
      (kappa a z.a₂₃ (baseA v)) (kappa a z.a (baseA v)) ≤ g.evalA v n := by
  have h₁ := improve_pair hv.a ha hz.a₁ g.wA1
  have h₂ := improve_pair hv.a ha hz.a₂ g.wA2
  have h₃ := merge_pair hv.a ha hz.a₂₃
  have h₄ := merge_pair hv.a ha (s := g.A1) (t := (g.A2+g.A3)/2) hz.a
  rw [splitA' g] at h₃
  rw [splitA hg] at h₄
  have he := end_pair hv.a ha hz.a
  have h₅ := avg_mono hv.a ha han hp.a1p hp.a1n
  have h₆ := avg_mono hv.a ha han hp.a2p hp.a2n
  have h₇ := gain_mono hv.a hp.a3 (by omega) han
  unfold Aweight evalA blockA avg excess
  unfold avg at h₁ h₂ h₅ h₆
  unfold aMean at he
  simp only [wA1,wA2] at h₁ h₂ h₅ h₆ ⊢
  linear_combination h₁/2 + h₂/4 + h₃/2 + h₄ + he + h₅/2 + h₆/4 + h₇/4

theorem curveC (hv : Band v) (hp : g.Pos) (hz : g.ACRatios v z)
    (ha : 2 ≤ a) (han : a ≤ n) :
    g.cMean - baseC v + kappa a z.c₁ (baseC v)*(2*g.dc^2) +
      kappa a z.c (baseC v)*g.dy^2 ≤ g.blockC (gain n (baseC v)) := by
  have h₁ := merge_pair hv.c ha hz.c₁
  have h₂ := merge_pair hv.c ha (s := (g.C1+g.C2)/2) (t := g.C3) hz.c
  rw [splitC g] at h₁
  rw [splitC' g] at h₂
  have he := end_pair hv.c ha hz.c
  have h₃ := gain_mono hv.c hp.c1 (by omega) han
  have h₄ := gain_mono hv.c hp.c2 (by omega) han
  have h₅ := gain_mono hv.c hp.c3 (by omega) han
  unfold blockC cMean
  unfold cMean at he
  linear_combination h₁/2 + h₂ + he + h₃/4 + h₄/4 + h₅/2

private theorem curveB_pair (hv : Band v) (hp : g.Pos) (hz : g.BRatios v z)
    (ha : 2 ≤ a) (han : a ≤ n) :
    g.bMean - baseB v + kappa a z.b₁ (baseB v)*g.VB +
      kappa a z.b (baseB v)*g.db^2 ≤ g.blockB (gain n (baseB v)) := by
  have h₁ := improve_pair hv.b ha hz.b₁ g.wB1
  have h₂ := improve_pair hv.b ha hz.b₂ g.wB2
  have h₃ := merge_pair hv.b ha (s := g.B1) (t := g.B2) hz.b
  rw [splitB g] at h₃
  have he := end_pair hv.b ha hz.b
  have h₄ := avg_mono hv.b ha han hp.b1p hp.b1n
  have h₅ := avg_mono hv.b ha han hp.b2p hp.b2n
  unfold blockB bMean VB
  unfold bMean at he
  linear_combination h₁/2 + h₂/2 + h₃ + he + h₄/2 + h₅/2

private theorem single_aux {x : ℝ} (hb : 0 < b) (ha : 2 ≤ a) (han : a ≤ n)
    (hk : mill k*b ≤ x) :
    x-b+singleK a k b*(x-b)^2 ≤ gain n b x := by
  have ht : 0 ≤ mill k := by unfold mill; positivity
  have hx := (mul_nonneg ht hb.le).trans hk
  exact (gain_curve hb ht hk (by omega : 1 ≤ a)).trans (gain_mono hb hx (by omega) han)

theorem single_nonneg {k : ℕ} (a : ℕ) (hb : 0 < b) : 0 ≤ singleK a k b :=
  div_nonneg (curve_nonneg (by unfold mill; positivity) _) (by positivity)

private theorem curveB_single (hv : Band v) (hz : g.BRatios v z)
    (ha : 2 ≤ a) (han : a ≤ n) :
    g.bMean - baseB v + singleK a z.b₀ (baseB v)*g.VB +
      singleK a z.b₀ (baseB v)*g.db^2 ≤ g.blockB (gain n (baseB v)) := by
  have h₁ := single_aux hv.b ha han hz.e₁
  have h₂ := single_aux hv.b ha han hz.e₂
  have h₃ := single_aux hv.b ha han hz.e₃
  have h₄ := single_aux hv.b ha han hz.e₄
  have h₅ := mul_nonneg (single_nonneg (k := z.b₀) a hv.b) (sq_nonneg (g.bMean-baseB v))
  rw [← splitB]
  unfold blockB avg VB bMean
  unfold bMean at h₅
  linear_combination h₁/4 + h₂/4 + h₃/4 + h₄/4 + h₅

theorem curveB (hv : Band v) (hp : g.Pos) (hz : g.BRatios v z)
    (ha : 2 ≤ a) (han : a ≤ n) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    g.bMean - baseB v +
      mix w (kappa a z.b₁ (baseB v)) (singleK a z.b₀ (baseB v))*g.VB +
      mix w (kappa a z.b (baseB v)) (singleK a z.b₀ (baseB v))*g.db^2 ≤
      g.blockB (gain n (baseB v)) := by
  have h₁ := mul_le_mul_of_nonneg_left (curveB_pair hv hp hz ha han) (sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_left (curveB_single hv hz ha han) hw.1
  unfold mix
  linear_combination h₁+h₂

theorem curveD (hv : Band v) (hp : g.Pos) (hn : 1 ≤ n) :
    g.dMean - baseD v ≤ g.blockD (gain n (baseD v)) := by
  unfold dMean blockD avg
  linear_combination (gain_tangent hv.d hp.d1p hn)/4 + (gain_tangent hv.d hp.d1n hn)/4 +
    (gain_tangent hv.d hp.d2p hn)/4 + (gain_tangent hv.d hp.d2n hn)/4

end Chart

end Sphere.Proofs.M730Work
