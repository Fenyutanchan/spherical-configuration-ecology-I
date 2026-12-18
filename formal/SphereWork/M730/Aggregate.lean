import SphereWork.M730.Means
import SphereWork.M730.Inverse

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Chart
variable (g : Chart)

/-- Nonnegativity is needed on each shifted edge, including the shortest row. -/
structure Pos : Prop where
  c1 : 0 ≤ g.C1
  a1p : 0 ≤ g.A1 + g.wA1
  b1p : 0 ≤ g.B1 + g.wB1
  d1n : 0 ≤ g.D1 - g.wD1
  a1n : 0 ≤ g.A1 - g.wA1
  d1p : 0 ≤ g.D1 + g.wD1
  b1n : 0 ≤ g.B1 - g.wB1
  c2 : 0 ≤ g.C2
  b2p : 0 ≤ g.B2 + g.wB2
  d2p : 0 ≤ g.D2 + g.wD2
  b2n : 0 ≤ g.B2 - g.wB2
  d2n : 0 ≤ g.D2 - g.wD2
  a2n : 0 ≤ g.A2 - g.wA2
  a3 : 0 ≤ g.A3
  c3 : 0 ≤ g.C3
  a2p : 0 ≤ g.A2 + g.wA2

variable {g : Chart}

theorem edge_pos (hg : g.Valid) (hc : Configuration g.pts) : g.Pos := by
  have h (i j : Fin 8) : 0 ≤ 1+⟪g.pts i,g.pts j⟫ := by
    have hh := abs_real_inner_le_norm (g.pts i) (g.pts j)
    rw [hc.2, hc.2, mul_one] at hh
    linarith [(abs_le.mp hh).1]
  constructor
  · rw [← edge01 hg]
    exact h _ _
  · rw [← edge02 (g := g)]
    exact h _ _
  · rw [← edge04 (g := g)]
    exact h _ _
  · rw [← edge06 (g := g)]
    exact h _ _
  · rw [← edge12 (g := g)]
    exact h _ _
  · rw [← edge14 (g := g)]
    exact h _ _
  · rw [← edge16 (g := g)]
    exact h _ _
  · rw [← edge23 hg]
    exact h _ _
  · rw [← edge24 (g := g)]
    exact h _ _
  · rw [← edge25 (g := g)]
    exact h _ _
  · rw [← edge26 (g := g)]
    exact h _ _
  · rw [← edge27 (g := g)]
    exact h _ _
  · rw [← edge45 hg]
    exact h _ _
  · rw [← edge46 hg]
    exact h _ _
  · rw [← edge47 hg]
    exact h _ _
  · rw [← edge67 hg]
    exact h _ _

def evalA (g : Chart) (v : ℝ) (n : ℕ) :=
  g.blockA (excess n (baseA v))

private theorem join_bound {a b s t c k : ℝ}
    (ha : a ≤ k*s^2 + c*s) (hb : b ≤ k*t^2 + c*t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 0 ≤ k) :
    (a+b)/2 ≤ 2*k*((s+t)/2)^2 + c*((s+t)/2) := by
  have hp : 0 ≤ k*s*t := by positivity
  linear_combination ha/2 + hb/2 + hp

private theorem join_single {a s c : ℝ} (ha : a ≤ s^2+c*s) :
    a ≤ 2*s^2+c*s := by linarith [sq_nonneg s]

theorem evalA_nonneg {v : ℝ} (hv : Band v) (hp : g.Pos)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ g.evalA v n := by
  have ht {x : ℝ} (hx : 0 ≤ x) := excess_nonneg hv.a hx hn
  unfold evalA blockA avg
  have := ht hp.a1p
  have := ht hp.a1n
  have := ht hp.a2p
  have := ht hp.a2n
  have := ht hp.a3
  positivity

private theorem quad4 {a b e f s t u v c : ℝ}
    (ha : a ≤ s^2+c*s) (hb : b ≤ t^2+c*t)
    (he : e ≤ u^2+c*u) (hf : f ≤ v^2+c*v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((a+b)/2 + (e+f)/2)/2 ≤ 4*(((s+t)/2+(u+v)/2)/2)^2 +
      c*(((s+t)/2+(u+v)/2)/2) := by
  have ab := join_bound (k := 1) (by simpa using ha : a ≤ 1*s^2+c*s)
    (by simpa using hb : b ≤ 1*t^2+c*t) hs ht (by norm_num)
  have ef := join_bound (k := 1) (by simpa using he : e ≤ 1*u^2+c*u)
    (by simpa using hf : f ≤ 1*v^2+c*v) hu hv (by norm_num)
  convert join_bound ab ef (by positivity) (by positivity) (by norm_num) using 1
  norm_num

theorem excess_center {b c t : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    {n : ℕ} (hn : 2 ≤ n) : excess n b c ≤ avg (excess n b) c t := by
  have h := gain_pair hb hc t hn
  have hn' : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ n by omega)
  have hk := (le_add_of_nonneg_right (a := gain n b c)
    (by positivity : 0 ≤ ((n:ℝ)-1)/(2*b)*(c/b)^(n-2)*t^2)).trans h
  unfold pairGain at hk
  unfold avg excess
  linarith

theorem inverseA {v : ℝ} (hv : Band v) (hg : g.Valid) (hp : g.Pos)
    {n : ℕ} (hn : 2 ≤ n) :
    g.VA - 2*g.Z^2 ≤ 6*g.evalA v n ^ 2 + 5*baseA v/(2*((n:ℝ)-1))*g.evalA v n := by
  let F := excess n (baseA v)
  have w {x : ℝ} (hx : 0 ≤ x) := square_le_excess hv.a hx hn
  have h {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x :=
    excess_nonneg hv.a hx (by omega)
  have hc : 0 ≤ g.A2 := by linarith [hp.a2p, hp.a2n]
  have ha := w hp.a1p
  have hb := w hp.a1n
  have he := w hp.a3
  have hp₁ := h hp.a1p
  have hp₂ := h hp.a1n
  have hu := h hp.a2p
  have ht := h hp.a2n
  have hf := h hp.a3
  have h₁ := join_bound (k := 1)
    (a := (g.A2+g.wA2-baseA v)^2) (b := (g.A2-g.wA2-baseA v)^2)
    (c := 5*baseA v/(2*((n:ℝ)-1)))
    (by simpa only [one_mul] using w hp.a2p) (by simpa only [one_mul] using w hp.a2n)
    hu ht (by norm_num)
  have hm : 0 ≤ avg F g.A2 g.wA2 := by unfold avg; positivity
  rw [mul_one (2:ℝ)] at h₁
  have h₂ := join_bound h₁ (join_single he) hm hf (by norm_num)
  have h₃ := join_bound (k := (2:ℝ))
    (a := (g.A1+g.wA1-baseA v)^2) (b := (g.A1-g.wA1-baseA v)^2)
    (c := 5*baseA v/(2*((n:ℝ)-1)))
    (by linarith [sq_nonneg (F (g.A1+g.wA1))])
    (by linarith [sq_nonneg (F (g.A1-g.wA1))]) hp₁ hp₂ (by norm_num)
  have h₄ := join_bound h₃ h₂ (by positivity) (by exact div_nonneg (add_nonneg hm hf) (by norm_num)) (by norm_num)
  have h₅ : F g.A2 ≤ avg F g.A2 g.wA2 := excess_center hv.a hc hn
  have h₆ : (g.A2 - baseA v)^2 ≤ (avg F g.A2 g.wA2)^2 +
      5*baseA v/(2*((n:ℝ)-1))*avg F g.A2 g.wA2 := by
    refine (w hc).trans ?_
    have h₀ : 0 ≤ F g.A2 := h hc
    have hb₀ := hv.a
    have hn₀ : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ n by omega)
    change F g.A2 ^ 2 + _ * F g.A2 ≤ _
    gcongr
  have h₇ := quad4 ha hb h₆ he hp₁ hp₂ hm hf
  have hs := squaresA hg (baseA v)
  unfold evalA blockA avg
  unfold blockA avg at hs
  simp only [avg] at h₄ h₇
  simp only [F, wA2] at h₄ h₇ hs ⊢
  linear_combination h₄/2 + h₇/2 - hs + sq_nonneg (g.aMean-baseA v)

end Chart

end Sphere.Proofs.M730Work
