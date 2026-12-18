-- Adapted from formal/SphereWork/M523/Jet3.lean at 96426d0 by qq290637843 (repository CC BY-NC 4.0).
-- Changed module/namespace to meet task isolation; Series retains only the coefficient portion.
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Sphere.Work.M524.Reused

noncomputable section

open Filter Topology

structure Jet3 (f : ℝ → ℝ) where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  h0 : f 0 = c0
  h1 : f1 0 = c1
  h2 : f2 0 = c2
  df : ∀ᶠ x in 𝓝 0, HasDerivAt f (f1 x) x
  df1 : ∀ᶠ x in 𝓝 0, HasDerivAt f1 (f2 x) x
  df2 : HasDerivAt f2 c3 0

namespace Jet3

lemma deriv_eventually {f : ℝ → ℝ} (J : Jet3 f) : deriv f =ᶠ[𝓝 0] J.f1 :=
  J.df.mono fun _ hx => hx.deriv

lemma deriv2_eventually {f : ℝ → ℝ} (J : Jet3 f) : deriv (deriv f) =ᶠ[𝓝 0] J.f2 := by
  have h1 : deriv (deriv f) =ᶠ[𝓝 0] deriv J.f1 :=
    J.deriv_eventually.eventually_nhds.mono fun _ hx => Filter.EventuallyEq.deriv_eq hx
  have h2 : deriv J.f1 =ᶠ[𝓝 0] J.f2 := J.df1.mono fun _ hx => hx.deriv
  exact h1.trans h2

lemma eq_iteratedDeriv_two {f : ℝ → ℝ} (J : Jet3 f) : iteratedDeriv 2 f 0 = J.c2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact J.deriv2_eventually.self_of_nhds.trans J.h2

lemma eq_iteratedDeriv_three {f : ℝ → ℝ} (J : Jet3 f) : iteratedDeriv 3 f 0 = J.c3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [J.deriv2_eventually.deriv_eq]
  exact J.df2.deriv

def const (c : ℝ) : Jet3 (fun _ => c) where
  c0 := c; c1 := 0; c2 := 0; c3 := 0
  f1 := fun _ => 0; f2 := fun _ => 0
  h0 := rfl; h1 := rfl; h2 := rfl
  df := Eventually.of_forall fun x => hasDerivAt_const x c
  df1 := Eventually.of_forall fun x => hasDerivAt_const x 0
  df2 := hasDerivAt_const 0 0

def add {f g : ℝ → ℝ} (Jf : Jet3 f) (Jg : Jet3 g) : Jet3 (fun x => f x + g x) where
  c0 := Jf.c0 + Jg.c0
  c1 := Jf.c1 + Jg.c1
  c2 := Jf.c2 + Jg.c2
  c3 := Jf.c3 + Jg.c3
  f1 := fun x => Jf.f1 x + Jg.f1 x
  f2 := fun x => Jf.f2 x + Jg.f2 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h1, Jg.h1]
  h2 := by simp [Jf.h2, Jg.h2]
  df := (Jf.df.and Jg.df).mono fun _ hx => hx.1.add hx.2
  df1 := (Jf.df1.and Jg.df1).mono fun _ hx => hx.1.add hx.2
  df2 := Jf.df2.add Jg.df2

def sub {f g : ℝ → ℝ} (Jf : Jet3 f) (Jg : Jet3 g) : Jet3 (fun x => f x - g x) where
  c0 := Jf.c0 - Jg.c0
  c1 := Jf.c1 - Jg.c1
  c2 := Jf.c2 - Jg.c2
  c3 := Jf.c3 - Jg.c3
  f1 := fun x => Jf.f1 x - Jg.f1 x
  f2 := fun x => Jf.f2 x - Jg.f2 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h1, Jg.h1]
  h2 := by simp [Jf.h2, Jg.h2]
  df := (Jf.df.and Jg.df).mono fun _ hx => hx.1.sub hx.2
  df1 := (Jf.df1.and Jg.df1).mono fun _ hx => hx.1.sub hx.2
  df2 := Jf.df2.sub Jg.df2

def neg {f : ℝ → ℝ} (Jf : Jet3 f) : Jet3 (fun x => -f x) where
  c0 := -Jf.c0; c1 := -Jf.c1; c2 := -Jf.c2; c3 := -Jf.c3
  f1 := fun x => -Jf.f1 x; f2 := fun x => -Jf.f2 x
  h0 := by simp [Jf.h0]
  h1 := by simp [Jf.h1]
  h2 := by simp [Jf.h2]
  df := Jf.df.mono fun _ hx => hx.neg
  df1 := Jf.df1.mono fun _ hx => hx.neg
  df2 := Jf.df2.neg

def smul (k : ℝ) {f : ℝ → ℝ} (Jf : Jet3 f) : Jet3 (fun x => k * f x) where
  c0 := k * Jf.c0; c1 := k * Jf.c1; c2 := k * Jf.c2; c3 := k * Jf.c3
  f1 := fun x => k * Jf.f1 x; f2 := fun x => k * Jf.f2 x
  h0 := by simp [Jf.h0]
  h1 := by simp [Jf.h1]
  h2 := by simp [Jf.h2]
  df := Jf.df.mono fun _ hx => hx.const_mul k
  df1 := Jf.df1.mono fun _ hx => hx.const_mul k
  df2 := Jf.df2.const_mul k

def mul {f g : ℝ → ℝ} (Jf : Jet3 f) (Jg : Jet3 g) : Jet3 (fun x => f x * g x) where
  c0 := Jf.c0 * Jg.c0
  c1 := Jf.c1 * Jg.c0 + Jf.c0 * Jg.c1
  c2 := Jf.c2 * Jg.c0 + 2 * (Jf.c1 * Jg.c1) + Jf.c0 * Jg.c2
  c3 := Jf.c3 * Jg.c0 + 3 * (Jf.c2 * Jg.c1) + 3 * (Jf.c1 * Jg.c2) + Jf.c0 * Jg.c3
  f1 := fun x => Jf.f1 x * g x + f x * Jg.f1 x
  f2 := fun x => Jf.f2 x * g x + 2 * (Jf.f1 x * Jg.f1 x) + f x * Jg.f2 x
  h0 := by simp [Jf.h0, Jg.h0]
  h1 := by simp [Jf.h0, Jg.h0, Jf.h1, Jg.h1]
  h2 := by simp [Jf.h0, Jg.h0, Jf.h1, Jg.h1, Jf.h2, Jg.h2]
  df := (Jf.df.and Jg.df).mono fun _ hx => hx.1.mul hx.2
  df1 := (Jf.df.and Jg.df |>.and (Jf.df1.and Jg.df1)).mono fun _ h => by
    have hmul1 := h.2.1.mul h.1.2
    have hmul2 := h.1.1.mul h.2.2
    exact (hmul1.add hmul2).congr_deriv (by ring)
  df2 := by
    have hf := Jf.df.self_of_nhds
    have hg := Jg.df.self_of_nhds
    have hf1 := Jf.df1.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have h1 := Jf.df2.mul hg
    have h2 := ((hf1.mul hg1).const_mul 2)
    have h3 := hf.mul Jg.df2
    exact ((h1.add h2).add h3).congr_deriv (by
      rw [Jf.h0, Jg.h0, Jf.h1, Jg.h1, Jf.h2, Jg.h2]; ring)

def inv {g : ℝ → ℝ} (Jg : Jet3 g) (hg0 : Jg.c0 ≠ 0) : Jet3 (fun x => (g x)⁻¹) where
  c0 := Jg.c0⁻¹
  c1 := -Jg.c1 / Jg.c0 ^ 2
  c2 := (2 * Jg.c1 ^ 2 - Jg.c0 * Jg.c2) / Jg.c0 ^ 3
  c3 := (-Jg.c0 ^ 2 * Jg.c3 + 6 * Jg.c0 * Jg.c1 * Jg.c2 - 6 * Jg.c1 ^ 3) / Jg.c0 ^ 4
  f1 := fun x => -Jg.f1 x / g x ^ 2
  f2 := fun x => (2 * Jg.f1 x ^ 2 - g x * Jg.f2 x) / g x ^ 3
  h0 := by simp [Jg.h0]
  h1 := by simp [Jg.h0, Jg.h1]
  h2 := by simp [Jg.h0, Jg.h1, Jg.h2]
  df := by
    have hne : ∀ᶠ x in 𝓝 0, g x ≠ 0 :=
      Jg.df.self_of_nhds.continuousAt.eventually_ne (by rw [Jg.h0]; exact hg0)
    exact (Jg.df.and hne).mono fun x hx => (hx.1.inv hx.2).congr_deriv (by ring)
  df1 := by
    have hne : ∀ᶠ x in 𝓝 0, g x ≠ 0 :=
      Jg.df.self_of_nhds.continuousAt.eventually_ne (by rw [Jg.h0]; exact hg0)
    exact (Jg.df.and Jg.df1 |>.and hne).mono fun x h => by
      have hg_x := h.1.1
      have hg1_x := h.1.2
      have hgx : g x ≠ 0 := h.2
      have hsq : HasDerivAt (fun y => g y ^ 2) (2 * g x * Jg.f1 x) x :=
        (hg_x.fun_pow 2).congr_deriv (by ring)
      have hd := (hg1_x.fun_neg).fun_div hsq (pow_ne_zero 2 hgx)
      exact hd.congr_deriv (by field_simp [hgx]; ring)
  df2 := by
    have hgx : g 0 ≠ 0 := by rw [Jg.h0]; exact hg0
    have hg := Jg.df.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have hnum := ((hg1.fun_pow 2).const_mul 2).fun_sub (hg.fun_mul Jg.df2)
    have hden := hg.fun_pow 3
    have hd := hnum.fun_div hden (pow_ne_zero 3 hgx)
    exact hd.congr_deriv (by
      rw [Jg.h0, Jg.h1, Jg.h2]; field_simp [hg0]; ring)

def sqrt {g : ℝ → ℝ} (Jg : Jet3 g) (hg0 : 0 < Jg.c0) : Jet3 (fun x => Real.sqrt (g x)) where
  c0 := Real.sqrt Jg.c0
  c1 := Jg.c1 / (2 * Real.sqrt Jg.c0)
  c2 := (2 * Jg.c0 * Jg.c2 - Jg.c1 ^ 2) / (4 * Jg.c0 * Real.sqrt Jg.c0)
  c3 := (4 * Jg.c0 ^ 2 * Jg.c3 - 6 * Jg.c0 * Jg.c1 * Jg.c2 + 3 * Jg.c1 ^ 3) /
          (8 * Jg.c0 ^ 2 * Real.sqrt Jg.c0)
  f1 := fun x => Jg.f1 x / (2 * Real.sqrt (g x))
  f2 := fun x => (2 * g x * Jg.f2 x - Jg.f1 x ^ 2) / (4 * g x * Real.sqrt (g x))
  h0 := by simp [Jg.h0]
  h1 := by simp [Jg.h0, Jg.h1]
  h2 := by simp [Jg.h0, Jg.h1, Jg.h2]
  df := by
    have hpos : ∀ᶠ x in 𝓝 0, 0 < g x :=
      Jg.df.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [Jg.h0]; exact hg0))
    exact (Jg.df.and hpos).mono fun x hx => hx.1.sqrt hx.2.ne'
  df1 := by
    have hpos : ∀ᶠ x in 𝓝 0, 0 < g x :=
      Jg.df.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [Jg.h0]; exact hg0))
    exact (Jg.df.and Jg.df1 |>.and hpos).mono fun x h => by
      have hgx_pos := h.2
      have hs_pos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgx_pos
      have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgx_pos.le
      have hden : HasDerivAt (fun y => 2 * Real.sqrt (g y)) (2 * (Jg.f1 x / (2 * Real.sqrt (g x)))) x :=
        (h.1.1.sqrt hgx_pos.ne').const_mul 2
      have hd := h.1.2.div hden (by positivity)
      refine hd.congr_deriv ?_
      field_simp [hgx_pos.ne', hs_pos.ne']
      rw [hsq]; ring
  df2 := by
    have hg0_val : g 0 = Jg.c0 := Jg.h0
    have hgx_pos : 0 < g 0 := hg0_val ▸ hg0
    have hs_pos : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hgx_pos
    have hsq : Real.sqrt (g 0) ^ 2 = g 0 := Real.sq_sqrt hgx_pos.le
    have hg := Jg.df.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have hnum := ((hg.const_mul 2).fun_mul Jg.df2).fun_sub (hg1.fun_pow 2)
    have hden := (hg.const_mul 4).fun_mul (hg.sqrt hgx_pos.ne')
    have hne : 4 * g 0 * Real.sqrt (g 0) ≠ 0 := by positivity
    have hd := hnum.fun_div hden hne
    refine hd.congr_deriv ?_
    rw [Jg.h0, Jg.h1, Jg.h2]
    have hs_pos' : 0 < Real.sqrt Jg.c0 := Real.sqrt_pos.mpr hg0
    have hsq' : Real.sqrt Jg.c0 ^ 2 = Jg.c0 := Real.sq_sqrt hg0.le
    field_simp [hg0.ne', hs_pos'.ne']
    rw [hsq']; ring

def cosLin (θ ω : ℝ) : Jet3 (fun x => Real.cos (θ + ω * x)) where
  c0 := Real.cos θ
  c1 := -ω * Real.sin θ
  c2 := -(ω ^ 2) * Real.cos θ
  c3 := ω ^ 3 * Real.sin θ
  f1 := fun x => -ω * Real.sin (θ + ω * x)
  f2 := fun x => -(ω ^ 2) * Real.cos (θ + ω * x)
  h0 := by simp
  h1 := by simp
  h2 := by simp
  df := Eventually.of_forall fun x => by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω x :=
      ((hasDerivAt_const x θ).add ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
    exact (hlin.cos).congr_deriv (by ring)
  df1 := Eventually.of_forall fun x => by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω x :=
      ((hasDerivAt_const x θ).add ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
    exact ((hlin.sin).const_mul (-ω)).congr_deriv (by ring)
  df2 := by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω 0 :=
      ((hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).const_mul ω)).congr_deriv (by ring)
    exact ((hlin.cos).const_mul (-(ω ^ 2))).congr_deriv (by simp; ring)

def sinLin (θ ω : ℝ) : Jet3 (fun x => Real.sin (θ + ω * x)) where
  c0 := Real.sin θ
  c1 := ω * Real.cos θ
  c2 := -(ω ^ 2) * Real.sin θ
  c3 := -(ω ^ 3) * Real.cos θ
  f1 := fun x => ω * Real.cos (θ + ω * x)
  f2 := fun x => -(ω ^ 2) * Real.sin (θ + ω * x)
  h0 := by simp
  h1 := by simp
  h2 := by simp
  df := Eventually.of_forall fun x => by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω x :=
      ((hasDerivAt_const x θ).add ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
    exact (hlin.sin).congr_deriv (by ring)
  df1 := Eventually.of_forall fun x => by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω x :=
      ((hasDerivAt_const x θ).add ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)
    exact ((hlin.cos).const_mul ω).congr_deriv (by ring)
  df2 := by
    have hlin : HasDerivAt (fun y => θ + ω * y) ω 0 :=
      ((hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).const_mul ω)).congr_deriv (by ring)
    exact ((hlin.sin).const_mul (-(ω ^ 2))).congr_deriv (by simp; ring)

def expScaled (s : ℝ) (hs : s ≠ 0) {g : ℝ → ℝ} (Jg : Jet3 g) :
    Jet3 (fun x => (Real.exp (s * g x) - 1) / s) where
  c0 := (Real.exp (s * Jg.c0) - 1) / s
  c1 := Jg.c1 * Real.exp (s * Jg.c0)
  c2 := (Jg.c2 + s * Jg.c1 ^ 2) * Real.exp (s * Jg.c0)
  c3 := (Jg.c3 + 3 * s * Jg.c1 * Jg.c2 + s ^ 2 * Jg.c1 ^ 3) * Real.exp (s * Jg.c0)
  f1 := fun x => Jg.f1 x * Real.exp (s * g x)
  f2 := fun x => (Jg.f2 x + s * Jg.f1 x ^ 2) * Real.exp (s * g x)
  h0 := by simp [Jg.h0]
  h1 := by simp [Jg.h0, Jg.h1]
  h2 := by simp [Jg.h0, Jg.h1, Jg.h2]
  df := Jg.df.mono fun x hx => by
    have hexp := (hx.const_mul s).exp
    have hnum := hexp.sub_const 1
    exact (hnum.div_const s).congr_deriv (by field_simp [hs])
  df1 := (Jg.df.and Jg.df1).mono fun x hx => by
    have hexp := (hx.1.const_mul s).exp
    exact (hx.2.mul hexp).congr_deriv (by ring)
  df2 := by
    have hg := Jg.df.self_of_nhds
    have hg1 := Jg.df1.self_of_nhds
    have hexp := (hg.const_mul s).exp
    have hcoef := Jg.df2.fun_add ((hg1.fun_pow 2).const_mul s)
    exact (hcoef.fun_mul hexp).congr_deriv (by
      rw [Jg.h0, Jg.h1, Jg.h2]; ring)

def congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) (J : Jet3 f) : Jet3 g where
  c0 := J.c0
  c1 := J.c1
  c2 := J.c2
  c3 := J.c3
  f1 := J.f1
  f2 := J.f2
  h0 := (h 0).symm.trans J.h0
  h1 := J.h1
  h2 := J.h2
  df := J.df.mono fun _ hx => hx.congr_of_eventuallyEq (Eventually.of_forall fun y => (h y).symm)
  df1 := J.df1
  df2 := J.df2

end Jet3

end

end Sphere.Work.M524.Reused
