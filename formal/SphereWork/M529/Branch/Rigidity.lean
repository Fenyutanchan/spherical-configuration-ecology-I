import SphereTasks.Part1B
import SphereWork.M529.Numeric.Basic
import SphereTasks.Part5
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

namespace Sphere.Proofs.M529Work
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

namespace M1Rigidity

-- The radial identity and angular simplifications below are adapted from
-- M517Aux in SphereProofs/M517.lean (project contributors, CC BY-NC 4.0).
lemma depth_rels {m : ℝ} (hm : isCodeRoot m) :
    let b := gapDepth m (2 * Real.pi / 3)
    0 < b ∧ b < 1 ∧ (3 * b ^ 2 - 1) / 2 = m ∧
      Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - b ^ 2) / 2 = m * (1 + b) := by
  obtain ⟨hl, hu, hp⟩ := hm
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 / 4 := by linarith
  have hm₂ : m ^ 2 ≤ 1 / 16 := by nlinarith
  let b := gapDepth m (2 * Real.pi / 3)
  have hd : 0 < 1 + 3 * m ^ 2 := by positivity
  have hb : b * (1 + 3 * m ^ 2) = 1 - 5 * m ^ 2 := by
    apply (eq_div_iff hd.ne').mp
    dsimp only [b, gapDepth]
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb_pos : 0 < b := by nlinarith
  have hb_lt : b < 1 := by nlinarith
  have hb₂ : 3 * b ^ 2 = 1 + 2 * m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3 * b ^ 2 * (1 + 3 * m ^ 2) ^ 2 = 3 * (b * (1 + 3 * m ^ 2)) ^ 2 := by ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 -
            2 * (m - 1) * (3 * m + 1) * (3 * m ^ 3 - 9 * m ^ 2 - 3 * m + 1) := by
        rw [hb]; ring
      _ = (1 + 2 * m) * (1 + 3 * m ^ 2) ^ 2 := by rw [hp]; ring
  refine ⟨hb_pos, hb_lt, by linarith, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - m ^ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ 1 - b ^ 2)]
  nlinarith [hb, hb₂]

lemma optSeven_0 : optSeven 0 = xyz 0 0 1 := by
  simp [optSeven, gapPoints]

lemma optSeven_1 : optSeven 1 = polar codeM 0 := by
  simp [optSeven, gapPoints]

lemma optSeven_2 :
    optSeven 2 = polar (-gapDepth codeM (2 * Real.pi / 3)) (Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

lemma optSeven_3 : optSeven 3 = polar codeM (2 * Real.pi / 3) := by
  simp [optSeven, gapPoints]

lemma optSeven_4 :
    optSeven 4 = polar (-gapDepth codeM (2 * Real.pi / 3)) Real.pi := by
  simp [optSeven, gapPoints]
  ring_nf

lemma optSeven_5 : optSeven 5 = polar codeM (4 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

lemma optSeven_6 :
    optSeven 6 = polar (-gapDepth codeM (2 * Real.pi / 3)) (5 * Real.pi / 3) := by
  simp [optSeven, gapPoints]
  ring_nf

structure Frame (X : Points 7) (m b r R : ℝ) : Prop where
  north : X 0 = xyz 0 0 1
  u : X 1 = xyz r 0 m
  v : X 3 = xyz (-r/2) (r*Real.sqrt 3/2) m
  w : X 5 = xyz (-r/2) (-r*Real.sqrt 3/2) m
  a : X 4 = xyz (-R) 0 (-b)
  c : X 6 = xyz (R/2) (-R*Real.sqrt 3/2) (-b)
  e : X 2 = xyz (R/2) (R*Real.sqrt 3/2) (-b)

lemma coordinates :
    let b := gapDepth codeM (2 * Real.pi / 3)
    Frame optSeven codeM b (Real.sqrt (1-codeM^2)) (Real.sqrt (1-b^2)) := by
  have eq3 : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  have eq4 : 4*Real.pi/3 = 2*Real.pi - (Real.pi - Real.pi/3) := by ring
  have eq5 : 5*Real.pi/3 = 2*Real.pi - Real.pi/3 := by ring
  refine ⟨optSeven_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [optSeven_1, optSeven_2, optSeven_3, optSeven_4, optSeven_5, optSeven_6,
      polar, neg_sq, eq3, eq4, eq5, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three, Real.sin_zero, Real.cos_zero]
    congr 1 <;> ring

structure Rings (X : Points 7) (m b x y : ℝ) : Prop where
  upper : X 1 + X 3 + X 5 = (3*m) • X 0
  lower : X 4 + X 6 + X 2 = (-3*b) • X 0
  opp1 : X 4 + x • X 1 = (m*x-b) • X 0
  opp3 : X 6 + x • X 3 = (m*x-b) • X 0
  opp5 : X 2 + x • X 5 = (m*x-b) • X 0
  rev1 : X 1 + y • X 4 = (m-b*y) • X 0
  rev3 : X 3 + y • X 6 = (m-b*y) • X 0
  rev5 : X 5 + y • X 2 = (m-b*y) • X 0

lemma Frame.rings {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : 0 < r) (hR : 0 < R) : Rings X m b (R/r) (r/R) := by
  constructor
  all_goals
    rw [H.north]
    simp only [H.u, H.v, H.w, H.a, H.c, H.e]
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [xyz, PiLp.add_apply, PiLp.smul_apply] <;> field_simp <;> ring

lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

structure Table (X : Points 7) (m b : ℝ) : Prop where
  h01 : ⟪X 0, X 1⟫ = m
  h02 : ⟪X 0, X 2⟫ = -b
  h03 : ⟪X 0, X 3⟫ = m
  h04 : ⟪X 0, X 4⟫ = -b
  h05 : ⟪X 0, X 5⟫ = m
  h06 : ⟪X 0, X 6⟫ = -b
  h12 : ⟪X 1, X 2⟫ = m
  h13 : ⟪X 1, X 3⟫ = (3*m^2-1)/2
  h14 : ⟪X 1, X 4⟫ = -m*b - 2*m*(1+b)
  h15 : ⟪X 1, X 5⟫ = (3*m^2-1)/2
  h16 : ⟪X 1, X 6⟫ = m
  h23 : ⟪X 2, X 3⟫ = m
  h24 : ⟪X 2, X 4⟫ = m
  h25 : ⟪X 2, X 5⟫ = -m*b - 2*m*(1+b)
  h26 : ⟪X 2, X 6⟫ = m
  h34 : ⟪X 3, X 4⟫ = m
  h35 : ⟪X 3, X 5⟫ = (3*m^2-1)/2
  h36 : ⟪X 3, X 6⟫ = -m*b - 2*m*(1+b)
  h45 : ⟪X 4, X 5⟫ = m
  h46 : ⟪X 4, X 6⟫ = m
  h56 : ⟪X 5, X 6⟫ = m

lemma Frame.table {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : r^2 = 1-m^2) (hR : R^2 = 1-b^2) (hb : (3*b^2-1)/2 = m)
    (hc : r*R/2 = m*(1+b)) : Table X m b := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · rw [H.north, H.u, inner_xyz]
    ring
  · rw [H.north, H.e, inner_xyz]
    ring
  · rw [H.north, H.v, inner_xyz]
    ring
  · rw [H.north, H.a, inner_xyz]
    ring
  · rw [H.north, H.w, inner_xyz]
    ring
  · rw [H.north, H.c, inner_xyz]
    ring
  · rw [H.u, H.e, inner_xyz]
    linear_combination hc
  · rw [H.u, H.v, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.a, inner_xyz]
    linear_combination - 2 * hc
  · rw [H.u, H.w, inner_xyz]
    linear_combination - (1/2) * hr
  · rw [H.u, H.c, inner_xyz]
    linear_combination hc
  · rw [H.e, H.v, inner_xyz]
    linear_combination hc + R * r / 4 * h3
  · rw [H.e, H.a, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.e, H.w, inner_xyz]
    linear_combination - 2 * hc - R * r / 4 * h3
  · rw [H.e, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb - R * R / 4 * h3
  · rw [H.v, H.a, inner_xyz]
    linear_combination hc
  · rw [H.v, H.w, inner_xyz]
    linear_combination - (1/2) * hr - r * r / 4 * h3
  · rw [H.v, H.c, inner_xyz]
    linear_combination - 2 * hc - r * R / 4 * h3
  · rw [H.a, H.w, inner_xyz]
    linear_combination hc
  · rw [H.a, H.c, inner_xyz]
    linear_combination - (1/2) * hR + hb
  · rw [H.w, H.c, inner_xyz]
    linear_combination hc + r * R / 4 * h3

structure Window (m b x y : ℝ) : Prop where
  ml : 0.21 < m
  mu : m < 0.22
  bl : 0.68 < b
  bu : b < 0.70
  xl : 0.72 < x
  xu : x < 0.76
  yl : 1.32 < y
  yu : y < 1.38

lemma assembly (hM : M517) :
    ∃ b x y r R, Window codeM b x y ∧ Frame optSeven codeM b r R ∧ 0 < r ∧
      Rings optSeven codeM b x y ∧ Table optSeven codeM b := by
  let b := gapDepth codeM (2*Real.pi/3)
  let r := Real.sqrt (1-codeM^2)
  let R := Real.sqrt (1-b^2)
  have hm : isCodeRoot codeM := hM.1
  have hm1 : 0.21 < codeM := by linarith [hm.1]
  have hm2 : codeM < 0.22 := by linarith [hm.2.1]
  obtain ⟨hb0, hb1, hb, hc⟩ := depth_rels hm
  change (3*b^2-1)/2 = codeM at hb
  change 0 < b at hb0
  have hb2 : 0.68 < b := by nlinarith
  have hb3 : b < 0.70 := by nlinarith
  have hr : r^2 = 1-codeM^2 := Real.sq_sqrt (by nlinarith)
  have hR : R^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  have hr1 : 0.975 < r := by nlinarith
  have hr2 : r < 0.98 := by nlinarith
  have hR1 : 0.715 < R := by nlinarith
  have hR2 : R < 0.734 := by nlinarith
  have H : Frame optSeven codeM b r R := coordinates
  refine ⟨b, R/r, r/R, r, R, ?_, H, hr0, H.rings hr0 hR0, H.table hr hR hb hc⟩
  refine ⟨hm1, hm2, hb2, hb3, (lt_div_iff₀ hr0).mpr ?_, (div_lt_iff₀ hr0).mpr ?_,
    (lt_div_iff₀ hR0).mpr ?_, (div_lt_iff₀ hR0).mpr ?_⟩ <;> linarith

noncomputable def northRow (X v : Points 7) :=
  edgeD X v 0 1 +
    edgeD X v 0 3 +
    edgeD X v 0 5

noncomputable def lowerRow (X v : Points 7) :=
  edgeD X v 2 4 +
    edgeD X v 2 6 +
    edgeD X v 4 6

noncomputable def crossRow (X v : Points 7) :=
  edgeD X v 1 2 +
    edgeD X v 1 6 +
    edgeD X v 2 3 +
    edgeD X v 3 4 +
    edgeD X v 4 5 +
    edgeD X v 5 6

noncomputable def poleRow (X v : Points 7) :=
  edgeD X v 0 2 +
    edgeD X v 0 4 +
    edgeD X v 0 6

noncomputable def farRow (X v : Points 7) :=
  edgeD X v 1 4 +
    edgeD X v 2 5 +
    edgeD X v 3 6

noncomputable def upperRow (X v : Points 7) :=
  edgeD X v 1 3 +
    edgeD X v 1 5 +
    edgeD X v 3 5

lemma Rings.upperD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    upperRow X v = 3*m * northRow X v := by
  have upper1 := congrArg (fun z : E => ⟪z, v 1⟫) H.upper
  have upper3 := congrArg (fun z : E => ⟪z, v 3⟫) H.upper
  have upper5 := congrArg (fun z : E => ⟪z, v 5⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at upper1 upper3 upper5 upper0
  simp only [upperRow, northRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination upper1 + upper3 + upper5 - 3*m * upper0

lemma Rings.lowerD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    lowerRow X v = -3*b * poleRow X v := by
  have lower4 := congrArg (fun z : E => ⟪z, v 4⟫) H.lower
  have lower6 := congrArg (fun z : E => ⟪z, v 6⟫) H.lower
  have lower2 := congrArg (fun z : E => ⟪z, v 2⟫) H.lower
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at lower4 lower6 lower2 lower0
  simp only [lowerRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination lower4 + lower6 + lower2 + 3*b * lower0

lemma Rings.allD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    crossRow X v + farRow X v = -3*b * northRow X v + 3*m * poleRow X v := by
  have lower1 := congrArg (fun z : E => ⟪z, v 1⟫) H.lower
  have lower3 := congrArg (fun z : E => ⟪z, v 3⟫) H.lower
  have lower5 := congrArg (fun z : E => ⟪z, v 5⟫) H.lower
  have upper4 := congrArg (fun z : E => ⟪z, v 4⟫) H.upper
  have upper6 := congrArg (fun z : E => ⟪z, v 6⟫) H.upper
  have upper2 := congrArg (fun z : E => ⟪z, v 2⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at lower1 lower3 lower5 upper4 upper6 upper2 upper0 lower0
  simp only [crossRow, farRow, northRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination lower1 + lower3 + lower5 + upper4 + upper6 + upper2 + 3*b * upper0 - 3*m * lower0

lemma Rings.farD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    farRow X v = (m*x-b) * northRow X v + (m-b*y) * poleRow X v := by
  have opp11 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp1
  have opp33 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp3
  have opp55 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp5
  have rev14 := congrArg (fun z : E => ⟪z, v 4⟫) H.rev1
  have rev36 := congrArg (fun z : E => ⟪z, v 6⟫) H.rev3
  have rev52 := congrArg (fun z : E => ⟪z, v 2⟫) H.rev5
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have lower0 := congrArg (fun z : E => ⟪z, v 0⟫) H.lower
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp11 opp33 opp55 rev14 rev36 rev52 upper0 lower0
  simp only [farRow, northRow, poleRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp11 + opp33 + opp55 + rev14 + rev36 + rev52 - (m*x-b) * upper0 - (m-b*y) * lower0

lemma Rings.crossD {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    crossRow X v = -(2*b+m*x)*northRow X v + (2*m+b*y)*poleRow X v := by
  linear_combination H.allD hv - H.farD hv

-- Differentiate Gram relations twice linearly, once in each slot:
-- if Xc = Xd = 0 then cᵀ (dG) d = 0. Use the three opposite
-- pairs and the upper-ring barycentre as the four dependencies.
lemma Rings.far1 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    edgeD X v 1 4 = (m*x-b)*edgeD X v 0 1 + (m-b*y)*edgeD X v 0 4 := by
  have opp11 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp1
  have rev14 := congrArg (fun z : E => ⟪z, v 4⟫) H.rev1
  have opp10 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp1
  have rev10 := congrArg (fun z : E => ⟪z, v 0⟫) H.rev1
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp11 rev14 opp10 rev10
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp11 + rev14 - m * opp10 + b * rev10

lemma Rings.mix1 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x*(edgeD X v 1 3+edgeD X v 1 5) +
      edgeD X v 1 4 + edgeD X v 3 4 + edgeD X v 4 5 =
      (m*x-b)*northRow X v + 3*m*(x*edgeD X v 0 1 + edgeD X v 0 4) := by
  have upper4 := congrArg (fun z : E => ⟪z, v 4⟫) H.upper
  have upper1 := congrArg (fun z : E => ⟪z, v 1⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have opp11 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp1
  have opp13 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp1
  have opp15 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp1
  have opp10 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp1
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at upper4 upper1 upper0 opp11 opp13 opp15 opp10
  simp only [northRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination upper4 + x * upper1 - (m*x-b) * upper0 + opp11 + opp13 + opp15 - 3*m * opp10

lemma Rings.far3 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    edgeD X v 3 6 = (m*x-b)*edgeD X v 0 3 + (m-b*y)*edgeD X v 0 6 := by
  have opp33 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp3
  have rev36 := congrArg (fun z : E => ⟪z, v 6⟫) H.rev3
  have opp30 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp3
  have rev30 := congrArg (fun z : E => ⟪z, v 0⟫) H.rev3
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp33 rev36 opp30 rev30
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp33 + rev36 - m * opp30 + b * rev30

lemma Rings.mix3 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x*(edgeD X v 1 3+edgeD X v 3 5) +
      edgeD X v 1 6 + edgeD X v 3 6 + edgeD X v 5 6 =
      (m*x-b)*northRow X v + 3*m*(x*edgeD X v 0 3 + edgeD X v 0 6) := by
  have upper6 := congrArg (fun z : E => ⟪z, v 6⟫) H.upper
  have upper3 := congrArg (fun z : E => ⟪z, v 3⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have opp31 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp3
  have opp33 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp3
  have opp35 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp3
  have opp30 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp3
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at upper6 upper3 upper0 opp31 opp33 opp35 opp30
  simp only [northRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination upper6 + x * upper3 - (m*x-b) * upper0 + opp31 + opp33 + opp35 - 3*m * opp30

lemma Rings.far5 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    edgeD X v 2 5 = (m*x-b)*edgeD X v 0 5 + (m-b*y)*edgeD X v 0 2 := by
  have opp55 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp5
  have rev52 := congrArg (fun z : E => ⟪z, v 2⟫) H.rev5
  have opp50 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp5
  have rev50 := congrArg (fun z : E => ⟪z, v 0⟫) H.rev5
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp55 rev52 opp50 rev50
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp55 + rev52 - m * opp50 + b * rev50

lemma Rings.mix5 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x*(edgeD X v 1 5+edgeD X v 3 5) +
      edgeD X v 1 2 + edgeD X v 2 3 + edgeD X v 2 5 =
      (m*x-b)*northRow X v + 3*m*(x*edgeD X v 0 5 + edgeD X v 0 2) := by
  have upper2 := congrArg (fun z : E => ⟪z, v 2⟫) H.upper
  have upper5 := congrArg (fun z : E => ⟪z, v 5⟫) H.upper
  have upper0 := congrArg (fun z : E => ⟪z, v 0⟫) H.upper
  have opp51 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp5
  have opp53 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp5
  have opp55 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp5
  have opp50 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp5
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at upper2 upper5 upper0 opp51 opp53 opp55 opp50
  simp only [northRow, edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination upper2 + x * upper5 - (m*x-b) * upper0 + opp51 + opp53 + opp55 - 3*m * opp50

lemma Rings.pair13 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x^2*edgeD X v 1 3 + x*(edgeD X v 1 6+edgeD X v 3 4) + edgeD X v 4 6 =
      (m*x-b)*(x*(edgeD X v 0 1+edgeD X v 0 3)+edgeD X v 0 4+edgeD X v 0 6) := by
  have opp16 := congrArg (fun z : E => ⟪z, v 6⟫) H.opp1
  have opp13 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp1
  have opp10 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp1
  have opp34 := congrArg (fun z : E => ⟪z, v 4⟫) H.opp3
  have opp31 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp3
  have opp30 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp3
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp16 opp13 opp10 opp34 opp31 opp30
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp16 + x * opp13 - (m*x-b) * opp10 + opp34 + x * opp31 - (m*x-b) * opp30

lemma Rings.pair15 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x^2*edgeD X v 1 5 + x*(edgeD X v 1 2+edgeD X v 4 5) + edgeD X v 2 4 =
      (m*x-b)*(x*(edgeD X v 0 1+edgeD X v 0 5)+edgeD X v 0 4+edgeD X v 0 2) := by
  have opp12 := congrArg (fun z : E => ⟪z, v 2⟫) H.opp1
  have opp15 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp1
  have opp10 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp1
  have opp54 := congrArg (fun z : E => ⟪z, v 4⟫) H.opp5
  have opp51 := congrArg (fun z : E => ⟪z, v 1⟫) H.opp5
  have opp50 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp5
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp12 opp15 opp10 opp54 opp51 opp50
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp12 + x * opp15 - (m*x-b) * opp10 + opp54 + x * opp51 - (m*x-b) * opp50

lemma Rings.pair35 {X v : Points 7} {m b x y : ℝ}
    (H : Rings X m b x y) (hv : Tangent X v) :
    x^2*edgeD X v 3 5 + x*(edgeD X v 2 3+edgeD X v 5 6) + edgeD X v 2 6 =
      (m*x-b)*(x*(edgeD X v 0 3+edgeD X v 0 5)+edgeD X v 0 6+edgeD X v 0 2) := by
  have opp32 := congrArg (fun z : E => ⟪z, v 2⟫) H.opp3
  have opp35 := congrArg (fun z : E => ⟪z, v 5⟫) H.opp3
  have opp30 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp3
  have opp56 := congrArg (fun z : E => ⟪z, v 6⟫) H.opp5
  have opp53 := congrArg (fun z : E => ⟪z, v 3⟫) H.opp5
  have opp50 := congrArg (fun z : E => ⟪z, v 0⟫) H.opp5
  unfold Tangent at hv
  simp only [inner_add_left, real_inner_smul_left, hv] at opp32 opp35 opp30 opp56 opp53 opp50
  simp only [edgeD, show ∀ i j, ⟪v i, X j⟫ = ⟪X j, v i⟫ from
    fun i j => real_inner_comm _ _]
  linear_combination opp32 + x * opp35 - (m*x-b) * opp30 + opp56 + x * opp53 - (m*x-b) * opp50

lemma kill {m b x y : ℝ} {X v : Points 7} (W : Window m b x y)
    (H : Rings X m b x y) (T : Table X m b) (hv : Tangent X v) (hc : contactD X m v) :
    ∀ i j, i < j → edgeD X v i j = 0 := by
  have hm : 0 < m := by linarith [W.ml]
  have hb : 0 < b := by linarith [W.bl]
  have hx : 0 < x := by linarith [W.xl]
  have hy : 0 < y := by linarith [W.yl]
  have hp : 0 < 2*b+m*x := by positivity
  have hq : 0 < 2*m+b*y := by positivity
  have c01 := hc 0 1 (by decide) T.h01
  have c03 := hc 0 3 (by decide) T.h03
  have c05 := hc 0 5 (by decide) T.h05
  have c12 := hc 1 2 (by decide) T.h12
  have c16 := hc 1 6 (by decide) T.h16
  have c23 := hc 2 3 (by decide) T.h23
  have c24 := hc 2 4 (by decide) T.h24
  have c26 := hc 2 6 (by decide) T.h26
  have c34 := hc 3 4 (by decide) T.h34
  have c45 := hc 4 5 (by decide) T.h45
  have c46 := hc 4 6 (by decide) T.h46
  have c56 := hc 5 6 (by decide) T.h56
  have hA : northRow X v ≤ 0 := by
    unfold northRow
    linarith only [c01, c03, c05]
  have hB : lowerRow X v ≤ 0 := by
    unfold lowerRow
    linarith only [c24, c26, c46]
  have hC : crossRow X v ≤ 0 := by
    unfold crossRow
    linarith only [c12, c16, c23, c34, c45, c56]
  have hP : 0 ≤ poleRow X v := by
    by_contra! hn
    have h := mul_pos_of_neg_of_neg (show -3*b < 0 by linarith) hn
    linarith only [h, hB, H.lowerD hv]
  have ea : northRow X v = 0 := by
    by_contra hn
    have h := mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (lt_of_le_of_ne hA hn)
    linarith only [h, mul_nonneg hq.le hP, hC, H.crossD hv]
  have ep : poleRow X v = 0 := by
    by_contra hn
    have h := mul_pos hq (lt_of_le_of_ne hP (Ne.symm hn))
    have e := H.crossD hv
    rw [ea] at e
    linarith only [e, h, hC]
  have eb : lowerRow X v = 0 := by rw [H.lowerD hv, ep, mul_zero]
  have ec : crossRow X v = 0 := by rw [H.crossD hv, ep, ea]; ring
  unfold northRow at ea
  unfold lowerRow at eb
  unfold crossRow at ec
  unfold poleRow at ep
  have z01 : edgeD X v 0 1 = 0 := by linarith only [ea, c01, c03, c05]
  have z03 : edgeD X v 0 3 = 0 := by linarith only [ea, c01, c03, c05]
  have z05 : edgeD X v 0 5 = 0 := by linarith only [ea, c01, c03, c05]
  have z12 : edgeD X v 1 2 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have z16 : edgeD X v 1 6 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have z23 : edgeD X v 2 3 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have z24 : edgeD X v 2 4 = 0 := by linarith only [eb, c24, c26, c46]
  have z26 : edgeD X v 2 6 = 0 := by linarith only [eb, c24, c26, c46]
  have z34 : edgeD X v 3 4 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have z45 : edgeD X v 4 5 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have z46 : edgeD X v 4 6 = 0 := by linarith only [eb, c24, c26, c46]
  have z56 : edgeD X v 5 6 = 0 := by linarith only [ec, c12, c16, c23, c34, c45, c56]
  have mix1 := H.mix1 hv
  have mix3 := H.mix3 hv
  have mix5 := H.mix5 hv
  have far1 := H.far1 hv
  have far3 := H.far3 hv
  have far5 := H.far5 hv
  have pair13 := H.pair13 hv
  have pair15 := H.pair15 hv
  have pair35 := H.pair35 hv
  simp only [northRow, z01, z03, z05, z12, z16, z23, z24, z26, z34, z45, z46, z56,
    mul_zero, zero_add, add_zero] at mix1 mix3 mix5 far1 far3 far5 pair13 pair15 pair35
  have hd : m*x-b < 0 := by nlinarith [W.mu, W.xu, W.bl]
  have he : m-b*y < 0 := by nlinarith [W.mu, W.yl, W.bl]
  have hn : m*x-b + x*(m-b*y-3*m) < 0 :=
    add_neg hd (mul_neg_of_pos_of_neg hx (by linarith))
  have z04 : edgeD X v 0 4 = 0 := by
    apply (mul_eq_zero.mp (show (m*x-b + x*(m-b*y-3*m))*edgeD X v 0 4 = 0 from ?_)).resolve_left hn.ne
    linear_combination x * mix1 - pair13 - pair15 - x * far1 - (m*x-b) * ep
  have z06 : edgeD X v 0 6 = 0 := by
    apply (mul_eq_zero.mp (show (m*x-b + x*(m-b*y-3*m))*edgeD X v 0 6 = 0 from ?_)).resolve_left hn.ne
    linear_combination x * mix3 - pair13 - pair35 - x * far3 - (m*x-b) * ep
  have z02 : edgeD X v 0 2 = 0 := by
    apply (mul_eq_zero.mp (show (m*x-b + x*(m-b*y-3*m))*edgeD X v 0 2 = 0 from ?_)).resolve_left hn.ne
    linear_combination x * mix5 - pair15 - pair35 - x * far5 - (m*x-b) * ep
  have z14 : edgeD X v 1 4 = 0 := by rw [far1, z04, mul_zero]
  have z36 : edgeD X v 3 6 = 0 := by rw [far3, z06, mul_zero]
  have z25 : edgeD X v 2 5 = 0 := by rw [far5, z02, mul_zero]
  have z13 : edgeD X v 1 3 = 0 := by
    rw [z04, z06, add_zero, mul_zero] at pair13
    exact (mul_eq_zero.mp pair13).resolve_left (pow_ne_zero _ hx.ne')
  have z15 : edgeD X v 1 5 = 0 := by
    rw [z04, z02, add_zero, mul_zero] at pair15
    exact (mul_eq_zero.mp pair15).resolve_left (pow_ne_zero _ hx.ne')
  have z35 : edgeD X v 3 5 = 0 := by
    rw [z06, z02, add_zero, mul_zero] at pair35
    exact (mul_eq_zero.mp pair35).resolve_left (pow_ne_zero _ hx.ne')
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

lemma Frame.full {X : Points 7} {m b r R : ℝ} (H : Frame X m b r R)
    (hr : 0 < r) : FullRank X := by
  unfold FullRank
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have h (i : Fin 7) : ⟪X i,u⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨i, rfl⟩)
  have hi (x y z : ℝ) : ⟪xyz x y z, u⟫ = x*u 0 + y*u 1 + z*u 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change u 0*x + u 1*y + u 2*z = _
    ring
  have h0 := h 0
  have h1 := h 1
  have h3 := h 3
  rw [H.north, hi] at h0
  rw [H.u, hi] at h1
  rw [H.v, hi] at h3
  have h2 : u 2 = 0 := by linarith
  have hx : u 0 = 0 := by
    rw [h2] at h1
    exact (mul_eq_zero.mp (show r * u 0 = 0 by linarith)).resolve_left hr.ne'
  have hy : u 1 = 0 := by
    rw [hx, h2] at h3
    exact (mul_eq_zero.mp (show r*Real.sqrt 3/2 * u 1 = 0 by linarith)).resolve_left
      (by positivity)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact h2

-- A velocity is prescribed by its pairings with the spanning family.
lemma rotate {n : ℕ} {X v : Points n} (h : FullRank X)
    (hv : Tangent X v) (hd : ∀ i j, i < j → edgeD X v i j = 0) : Rotational X v := by
  have he (i j : Fin n) : ⟪v i,X j⟫ + ⟪X i,v j⟫ = 0 := by
    rcases lt_trichotomy i j with hl | rfl | hg
    · exact hd i j hl
    · rw [real_inner_comm (X i) (v i), hv, add_zero]
    · rw [real_inner_comm (X j) (v i), real_inner_comm (v j) (X i), add_comm]
      exact hd j i hg
  have mem (u : E) : u ∈ Submodule.span ℝ (Set.range X) := h.symm ▸ Submodule.mem_top
  have ex (u : E) : ∃ w : E, ∀ i, ⟪w, X i⟫ + ⟪u, v i⟫ = 0 := by
    induction mem u using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨v i, he i⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨wa, ha⟩ := ha
      obtain ⟨wb, hb⟩ := hb
      exact ⟨wa + wb, fun i => by simp only [inner_add_left]; linarith [ha i, hb i]⟩
    | smul r a _ ha =>
      obtain ⟨w, hw⟩ := ha
      exact ⟨r • w, fun i => by
        simp only [real_inner_smul_left, ← mul_add, hw, mul_zero]⟩
  choose A hA using ex
  have unique {a b : E} (hab : ∀ i, ⟪a,X i⟫ = ⟪b,X i⟫) : a = b := by
    have hh (z : E) : ⟪a-b,z⟫ = 0 := by
      induction mem z using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        rw [inner_sub_left, hab, sub_self]
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hh _))
  let L : E →ₗ[ℝ] E := {
    toFun := A
    map_add' := fun a b => unique fun i => by
      rw [inner_add_left]
      have h := hA (a+b) i
      rw [inner_add_left] at h
      linarith [hA a i, hA b i]
    map_smul' := fun r a => unique fun i => by
      rw [RingHom.id_apply, real_inner_smul_left]
      have h := hA (r • a) i
      rw [real_inner_smul_left] at h
      linear_combination h - r * hA a i }
  have hL (i : Fin n) : v i = L (X i) := unique fun j => by
    change ⟪v i, X j⟫ = ⟪A (X i), X j⟫
    linarith [he i j, hA (X i) j]
  refine ⟨L, ?_, hL⟩
  intro a b
  induction mem b using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [← hL]
    exact hA a i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, inner_add_right, inner_add_right]; linarith
  | smul r x _ hx => rw [map_smul, real_inner_smul_right, real_inner_smul_right,
      ← mul_add, hx, mul_zero]

-- A Cayley step is enough; no smooth uniform choice of the quotient chart
-- is needed.  Applying I − tA/2 can only increase a norm.
lemma cayley (A : E →ₗ[ℝ] E) (hA : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0)
    (t : ℝ) (ht : 0 < t) : ∃ Q : O, ∀ x v : E,
    ‖x + t • v - Q x‖ ≤ t * ‖v - A x - (t/2) • A v‖ := by
  let B : E →ₗ[ℝ] E := LinearMap.id - (t/2) • A
  let C : E →ₗ[ℝ] E := LinearMap.id + (t/2) • A
  have ortho (x : E) : ⟪x, (t/2) • A x⟫ = 0 := by
    rw [real_inner_smul_right]
    have h := hA x x
    rw [real_inner_comm x (A x)] at h
    rw [show ⟪x,A x⟫ = 0 by linarith, mul_zero]
  have eq (x : E) : ‖B x‖^2 = ‖x‖^2 + ‖(t/2) • A x‖^2 := by
    change ‖x - (t/2) • A x‖^2 = _
    rw [norm_sub_sq_real, ortho]; ring
  have hbc (x : E) : ‖B x‖ = ‖C x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [eq]
    change _ = ‖x + (t/2) • A x‖^2
    rw [norm_add_sq_real, ortho]; ring
  have hB (x : E) : ‖x‖ ≤ ‖B x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hB x
    rw [hx, norm_zero] at h
    exact norm_le_zero_iff.mp h
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective B ⟨hinj, hsurj⟩
  let D := e.symm.toLinearMap.comp C
  have hD (x : E) : B (D x) = C x := e.apply_symm_apply _
  have hnorm (x : E) : ‖D x‖ = ‖x‖ := by
    have h2 (y : E) : ‖D (B y)‖ = ‖B y‖ := by
      have h3 : D (B y) = C y := by
        apply hinj
        rw [hD]
        change C (y - (t/2) • A y) = B (y + (t/2) • A y)
        rw [map_sub, map_smul, map_add, map_smul]
        change (y + (t/2) • A y) - (t/2) • (A y + (t/2) • A (A y)) =
          (y - (t/2) • A y) + (t/2) • (A y - (t/2) • A (A y))
        module
      rw [h3, hbc]
    obtain ⟨y, rfl⟩ := hsurj x
    exact h2 y
  let L : E →ₗᵢ[ℝ] E := ⟨D, hnorm⟩
  refine ⟨L.toLinearIsometryEquiv rfl, ?_⟩
  intro x v
  change ‖x + t • v - D x‖ ≤ _
  apply le_trans (hB _)
  rw [map_sub, map_add, map_smul, hD]
  change ‖(x - (t/2) • A x) + t • (v - (t/2) • A v) - (x + (t/2) • A x)‖ ≤ _
  rw [show (x - (t/2) • A x) + t • (v - (t/2) • A v) - (x + (t/2) • A x) =
    t • (v - A x - (t/2) • A v) by module]
  rw [norm_smul, Real.norm_of_nonneg ht.le]

lemma bound_dot {n : ℕ} {Y : Points n} (hY : Configuration Y)
    {i j : Fin n} (h : i ≠ j) : ⟪Y i,Y j⟫ ≤ maxDot Y := by
  have hb : BddAbove (InnerValues Y) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u,v,_,rfl⟩
    have h := norm_sub_sq_real (Y u) (Y v)
    rw [hY.2 u, hY.2 v] at h
    change ⟪Y u,Y v⟫ ≤ 1
    nlinarith [sq_nonneg ‖Y u - Y v‖]
  apply le_csSup hb
  rcases h.lt_or_gt with hl | hg
  · exact ⟨i, j, hl, rfl⟩
  · exact ⟨j, i, hg, real_inner_comm _ _⟩

-- If no linear estimate worked, an optimally aligned displacement
-- would give an almost feasible velocity which no rotation improves.
lemma bad {n : ℕ} {X : Points n} {q : ℝ} (hX : Configuration X)
    (hq : q ∈ InnerValues X) (hn : ¬ codeGrowth X q) (k : ℕ) :
    ∃ (t : ℝ) (v : Points n), 0 < t ∧ t ≤ 1/((k:ℝ)+1) ∧ ‖v‖ ≤ 1 ∧
      (∀ i, 2 * ⟪X i,v i⟫ + t*‖v i‖^2 = 0) ∧
      (∀ i j, i < j → ⟪X i,X j⟫ = q →
        edgeD X v i j + t*⟪v i,v j⟫ ≤ 1/((k:ℝ)+1)) ∧
      (∀ P : O, ¬ ∀ i, ‖X i + t • v i - P (X i)‖ ≤ t/2) := by
  let c := (k : ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨Y,hY,hy,hg⟩ : ∃ Y : Points n, Configuration Y ∧ dist X Y < 1/c ∧
      c * (maxDot Y-q) < dist (shape X) (shape Y) := by
    by_contra! hu
    exact hn ⟨c, 1/c, hc, one_div_pos.mpr hc, hu⟩
  let t := dist (shape X) (shape Y)
  have htle : 0 ≤ t := dist_nonneg
  obtain ⟨Q,σ,hm⟩ := (shape_dist_le_iff X Y htle).mp le_rfl
  let Z : Points n := fun i => Q (Y (σ i))
  have bound (i j : Fin n) (h : i < j) : ⟪Z i,Z j⟫ ≤ maxDot Y := by
    unfold Z
    rw [Q.inner_map_map]
    exact bound_dot hY (σ.injective.ne h.ne)
  have ht : 0 < t := by
    by_contra! h
    obtain ⟨i,j,hij,he⟩ := hq
    have eq (l : Fin n) : X l = Z l := sub_eq_zero.mp (norm_le_zero_iff.mp ((hm l).trans h))
    have hq' : q ≤ maxDot Y := by rw [he,eq i,eq j]; exact bound i j hij
    exact not_lt.mpr (h.trans (mul_nonneg hc.le (sub_nonneg.mpr hq'))) hg
  have ht' : t ≤ 1/c := by
    apply (shape_dist_le_iff X Y (one_div_pos.mpr hc).le).mpr
    refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
    change ‖X i-Y i‖ ≤ _
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist X Y i).trans hy.le
  let v : Points n := fun i => t⁻¹ • (Z i-X i)
  have he (i : Fin n) : Z i = X i + t • v i := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
  refine ⟨t,v,ht,ht',?_,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), norm_sub_rev]
    apply le_trans (mul_le_mul_of_nonneg_left (hm i) (inv_nonneg.mpr ht.le))
    rw [inv_mul_cancel₀ ht.ne']
  · intro i
    have hnorm : ‖Z i‖ = 1 := (Q.norm_map _).trans (hY.2 _)
    have hs := congrArg (fun a : ℝ => a^2) hnorm
    rw [he, norm_add_sq_real, hX.2 i, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le] at hs
    apply (mul_eq_zero.mp (show t * (2*⟪X i,v i⟫ + t*‖v i‖^2) = 0 from ?_)).resolve_left ht.ne'
    linarith only [hs]
  · intro i j hij heq
    have hg' : maxDot Y-q < t * (1/c) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hc, mul_comm]
      exact hg
    have hi := bound i j hij
    rw [he i, he j] at hi
    simp only [inner_add_left, inner_add_right, heq,
      real_inner_smul_left, real_inner_smul_right] at hi
    apply (mul_le_mul_iff_right₀ ht).mp
    unfold edgeD
    change _ ≤ t * (1/c)
    linarith only [hi,hg']
  · intro P hp
    have h' : t ≤ t/2 := by
      apply (shape_dist_le_iff X Y (half_pos ht).le).mpr
      refine ⟨Q.trans P.symm, σ, fun i => ?_⟩
      rw [← P.norm_map, map_sub]
      change ‖P (X i) - P (P.symm (Z i))‖ ≤ t/2
      rw [P.apply_symm_apply, norm_sub_rev, he]
      exact hp i
    linarith

lemma growth {n : ℕ} {X : Points n} {q : ℝ} (hX : Configuration X)
    (hq : q ∈ InnerValues X)
    (rigid : ∀ v, Tangent X v → contactD X q v → Rotational X v) :
    codeGrowth X q := by
  by_contra hn
  choose t V ht ht' hb htan hcont hmin using bad hX hq hn
  have hb' (k : ℕ) : V k ∈ Metric.closedBall (0 : Points n) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb k
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : Points n) 1).tendsto_subseq hb'
  have h0 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : Tendsto (fun k => t (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp hφ.tendsto_atTop)
      (fun k => (ht (φ k)).le) (fun k => ht' (φ k))
  have hv0 (i : Fin n) : Tendsto (fun k => V (φ k) i) atTop (𝓝 (v i)) :=
    tendsto_pi_nhds.mp hv i
  have htangent : Tangent X v := by
    intro i
    have hh : Tendsto (fun k => 2*⟪X i,V (φ k) i⟫ + t (φ k)*‖V (φ k) i‖^2)
        atTop (𝓝 (2*⟪X i,v i⟫ + 0 * ‖v i‖^2)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.inner (hv0 i))).add
        (ht0.mul ((hv0 i).norm.pow 2))
    have h' : 2*⟪X i,v i⟫ + 0 * ‖v i‖^2 = 0 := by
      exact tendsto_nhds_unique hh
        ((tendsto_const_nhds (x := (0:ℝ))).congr (fun k => (htan (φ k) i).symm))
    linarith
  have hcontact : contactD X q v := by
    intro i j hij he
    have hh : Tendsto (fun k =>
        edgeD X (V (φ k)) i j + t (φ k)*⟪V (φ k) i,V (φ k) j⟫)
        atTop (𝓝 (edgeD X v i j + 0 * ⟪v i,v j⟫)) :=
      (((hv0 i).inner tendsto_const_nhds).add (tendsto_const_nhds.inner (hv0 j))).add
        (ht0.mul ((hv0 i).inner (hv0 j)))
    simpa only [zero_mul,add_zero] using
      le_of_tendsto_of_tendsto' hh (h0.comp hφ.tendsto_atTop)
        (fun k => hcont (φ k) i j hij he)
  obtain ⟨A,hA,ha⟩ := rigid v htangent hcontact
  have hh : ∀ᶠ k in atTop, ∀ i,
      ‖V (φ k) i - A (X i) - (t (φ k)/2) • A (V (φ k) i)‖ ≤ 1/2 := by
    apply eventually_all.mpr
    intro i
    have hAi := (A.continuous_of_finiteDimensional.tendsto (v i)).comp (hv0 i)
    have hnorm : Tendsto (fun k =>
        ‖V (φ k) i - A (X i) - (t (φ k)/2) • A (V (φ k) i)‖) atTop (𝓝 0) := by
      have hh := (((hv0 i).sub (tendsto_const_nhds (x := A (X i)))).sub
        ((ht0.div_const 2).smul hAi)).norm
      simpa only [Function.comp_apply, zero_div, zero_smul, sub_zero,
        ← ha i, sub_self, norm_zero] using hh
    exact (hnorm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => h.le
  obtain ⟨k,hk⟩ := hh.exists
  obtain ⟨P,hP⟩ := cayley A hA (t (φ k)) (ht _)
  apply hmin (φ k) P
  intro i
  apply (hP _ _).trans
  exact (mul_le_mul_of_nonneg_left (hk i) (ht _).le).trans_eq (by ring)

end M1Rigidity
open Sphere.Proofs.M529Work.Numeric
open Sphere.Proofs.M529Work.M1Rigidity

-- Public rigidity consequences extracted from the M520 helper development.
lemma optSeven_contact_rigid (v : Points 7) (hv : Tangent optSeven v)
    (hc : ∀ i j : Fin 7, i < j → ⟪optSeven i, optSeven j⟫ = codeM →
      edgeD optSeven v i j = 0) : Rotational optSeven v := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  exact rotate (F.full hr) hv (kill W H T hv (fun i j hij he => (hc i j hij he).le))

lemma optSeven_fullRank : FullRank optSeven := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  exact F.full hr

end Sphere.Proofs.M529Work
