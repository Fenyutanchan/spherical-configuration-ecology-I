import SphereWork.M542.Beta

/-!
# M542：步距二乘子关于数据的连续性

两原子势的导数是 `pot1 = e^{s₁t} + w e^{s₂t}`，故 `wA₀, wA₁, wB₀, wB₁` 是权、点组、
`M` 与近端乘子的显式函数；分母 `⟪zv Z₀, Z₂⟫` 等在编码处不为零，于是它们在
`(w₀, 编码, q, 0)` 处连续，取值 `β = β_{s₁} + w₀ β_{s₂}`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section cont
variable {s1 s2 : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)

theorem cont_pot1 : Continuous (fun x : ℝ × ℝ => pot1 s1 s2 x.1 x.2) := by
  unfold pot1; fun_prop

theorem cont_zv : Continuous zv := by unfold zv; fun_prop
theorem cont_fv : Continuous fv := by unfold fv; fun_prop

include hs1 hs2

theorem deriv_pot (w : ℝ) : deriv (pot s1 s2 w) = pot1 s1 s2 w :=
  funext fun t => (pot_hasDerivAt w hs1 hs2 t).deriv

/-- 点 0 处其余合力关于数据连续。 -/
theorem cont_rest0 : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
    rest0 (pot s1 s2 x.1) x.2.1 x.2.2.2) := by
  simp only [rest0, deriv_pot hs1 hs2, pot1]
  fun_prop

theorem cont_rest1 : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
    rest1 (pot s1 s2 x.1) x.2.1 x.2.2.2) := by
  simp only [rest1, deriv_pot hs1 hs2, pot1]
  fun_prop

end cont

section lim
variable {s1 s2 w0 : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
include hs1 hs2

theorem wA_contAt :
    ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => wA0 (pot s1 s2 x.1) x.2.1 x.2.2.1 x.2.2.2)
        (w0, optEight, codeQ, 0) ∧
      ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => wA1 (pot s1 s2 x.1) x.2.1 x.2.2.1 x.2.2.2)
        (w0, optEight, codeQ, 0) := by
  obtain ⟨-, -, fz, ff, -⟩ := code_frames
  have hr := cont_rest0 hs1 hs2
  have nz : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
      ⟪zv (x.2.1 0), rest0 (pot s1 s2 x.1) x.2.1 x.2.2.2⟫) := by
    unfold zv; fun_prop
  have nf : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
      ⟪fv (x.2.1 0), rest0 (pot s1 s2 x.1) x.2.1 x.2.2.2⟫) := by
    unfold fv; fun_prop
  have dz : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => ⟪zv (x.2.1 0), x.2.1 2⟫) := by
    unfold zv; fun_prop
  have df : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => ⟪fv (x.2.1 0), x.2.1 2⟫) := by
    unfold fv; fun_prop
  have hS : ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => S0 (pot s1 s2 x.1) x.2.1 x.2.2.2)
      (w0, optEight, codeQ, 0) := nz.continuousAt.neg.div dz.continuousAt fz
  have hD : ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => D0 (pot s1 s2 x.1) x.2.1 x.2.2.2)
      (w0, optEight, codeQ, 0) := nf.continuousAt.neg.div df.continuousAt ff
  have hP : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => deriv (pot s1 s2 x.1) x.2.2.1) := by
    simp only [deriv_pot hs1 hs2, pot1]
    fun_prop
  exact ⟨((hS.add hD).div_const 2).sub hP.continuousAt,
    ((hS.sub hD).div_const 2).sub hP.continuousAt⟩

theorem wB_contAt :
    ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => wB0 (pot s1 s2 x.1) x.2.1 x.2.2.1 x.2.2.2)
        (w0, optEight, codeQ, 0) ∧
      ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => wB1 (pot s1 s2 x.1) x.2.1 x.2.2.1 x.2.2.2)
        (w0, optEight, codeQ, 0) := by
  obtain ⟨-, -, -, -, -, -, fz, ff⟩ := code_frames
  have hr := cont_rest1 hs1 hs2
  have nz : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
      ⟪zv (x.2.1 1), rest1 (pot s1 s2 x.1) x.2.1 x.2.2.2⟫) := by
    unfold zv; fun_prop
  have nf : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ =>
      ⟪fv (x.2.1 1), rest1 (pot s1 s2 x.1) x.2.1 x.2.2.2⟫) := by
    unfold fv; fun_prop
  have dz : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => ⟪zv (x.2.1 1), x.2.1 3⟫) := by
    unfold zv; fun_prop
  have df : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => ⟪fv (x.2.1 1), x.2.1 3⟫) := by
    unfold fv; fun_prop
  have hS : ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => S1 (pot s1 s2 x.1) x.2.1 x.2.2.2)
      (w0, optEight, codeQ, 0) := nz.continuousAt.neg.div dz.continuousAt fz
  have hD : ContinuousAt (fun x : ℝ × Points 8 × ℝ × ℝ => D1 (pot s1 s2 x.1) x.2.1 x.2.2.2)
      (w0, optEight, codeQ, 0) := nf.continuousAt.neg.div df.continuousAt ff
  have hP : Continuous (fun x : ℝ × Points 8 × ℝ × ℝ => deriv (pot s1 s2 x.1) x.2.2.1) := by
    simp only [deriv_pot hs1 hs2, pot1]
    fun_prop
  exact ⟨((hS.add hD).div_const 2).sub hP.continuousAt,
    ((hS.sub hD).div_const 2).sub hP.continuousAt⟩

end lim

end Sphere.Work.M542
