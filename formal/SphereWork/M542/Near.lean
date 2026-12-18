import SphereWork.M542.Good
import SphereWork.M542.Curve

/-!
# M542：编码点附近的数值界

对 `p = (M, u, v, ψ)`，`inHalf` 的高度与 `cos θ, sin θ` 都是 `p` 的连续函数。
在编码点 `(q, 0, 0, 0)` 处四个高度都等于 `√q`，`θ = π/4`，跨环正号项等于 `q`、负号项等于 `-3q`，
故 `Good` 的各条严格不等式在一个邻域内成立。
本文件复制自本人在 PR #820（M538）中的同名文件。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Near.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 四个参数。 -/
abbrev P4 := ℝ × ℝ × ℝ × ℝ

def hA (p : P4) : ℝ := Real.sqrt p.1 * Real.exp p.2.1
def hB (p : P4) : ℝ := Real.sqrt p.1 * Real.exp p.2.2.1
def hH (p : P4) : ℝ := Real.sqrt p.1 * Real.exp (-p.2.1)
def hE (p : P4) : ℝ := Real.sqrt p.1 * Real.exp (-p.2.2.1)
def hC (p : P4) : ℝ := Real.cos (Real.pi / 4 + p.2.2.2)
def hS (p : P4) : ℝ := Real.sin (Real.pi / 4 + p.2.2.2)

/-- 编码点。 -/
def base : P4 := (codeQ, 0, 0, 0)

theorem inHalf_hgt (p : P4) :
    inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) :=
  inHalf_ring8 _ _ _ _

theorem cont_hA : Continuous hA := by unfold hA; fun_prop
theorem cont_hB : Continuous hB := by unfold hB; fun_prop
theorem cont_hH : Continuous hH := by unfold hH; fun_prop
theorem cont_hE : Continuous hE := by unfold hE; fun_prop
theorem cont_hC : Continuous hC := by unfold hC; fun_prop
theorem cont_hS : Continuous hS := by unfold hS; fun_prop

theorem cont_R : Continuous R := by unfold R; fun_prop

theorem cont_Qp {f g k : P4 → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p => Qp (f p) (g p) (k p)) := by
  unfold Qp
  exact ((hf.mul hg).neg).add (((cont_R.comp hf).mul (cont_R.comp hg)).mul hk)

theorem cont_Qm {f g k : P4 → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p => Qm (f p) (g p) (k p)) := by
  unfold Qm
  exact ((hf.mul hg).neg).sub (((cont_R.comp hf).mul (cont_R.comp hg)).mul hk)

/-! ## 基点值 -/

theorem cos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
theorem sin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four

theorem base_vals : hA base = Real.sqrt codeQ ∧ hB base = Real.sqrt codeQ ∧
    hH base = Real.sqrt codeQ ∧ hE base = Real.sqrt codeQ ∧
    hC base = Real.sqrt 2 / 2 ∧ hS base = Real.sqrt 2 / 2 := by
  simp [hA, hB, hH, hE, hC, hS, base]

/-- `(1 - q)·(√2/2) = 2q`。 -/
theorem q_half : (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := by
  have h := q_mul
  have hs := sqrt2_sq
  linear_combination (-(Real.sqrt 2 / 2)) * h + codeQ * hs

theorem Rq_sq : R (Real.sqrt codeQ) ^ 2 = 1 - codeQ := by
  rw [R_sq (by rw [sq_sqrt_q]; linarith [q_bounds.2]), sq_sqrt_q]

theorem Qp_base : Qp (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt 2 / 2) = codeQ := by
  unfold Qp
  have h1 : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := by rw [← sq, sq_sqrt_q]
  have h2 : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by rw [← sq, Rq_sq]
  rw [h1, h2, q_half]; ring

theorem Qm_base : Qm (Real.sqrt codeQ) (Real.sqrt codeQ) (Real.sqrt 2 / 2) = -3 * codeQ := by
  unfold Qm
  have h1 : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := by rw [← sq, sq_sqrt_q]
  have h2 : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by rw [← sq, Rq_sq]
  rw [h1, h2, q_half]; ring

theorem ev_lt {f g : P4 → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f base < g base) :
    ∀ᶠ p in 𝓝 base, f p < g p :=
  hf.continuousAt.eventually_lt hg.continuousAt h

/-- `Good` 在编码点附近成立。 -/
theorem good_near : ∀ᶠ p in 𝓝 base, Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := by
  obtain ⟨vA, vB, vH, vE, vC, vS⟩ := base_vals
  have hq := q_bounds
  have hr := sqrt_q_bounds
  have hs2 := sqrt2_bounds
  have hr2 := sq_sqrt_q
  have k0 : Continuous (fun _ : P4 => (0 : ℝ)) := continuous_const
  have k3 : Continuous (fun _ : P4 => (1 / 3 : ℝ)) := continuous_const
  have k19 : Continuous (fun _ : P4 => (0.19 : ℝ)) := continuous_const
  have k30 : Continuous (fun _ : P4 => (-0.3 : ℝ)) := continuous_const
  have k65 : Continuous (fun _ : P4 => (-0.65 : ℝ)) := continuous_const
  have sA : Continuous (fun p => hA p ^ 2) := cont_hA.pow 2
  have sB : Continuous (fun p => hB p ^ 2) := cont_hB.pow 2
  have sH : Continuous (fun p => hH p ^ 2) := cont_hH.pow 2
  have sE : Continuous (fun p => hE p ^ 2) := cont_hE.pow 2
  have pA := ev_lt k0 cont_hA (by show (0:ℝ) < hA base; rw [vA]; linarith)
  have pB := ev_lt k0 cont_hB (by show (0:ℝ) < hB base; rw [vB]; linarith)
  have pH := ev_lt k0 cont_hH (by show (0:ℝ) < hH base; rw [vH]; linarith)
  have pE := ev_lt k0 cont_hE (by show (0:ℝ) < hE base; rw [vE]; linarith)
  have uA := ev_lt sA k3 (by show hA base ^ 2 < 1 / 3; rw [vA, hr2]; linarith)
  have uB := ev_lt sB k3 (by show hB base ^ 2 < 1 / 3; rw [vB, hr2]; linarith)
  have uH := ev_lt sH k3 (by show hH base ^ 2 < 1 / 3; rw [vH, hr2]; linarith)
  have uE := ev_lt sE k3 (by show hE base ^ 2 < 1 / 3; rw [vE, hr2]; linarith)
  have lA := ev_lt k19 sA (by show (0.19:ℝ) < hA base ^ 2; rw [vA, hr2]; linarith)
  have lB := ev_lt k19 sB (by show (0.19:ℝ) < hB base ^ 2; rw [vB, hr2]; linarith)
  have lH := ev_lt k19 sH (by show (0.19:ℝ) < hH base ^ 2; rw [vH, hr2]; linarith)
  have lE := ev_lt k19 sE (by show (0.19:ℝ) < hE base ^ 2; rw [vE, hr2]; linarith)
  have pC := ev_lt k0 cont_hC (by show (0:ℝ) < hC base; rw [vC]; linarith)
  have pS := ev_lt k0 cont_hS (by show (0:ℝ) < hS base; rw [vS]; linarith)
  have q1 := ev_lt k30 (cont_Qp cont_hA cont_hB cont_hC)
    (by show (-0.3:ℝ) < Qp (hA base) (hB base) (hC base); rw [vA, vB, vC, Qp_base]; linarith)
  have q2 := ev_lt k30 (cont_Qp cont_hA cont_hE cont_hS)
    (by show (-0.3:ℝ) < Qp (hA base) (hE base) (hS base); rw [vA, vE, vS, Qp_base]; linarith)
  have q3 := ev_lt k30 (cont_Qp cont_hH cont_hB cont_hS)
    (by show (-0.3:ℝ) < Qp (hH base) (hB base) (hS base); rw [vH, vB, vS, Qp_base]; linarith)
  have q4 := ev_lt k30 (cont_Qp cont_hH cont_hE cont_hC)
    (by show (-0.3:ℝ) < Qp (hH base) (hE base) (hC base); rw [vH, vE, vC, Qp_base]; linarith)
  have m1 := ev_lt (cont_Qm cont_hA cont_hB cont_hC) k65
    (by show Qm (hA base) (hB base) (hC base) < -0.65; rw [vA, vB, vC, Qm_base]; linarith)
  have m2 := ev_lt (cont_Qm cont_hA cont_hE cont_hS) k65
    (by show Qm (hA base) (hE base) (hS base) < -0.65; rw [vA, vE, vS, Qm_base]; linarith)
  have m3 := ev_lt (cont_Qm cont_hH cont_hB cont_hS) k65
    (by show Qm (hH base) (hB base) (hS base) < -0.65; rw [vH, vB, vS, Qm_base]; linarith)
  have m4 := ev_lt (cont_Qm cont_hH cont_hE cont_hC) k65
    (by show Qm (hH base) (hE base) (hC base) < -0.65; rw [vH, vE, vC, Qm_base]; linarith)
  filter_upwards [pA, pB, pH, pE, uA, uB, uH, uE, lA, lB, lH, lE, pC, pS, q1, q2, q3, q4,
    m1, m2, m3, m4] with p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    by simp only [hC, hS]; exact Real.cos_sq_add_sin_sq _, a15, a16, a17, a18, a19, a20, a21, a22⟩

end Sphere.Work.M542
