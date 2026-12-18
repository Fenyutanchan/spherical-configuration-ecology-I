import SphereWork.M542.Sym
import SphereWork.M542.Near
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# M542：四参数能量的光滑性

`F f p = Energy (dot f) (inHalf M u v ψ)`。在编码点的一个球内它等于按边型合并的
`chord`，后者由 `f` 在实际内积处的光滑性及各高度的光滑性给出四阶连续可微。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821，最早见 PR #820 的 M538），
其中的光滑阶由二统一提高到四，供曲线能量的四阶导数使用。
本文件复制自本人已合并的 `SphereWork/M541/C/Energy4.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 能量 -/

def F (f : ℝ → ℝ) (p : P4) : ℝ := Energy (dot f) (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2)

def Fc (f : ℝ → ℝ) (p : P4) : ℝ := chord f (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)

theorem F_eq_Fc (f : ℝ → ℝ) {p : P4}
    (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) : F f p = Fc f p := by
  rw [F, inHalf_hgt, energy_ring8 f hG.sa hG.sb hG.sh hG.se hG.cs]; rfl

/-- 编码点附近 `Good` 成立的球。 -/
theorem good_ball : ∃ ε > 0, ∀ p, dist p base < ε →
    Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) :=
  Metric.eventually_nhds_iff.mp good_near

theorem Good.p1_pos {p : P4} (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) :
    0 < p.1 := by
  have h := hG.pa
  unfold hA at h
  have : 0 < Real.sqrt p.1 := pos_of_mul_pos_left h (Real.exp_pos _).le
  exact Real.sqrt_pos.mp this

/-! ## 光滑性 -/

section smooth
variable {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 4 f t)

theorem cd_p1 (p : P4) : ContDiffAt ℝ 4 (fun q : P4 => q.1) p := contDiffAt_fst
theorem cd_p2 (p : P4) : ContDiffAt ℝ 4 (fun q : P4 => q.2.1) p := contDiffAt_snd.fst
theorem cd_p3 (p : P4) : ContDiffAt ℝ 4 (fun q : P4 => q.2.2.1) p := contDiffAt_snd.snd.fst
theorem cd_p4 (p : P4) : ContDiffAt ℝ 4 (fun q : P4 => q.2.2.2) p := contDiffAt_snd.snd.snd

theorem cd_hA {p : P4} (hp : 0 < p.1) : ContDiffAt ℝ 4 hA p :=
  ((cd_p1 p).sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p (cd_p2 p))
theorem cd_hB {p : P4} (hp : 0 < p.1) : ContDiffAt ℝ 4 hB p :=
  ((cd_p1 p).sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p (cd_p3 p))
theorem cd_hH {p : P4} (hp : 0 < p.1) : ContDiffAt ℝ 4 hH p :=
  ((cd_p1 p).sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p (cd_p2 p).neg)
theorem cd_hE {p : P4} (hp : 0 < p.1) : ContDiffAt ℝ 4 hE p :=
  ((cd_p1 p).sqrt hp.ne').mul (Real.contDiff_exp.contDiffAt.comp p (cd_p3 p).neg)
theorem cd_hC (p : P4) : ContDiffAt ℝ 4 hC p :=
  Real.contDiff_cos.contDiffAt.comp p (contDiffAt_const.add (cd_p4 p))
theorem cd_hS (p : P4) : ContDiffAt ℝ 4 hS p :=
  Real.contDiff_sin.contDiffAt.comp p (contDiffAt_const.add (cd_p4 p))

theorem cd_R {g : P4 → ℝ} {p : P4} (hg : ContDiffAt ℝ 4 g p) (h1 : g p ^ 2 < 1) :
    ContDiffAt ℝ 4 (fun q => R (g q)) p := by
  unfold R
  exact (contDiffAt_const.sub (hg.pow 2)).sqrt (by linarith)

theorem cd_Qp {g k l : P4 → ℝ} {p : P4} (hg : ContDiffAt ℝ 4 g p) (hk : ContDiffAt ℝ 4 k p)
    (hl : ContDiffAt ℝ 4 l p) (h1 : g p ^ 2 < 1) (h2 : k p ^ 2 < 1) :
    ContDiffAt ℝ 4 (fun q => Qp (g q) (k q) (l q)) p := by
  unfold Qp
  exact (hg.mul hk).neg.add (((cd_R hg h1).mul (cd_R hk h2)).mul hl)

theorem cd_Qm {g k l : P4 → ℝ} {p : P4} (hg : ContDiffAt ℝ 4 g p) (hk : ContDiffAt ℝ 4 k p)
    (hl : ContDiffAt ℝ 4 l p) (h1 : g p ^ 2 < 1) (h2 : k p ^ 2 < 1) :
    ContDiffAt ℝ 4 (fun q => Qm (g q) (k q) (l q)) p := by
  unfold Qm
  exact (hg.mul hk).neg.sub (((cd_R hg h1).mul (cd_R hk h2)).mul hl)

include hf in
theorem cd_f {g : P4 → ℝ} {p : P4} (hg : ContDiffAt ℝ 4 g p) (h1 : g p < 1) :
    ContDiffAt ℝ 4 (fun q => f (g q)) p :=
  (hf (g p) h1).comp p hg

include hf in
theorem cd_Fc {p : P4} (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) :
    ContDiffAt ℝ 4 (Fc f) p := by
  have hp := hG.p1_pos
  have A := cd_hA hp; have B := cd_hB hp; have H := cd_hH hp; have Ee := cd_hE hp
  have C := cd_hC p; have S := cd_hS p
  have ua : hA p ^ 2 < 1 := by linarith [hG.ua]
  have ub : hB p ^ 2 < 1 := by linarith [hG.ub]
  have uh : hH p ^ 2 < 1 := by linarith [hG.uh]
  have ue : hE p ^ 2 < 1 := by linarith [hG.ue]
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have ah : hA p * hH p < 1 := by nlinarith [hG.ua, hG.uh]
  have be : hB p * hE p < 1 := by nlinarith [hG.ub, hG.ue]
  have q1 := Qp_lt_one pa pb hG.pc.le hG.c_le
  have q2 := Qp_lt_one pa pe hG.ps.le hG.s_le
  have q3 := Qp_lt_one ph pb hG.ps.le hG.s_le
  have q4 := Qp_lt_one ph pe hG.pc.le hG.c_le
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  have t1 : ContDiffAt ℝ 4 (fun q => f (hA q * hH q)) p := cd_f hf (A.mul H) ah
  have t2 : ContDiffAt ℝ 4 (fun q => f (hB q * hE q)) p := cd_f hf (B.mul Ee) be
  have t3 : ContDiffAt ℝ 4 (fun q => f (2 * hA q ^ 2 - 1)) p :=
    cd_f hf ((contDiffAt_const.mul (A.pow 2)).sub contDiffAt_const)
      (by show 2 * hA p ^ 2 - 1 < 1; linarith)
  have t4 : ContDiffAt ℝ 4 (fun q => f (2 * hB q ^ 2 - 1)) p :=
    cd_f hf ((contDiffAt_const.mul (B.pow 2)).sub contDiffAt_const)
      (by show 2 * hB p ^ 2 - 1 < 1; linarith)
  have t5 : ContDiffAt ℝ 4 (fun q => f (2 * hH q ^ 2 - 1)) p :=
    cd_f hf ((contDiffAt_const.mul (H.pow 2)).sub contDiffAt_const)
      (by show 2 * hH p ^ 2 - 1 < 1; linarith)
  have t6 : ContDiffAt ℝ 4 (fun q => f (2 * hE q ^ 2 - 1)) p :=
    cd_f hf ((contDiffAt_const.mul (Ee.pow 2)).sub contDiffAt_const)
      (by show 2 * hE p ^ 2 - 1 < 1; linarith)
  have s1 : ContDiffAt ℝ 4 (fun q => f (Qp (hA q) (hB q) (hC q))) p :=
    cd_f hf (cd_Qp A B C ua ub) q1
  have s2 : ContDiffAt ℝ 4 (fun q => f (Qm (hA q) (hB q) (hC q))) p :=
    cd_f hf (cd_Qm A B C ua ub) (by linarith)
  have s3 : ContDiffAt ℝ 4 (fun q => f (Qp (hA q) (hE q) (hS q))) p :=
    cd_f hf (cd_Qp A Ee S ua ue) q2
  have s4 : ContDiffAt ℝ 4 (fun q => f (Qm (hA q) (hE q) (hS q))) p :=
    cd_f hf (cd_Qm A Ee S ua ue) (by linarith)
  have s5 : ContDiffAt ℝ 4 (fun q => f (Qp (hH q) (hB q) (hS q))) p :=
    cd_f hf (cd_Qp H B S uh ub) q3
  have s6 : ContDiffAt ℝ 4 (fun q => f (Qm (hH q) (hB q) (hS q))) p :=
    cd_f hf (cd_Qm H B S uh ub) (by linarith)
  have s7 : ContDiffAt ℝ 4 (fun q => f (Qp (hH q) (hE q) (hC q))) p :=
    cd_f hf (cd_Qp H Ee C uh ue) q4
  have s8 : ContDiffAt ℝ 4 (fun q => f (Qm (hH q) (hE q) (hC q))) p :=
    cd_f hf (cd_Qm H Ee C uh ue) (by linarith)
  unfold Fc chord
  exact (((((((contDiffAt_const.mul t1).add (contDiffAt_const.mul t2)).add t3).add t4).add
    t5).add t6).add (contDiffAt_const.mul (((((((s1.add s2).add s3).add s4).add s5).add
    s6).add s7).add s8)))

end smooth

end Sphere.Work.M542
