import SphereWork.M542.CurveDer

/-!
# M542：沿 `v` 的各阶偏导数

对 `ℝ × ℝ` 上的函数 `G`，记 `vd G (M, v) = DG(M, v)(0, 1)` 为沿第二个坐标的偏导数，
`vdn k G` 为其 `k` 次迭代。若 `G` 在开集 `U` 上 `n` 阶连续可微，则 `vd G` 在 `U` 上
`n - 1` 阶连续可微，且 `v ↦ vdn k G (M, v)` 的导数是 `vdn (k+1) G (M, v)`；于是
`v ↦ G (M, v)` 的 `k` 阶迭代导数就是 `vdn k G (M, v)`。若 `G` 关于 `v` 为偶函数，
则奇数阶偏导数在 `v = 0` 处为零。
本文件复制自本人已合并的 `SphereWork/M541/C/Line.lean`（PR #837）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 沿第二个坐标的偏导数。 -/
def vd (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (0, 1)

/-- 沿第二个坐标的 `k` 阶偏导数。 -/
def vdn : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, G => G
  | k + 1, G => vd (vdn k G)

theorem vdn_zero (G : ℝ × ℝ → ℝ) : vdn 0 G = G := rfl
theorem vdn_succ (k : ℕ) (G : ℝ × ℝ → ℝ) : vdn (k + 1) G = vd (vdn k G) := rfl

section line
variable {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}

theorem vd_contDiffOn {m n : WithTop ℕ∞} (hG : ContDiffOn ℝ n G U) (hU : IsOpen U)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (vd G) U :=
  (hG.fderiv_of_isOpen hU hmn).clm_apply contDiffOn_const

theorem slice_hasDerivAt (M t : ℝ) :
    HasDerivAt (fun v : ℝ => ((M, v) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t M).prodMk (hasDerivAt_id t)

theorem slice_open (hU : IsOpen U) (M : ℝ) : IsOpen {v : ℝ | ((M, v) : ℝ × ℝ) ∈ U} :=
  hU.preimage (continuous_const.prodMk continuous_id)

theorem vd_hasDerivAt {n : WithTop ℕ∞} (hG : ContDiffOn ℝ n G U) (hU : IsOpen U) (hn : n ≠ 0)
    {M t : ℝ} (h : ((M, t) : ℝ × ℝ) ∈ U) :
    HasDerivAt (fun v => G (M, v)) (vd G (M, t)) t := by
  have hd : DifferentiableAt ℝ G (M, t) :=
    (hG.contDiffAt (hU.mem_nhds h)).differentiableAt hn
  exact hd.hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt M t)

/-- 迭代导数的一步。 -/
theorem iter_step {g : ℝ → ℝ} {k : ℕ} {A B : ℝ × ℝ → ℝ} (hU : IsOpen U) {M : ℝ}
    (hk : ∀ t, ((M, t) : ℝ × ℝ) ∈ U → iteratedDeriv k g t = A (M, t))
    (hd : ∀ t, ((M, t) : ℝ × ℝ) ∈ U → HasDerivAt (fun v => A (M, v)) (B (M, t)) t)
    {t : ℝ} (ht : ((M, t) : ℝ × ℝ) ∈ U) : iteratedDeriv (k + 1) g t = B (M, t) := by
  have hev : iteratedDeriv k g =ᶠ[𝓝 t] fun v => A (M, v) := by
    filter_upwards [(slice_open hU M).mem_nhds ht] with v hv using hk v hv
  rw [iteratedDeriv_succ, hev.deriv_eq]
  exact (hd t ht).deriv

/-- 四阶连续可微时的各阶偏导数。 -/
structure Smooth4 (G : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen U
  c0 : ContDiffOn ℝ 4 G U

theorem Smooth4.c1 (h : Smooth4 G U) : ContDiffOn ℝ 3 (vdn 1 G) U :=
  vd_contDiffOn h.c0 h.isOpen (by norm_num)

theorem Smooth4.c2 (h : Smooth4 G U) : ContDiffOn ℝ 2 (vdn 2 G) U :=
  vd_contDiffOn h.c1 h.isOpen (by norm_num)

theorem Smooth4.c3 (h : Smooth4 G U) : ContDiffOn ℝ 1 (vdn 3 G) U :=
  vd_contDiffOn h.c2 h.isOpen (by norm_num)

theorem Smooth4.c4 (h : Smooth4 G U) : ContinuousOn (vdn 4 G) U :=
  (vd_contDiffOn (m := 0) h.c3 h.isOpen (by norm_num)).continuousOn

theorem Smooth4.d0 (h : Smooth4 G U) {M t : ℝ} (ht : ((M, t) : ℝ × ℝ) ∈ U) :
    HasDerivAt (fun v => vdn 0 G (M, v)) (vdn 1 G (M, t)) t :=
  vd_hasDerivAt h.c0 h.isOpen (by norm_num) ht

theorem Smooth4.d1 (h : Smooth4 G U) {M t : ℝ} (ht : ((M, t) : ℝ × ℝ) ∈ U) :
    HasDerivAt (fun v => vdn 1 G (M, v)) (vdn 2 G (M, t)) t :=
  vd_hasDerivAt h.c1 h.isOpen (by norm_num) ht

theorem Smooth4.d2 (h : Smooth4 G U) {M t : ℝ} (ht : ((M, t) : ℝ × ℝ) ∈ U) :
    HasDerivAt (fun v => vdn 2 G (M, v)) (vdn 3 G (M, t)) t :=
  vd_hasDerivAt h.c2 h.isOpen (by norm_num) ht

theorem Smooth4.d3 (h : Smooth4 G U) {M t : ℝ} (ht : ((M, t) : ℝ × ℝ) ∈ U) :
    HasDerivAt (fun v => vdn 3 G (M, v)) (vdn 4 G (M, t)) t :=
  vd_hasDerivAt h.c3 h.isOpen (by norm_num) ht

/-- 沿 `v` 的迭代导数等于偏导数。 -/
theorem Smooth4.iter (h : Smooth4 G U) {M : ℝ} :
    ∀ k ≤ 4, ∀ t, ((M, t) : ℝ × ℝ) ∈ U →
      iteratedDeriv k (fun v => G (M, v)) t = vdn k G (M, t) := by
  have s0 : ∀ t, ((M, t) : ℝ × ℝ) ∈ U →
      iteratedDeriv 0 (fun v => G (M, v)) t = vdn 0 G (M, t) := fun t _ => rfl
  have s1 := fun t (ht : ((M, t) : ℝ × ℝ) ∈ U) =>
    iter_step h.isOpen s0 (fun t ht => h.d0 ht) ht
  have s2 := fun t (ht : ((M, t) : ℝ × ℝ) ∈ U) =>
    iter_step h.isOpen s1 (fun t ht => h.d1 ht) ht
  have s3 := fun t (ht : ((M, t) : ℝ × ℝ) ∈ U) =>
    iter_step h.isOpen s2 (fun t ht => h.d2 ht) ht
  have s4 := fun t (ht : ((M, t) : ℝ × ℝ) ∈ U) =>
    iter_step h.isOpen s3 (fun t ht => h.d3 ht) ht
  intro k hk
  interval_cases k
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4

/-- 偶函数的奇数阶偏导数在 `v = 0` 处为零。 -/
theorem Smooth4.odd_zero (h : Smooth4 G U) {M : ℝ} (h0 : ((M, 0) : ℝ × ℝ) ∈ U)
    (heven : ∀ᶠ v in 𝓝 (0 : ℝ), G (M, -v) = G (M, v)) {k : ℕ} (hk : k ≤ 4) (hodd : Odd k) :
    vdn k G (M, 0) = 0 := by
  have hev : (fun v => G (M, v)) =ᶠ[𝓝 (0 : ℝ)] fun v => G (M, -v) :=
    heven.mono fun v hv => hv.symm
  have h1 := (hev.iteratedDeriv k).eq_of_nhds
  rw [iteratedDeriv_comp_neg k (fun v => G (M, v)) 0, neg_zero, hodd.neg_one_pow,
    smul_eq_mul] at h1
  have h2 : iteratedDeriv k (fun v => G (M, v)) 0 = 0 := by linarith
  rw [← h.iter k hk 0 h0]
  exact h2

end line

end Sphere.Work.M542
