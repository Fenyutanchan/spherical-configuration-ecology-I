import SphereWork.M529.First.Basic
import SphereAudit
import Mathlib.Topology.Order.Lattice

/-!
# M522：可行点向编码的定位

单位点组构成紧集。离编码形状至少 `r` 的单位点组上，两两内积的最大值连续且严格大于
`codeM`（否则由 M518 的唯一性，它与编码全等），故最大内积不超过 `codeM + η` 的构型都在
编码形状的 `r` 邻域内；再用 M520 的局部线性增长，商距离至多 `Cδ`，从而取到与编码逐点
相差至多 `Cδ` 的代表。约束极小与能量在全等下不变。
本文件改编自本人在 PR #826（M537）中的 `Local.lean` 与 `Equal.lean`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M529.First
open Sphere Sphere.Tasks

/-! ## 一般引理 -/

theorem inner_lt_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) : ⟪x, y⟫ < 1 := by
  have h := norm_sub_sq_real x y
  rw [hx, hy] at h
  have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  nlinarith

theorem MaxLe.mono {n : ℕ} {X : Points n} {M M' : ℝ} (h : MaxLe X M) (hM : M ≤ M') :
    MaxLe X M' := fun i j hij => (h i j hij).trans hM

/-- 不同下标的内积上界。 -/
theorem maxLe_ne {n : ℕ} {X : Points n} {M : ℝ} (h : MaxLe X M) {i j : Fin n} (hij : i ≠ j) :
    ⟪X i, X j⟫ ≤ M := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact h i j h1
  · rw [real_inner_comm]; exact h j i h1

theorem dist_shape_le {n : ℕ} (X Y : Points n) : dist (shape X) (shape Y) ≤ dist X Y := by
  rw [shape_dist_le_iff X Y dist_nonneg]
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  show ‖X i - Y i‖ ≤ dist X Y
  rw [← dist_eq_norm]
  exact dist_le_pi_dist X Y i

theorem cont_shape_dist {n : ℕ} (Z : Points n) :
    Continuous (fun X : Points n => dist (shape X) (shape Z)) := by
  have hL : LipschitzWith 1 (fun X : Points n => shape X) :=
    LipschitzWith.of_dist_le_mul fun X Y => by simpa using dist_shape_le X Y
  exact hL.continuous.dist continuous_const

theorem energy_shape (f : ℝ → ℝ) {n : ℕ} {X Y : Points n} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot, real_inner_comm x y])
    (fun Q x y => by simp [dot, Q.inner_map_map]) h

theorem capMin_shape {f : ℝ → ℝ} {M : ℝ} {n : ℕ} {X Y : Points n} (hX : capMin f M X)
    (h : shape X = shape Y) : capMin f M Y := by
  obtain ⟨Q, σ, hY⟩ := (shape_eq_iff Y X).mp h.symm
  obtain ⟨⟨hinj, hnorm⟩, hmax, hmin⟩ := hX
  refine ⟨⟨fun i j hij => ?_, fun i => by rw [hY, Q.norm_map, hnorm]⟩, ?_, ?_⟩
  · rw [hY, hY] at hij
    exact σ.injective (hinj (Q.injective hij))
  · intro i j hij
    rw [hY, hY, Q.inner_map_map]
    exact maxLe_ne hmax (σ.injective.ne hij.ne)
  · intro Z hZ hZM
    rw [← energy_shape f h]
    exact hmin Z hZ hZM

theorem shape_of_pts {n : ℕ} {X Y : Points n} (Q : O) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, Y i = Q (X (σ i))) : shape Y = shape X :=
  (shape_eq_iff Y X).mpr ⟨Q, σ, h⟩

/-! ## 最大内积 -/

def pairs7 : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 < p.2)

theorem pairs7_ne : pairs7.Nonempty := ⟨(0, 1), by decide⟩

/-- 两两内积的最大值。 -/
def gmax (X : Points 7) : ℝ := pairs7.sup' pairs7_ne (fun p => ⟪X p.1, X p.2⟫)

theorem gmax_cont : Continuous gmax := by
  unfold gmax
  apply Continuous.finset_sup'_apply
  intro p _
  fun_prop

theorem le_gmax (X : Points 7) {i j : Fin 7} (hij : i < j) : ⟪X i, X j⟫ ≤ gmax X :=
  Finset.le_sup' (fun p : Fin 7 × Fin 7 => ⟪X p.1, X p.2⟫) (show (i, j) ∈ pairs7 by
    simp [pairs7, hij])

theorem gmax_le {X : Points 7} {M : ℝ} (h : MaxLe X M) : gmax X ≤ M :=
  Finset.sup'_le _ _ fun p hp => h p.1 p.2 (by simpa [pairs7] using hp)

theorem maxLe_of_gmax {X : Points 7} {M : ℝ} (h : gmax X ≤ M) : MaxLe X M :=
  fun _ _ hij => (le_gmax X hij).trans h

theorem maxDot_le {X : Points 7} {M : ℝ} (h : MaxLe X M) : maxDot X ≤ M := by
  unfold maxDot
  have hne : (InnerValues X).Nonempty := ⟨⟪X 0, X 1⟫, 0, 1, by decide, rfl⟩
  apply csSup_le hne
  rintro t ⟨a, b, hab, rfl⟩
  exact h a b hab

/-- 内积不超过 `M < 1` 的单位点组两两不同。 -/
theorem inj_of_le {n : ℕ} {X : Points n} (hX : ∀ i, ‖X i‖ = 1) {M : ℝ} (hM : M < 1)
    (h : MaxLe X M) : Function.Injective X := by
  intro i j hij
  by_contra hne
  have := maxLe_ne h hne
  rw [hij, real_inner_self_eq_norm_sq, hX j] at this
  linarith

/-! ## 定位 -/

/-- 最大内积接近 `codeM` 的构型在编码形状附近。 -/
theorem near_code (hM518 : M518) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : Points 7, Configuration X → MaxLe X (codeM + η) →
      dist (shape X) (shape optSeven) < r := by
  set K : Set (Points 7) := {X | ∀ i, ‖X i‖ = 1} with hKdef
  have hK : IsCompact K := by
    have : K = Set.pi Set.univ (fun _ => Metric.sphere (0 : E) 1) := by
      ext X; simp [K]
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_sphere 0 1
  set S := K ∩ {X | r ≤ dist (shape X) (shape optSeven)} with hSdef
  have hS : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const (cont_shape_dist optSeven))
  have hm1 : codeM < 1 := by linarith [m_bounds.2]
  by_cases hne : S.Nonempty
  · obtain ⟨X0, hX0, hmin⟩ := hS.exists_isMinOn hne gmax_cont.continuousOn
    have hgt : codeM < gmax X0 := by
      by_contra hle
      have hML : MaxLe X0 codeM := maxLe_of_gmax (not_lt.mp hle)
      have hcfg : Configuration X0 := ⟨inj_of_le hX0.1 hm1 hML, hX0.1⟩
      have h1 := hM518.2.2 X0 hcfg
      have heq : maxDot X0 = codeM := le_antisymm (maxDot_le hML) h1.1
      have hsh := h1.2.mp heq
      have := hX0.2
      simp only [Set.mem_ofPred_eq, hsh, dist_self] at this
      linarith
    refine ⟨(gmax X0 - codeM) / 2, by linarith, fun X hX hML => ?_⟩
    by_contra hcon
    have hXS : X ∈ S := ⟨hX.2, not_lt.mp hcon⟩
    have h1 : gmax X0 ≤ gmax X := hmin hXS
    have h2 := gmax_le hML
    linarith
  · refine ⟨1, one_pos, fun X hX _ => ?_⟩
    by_contra hcon
    exact hne ⟨X, hX.2, not_lt.mp hcon⟩

/-- 可行构型有与编码逐点相差至多 `Cδ` 的代表。 -/
theorem localize (hM518 : M518) (hM520 : M520) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 7, Configuration X → MaxLe X (codeM + δ) →
      ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7), ∀ i, ‖optSeven i - Q (X (σ i))‖ ≤ C * δ := by
  obtain ⟨C, r, hC, hr, hgrow⟩ := hM520.2
  obtain ⟨η, hη, hnear⟩ := near_code hM518 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ X hX hML
  have hd := hnear X hX (MaxLe.mono hML (by linarith [hδ.2]))
  obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff X optSeven dist_nonneg).mp le_rfl
  set Y : Points 7 := fun i => Q.symm (X (σ.symm i)) with hYdef
  have hY : Configuration Y := by
    refine ⟨fun i j hij => ?_, fun i => by simp [hYdef, hX.2]⟩
    have := Q.symm.injective hij
    exact σ.symm.injective (hX.1 this)
  have hYd : dist optSeven Y < r := by
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun i => ?_) hd
    rw [dist_comm]
    show dist (Q.symm (X (σ.symm i))) (optSeven i) ≤ _
    rw [← Q.isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply, dist_eq_norm]
    have := hQ (σ.symm i)
    simpa only [Equiv.apply_symm_apply] using this
  have hYM : MaxLe Y (codeM + δ) := by
    intro i j hij
    show ⟪Q.symm (X (σ.symm i)), Q.symm (X (σ.symm j))⟫ ≤ _
    rw [LinearIsometryEquiv.inner_map_map]
    exact maxLe_ne hML (σ.symm.injective.ne hij.ne)
  have hg := hgrow Y hY hYd
  have hmd := maxDot_le hYM
  have hsY : shape Y = shape X := by
    rw [shape_eq_iff]
    exact ⟨Q.symm, σ.symm, fun i => rfl⟩
  have hfin : dist (shape optSeven) (shape X) ≤ C * δ := by
    rw [← hsY]
    calc dist (shape optSeven) (shape Y) ≤ C * (maxDot Y - codeM) := hg
      _ ≤ C * δ := by gcongr; linarith
  exact (shape_dist_le_iff optSeven X (mul_pos hC hδ.1).le).mp hfin

end Sphere.Work.M529.First
