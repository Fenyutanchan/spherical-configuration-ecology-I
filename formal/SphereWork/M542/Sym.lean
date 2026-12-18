import SphereWork.M542.Good
import SphereAudit

/-!
# M542：三参数的对称

`inHalf M u v ψ` 在 `(u, v, ψ) ↦ (v, u, ψ)`（绕 `θ/2` 方向水平轴的半转）、
`(u, v, ψ) ↦ (-u, -v, ψ)`（绕竖轴转 `-π/2`）与 `(u, v, ψ) ↦ (u, -v, -ψ)`（关于 `xz` 平面的反射）
下全等；约束极小性与能量都只依赖全等类。
本文件取自本人在 PR #820（M538）中的 `Sym.lean`，把用到的下标置换直接写出。
本文件复制自本人已合并的 `SphereWork/M539/` 同名文件（PR #821）。
本文件复制自本人已合并的 `SphereWork/M541/C/Sym.lean`（PR #837）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem diagFun_xyz (ε δ x y z : ℝ) : diagFun ε δ (xyz x y z) = xyz (ε * x) (δ * y) z := rfl

theorem hturnFun_xyz (c s x y z : ℝ) :
    hturnFun c s (xyz x y z) = xyz (c * x + s * y) (s * x - c * y) (-z) := rfl

theorem rotFun_xyz (c s x y z : ℝ) :
    rotFun c s (xyz x y z) = xyz (c * x - s * y) (s * x + c * y) z := rfl

/-! ## 下标置换 -/

/-- 对合给出的置换。 -/
def invPerm (f : Fin 8 → Fin 8) (hf : ∀ i, f (f i) = i) : Equiv.Perm (Fin 8) := ⟨f, f, hf, hf⟩

def pSwap : Fin 8 → Fin 8 := ![1, 0, 7, 6, 5, 4, 3, 2]
def pRefl : Fin 8 → Fin 8 := ![0, 7, 6, 5, 4, 3, 2, 1]

theorem pSwap_inv (i : Fin 8) : pSwap (pSwap i) = i := by revert i; decide
theorem pRefl_inv (i : Fin 8) : pRefl (pRefl i) = i := by revert i; decide

def perm2 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 4, 5, 6, 7, 0, 1]
  invFun := ![6, 7, 0, 1, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

/-! ## 三个对称 -/

theorem swap_pts {a b h e c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (i : Fin 8) :
    ring8 b a e h c s i = hturnFun c s (ring8 a b h e c s (pSwap i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [pSwap, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    hturnFun_xyz] <;>
  refine xyz_ext ?_ ?_ ?_ <;>
  first
  | ring1
  | linear_combination (-R a) * hcs
  | linear_combination (-R b) * hcs
  | linear_combination (-R h) * hcs
  | linear_combination (-R e) * hcs
  | linear_combination R a * hcs
  | linear_combination R b * hcs
  | linear_combination R h * hcs
  | linear_combination R e * hcs

theorem neg_pts {a b h e c s : ℝ} (i : Fin 8) :
    ring8 h e a b c s i = rotFun 0 (-1) (ring8 a b h e c s (perm2 i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [perm2, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    rotFun_xyz]

theorem refl_pts {a b h e c s : ℝ} (i : Fin 8) :
    ring8 a e h b s c i = diagFun 1 (-1) (ring8 a b h e c s (pRefl i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [pRefl, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    diagFun_xyz]

theorem shape_of_pts {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (h : ∀ i, Y i = Q (X (σ i))) : shape Y = shape X :=
  (shape_eq_iff Y X).mpr ⟨Q, σ, h⟩

theorem shape_swap (M u v ψ : ℝ) : shape (inHalf M v u ψ) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8]
  exact shape_of_pts (hturnO (Real.cos_sq_add_sin_sq _)) (invPerm pSwap pSwap_inv)
    (swap_pts (Real.cos_sq_add_sin_sq _))

theorem shape_neg (M u v ψ : ℝ) : shape (inHalf M (-u) (-v) ψ) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8, neg_neg, neg_neg]
  exact shape_of_pts (rotO (c := 0) (s := -1) (by norm_num)) perm2 neg_pts

theorem shape_refl (M u v ψ : ℝ) : shape (inHalf M u (-v) (-ψ)) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8, neg_neg]
  have hc : Real.cos (Real.pi / 4 + -ψ) = Real.sin (Real.pi / 4 + ψ) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hs : Real.sin (Real.pi / 4 + -ψ) = Real.cos (Real.pi / 4 + ψ) := by
    rw [← Real.sin_pi_div_two_sub]; ring_nf
  rw [hc, hs]
  exact shape_of_pts (diagO (Or.inl rfl) (Or.inr rfl)) (invPerm pRefl pRefl_inv) refl_pts

/-! ## 只依赖全等类 -/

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
    have hne : σ i ≠ σ j := σ.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hmax _ _ h1
    · rw [real_inner_comm]; exact hmax _ _ h1
  · intro Z hZ hZM
    rw [← energy_shape f h]
    exact hmin Z hZ hZM

end Sphere.Work.M542
