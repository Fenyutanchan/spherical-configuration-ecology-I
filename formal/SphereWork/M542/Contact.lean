import SphereWork.M542.GSigns

/-!
# M542：由截面数据得到正接触

对 `ring8` 点组与乘子矩阵 `wfull`：截面上三个方向的驻点式给出全空间驻点；
步距二乘子为正、近端乘子在活跃边上为正而在非活跃边上为零，给出乘子的符号条件；
偶部截面速度与奇部切向场上二次型的正性给出核上的正曲率。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 正接触的组装。 -/
theorem contact_of {f : ℝ → ℝ} {a b h e c s M m12 m23 m34 : ℝ} (hG : Good a b h e c s)
    (hah : a * h = M) (hbe : b * e = M) (h0 : Qp a b c < M)
    (h12 : (Qp h b s = M ∧ 0 < m12) ∨ (Qp h b s < M ∧ m12 = 0))
    (h23 : (Qp h e c = M ∧ 0 < m23) ∨ (Qp h e c < M ∧ m23 = 0))
    (h34 : (Qp a e s = M ∧ 0 < m34) ∨ (Qp a e s < M ∧ m34 = 0))
    (hx : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e (1 / 2) (1 / 2)) (dφv 0)) = 0)
    (hy : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e (1 / 2) (-(1 / 2))) (dφv 0)) = 0)
    (hψ : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e 0 0) (dφv 1)) = 0)
    (hA : 0 < wA0 f (ring8 a b h e c s) M m34 ∧ 0 < wA1 f (ring8 a b h e c s) M m34 ∧
      0 < wB0 f (ring8 a b h e c s) M m12 ∧ 0 < wB1 f (ring8 a b h e c s) M m12)
    (hE : ∀ wu wv wψ : ℝ,
      (⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M → d12 b h c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M → d23 h e c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 3, ring8 a b h e c s 4⟫ = M → d34 a e c s wu wv wψ = 0) →
      phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) = 0 ∨
        0 < qform f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
          (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)))
    (hO : ∀ u : Points 8, Tangent (ring8 a b h e c s) u → (∀ i, u (i + 4) = -tau (u i)) →
      u 0 = 0 → (∀ k, edgeD (ring8 a b h e c s) u k (k + 2) = 0) →
      u = 0 ∨ 0 < qform f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34) u) :
    positiveContact (ring8 a b h e c s) M f := by
  set Z := ring8 a b h e c s with hZdef
  set W := wfull f Z M m12 m23 m34 with hWdef
  have hM : 0 < M := hG.M_pos hah
  have hWsym : ∀ i j, W i j = W j i := wfull_symm f Z M m12 m23 m34
  have hWs : ∀ i j, W (i + 4) (j + 4) = W i j := wfull_shift f Z M m12 m23 m34
  have hWM : ∀ i j, i < j → W i j ≠ 0 → ⟪Z i, Z j⟫ = M :=
    wmat_WM hG hah hbe
      (fun hm => by rcases h12 with ⟨h, -⟩ | ⟨-, h⟩; exact h; exact absurd h hm)
      (fun hm => by rcases h23 with ⟨h, -⟩ | ⟨-, h⟩; exact h; exact absurd h hm)
      (fun hm => by rcases h34 with ⟨h, -⟩ | ⟨-, h⟩; exact h; exact absurd h hm)
  have hWpos : ∀ i j, i < j → ⟪Z i, Z j⟫ = M → 0 < W i j :=
    wmat_pos hG hM hA h0
      (by rcases h12 with ⟨-, h⟩ | ⟨h, -⟩; exact Or.inr h; exact Or.inl h)
      (by rcases h23 with ⟨-, h⟩ | ⟨h, -⟩; exact Or.inr h; exact Or.inl h)
      (by rcases h34 with ⟨-, h⟩ | ⟨h, -⟩; exact Or.inr h; exact Or.inl h)
  have hpar := stat_ring hG hah hbe hx hy hψ
  have hpar' : ∀ i, ∀ t : E, ⟪Z i, t⟫ = 0 → ⟪t, force Z (cc f Z W) i⟫ = 0 := by
    intro i t ht
    have ht' : ⟪t, ring8 a b h e c s i⟫ = 0 := by rw [real_inner_comm]; exact ht
    rw [hpar i, real_inner_smul_right, ht', mul_zero]
  refine ⟨W, fun i j hij => ⟨hWpos i j hij, fun hne => ?_⟩, fun v hv => ?_,
    fun v hv hrot hact => ?_⟩
  · by_contra hW0
    exact hne (hWM i j hij hW0)
  · exact lagr1_zero f Z W hWsym hpar' v hv
  · exact second_pos hG hah hbe hWsym hWs hWM hpar hE hO v hv hrot hact

end Sphere.Work.M542
