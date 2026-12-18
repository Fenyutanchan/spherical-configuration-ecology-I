import SphereWork.M542.SliceEq

/-!
# M542：核上二阶型的正性（一般框架）

在 `ring8` 点组处，设合力都平行于对应的点、乘子矩阵对称且在平移 4 下不变。
活跃边微分全为零的切向量 `v` 分解为半转下的偶部与奇部，两者都仍在核中，二次型按偶奇相加。
偶部是截面速度加竖轴旋转，二次型只依赖截面速度；奇部减去一个使第 0 点速度为零的奇旋转，
二次型不变。于是只要截面速度上的二次型（在近端约束的核中）为正或速度为零，
且奇、零起点、步距二核中的切向场上二次型为正或场为零，便得到 `v` 为旋转或二次型为正。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 奇旋转 -/

/-- 绕水平轴的旋转：`α e_x × p + β e_y × p`。 -/
def rotOdd (α β : ℝ) : E →ₗ[ℝ] E where
  toFun p := xyz (β * p 2) (-(α * p 2)) (α * p 1 - β * p 0)
  map_add' x y := by ext k; fin_cases k <;> simp [xyz] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [xyz] <;> ring

theorem rotOdd_skew (α β : ℝ) (x y : E) : ⟪rotOdd α β x, y⟫ + ⟪x, rotOdd α β y⟫ = 0 := by
  simp only [rotOdd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ip, ip]; simp [xyz]; ring

theorem rotOdd_tau (α β : ℝ) (x : E) : rotOdd α β (tau x) = -tau (rotOdd α β x) := by
  simp only [rotOdd, LinearMap.coe_mk, AddHom.coe_mk, tau]
  ext k; fin_cases k <;> simp [xyz]; ring

/-- 第 0 点的切向量可由奇旋转实现。 -/
theorem rotOdd_hit {a : ℝ} (ha : a ≠ 0) {r0 : ℝ} {t : E} (ht : ⟪xyz r0 0 a, t⟫ = 0) :
    rotOdd (-(t 1) / a) (t 0 / a) (xyz r0 0 a) = t := by
  rw [ip] at ht
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at ht
  simp only [rotOdd, LinearMap.coe_mk, AddHom.coe_mk, xyz_apply0, xyz_apply1, xyz_apply2]
  ext k; fin_cases k
  · simp [xyz]; field_simp
  · simp [xyz]; field_simp
  · simp [xyz]; field_simp; linarith

/-! ## 半转的作用 -/

/-- 切向场在半转下的像。 -/
def hT (v : Points 8) : Points 8 := fun i => tau (v (i + 4))

theorem hT_hT (v : Points 8) : hT (hT v) = v := by
  funext i; simp only [hT, tau_tau]; congr 1
  rw [add_assoc, show (4 : Fin 8) + 4 = 0 from rfl, add_zero]

section half
variable {Z : Points 8} (hZ : ∀ i, Z (i + 4) = tau (Z i))
include hZ

theorem hT_tangent {v : Points 8} (hv : Tangent Z v) : Tangent Z (hT v) := by
  intro i
  simp only [hT]
  rw [← inner_tau, tau_tau, ← hZ]
  exact hv (i + 4)

theorem hT_edgeD (v : Points 8) (i j : Fin 8) : edgeD Z (hT v) i j = edgeD Z v (i + 4) (j + 4) := by
  unfold edgeD hT
  rw [hZ, hZ, ← inner_tau (v (i + 4)), tau_tau, ← inner_tau (Z i), tau_tau]

end half

/-! ## 偶奇分解 -/

section split
variable {Z : Points 8} {M : ℝ}

/-- 核中的切向量分解为核中的偶部与奇部。 -/
theorem half_split (hZ : ∀ i, Z (i + 4) = tau (Z i)) {v : Points 8} (hv : Tangent Z v)
    (hact : ∀ i j, ⟪Z i, Z j⟫ = M → edgeD Z v i j = 0) :
    ∃ ve vo : Points 8, v = ve + vo ∧ (∀ i, ve (i + 4) = tau (ve i)) ∧
      (∀ i, vo (i + 4) = -tau (vo i)) ∧ Tangent Z ve ∧ Tangent Z vo ∧
      (∀ i j, ⟪Z i, Z j⟫ = M → edgeD Z ve i j = 0) ∧
      (∀ i j, ⟪Z i, Z j⟫ = M → edgeD Z vo i j = 0) := by
  have hTk : ∀ i j, ⟪Z i, Z j⟫ = M → edgeD Z (hT v) i j = 0 := by
    intro i j hM
    rw [hT_edgeD hZ]
    apply hact
    rw [hZ, hZ, inner_tau, hM]
  have h44 : ∀ i : Fin 8, i + 4 + 4 = i := fun i => by
    rw [add_assoc, show (4 : Fin 8) + 4 = 0 from rfl, add_zero]
  refine ⟨(1 / 2 : ℝ) • (v + hT v), (1 / 2 : ℝ) • (v - hT v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← smul_add, show v + hT v + (v - hT v) = (2 : ℝ) • v by rw [two_smul]; abel,
      smul_smul]
    norm_num
  · intro i
    simp only [Pi.smul_apply, Pi.add_apply, hT, tau_smul, tau_add, tau_tau]
    rw [h44, add_comm (v (i + 4))]
  · intro i
    simp only [Pi.smul_apply, Pi.sub_apply, hT, tau_smul, tau_sub, tau_tau]
    rw [h44, ← smul_neg, neg_sub]
  · intro i; simp only [Pi.smul_apply, Pi.add_apply, inner_smul_right, inner_add_right,
      hv i, hT_tangent hZ hv i]; ring
  · intro i; simp only [Pi.smul_apply, Pi.sub_apply, inner_smul_right, inner_sub_right,
      hv i, hT_tangent hZ hv i]; ring
  · intro i j hM
    rw [edgeD_smul, edgeD_add, hact i j hM, hTk i j hM]; ring
  · intro i j hM
    rw [edgeD_smul, edgeD_sub, hact i j hM, hTk i j hM]; ring

end split

/-! ## 奇部的规范化 -/

section oddnorm
variable {a b h e c s : ℝ}

/-- 奇切向场减去一个奇旋转后第 0 点速度为零。 -/
theorem odd_normalize (hG : Good a b h e c s) {vo : Points 8}
    (hvo : Tangent (ring8 a b h e c s) vo) (hodd : ∀ i, vo (i + 4) = -tau (vo i)) :
    ∃ r : Points 8, Rotational (ring8 a b h e c s) r ∧ Tangent (ring8 a b h e c s) (vo - r) ∧
      (∀ i, (vo - r) (i + 4) = -tau ((vo - r) i)) ∧ (vo - r) 0 = 0 := by
  set Z := ring8 a b h e c s with hZdef
  have hZs : ∀ i, Z (i + 4) = tau (Z i) := ring8_sym a b h e c s
  have hZ0 : Z 0 = xyz (R a) 0 a := rfl
  have ht0 : ⟪xyz (R a) 0 a, vo 0⟫ = 0 := by rw [← hZ0]; exact hvo 0
  set Ao := rotOdd (-(vo 0 1) / a) (vo 0 0 / a) with hAo
  refine ⟨fun i => Ao (Z i), ⟨Ao, rotOdd_skew _ _, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro i
    have hs := rotOdd_skew (-(vo 0 1) / a) (vo 0 0 / a) (Z i) (Z i)
    have hc : ⟪rotOdd (-(vo 0 1) / a) (vo 0 0 / a) (Z i), Z i⟫ =
        ⟪Z i, rotOdd (-(vo 0 1) / a) (vo 0 0 / a) (Z i)⟫ := real_inner_comm _ _
    have h1 : ⟪Z i, Ao (Z i)⟫ = 0 := by rw [hAo]; linarith
    simp only [Pi.sub_apply, inner_sub_right, hvo i, h1, sub_zero]
  · intro i
    simp only [Pi.sub_apply, hodd, hZs, hAo, rotOdd_tau, tau_sub]
    abel
  · simp only [Pi.sub_apply, hZ0, hAo]
    rw [rotOdd_hit hG.pa.ne' ht0, sub_self]

theorem ring8_A {M : ℝ} (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M) (k : Fin 8) :
    ⟪ring8 a b h e c s k, ring8 a b h e c s (k + 2)⟫ = M := by
  rw [hG.ip]; fin_cases k <;> simp [tab, hah, hbe]

end oddnorm

/-! ## 一般定理 -/

section main
variable {f : ℝ → ℝ} {a b h e c s M : ℝ} {W : Fin 8 → Fin 8 → ℝ}

theorem qform_zero (f : ℝ → ℝ) (Z : Points 8) (W : Fin 8 → Fin 8 → ℝ) : qform f Z W 0 = 0 := by
  have := qform_smul f Z W 0 0; simp at this; linarith

theorem rot_add {Z u v : Points 8} (hu : Rotational Z u) (hv : Rotational Z v) :
    Rotational Z (u + v) := by
  obtain ⟨A1, hA1, hA1z⟩ := hu
  obtain ⟨A2, hA2, hA2z⟩ := hv
  refine ⟨A1 + A2, fun x y => ?_, fun i => ?_⟩
  · simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    linarith [hA1 x y, hA2 x y]
  · simp only [Pi.add_apply, LinearMap.add_apply, hA1z i, hA2z i]

theorem rot_smul {Z u : Points 8} (r : ℝ) (hu : Rotational Z u) : Rotational Z (r • u) := by
  obtain ⟨A, hA, hAz⟩ := hu
  refine ⟨r • A, fun x y => ?_, fun i => ?_⟩
  · simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_add, hA, mul_zero]
  · simp [hAz i]

theorem pos_combine {P Q : Prop} {x y : ℝ} (hP : P ∨ 0 < x) (hQ : Q ∨ 0 < y)
    (hPQ : P → Q → False) (hx : P → x = 0) (hy : Q → y = 0) : 0 < x + y := by
  rcases hP with hp | hp <;> rcases hQ with hq | hq
  · exact (hPQ hp hq).elim
  · rw [hx hp, zero_add]; exact hq
  · rw [hy hq, add_zero]; exact hp
  · exact add_pos hp hq

/-- 核上二阶型为正的一般框架。 -/
theorem second_pos (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (hW : ∀ i j, W i j = W j i) (hWs : ∀ i j, W (i + 4) (j + 4) = W i j)
    (hWM : ∀ i j, i < j → W i j ≠ 0 → ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = M)
    (hpar : ∀ i, force (ring8 a b h e c s) (cc f (ring8 a b h e c s) W) i =
      ⟪force (ring8 a b h e c s) (cc f (ring8 a b h e c s) W) i, ring8 a b h e c s i⟫ •
        ring8 a b h e c s i)
    (hE : ∀ wu wv wψ : ℝ,
      (⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = M → d12 b h c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 2, ring8 a b h e c s 3⟫ = M → d23 h e c s wu wv wψ = 0) →
      (⟪ring8 a b h e c s 3, ring8 a b h e c s 4⟫ = M → d34 a e c s wu wv wψ = 0) →
      phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) = 0 ∨
        0 < qform f (ring8 a b h e c s) W (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)))
    (hO : ∀ u : Points 8, Tangent (ring8 a b h e c s) u → (∀ i, u (i + 4) = -tau (u i)) →
      u 0 = 0 → (∀ k, edgeD (ring8 a b h e c s) u k (k + 2) = 0) →
      u = 0 ∨ 0 < qform f (ring8 a b h e c s) W u) :
    ∀ v, Tangent (ring8 a b h e c s) v → ¬ Rotational (ring8 a b h e c s) v →
      (∀ i j, i < j → ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = M →
        edgeD (ring8 a b h e c s) v i j = 0) →
      0 < lagr2 f (ring8 a b h e c s) W M v := by
  set Z := ring8 a b h e c s with hZdef
  intro v hv hrot hact
  have hZs : ∀ i, Z (i + 4) = tau (Z i) := ring8_sym a b h e c s
  have hn : ∀ i, ‖Z i‖ = 1 := hG.norm
  rw [lagr2_eq f Z W hWM]
  have hact' : ∀ i j, ⟪Z i, Z j⟫ = M → edgeD Z v i j = 0 := by
    intro i j hM
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hact i j hij hM
    · exfalso
      have h1 : ⟪Z i, Z i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn i, one_pow]
      have := hG.M_lt hah
      linarith
    · rw [edgeD_symm]; rw [real_inner_comm] at hM; exact hact j i hij hM
  obtain ⟨ve, vo, hsplit, ve_even, vo_odd, ve_tan, vo_tan, ve_ker, vo_ker⟩ :=
    half_split hZs hv hact'
  have hq : qform f Z W v = qform f Z W ve + qform f Z W vo := by
    rw [hsplit, qform_add, bform_even_odd hZs hWs hW ve_even vo_odd]; ring
  have Ak := ring8_A hG hah hbe
  -- 偶部
  obtain ⟨wu, wv, wψ, ρ, hved⟩ := even_kernel hG ve_tan ve_even (ve_ker 0 2 (Ak 0))
    (ve_ker 2 4 (Ak 2)) (ve_ker 1 3 (Ak 1)) (ve_ker 3 5 (Ak 3))
  have hrz : Rotational Z (rz Z) := rz_rot Z
  have hρrot : Rotational Z (ρ • rz Z) := rot_smul ρ hrz
  have hqe : qform f Z W ve = qform f Z W (phi Z (dzv a b h e wu wv) (dφv wψ)) := by
    rw [hved, qform_add_rot hW hpar _ _ hρrot]
  have hrows : ∀ i j, ⟪Z i, Z j⟫ = M →
      edgeD Z (phi Z (dzv a b h e wu wv) (dφv wψ)) i j = 0 := by
    intro i j hM
    have := ve_ker i j hM
    rw [hved, edgeD_add, edgeD_smul, rot_edgeD hrz, mul_zero, add_zero] at this
    exact this
  have hb1 : b ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : h ^ 2 < 1 := by linarith [hG.uh]
  have he1 : e ^ 2 < 1 := by linarith [hG.ue]
  have ha1 : a ^ 2 < 1 := by linarith [hG.ua]
  have hEv := hE wu wv wψ (fun hM => by rw [← edge12 hb1 hh1]; exact hrows 1 2 hM)
    (fun hM => by rw [← edge23 hh1 he1]; exact hrows 2 3 hM)
    (fun hM => by rw [← edge34 ha1 he1]; exact hrows 3 4 hM)
  -- 奇部
  obtain ⟨r, rrot, u_tan, u_odd, u0⟩ := odd_normalize hG vo_tan vo_odd
  have u_A : ∀ k, edgeD Z (vo - r) k (k + 2) = 0 := by
    intro k
    rw [edgeD_sub, vo_ker k (k + 2) (Ak k), rot_edgeD rrot, sub_zero]
  have hqo : qform f Z W vo = qform f Z W (vo - r) := by
    have : vo = (vo - r) + r := by rw [sub_add_cancel]
    conv_lhs => rw [this]
    rw [qform_add_rot hW hpar _ _ rrot]
  have hOu := hO (vo - r) u_tan u_odd u0 u_A
  rw [hq, hqe, hqo]
  refine pos_combine hEv hOu (fun hph hu0 => hrot ?_) (fun hph => ?_) (fun hu0 => ?_)
  · have hvo0 : vo = r := by rw [← sub_eq_zero]; exact hu0
    have hve0 : ve = ρ • rz Z := by rw [hved, hph, zero_add]
    rw [hsplit, hve0, hvo0]
    exact rot_add hρrot rrot
  · rw [hph, qform_zero]
  · rw [hu0, qform_zero]

end main

end Sphere.Work.M542
