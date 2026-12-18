import SphereWork.M542.Weights

/-!
# M542：由截面上的三个驻点式得到全空间驻点

对 `ring8` 点组与乘子矩阵 `wfull`：点 0、1 的合力由定义没有切向分量。半转对称使
`F_{i+4} = τ F_i`，于是偶速度上的一阶式等于前四点切向分量的两倍之和。截面速度
`x, y` 两方向的驻点式给出点 2 的竖直分量与点 3 的竖直分量为零，`ψ` 方向给出点 3 的方位分量为零，
绕竖轴旋转给出点 2 的方位分量为零。于是全部合力都平行于对应的点。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-- 半转作为线性映射。 -/
def tauL : E →ₗ[ℝ] E where
  toFun := tau
  map_add' := tau_add
  map_smul' := tau_smul

theorem tauL_apply (x : E) : tauL x = tau x := rfl

/-- 对称点组与平移不变系数下，合力在半转下对称。 -/
theorem force_sym {Z : Points 8} {c : Fin 8 → Fin 8 → ℝ} (hZ : ∀ i, Z (i + 4) = tau (Z i))
    (hc : ∀ i j, c (i + 4) (j + 4) = c i j) (i : Fin 8) :
    force Z c (i + 4) = tau (force Z c i) := by
  unfold force
  rw [← tauL_apply, map_sum]
  simp only [sum_filter]
  rw [← Fintype.sum_equiv (Equiv.addRight 4) (fun j => if j + 4 ≠ i + 4 then
    c (i + 4) (j + 4) • Z (j + 4) else 0) _ (fun _ => rfl)]
  refine sum_congr rfl fun j _ => ?_
  simp only [ne_eq, add_left_inj, hc, hZ]
  split_ifs <;> simp [tauL_apply]

theorem cc_shift {f : ℝ → ℝ} {Z : Points 8} {W : Fin 8 → Fin 8 → ℝ}
    (hZ : ∀ i, Z (i + 4) = tau (Z i)) (hW : ∀ i j, W (i + 4) (j + 4) = W i j) (i j : Fin 8) :
    cc f Z W (i + 4) (j + 4) = cc f Z W i j := by
  unfold cc; rw [hZ, hZ, inner_tau, hW]

/-- 一阶式关于速度线性。 -/
theorem lagr1_add (f : ℝ → ℝ) (Z : Points 8) (W : Fin 8 → Fin 8 → ℝ) (u v : Points 8) :
    lagr1 f Z W (u + v) = lagr1 f Z W u + lagr1 f Z W v := by
  simp only [lagr1_eq, edgeD_add, mul_add, sum_add_distrib]

theorem lagr1_smul (f : ℝ → ℝ) (Z : Points 8) (W : Fin 8 → Fin 8 → ℝ) (r : ℝ) (v : Points 8) :
    lagr1 f Z W (r • v) = r * lagr1 f Z W v := by
  simp only [lagr1_eq, edgeD_smul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- 偶速度上一阶式等于前四点之和的两倍。 -/
theorem lagr1_even {f : ℝ → ℝ} {Z : Points 8} {W : Fin 8 → Fin 8 → ℝ}
    (hW : ∀ i j, W i j = W j i) (hZ : ∀ i, Z (i + 4) = tau (Z i))
    (hWs : ∀ i j, W (i + 4) (j + 4) = W i j) {v : Points 8} (hv : ∀ k, v (k + 4) = tau (v k)) :
    lagr1 f Z W v = 2 * (⟪v 0, force Z (cc f Z W) 0⟫ + ⟪v 1, force Z (cc f Z W) 1⟫ +
      ⟪v 2, force Z (cc f Z W) 2⟫ + ⟪v 3, force Z (cc f Z W) 3⟫) := by
  have hF := force_sym (c := cc f Z W) hZ (cc_shift hZ hWs)
  have hk : ∀ k : Fin 8, ⟪v (k + 4), force Z (cc f Z W) (k + 4)⟫ = ⟪v k, force Z (cc f Z W) k⟫ :=
    fun k => by rw [hv, hF, inner_tau]
  rw [lagr1_force f Z W hW, Fin.sum_univ_eight]
  have h4 := hk 0; have h5 := hk 1; have h6 := hk 2; have h7 := hk 3
  simp only [show (0 : Fin 8) + 4 = 4 from rfl, show (1 : Fin 8) + 4 = 5 from rfl,
    show (2 : Fin 8) + 4 = 6 from rfl, show (3 : Fin 8) + 4 = 7 from rfl] at h4 h5 h6 h7
  rw [h4, h5, h6, h7]
  ring

/-- 竖直与方位分量都为零时合力平行于点。 -/
theorem parallel_of_frame {x F : E} (hx : ‖x‖ = 1) (hz : x 2 ^ 2 < 1) (h1 : ⟪zv x, F⟫ = 0)
    (h2 : ⟪fv x, F⟫ = 0) : F = ⟪F, x⟫ • x := by
  apply force_parallel hx
  intro t ht
  rw [frame_split' hx hz ht, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
  ring

section stat
variable {f : ℝ → ℝ} {a b h e c s M m12 m23 m34 : ℝ}

theorem ip_zv06 : ⟪zv (ring8 a b h e c s 0), ring8 a b h e c s 6⟫ = (1 - a ^ 2) * h := by
  frame_calc; ring
theorem ip_fv06 : ⟪fv (ring8 a b h e c s 0), ring8 a b h e c s 6⟫ = -(R a * R h) := by
  frame_calc; ring
theorem ip_zv17 : ⟪zv (ring8 a b h e c s 1), ring8 a b h e c s 7⟫ = -(e * (1 - b ^ 2)) := by
  frame_calc; ring
theorem ip_fv17 (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪fv (ring8 a b h e c s 1), ring8 a b h e c s 7⟫ = -(R b * R e) := by
  frame_calc; linear_combination (-(R b * R e)) * hcs

/-- 截面驻点式给出全空间驻点：所有合力平行于对应的点。 -/
theorem stat_ring (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (hx : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e (1 / 2) (1 / 2)) (dφv 0)) = 0)
    (hy : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e (1 / 2) (-(1 / 2))) (dφv 0)) = 0)
    (hψ : lagr1 f (ring8 a b h e c s) (wfull f (ring8 a b h e c s) M m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e 0 0) (dφv 1)) = 0) :
    ∀ i, force (ring8 a b h e c s) (cc f (ring8 a b h e c s)
      (wfull f (ring8 a b h e c s) M m12 m23 m34)) i =
      ⟪force (ring8 a b h e c s) (cc f (ring8 a b h e c s)
        (wfull f (ring8 a b h e c s) M m12 m23 m34)) i, ring8 a b h e c s i⟫ •
        ring8 a b h e c s i := by
  set Z := ring8 a b h e c s with hZdef
  set W := wfull f Z M m12 m23 m34 with hWdef
  set F := force Z (cc f Z W) with hFdef
  have hn : ∀ i, ‖Z i‖ = 1 := hG.norm
  have hZs : ∀ i, Z (i + 4) = tau (Z i) := ring8_sym a b h e c s
  have hWsym : ∀ i j, W i j = W j i := wfull_symm f Z M m12 m23 m34
  have hWs : ∀ i j, W (i + 4) (j + 4) = W i j := wfull_shift f Z M m12 m23 m34
  have hcs := hG.cs
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have Ra := hG.Ra; have Rb := hG.Rb; have Rh := hG.Rh; have Re := hG.Re
  have qa : 0 < 1 - a ^ 2 := by linarith [hG.ua]
  have qb : 0 < 1 - b ^ 2 := by linarith [hG.ub]
  have qh : 0 < 1 - h ^ 2 := by linarith [hG.uh]
  have qe : 0 < 1 - e ^ 2 := by linarith [hG.ue]
  -- 点 0、1
  have ip : ∀ i j, ⟪Z i, Z j⟫ = tab a b h e c s i j := hG.ip
  obtain ⟨z0, f0⟩ := force0_tangential (f := f) (Z := Z) (M := M) (m12 := m12) (m23 := m23)
    (m34 := m34) (by rw [ip]; simp [tab, hah]) (by rw [ip]; simp [tab, hah])
    (by rw [ip_zv02, ip_zv06]) (by rw [ip_fv02, ip_fv06])
    (by rw [ip_zv02]; positivity) (by rw [ip_fv02]; positivity)
  obtain ⟨z1, f1⟩ := force1_tangential (f := f) (Z := Z) (M := M) (m12 := m12) (m23 := m23)
    (m34 := m34) (by rw [ip]; simp [tab, hbe]) (by rw [ip]; simp [tab, hbe])
    (by rw [ip_zv13, ip_zv17]) (by rw [ip_fv13 hcs, ip_fv17 hcs])
    (by rw [ip_zv13]; have := mul_pos pe qb; linarith) (by rw [ip_fv13 hcs]; positivity)
  -- 偶速度上的一阶式
  have hev := fun {v : Points 8} (hv : ∀ k, v (k + 4) = tau (v k)) =>
    lagr1_even (f := f) hWsym hZs hWs hv
  have phi_pt : ∀ (dz dφ : Fin 8 → ℝ) (k : Fin 8), ⟪phi Z dz dφ k, F k⟫ =
      dz k / (1 - Z k 2 ^ 2) * ⟪zv (Z k), F k⟫ + dφ k * ⟪fv (Z k), F k⟫ := by
    intro dz dφ k
    simp only [phi, inner_add_left, real_inner_smul_left]
  have z0' : Z 0 2 = a := rfl
  have z1' : Z 1 2 = -b := rfl
  have z2' : Z 2 2 = h := rfl
  have z3' : Z 3 2 = -e := rfl
  have ex := hev (phi_even hZs (dzv_sym a b h e (1 / 2) (1 / 2)) (dφv_sym 0))
  have ey := hev (phi_even hZs (dzv_sym a b h e (1 / 2) (-(1 / 2))) (dφv_sym 0))
  have eψ := hev (phi_even hZs (dzv_sym a b h e 0 0) (dφv_sym 1))
  rw [hx, ← hFdef] at ex; rw [hy, ← hFdef] at ey; rw [hψ, ← hFdef] at eψ
  simp only [phi_pt, dzv, dφv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    z0', z1', z2', z3', neg_sq] at ex ey eψ
  change ⟪zv (Z 0), F 0⟫ = 0 at z0
  change ⟪fv (Z 0), F 0⟫ = 0 at f0
  change ⟪zv (Z 1), F 1⟫ = 0 at z1
  change ⟪fv (Z 1), F 1⟫ = 0 at f1
  rw [z0, z1, f0, f1] at ex ey
  rw [f1] at eψ
  have ex' : -(h / (1 - h ^ 2)) * ⟪zv (Z 2), F 2⟫ + e / (1 - e ^ 2) * ⟪zv (Z 3), F 3⟫ = 0 := by
    linear_combination (-1 : ℝ) * ex
  have ey' : -(h / (1 - h ^ 2)) * ⟪zv (Z 2), F 2⟫ - e / (1 - e ^ 2) * ⟪zv (Z 3), F 3⟫ = 0 := by
    linear_combination (-1 : ℝ) * ey
  have z2 : ⟪zv (Z 2), F 2⟫ = 0 := by
    have : (h / (1 - h ^ 2)) * ⟪zv (Z 2), F 2⟫ = 0 := by
      linear_combination (-1 / 2 : ℝ) * (ex' + ey')
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; have : 0 < h / (1 - h ^ 2) := by positivity
      linarith
    · exact h0
  have z3 : ⟪zv (Z 3), F 3⟫ = 0 := by
    have : e / (1 - e ^ 2) * ⟪zv (Z 3), F 3⟫ = 0 := by linear_combination (1 / 2 : ℝ) * (ex' - ey')
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; have : 0 < e / (1 - e ^ 2) := by positivity
      linarith
    · exact h0
  have f3 : ⟪fv (Z 3), F 3⟫ = 0 := by linear_combination (-1 / 2 : ℝ) * eψ
  -- 绕竖轴旋转
  have er := hev (rz_even hZs)
  have hr0 : lagr1 f Z W (rz Z) = 0 := by
    rw [lagr1_eq]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [rot_edgeD (rz_rot Z), mul_zero]
  rw [hr0] at er
  simp only [rz] at er
  rw [← hFdef] at er
  rw [f0, f1, f3] at er
  have f2 : ⟪fv (Z 2), F 2⟫ = 0 := by linarith
  -- 前四点平行
  have hz : ∀ k, Z k 2 ^ 2 < 1 := by
    have ha1 : a ^ 2 < 1 := by linarith [hG.ua]
    have hb1 : (-b) ^ 2 < 1 := by rw [neg_sq]; linarith [hG.ub]
    have hh1 : h ^ 2 < 1 := by linarith [hG.uh]
    have he1 : (-e) ^ 2 < 1 := by rw [neg_sq]; linarith [hG.ue]
    intro k
    fin_cases k
    exacts [ha1, hb1, hh1, he1, ha1, hb1, hh1, he1]
  have par : ∀ k : Fin 8, k.val < 4 → F k = ⟪F k, Z k⟫ • Z k := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact parallel_of_frame (hn 0) (hz 0) z0 f0
    · exact parallel_of_frame (hn 1) (hz 1) z1 f1
    · exact parallel_of_frame (hn 2) (hz 2) z2 f2
    · exact parallel_of_frame (hn 3) (hz 3) z3 f3
  have hF' : ∀ k, F (k + 4) = tau (F k) := fun k => force_sym hZs (cc_shift hZs hWs) k
  intro i
  by_cases hi : i.val < 4
  · exact par i hi
  · obtain ⟨k, hk, rfl⟩ : ∃ k : Fin 8, k.val < 4 ∧ i = k + 4 := by
      refine ⟨i - 4, by omega, by simp⟩
    rw [hF' k, hZs k, inner_tau]
    conv_lhs => rw [par k hk]
    rw [tau_smul]

end stat

end Sphere.Work.M542
