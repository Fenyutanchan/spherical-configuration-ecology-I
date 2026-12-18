import SphereWork.M542.VelRing

/-!
# M542：偶空间中步距二约束的核

在 `ring8` 点组处，半转下为偶、且四条步距二边（`(0,2), (2,4), (1,3), (3,5)`，
其余由半转得到）的边微分为零的切向量，恰是截面速度加上绕竖轴的旋转速度。
做法：在每点的切平面标架 `(zv, fv)` 下写出系数，步距二边的两两和与差给出
高度系数的比例关系与方位系数相等。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section ker
variable {a b h e c s : ℝ}

set_option hygiene false in
macro "frame_calc" : tactic => `(tactic|
  (simp only [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
      zv, fv, xyz_apply0, xyz_apply1, xyz_apply2, inner_xyz, neg_sq]))

theorem ip_zv02 : ⟪zv (ring8 a b h e c s 0), ring8 a b h e c s 2⟫ = (1 - a ^ 2) * h := by
  frame_calc; ring
theorem ip_fv02 : ⟪fv (ring8 a b h e c s 0), ring8 a b h e c s 2⟫ = R a * R h := by
  frame_calc; ring
theorem ip_02zv : ⟪ring8 a b h e c s 0, zv (ring8 a b h e c s 2)⟫ = a * (1 - h ^ 2) := by
  frame_calc; ring
theorem ip_02fv : ⟪ring8 a b h e c s 0, fv (ring8 a b h e c s 2)⟫ = -(R a * R h) := by
  frame_calc; ring
theorem ip_zv24 : ⟪zv (ring8 a b h e c s 2), ring8 a b h e c s 4⟫ = a * (1 - h ^ 2) := by
  frame_calc; ring
theorem ip_fv24 : ⟪fv (ring8 a b h e c s 2), ring8 a b h e c s 4⟫ = R a * R h := by
  frame_calc; ring
theorem ip_24zv : ⟪ring8 a b h e c s 2, zv (ring8 a b h e c s 4)⟫ = h * (1 - a ^ 2) := by
  frame_calc; ring
theorem ip_24fv : ⟪ring8 a b h e c s 2, fv (ring8 a b h e c s 4)⟫ = -(R a * R h) := by
  frame_calc; ring

theorem ip_zv13 : ⟪zv (ring8 a b h e c s 1), ring8 a b h e c s 3⟫ = -(e * (1 - b ^ 2)) := by
  frame_calc; ring
theorem ip_fv13 (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪fv (ring8 a b h e c s 1), ring8 a b h e c s 3⟫ = R b * R e := by
  frame_calc; linear_combination (R b * R e) * hcs
theorem ip_13zv : ⟪ring8 a b h e c s 1, zv (ring8 a b h e c s 3)⟫ = -(b * (1 - e ^ 2)) := by
  frame_calc; ring
theorem ip_13fv (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪ring8 a b h e c s 1, fv (ring8 a b h e c s 3)⟫ = -(R b * R e) := by
  frame_calc; linear_combination (-(R b * R e)) * hcs
theorem ip_zv35 : ⟪zv (ring8 a b h e c s 3), ring8 a b h e c s 5⟫ = -(b * (1 - e ^ 2)) := by
  frame_calc; ring
theorem ip_fv35 (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪fv (ring8 a b h e c s 3), ring8 a b h e c s 5⟫ = R b * R e := by
  frame_calc; linear_combination (R b * R e) * hcs
theorem ip_35zv : ⟪ring8 a b h e c s 3, zv (ring8 a b h e c s 5)⟫ = -(e * (1 - b ^ 2)) := by
  frame_calc; ring
theorem ip_35fv (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪ring8 a b h e c s 3, fv (ring8 a b h e c s 5)⟫ = -(R b * R e) := by
  frame_calc; linear_combination (-(R b * R e)) * hcs

end ker

/-- 偶空间中步距二约束的核由截面速度与竖轴旋转张成。 -/
theorem even_kernel {a b h e c s : ℝ} (hG : Good a b h e c s) {v : Points 8}
    (hv : Tangent (ring8 a b h e c s) v) (hev : ∀ k, v (k + 4) = tau (v k))
    (h02 : edgeD (ring8 a b h e c s) v 0 2 = 0) (h24 : edgeD (ring8 a b h e c s) v 2 4 = 0)
    (h13 : edgeD (ring8 a b h e c s) v 1 3 = 0) (h35 : edgeD (ring8 a b h e c s) v 3 5 = 0) :
    ∃ wu wv wψ ρ : ℝ, v = phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) +
      ρ • rz (ring8 a b h e c s) := by
  set Z := ring8 a b h e c s with hZ
  have hn : ∀ i, ‖Z i‖ = 1 := hG.norm
  have hcs := hG.cs
  have z0 : Z 0 2 = a := rfl
  have z1 : Z 1 2 = -b := rfl
  have z2 : Z 2 2 = h := rfl
  have z3 : Z 3 2 = -e := rfl
  have ha1 : a ^ 2 < 1 := by linarith [hG.ua]
  have hb1 : b ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : h ^ 2 < 1 := by linarith [hG.uh]
  have he1 : e ^ 2 < 1 := by linarith [hG.ue]
  have f0 := frame_split' (hn 0) (by rw [z0]; exact ha1) (hv 0)
  have f1 := frame_split' (hn 1) (by rw [z1, neg_sq]; exact hb1) (hv 1)
  have f2 := frame_split' (hn 2) (by rw [z2]; exact hh1) (hv 2)
  have f3 := frame_split' (hn 3) (by rw [z3, neg_sq]; exact he1) (hv 3)
  generalize v 0 2 / (1 - Z 0 2 ^ 2) = α0 at f0
  generalize (Z 0 0 * v 0 1 - Z 0 1 * v 0 0) / (1 - Z 0 2 ^ 2) = β0 at f0
  generalize v 1 2 / (1 - Z 1 2 ^ 2) = α1 at f1
  generalize (Z 1 0 * v 1 1 - Z 1 1 * v 1 0) / (1 - Z 1 2 ^ 2) = β1 at f1
  generalize v 2 2 / (1 - Z 2 2 ^ 2) = α2 at f2
  generalize (Z 2 0 * v 2 1 - Z 2 1 * v 2 0) / (1 - Z 2 2 ^ 2) = β2 at f2
  generalize v 3 2 / (1 - Z 3 2 ^ 2) = α3 at f3
  generalize (Z 3 0 * v 3 1 - Z 3 1 * v 3 0) / (1 - Z 3 2 ^ 2) = β3 at f3
  have f4 : v 4 = α0 • zv (Z 4) + β0 • fv (Z 4) := by
    rw [show (4 : Fin 8) = 0 + 4 from rfl, hev 0, hZ, ring8_sym, zv_tau, fv_tau, f0, tau_add,
      tau_smul, tau_smul]
  have f5 : v 5 = α1 • zv (Z 5) + β1 • fv (Z 5) := by
    rw [show (5 : Fin 8) = 1 + 4 from rfl, hev 1, hZ, ring8_sym, zv_tau, fv_tau, f1, tau_add,
      tau_smul, tau_smul]
  -- 步距二边给出的关系
  have r02 : α0 * ((1 - a ^ 2) * h) + β0 * (R a * R h) + α2 * (a * (1 - h ^ 2)) +
      β2 * (-(R a * R h)) = 0 := by
    have := h02
    unfold edgeD at this
    rw [f0, f2, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ip_zv02, ip_fv02, ip_02zv, ip_02fv] at this
    linear_combination this
  have r24 : α2 * (a * (1 - h ^ 2)) + β2 * (R a * R h) + α0 * (h * (1 - a ^ 2)) +
      β0 * (-(R a * R h)) = 0 := by
    have := h24
    unfold edgeD at this
    rw [f2, f4, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ip_zv24, ip_fv24, ip_24zv, ip_24fv] at this
    linear_combination this
  have r13 : α1 * (-(e * (1 - b ^ 2))) + β1 * (R b * R e) + α3 * (-(b * (1 - e ^ 2))) +
      β3 * (-(R b * R e)) = 0 := by
    have := h13
    unfold edgeD at this
    rw [f1, f3, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ip_zv13, ip_fv13 hcs, ip_13zv,
      ip_13fv hcs] at this
    linear_combination this
  have r35 : α3 * (-(b * (1 - e ^ 2))) + β3 * (R b * R e) + α1 * (-(e * (1 - b ^ 2))) +
      β1 * (-(R b * R e)) = 0 := by
    have := h35
    unfold edgeD at this
    rw [f3, f5, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ip_zv35, ip_fv35 hcs, ip_35zv,
      ip_35fv hcs] at this
    linear_combination this
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have Ra := hG.Ra; have Rb := hG.Rb; have Rh := hG.Rh; have Re := hG.Re
  have qa : 0 < 1 - a ^ 2 := by linarith
  have qb : 0 < 1 - b ^ 2 := by linarith
  have qh : 0 < 1 - h ^ 2 := by linarith
  have qe : 0 < 1 - e ^ 2 := by linarith
  have hβ02 : β0 = β2 := by
    have : (β0 - β2) * (2 * (R a * R h)) = 0 := by linear_combination r02 - r24
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exfalso; have := mul_pos Ra Rh; linarith
  have hβ13 : β1 = β3 := by
    have : (β1 - β3) * (2 * (R b * R e)) = 0 := by linear_combination r13 - r35
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exfalso; have := mul_pos Rb Re; linarith
  have hα02 : α0 * ((1 - a ^ 2) * h) + α2 * (a * (1 - h ^ 2)) = 0 := by
    linear_combination (r02 + r24) / 2
  have hα13 : α1 * (e * (1 - b ^ 2)) + α3 * (b * (1 - e ^ 2)) = 0 := by
    linear_combination -(r13 + r35) / 2
  refine ⟨α0 * (1 - a ^ 2) / a, -(α1 * (1 - b ^ 2) / b), β1 - β0, β0, ?_⟩
  have c0 : dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)) 0 / (1 - Z 0 2 ^ 2) =
      α0 := by
    simp only [dzv, Matrix.cons_val_zero, z0]
    field_simp
  have c1 : dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)) 1 / (1 - Z 1 2 ^ 2) =
      α1 := by
    simp only [dzv, Matrix.cons_val_one, Matrix.cons_val_zero, z1, neg_sq]
    field_simp
  have c2 : dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)) 2 / (1 - Z 2 2 ^ 2) =
      α2 := by
    simp only [dzv, Matrix.cons_val, z2]
    field_simp
    linear_combination (-1 : ℝ) * hα02
  have c3 : dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)) 3 / (1 - Z 3 2 ^ 2) =
      α3 := by
    simp only [dzv, Matrix.cons_val, z3, neg_sq]
    field_simp
    linear_combination (-1 : ℝ) * hα13
  have e0 : v 0 = phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
      (dφv (β1 - β0)) 0 + β0 • rz Z 0 := by
    rw [f0]; simp only [phi, rz, c0, dφv, Matrix.cons_val_zero, zero_smul, add_zero]
  have e1 : v 1 = phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
      (dφv (β1 - β0)) 1 + β0 • rz Z 1 := by
    rw [f1]; simp only [phi, rz, c1, dφv, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [add_assoc, ← add_smul]; congr 2; ring
  have e2 : v 2 = phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
      (dφv (β1 - β0)) 2 + β0 • rz Z 2 := by
    rw [f2]; simp only [phi, rz, c2, dφv, Matrix.cons_val, zero_smul, add_zero]
    rw [hβ02]
  have e3 : v 3 = phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
      (dφv (β1 - β0)) 3 + β0 • rz Z 3 := by
    rw [f3]; simp only [phi, rz, c3, dφv, Matrix.cons_val]
    rw [add_assoc, ← add_smul, ← hβ13]; congr 2; ring
  have hsym : ∀ k, (phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
      (dφv (β1 - β0)) + β0 • rz Z) (k + 4) =
      tau ((phi Z (dzv a b h e (α0 * (1 - a ^ 2) / a) (-(α1 * (1 - b ^ 2) / b)))
        (dφv (β1 - β0)) + β0 • rz Z) k) := by
    intro k
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [phi_even (ring8_sym a b h e c s) (dzv_sym a b h e _ _) (dφv_sym _),
      rz_even (ring8_sym a b h e c s), tau_add, tau_smul]
  funext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · show v (0 + 4) = _
    rw [hev 0, e0]; exact (hsym 0).symm
  · show v (1 + 4) = _
    rw [hev 1, e1]; exact (hsym 1).symm
  · show v (2 + 4) = _
    rw [hev 2, e2]; exact (hsym 2).symm
  · show v (3 + 4) = _
    rw [hev 3, e3]; exact (hsym 3).symm

end Sphere.Work.M542
