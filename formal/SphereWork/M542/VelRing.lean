import SphereWork.M542.Vel

/-!
# M542：`ring8` 坐标下的速度与边微分

`ring8` 在半转下对称；速度 `phi` 是切向量，且在半转下为偶。对截面速度
`V = phi Z (dzv a b h e wu wv) (dφv wψ)`，四条步距二边的边微分为零，三条近端边
`(1,2), (2,3), (3,4)` 的边微分分别为 `d12, d23, d34`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

section ring
variable {a b h e c s : ℝ}

theorem ring8_sym (a b h e c s : ℝ) (k : Fin 8) :
    ring8 a b h e c s (k + 4) = tau (ring8 a b h e c s k) := by
  unfold tau
  fin_cases k <;> simp [ring8, xyz]

theorem dzv_sym (a b h e wu wv : ℝ) (k : Fin 8) :
    dzv a b h e wu wv (k + 4) = dzv a b h e wu wv k := by
  fin_cases k <;> rfl

theorem dφv_sym (wψ : ℝ) (k : Fin 8) : dφv wψ (k + 4) = dφv wψ k := by
  fin_cases k <;> rfl

theorem zv_tangent {x : E} (hx : ‖x‖ = 1) : ⟪x, zv x⟫ = 0 := by
  have h2 := ip_self x
  rw [real_inner_self_eq_norm_sq, hx] at h2
  rw [ip]
  simp only [zv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (x 2) * h2

theorem fv_tangent (x : E) : ⟪x, fv x⟫ = 0 := by
  rw [ip]
  simp only [fv, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

theorem phi_tangent {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1) (dz dφ : Fin 8 → ℝ) :
    Tangent Z (phi Z dz dφ) := by
  intro i
  simp only [phi, inner_add_right, real_inner_smul_right, zv_tangent (hZ i), fv_tangent]
  ring

theorem rz_tangent (Z : Points 8) : Tangent Z (rz Z) := fun i => fv_tangent (Z i)

theorem phi_even {Z : Points 8} (hZ : ∀ i, Z (i + 4) = tau (Z i)) {dz dφ : Fin 8 → ℝ}
    (hz : ∀ k, dz (k + 4) = dz k) (hφ : ∀ k, dφ (k + 4) = dφ k) (k : Fin 8) :
    phi Z dz dφ (k + 4) = tau (phi Z dz dφ k) := by
  simp only [phi, hZ, hz, hφ, zv_tau, fv_tau, tau_apply2, tau_add, tau_smul]

theorem rz_even {Z : Points 8} (hZ : ∀ i, Z (i + 4) = tau (Z i)) (k : Fin 8) :
    rz Z (k + 4) = tau (rz Z k) := by
  simp only [rz, hZ, fv_tau]

end ring

/-! ## 近端边的边微分 -/

/-- 边 `(1, 2)` 的边微分。 -/
def d12 (b h c s wu wv wψ : ℝ) : ℝ :=
  wu * (h * b + h ^ 2 * R b * s / R h) - wv * (h * b + b ^ 2 * R h * s / R b) +
    wψ * (R b * R h * c)

/-- 边 `(2, 3)` 的边微分。 -/
def d23 (h e c s wu wv wψ : ℝ) : ℝ :=
  wu * (h * e + h ^ 2 * R e * c / R h) + wv * (h * e + e ^ 2 * R h * c / R e) -
    wψ * (R h * R e * s)

/-- 边 `(3, 4)` 的边微分。 -/
def d34 (a e c s wu wv wψ : ℝ) : ℝ :=
  -(wu * (a * e + a ^ 2 * R e * s / R a)) + wv * (a * e + e ^ 2 * R a * s / R e) +
    wψ * (R a * R e * c)

section edges
variable {a b h e c s wu wv wψ : ℝ}

/-- 截面速度的点表达式。 -/
theorem phi_ring_pt (a b h e c s wu wv wψ : ℝ) (k : Fin 8) :
    phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ) k =
      (dzv a b h e wu wv k / (1 - ring8 a b h e c s k 2 ^ 2)) • zv (ring8 a b h e c s k) +
        dφv wψ k • fv (ring8 a b h e c s k) := rfl

set_option hygiene false in
macro "edge_calc" : tactic => `(tactic|
  (simp only [edgeD, phi, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5,
      ring8_6, ring8_7, dzv, dφv, zv, fv, xyz_apply0, xyz_apply1, xyz_apply2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_xyz,
      neg_sq]))

theorem edge02 (ha : a ^ 2 < 1) (hh : h ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 0 2 = 0 := by
  have h1 : 1 - a ^ 2 ≠ 0 := by linarith
  have h2 : 1 - h ^ 2 ≠ 0 := by linarith
  edge_calc
  field_simp
  ring

theorem edge24 (ha : a ^ 2 < 1) (hh : h ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 2 4 = 0 := by
  have h1 : 1 - a ^ 2 ≠ 0 := by linarith
  have h2 : 1 - h ^ 2 ≠ 0 := by linarith
  edge_calc
  field_simp
  ring

theorem edge13 (hb : b ^ 2 < 1) (he : e ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 1 3 = 0 := by
  have h1 : 1 - b ^ 2 ≠ 0 := by linarith
  have h2 : 1 - e ^ 2 ≠ 0 := by linarith
  edge_calc
  field_simp
  ring

theorem edge35 (hb : b ^ 2 < 1) (he : e ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 3 5 = 0 := by
  have h1 : 1 - b ^ 2 ≠ 0 := by linarith
  have h2 : 1 - e ^ 2 ≠ 0 := by linarith
  edge_calc
  field_simp
  ring

theorem edge12 (hb : b ^ 2 < 1) (hh : h ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 1 2 =
      d12 b h c s wu wv wψ := by
  have rb := R_sq hb.le
  have rh := R_sq hh.le
  have pb := R_pos hb
  have ph := R_pos hh
  have h1 : 1 - b ^ 2 ≠ 0 := by linarith
  have h2 : 1 - h ^ 2 ≠ 0 := by linarith
  unfold d12
  edge_calc
  rw [← rb, ← rh]
  field_simp
  ring

theorem edge23 (hh : h ^ 2 < 1) (he : e ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 2 3 =
      d23 h e c s wu wv wψ := by
  have rh := R_sq hh.le
  have re := R_sq he.le
  have ph := R_pos hh
  have pe := R_pos he
  have h1 : 1 - h ^ 2 ≠ 0 := by linarith
  have h2 : 1 - e ^ 2 ≠ 0 := by linarith
  unfold d23
  edge_calc
  rw [← rh, ← re]
  field_simp
  ring

theorem edge34 (ha : a ^ 2 < 1) (he : e ^ 2 < 1) :
    edgeD (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) 3 4 =
      d34 a e c s wu wv wψ := by
  have ra := R_sq ha.le
  have re := R_sq he.le
  have pa := R_pos ha
  have pe := R_pos he
  have h1 : 1 - a ^ 2 ≠ 0 := by linarith
  have h2 : 1 - e ^ 2 ≠ 0 := by linarith
  unfold d34
  edge_calc
  rw [← ra, ← re]
  field_simp
  ring

end edges

end Sphere.Work.M542
