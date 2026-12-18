import SphereWork.M542.ShapeInv

/-!
# M542：截面曲线的速度

单位向量 `x` 处的竖直方向 `zv x = e_z - x₂ x` 与方位方向 `fv x = e_z × x` 张成切平面。
沿 `polar (z t) (φ t)` 的速度是 `z'/(1 - z²)·zv + φ'·fv`。于是沿 `inHalf M (u t) (v t) (ψ t)`
的速度是 `phi Z dz dφ`，其中四对点的高度变化率为 `(a u', -b v', -h u', e v')`，
方位变化率为 `(0, ψ', 0, ψ')`。速度关于 `(u', v', ψ')` 线性，在半转下为偶。
在 `ring8` 坐标下，步距二边的边微分为零，三条近端边的边微分有显式表达式。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 切平面标架 -/

/-- 竖直方向。 -/
def zv (x : E) : E := xyz (-(x 2 * x 0)) (-(x 2 * x 1)) (1 - x 2 ^ 2)

/-- 方位方向 `e_z × x`。 -/
def fv (x : E) : E := xyz (-(x 1)) (x 0) 0

theorem Zv_eq (Y : Points 8) (j : Fin 8) : Zv Y j = zv (Y j) := rfl
theorem Fv_eq (Y : Points 8) (j : Fin 8) : Fv Y j = fv (Y j) := rfl

theorem zv_tau (x : E) : zv (tau x) = tau (zv x) := by
  unfold zv tau; ext k; fin_cases k <;> simp [xyz]

theorem fv_tau (x : E) : fv (tau x) = tau (fv x) := by
  unfold fv tau; ext k; fin_cases k <;> simp [xyz]

theorem tau_apply2 (x : E) : tau x 2 = x 2 := rfl

/-- 切平面的标架分解。 -/
theorem frame_split' {x v : E} (hx : ‖x‖ = 1) (hz : x 2 ^ 2 < 1) (hv : ⟪x, v⟫ = 0) :
    v = (v 2 / (1 - x 2 ^ 2)) • zv x + ((x 0 * v 1 - x 1 * v 0) / (1 - x 2 ^ 2)) • fv x :=
  frame_split hx hz hv

/-! ## 速度 -/

/-- 由高度与方位变化率给出的速度。 -/
def phi (Z : Points 8) (dz dφ : Fin 8 → ℝ) : Points 8 :=
  fun k => (dz k / (1 - Z k 2 ^ 2)) • zv (Z k) + dφ k • fv (Z k)

/-- 高度变化率。 -/
def dzv (a b h e wu wv : ℝ) : Fin 8 → ℝ :=
  ![a * wu, -(b * wv), -(h * wu), e * wv, a * wu, -(b * wv), -(h * wu), e * wv]

/-- 方位变化率。 -/
def dφv (wψ : ℝ) : Fin 8 → ℝ := ![0, wψ, 0, wψ, 0, wψ, 0, wψ]

/-- 绕竖轴的旋转速度。 -/
def rz (Z : Points 8) : Points 8 := fun k => fv (Z k)

theorem phi_add (Z : Points 8) (dz dz' dφ dφ' : Fin 8 → ℝ) :
    phi Z (dz + dz') (dφ + dφ') = phi Z dz dφ + phi Z dz' dφ' := by
  funext k
  simp only [phi, Pi.add_apply, add_div, add_smul]
  abel

theorem phi_smul (Z : Points 8) (r : ℝ) (dz dφ : Fin 8 → ℝ) :
    phi Z (r • dz) (r • dφ) = r • phi Z dz dφ := by
  funext k
  simp only [phi, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, mul_div_assoc]

theorem dzv_add (a b h e wu wv wu' wv' : ℝ) :
    dzv a b h e (wu + wu') (wv + wv') = dzv a b h e wu wv + dzv a b h e wu' wv' := by
  funext k; fin_cases k <;> simp [dzv] <;> ring

theorem dzv_smul (a b h e r wu wv : ℝ) :
    dzv a b h e (r * wu) (r * wv) = r • dzv a b h e wu wv := by
  funext k; fin_cases k <;> simp [dzv] <;> ring

theorem dφv_add (x y : ℝ) : dφv (x + y) = dφv x + dφv y := by
  funext k; fin_cases k <;> simp [dφv]

theorem dφv_smul (r x : ℝ) : dφv (r * x) = r • dφv x := by
  funext k; fin_cases k <;> simp [dφv]

theorem rz_rot (Z : Points 8) : Rotational Z (rz Z) := by
  refine ⟨{ toFun := fun x => xyz (-(x 1)) (x 0) 0, map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro x y; ext k; fin_cases k <;> simp [xyz, add_comm]
  · intro r x; ext k; fin_cases k <;> simp [xyz]
  · intro x y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [ip, ip]; simp [xyz]
  · intro i; rfl

/-! ## 极坐标的导数 -/

theorem hasDerivAt_xyz {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => xyz (x s) (y s) (z s)) (xyz x' y' z') t := by
  have e : (fun s => xyz (x s) (y s) (z s)) =
      fun s => x s • xyz 1 0 0 + y s • xyz 0 1 0 + z s • xyz 0 0 1 :=
    funext fun s => xyz_split _ _ _
  rw [e, xyz_split x' y' z']
  exact ((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)

theorem polar_coords (z a : ℝ) :
    polar z a = xyz (R z * Real.cos a) (R z * Real.sin a) z := rfl

/-- 沿 `polar (z t) (φ t)` 的速度。 -/
theorem polar_hasDerivAt {z φ : ℝ → ℝ} {z' φ' t : ℝ} (hz : HasDerivAt z z' t)
    (hφ : HasDerivAt φ φ' t) (h1 : z t ^ 2 < 1) :
    HasDerivAt (fun s => polar (z s) (φ s))
      ((z' / (1 - z t ^ 2)) • zv (polar (z t) (φ t)) + φ' • fv (polar (z t) (φ t))) t := by
  have hR := hasDerivAt_R hz h1
  have hc := hφ.cos
  have hs := hφ.sin
  have hx := hR.mul hc
  have hy := hR.mul hs
  have h := hasDerivAt_xyz hx hy hz
  simp only [polar_coords]
  refine h.congr_deriv ?_
  have hRp : 0 < R (z t) := R_pos h1
  have hRsq : R (z t) ^ 2 = 1 - z t ^ 2 := R_sq h1.le
  have hd : (1 - z t ^ 2) ≠ 0 := by linarith
  unfold zv fv
  rw [xyz_split, xyz_split, xyz_split]
  simp only [xyz_apply0, xyz_apply1, xyz_apply2, smul_add, smul_smul]
  ext k
  fin_cases k <;> simp [xyz] <;> field_simp <;> rw [← hRsq] <;> ring

/-! ## 沿 `inHalf` 的速度 -/

theorem inHalf_pt (M u v ψ : ℝ) :
    inHalf M u v ψ = ![polar (Real.sqrt M * Real.exp u) 0,
      polar (-(Real.sqrt M * Real.exp v)) (Real.pi / 4 + ψ),
      polar (Real.sqrt M * Real.exp (-u)) (Real.pi / 2),
      polar (-(Real.sqrt M * Real.exp (-v))) (Real.pi / 4 + ψ + Real.pi / 2),
      polar (Real.sqrt M * Real.exp u) Real.pi,
      polar (-(Real.sqrt M * Real.exp v)) (Real.pi / 4 + ψ + Real.pi),
      polar (Real.sqrt M * Real.exp (-u)) (3 * Real.pi / 2),
      polar (-(Real.sqrt M * Real.exp (-v))) (Real.pi / 4 + ψ + 3 * Real.pi / 2)] := rfl

theorem inHalf_z (M u v ψ : ℝ) (k : Fin 8) :
    inHalf M u v ψ k 2 = ![Real.sqrt M * Real.exp u, -(Real.sqrt M * Real.exp v),
      Real.sqrt M * Real.exp (-u), -(Real.sqrt M * Real.exp (-v)), Real.sqrt M * Real.exp u,
      -(Real.sqrt M * Real.exp v), Real.sqrt M * Real.exp (-u),
      -(Real.sqrt M * Real.exp (-v))] k := by
  fin_cases k <;> rfl

/-- 截面上的速度。 -/
def vel (p w : P4) : Points 8 :=
  phi (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (dzv (hA p) (hB p) (hH p) (hE p) w.2.1 w.2.2.1)
    (dφv w.2.2.2)

theorem vel_add (p w w' : P4) : vel p (w + w') = vel p w + vel p w' := by
  unfold vel
  rw [← phi_add, ← dzv_add, ← dφv_add]
  rfl

theorem vel_smul (p w : P4) (r : ℝ) : vel p (r • w) = r • vel p w := by
  unfold vel
  rw [← phi_smul, ← dzv_smul, ← dφv_smul]
  rfl

/-- 沿 `inHalf M (u t) (v t) (ψ t)` 的速度。 -/
theorem inHalf_hasDerivAt {M : ℝ} {u v ψ : ℝ → ℝ} {u' v' ψ' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hψ : HasDerivAt ψ ψ' t)
    (hG : Good (hA (M, u t, v t, ψ t)) (hB (M, u t, v t, ψ t)) (hH (M, u t, v t, ψ t))
      (hE (M, u t, v t, ψ t)) (hC (M, u t, v t, ψ t)) (hS (M, u t, v t, ψ t))) :
    HasDerivAt (fun s => inHalf M (u s) (v s) (ψ s))
      (vel (M, u t, v t, ψ t) (0, u', v', ψ')) t := by
  set p : P4 := (M, u t, v t, ψ t) with hp
  have ha1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hb1 : hB p ^ 2 < 1 := by linarith [hG.ub]
  have hh1 : hH p ^ 2 < 1 := by linarith [hG.uh]
  have he1 : hE p ^ 2 < 1 := by linarith [hG.ue]
  have sM := Real.sqrt M
  -- 高度的导数
  have dA : HasDerivAt (fun s => Real.sqrt M * Real.exp (u s)) (hA p * u') t := by
    have := (hu.exp).const_mul (Real.sqrt M)
    refine this.congr_deriv ?_
    simp only [hA, hp]; ring
  have dB : HasDerivAt (fun s => -(Real.sqrt M * Real.exp (v s))) (-(hB p * v')) t := by
    have := ((hv.exp).const_mul (Real.sqrt M)).neg
    refine this.congr_deriv ?_
    simp only [hB, hp]; ring
  have dH : HasDerivAt (fun s => Real.sqrt M * Real.exp (-u s)) (-(hH p * u')) t := by
    have := ((hu.neg).exp).const_mul (Real.sqrt M)
    refine this.congr_deriv ?_
    simp only [hH, hp, Pi.neg_apply]; ring
  have dE : HasDerivAt (fun s => -(Real.sqrt M * Real.exp (-v s))) (hE p * v') t := by
    have := (((hv.neg).exp).const_mul (Real.sqrt M)).neg
    refine this.congr_deriv ?_
    simp only [hE, hp, Pi.neg_apply]; ring
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have kπ : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 t := fun c => hasDerivAt_const t c
  have dθ : ∀ c : ℝ, HasDerivAt (fun s => Real.pi / 4 + ψ s + c) ψ' t := fun c => by
    have := (hψ.const_add (Real.pi / 4)).add_const c
    simpa using this
  have dθ0 : HasDerivAt (fun s => Real.pi / 4 + ψ s) ψ' t := by
    simpa using hψ.const_add (Real.pi / 4)
  apply hasDerivAt_points
  intro k
  simp only [inHalf_pt]
  fin_cases k
  · have h := polar_hasDerivAt dA (kπ 0) (by simpa [hA, hp] using ha1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dB dθ0 (by simpa [hB, hp] using hb1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dH (kπ (Real.pi / 2)) (by simpa [hH, hp] using hh1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dE (dθ (Real.pi / 2)) (by simpa [hE, hp] using he1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dA (kπ Real.pi) (by simpa [hA, hp] using ha1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dB (dθ Real.pi) (by simpa [hB, hp] using hb1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dH (kπ (3 * Real.pi / 2)) (by simpa [hH, hp] using hh1)
    convert h using 1 <;> rfl
  · have h := polar_hasDerivAt dE (dθ (3 * Real.pi / 2)) (by simpa [hE, hp] using he1)
    convert h using 1 <;> rfl

end Sphere.Work.M542
