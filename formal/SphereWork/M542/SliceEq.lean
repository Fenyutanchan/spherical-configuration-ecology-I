import SphereWork.M542.Stat

/-!
# M542：截面速度上的一阶式与链式法则

两原子势 `pot s₁ s₂ w = softExp s₁ + w·softExp s₂` 处处光滑，混合势与单指数势都是它的特例。
沿点组曲线，能量的导数是一阶变分、内积的导数是边微分。截面速度在半转下为偶，
步距二边的边微分为零，于是乘子矩阵下的一阶式等于一阶变分加上三条近端边的贡献。
截面直线与约束曲线的速度都是截面速度。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

/-! ## 两原子势 -/

section pot
variable (s1 s2 w : ℝ)

/-- 两原子势。 -/
def pot (t : ℝ) : ℝ := softExp s1 t + w * softExp s2 t
/-- 两原子势的导数。 -/
def pot1 (t : ℝ) : ℝ := Real.exp (s1 * t) + w * Real.exp (s2 * t)
/-- 两原子势的二阶导数。 -/
def pot2 (t : ℝ) : ℝ := s1 * Real.exp (s1 * t) + w * (s2 * Real.exp (s2 * t))

variable {s1 s2}

theorem pot_hasDerivAt (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (t : ℝ) :
    HasDerivAt (pot s1 s2 w) (pot1 s1 s2 w t) t := by
  unfold pot pot1
  exact (hasDerivAt_softExp hs1 t).add ((hasDerivAt_softExp hs2 t).const_mul w)

theorem pot1_hasDerivAt (t : ℝ) : HasDerivAt (pot1 s1 s2 w) (pot2 s1 s2 w t) t := by
  unfold pot1 pot2
  have h1 := hasDerivAt_exp_mul s1 t
  have h2 := (hasDerivAt_exp_mul s2 t).const_mul w
  refine (h1.add h2).congr_deriv ?_
  ring

theorem mixSoft_eq (w : ℝ) : mixSoft w = pot (1 / 10) 20 w := rfl

theorem softExp_eq (s : ℝ) : softExp s = pot s 1 0 := by
  funext t; simp [pot]

theorem energy_pot (X : Points 8) :
    Energy (dot (pot s1 s2 w)) X =
      Energy (dot (softExp s1)) X + w * Energy (dot (softExp s2)) X := by
  unfold Energy dot pot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

end pot

/-! ## 链式法则 -/

theorem hasDerivAt_energy {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    {Γ : ℝ → Points 8} {V : Points 8} {t : ℝ} (hΓ : HasDerivAt Γ V t) :
    HasDerivAt (fun s => Energy (dot f) (Γ s)) (firstVar f (Γ t) V) t := by
  have h := hasDerivAt_lam (fun _ _ => (0 : ℝ)) hf hΓ
  have hd : deriv f = f1 := funext fun t => (hf t).deriv
  have e1 : (fun s => lam (fun _ _ => (0 : ℝ)) f (Γ s)) = fun s => Energy (dot f) (Γ s) := by
    funext s; unfold lam Energy dot; simp
  have e2 : lam1 (fun _ _ => (0 : ℝ)) f1 (Γ t) V = firstVar f (Γ t) V := by
    unfold lam1 firstVar; rw [hd]; simp
  rw [e1, e2] at h
  exact h

theorem hasDerivAt_ip {Γ : ℝ → Points 8} {V : Points 8} {t : ℝ} (hΓ : HasDerivAt Γ V t)
    (i j : Fin 8) : HasDerivAt (fun s => ⟪Γ s i, Γ s j⟫) (edgeD (Γ t) V i j) t := by
  have h := (hasDerivAt_point hΓ i).inner ℝ (hasDerivAt_point hΓ j)
  refine h.congr_deriv ?_
  unfold edgeD; ring

theorem line_hasDerivAt' {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ}
    {x w : V} {t : ℝ} (hG : DifferentiableAt ℝ G (x + t • w)) :
    HasDerivAt (fun s => G (x + s • w)) (fderiv ℝ G (x + t • w) w) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  exact hG.hasFDerivAt.comp_hasDerivAt t hl

/-- 一阶导数经直线计算。 -/
theorem fderiv_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {x w : V}
    (hG : DifferentiableAt ℝ G x) {D : ℝ} (h : HasDerivAt (fun s : ℝ => G (x + s • w)) D 0) :
    fderiv ℝ G x w = D := by
  have h0 := line_hasDerivAt' (t := 0) (w := w) (by rwa [zero_smul, add_zero])
  rw [zero_smul, add_zero] at h0
  exact h0.unique h

/-! ## 乘子矩阵下截面速度的一阶式 -/

section slice
variable {f : ℝ → ℝ} {a b h e c s A0 A1 B0 B1 m12 m23 m34 wu wv wψ : ℝ}

/-- 截面速度在乘子矩阵下的一阶式。 -/
theorem lagr1_slice (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hh : h ^ 2 < 1) (he : e ^ 2 < 1) :
    lagr1 f (ring8 a b h e c s) (wmat A0 A1 B0 B1 m12 m23 m34)
      (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) =
      firstVar f (ring8 a b h e c s) (phi (ring8 a b h e c s) (dzv a b h e wu wv) (dφv wψ)) +
        2 * (m12 * d12 b h c s wu wv wψ + m23 * d23 h e c s wu wv wψ +
          m34 * d34 a e c s wu wv wψ) := by
  set Z := ring8 a b h e c s
  set v := phi Z (dzv a b h e wu wv) (dφv wψ)
  have hZs : ∀ i, Z (i + 4) = tau (Z i) := ring8_sym a b h e c s
  have hv : ∀ k, v (k + 4) = tau (v k) := phi_even hZs (dzv_sym a b h e wu wv) (dφv_sym wψ)
  have sh := edgeD_shift_even hZs hv
  have x02 : edgeD Z v 0 2 = 0 := edge02 ha hh
  have x24 : edgeD Z v 2 4 = 0 := edge24 ha hh
  have x13 : edgeD Z v 1 3 = 0 := edge13 hb he
  have x35 : edgeD Z v 3 5 = 0 := edge35 hb he
  have x46 : edgeD Z v 4 6 = 0 := by rw [show (4 : Fin 8) = 0 + 4 from rfl,
    show (6 : Fin 8) = 2 + 4 from rfl, sh, x02]
  have x06 : edgeD Z v 0 6 = 0 := by rw [show (0 : Fin 8) = 4 + 4 from rfl,
    show (6 : Fin 8) = 2 + 4 from rfl, sh, edgeD_symm, x24]
  have x57 : edgeD Z v 5 7 = 0 := by rw [show (5 : Fin 8) = 1 + 4 from rfl,
    show (7 : Fin 8) = 3 + 4 from rfl, sh, x13]
  have x17 : edgeD Z v 1 7 = 0 := by rw [show (1 : Fin 8) = 5 + 4 from rfl,
    show (7 : Fin 8) = 3 + 4 from rfl, sh, edgeD_symm, x35]
  have x56 : edgeD Z v 5 6 = edgeD Z v 1 2 := by rw [show (5 : Fin 8) = 1 + 4 from rfl,
    show (6 : Fin 8) = 2 + 4 from rfl, sh]
  have x67 : edgeD Z v 6 7 = edgeD Z v 2 3 := by rw [show (6 : Fin 8) = 2 + 4 from rfl,
    show (7 : Fin 8) = 3 + 4 from rfl, sh]
  have x07 : edgeD Z v 0 7 = edgeD Z v 3 4 := by rw [show (0 : Fin 8) = 4 + 4 from rfl,
    show (7 : Fin 8) = 3 + 4 from rfl, sh, edgeD_symm]
  unfold lagr1
  rw [wmat_sum, x02, x24, x13, x35, x46, x06, x57, x17, x56, x67, x07, edge12 hb hh,
    edge23 hh he, edge34 ha he]
  ring

end slice

/-! ## 截面直线与约束曲线的速度 -/

theorem P4_line (p w : P4) (t : ℝ) (hw : w.1 = 0) :
    p + t • w = (p.1, p.2.1 + t * w.2.1, p.2.2.1 + t * w.2.2.1, p.2.2.2 + t * w.2.2.2) := by
  obtain ⟨M, u, v, ψ⟩ := p; obtain ⟨w1, w2, w3, w4⟩ := w
  simp only at hw
  subst hw
  simp

/-- 截面能量沿方向 `w` 的导数等于截面速度上的一阶变分。 -/
theorem fderiv_F_eq {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) {p w : P4} (hw : w.1 = 0)
    (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) (hd : DifferentiableAt ℝ (F f) p) :
    fderiv ℝ (F f) p w = firstVar f (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) (vel p w) := by
  apply fderiv_line hd
  have hu : HasDerivAt (fun t : ℝ => p.2.1 + t * w.2.1) w.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add p.2.1
  have hv : HasDerivAt (fun t : ℝ => p.2.2.1 + t * w.2.2.1) w.2.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2.1).const_add p.2.2.1
  have hψ : HasDerivAt (fun t : ℝ => p.2.2.2 + t * w.2.2.2) w.2.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2.2).const_add p.2.2.2
  have hp : ((p.1, p.2.1 + 0 * w.2.1, p.2.2.1 + 0 * w.2.2.1, p.2.2.2 + 0 * w.2.2.2) : P4) = p := by
    simp
  have hG' := hG
  rw [← hp] at hG'
  have hΓ := inHalf_hasDerivAt hu hv hψ hG'
  rw [hp] at hΓ
  have hw' : ((0 : ℝ), w.2.1, w.2.2.1, w.2.2.2) = w := by
    obtain ⟨w1, w2, w3, w4⟩ := w; simp only at hw; subst hw; rfl
  rw [hw'] at hΓ
  have h := hasDerivAt_energy hf hΓ
  have hp0 : (p.2.1 + 0 * w.2.1) = p.2.1 ∧ (p.2.2.1 + 0 * w.2.2.1) = p.2.2.1 ∧
      (p.2.2.2 + 0 * w.2.2.2) = p.2.2.2 := by simp
  simp only [hp0.1, hp0.2.1, hp0.2.2] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [F, P4_line p w t hw]

/-- 约束曲线的速度。 -/
theorem curve_hasDerivAt {M v0 U1 Ψ1 : ℝ} (hU : HasDerivAt (fun v => curveU M v) U1 v0)
    (hΨ : HasDerivAt (fun v => curvePsi M v) Ψ1 v0)
    (hG : Good (hA (cpt M v0)) (hB (cpt M v0)) (hH (cpt M v0)) (hE (cpt M v0))
      (hC (cpt M v0)) (hS (cpt M v0))) :
    HasDerivAt (fun v => alongCurve M v) (vel (cpt M v0) (0, U1, 1, Ψ1)) v0 :=
  inHalf_hasDerivAt hU (hasDerivAt_id v0) hΨ hG

/-- 截面速度关于方向的分解。 -/
theorem vel_curve (p : P4) (U1 Ψ1 : ℝ) :
    vel p (0, U1, 1, Ψ1) = (U1 + 1) • vel p wx + (U1 - 1) • vel p wy + Ψ1 • vel p wψ := by
  rw [← vel_smul, ← vel_smul, ← vel_smul, ← vel_add, ← vel_add]
  congr 1
  simp only [wx, wy, wψ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end Sphere.Work.M542
