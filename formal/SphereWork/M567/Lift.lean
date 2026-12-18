/- 本文件改编自已合并的 `SphereWork/M564/Tangent.lean`、`Curve.lean`、`Lift.lean`
   （@inertia42，PR #853，56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），
   把八点改为七点、谱势改为处处光滑的势，能量与罚项函数之间的比例改为一；
   以下保留原文件的来源说明。 -/
/- Adapted from SphereWork/M582/Tangent.lean, Curve.lean, Chart.lean and Lift.lean
   by @inertia42 (PR #848), 54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M567.Uniform

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace

/-- A basis lifts to a continuous family of bases near the initial point. -/
private lemma span_near {P V : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : P → Submodule ℝ V)
    (lift : ∀ v : V, ∃ F : P → V, ContinuousAt F p ∧ F p = v ∧ ∀ x, F x ∈ S x) :
    ∀ᶠ x in 𝓝 p, ∀ v : V, v ∈ S x := by
  let b := Module.finBasis ℝ V
  choose F c e m using fun i => lift (b i)
  have h : Tendsto (fun x i => F i x) (𝓝 p) (𝓝 (⇑b)) :=
    tendsto_pi_nhds.mpr fun i => (e i) ▸ (c i).tendsto
  filter_upwards [h.eventually b.linearIndependent.eventually] with x hx
  have s := hx.span_eq_top_of_card_eq_finrank' (by simp)
  have l : Submodule.span ℝ (Set.range (fun i => F i x)) ≤ S x :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => m i x)
  rw [s] at l
  exact fun v => l (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))

private def extra (n : ℕ) :
    Points n →ₗ[ℝ] (Vec n × skew) →ₗ[ℝ] Points n where
  toFun Y :=
    { toFun := fun (p : Vec n × skew) i => p.1 i • Y i + p.2.val (Y i)
      map_add' := by
        intro p r
        funext i
        change (p.1 i + r.1 i) • Y i + (p.2.val + r.2.val) (Y i) = _
        rw [add_smul,add_apply,add_add_add_comm]
        rfl
      map_smul' := by
        intro c p
        funext i
        change (c*p.1 i) • Y i + (c • p.2.val) (Y i) = c • (p.1 i • Y i + p.2.val (Y i))
        rw [mul_smul,smul_add]; rfl }
  map_add' := by
    intro Y Z
    apply LinearMap.ext
    intro p
    funext i
    change p.1 i • (Y i + Z i) + p.2.val (Y i + Z i) = _
    rw [smul_add,map_add,add_add_add_comm]
    rfl
  map_smul' := by
    intro c Y
    apply LinearMap.ext
    intro p
    funext i
    change p.1 i • (c • Y i) + p.2.val (c • Y i) = c • (p.1 i • Y i + p.2.val (Y i))
    rw [smul_comm,map_smul,smul_add]

namespace Coords

variable (C : Coords)

private lemma onto_subtype (w : V) :
    fderiv ℝ C.pts 0 (fderiv ℝ (param C.L) 0 w) = w.val := by
  have e : C.pts ∘ param C.L =ᶠ[𝓝 (0:V)] sliceMap B := by
    filter_upwards [C.left] with v hv
    rw [Function.comp_apply,pts,hv]
  have d₀ : HasFDerivAt C.pts (fderiv ℝ C.pts 0) (param C.L 0) := by
    rw [C.origin]
    exact (C.pts_reg.differentiableAt (by decide)).hasFDerivAt
  have h := d₀.comp 0 (C.param_reg'.differentiable (by decide) 0).hasFDerivAt
  have d := h.unique ((slice_strict C.conf).hasFDerivAt.congr_of_eventuallyEq e)
  exact DFunLike.congr_fun d w

private lemma total_zero (v : Points 7) :
    ∃ a : Z, ∃ p : Vec 7 × skew, fderiv ℝ C.pts 0 a + extra 7 (C.pts 0) p = v := by
  obtain ⟨w,t,A,nw,h⟩ := splitAmbient C.conf v
  refine ⟨fderiv ℝ (param C.L) 0 ⟨w,nw⟩,(t,A),?_⟩
  rw [C.onto_subtype,C.pts_zero]
  funext i
  change w i + (t i • B i + A.val (B i)) = v i
  rw [← add_assoc,h]

private lemma total_surj :
    ∀ᶠ x in 𝓝 (0 : Z), ∀ v : Points 7, ∃ a : Z, ∃ p : Vec 7 × skew,
      fderiv ℝ C.pts x a + extra 7 (C.pts x) p = v := by
  let D := fderiv ℝ C.pts
  let S (x : Z) := LinearMap.range (D x).toLinearMap ⊔ LinearMap.range (extra 7 (C.pts x))
  have c : ContinuousAt D 0 := (C.pts_reg.fderiv_right (m := 1) (by decide)).continuousAt
  have s : ∀ᶠ x in 𝓝 (0 : Z), ∀ v : Points 7, v ∈ S x := by
    apply span_near S
    intro v
    obtain ⟨a,p,h⟩ := C.total_zero v
    refine ⟨fun x => D x a + extra 7 (C.pts x) p, ?_,h,fun x => ?_⟩
    · have ce := ((extra 7).flip p).continuous_of_finiteDimensional
      exact (c.clm_apply continuousAt_const).add (ce.continuousAt.comp C.pts_reg.continuousAt)
    · exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,rfl⟩
  filter_upwards [s] with x hx
  intro v
  obtain ⟨_,⟨a,rfl⟩,_,⟨p,rfl⟩,eq⟩ := Submodule.mem_sup.mp (hx v)
  exact ⟨a,p,eq⟩

private lemma velocity_orth (x a : Z) (hx : ContDiffAt ℝ 2 C.pts x) (i : Fin 7) :
    ⟪C.pts x i, fderiv ℝ C.pts x a i⟫ = 0 := by
  have h := (hx.differentiableAt (by decide)).hasFDerivAt
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have b := d.inner ℝ d
  have eq : (fun t : ℝ => ⟪C.pts (x+t • a) i,C.pts (x+t • a) i⟫) = fun _ => (1:ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq,C.unit _ i,one_pow]
  simp only [Function.comp_apply] at b
  rw [eq] at b
  have z := b.unique (hasDerivAt_const _ _)
  simp only [zero_smul,add_zero] at z
  rw [real_inner_comm (C.pts x i)] at z
  linarith

/-- The original normal coordinates still complement the rotation orbit at
neighbouring configurations. Radial directions have coefficient zero. -/
theorem velocities :
    ∀ᶠ x in 𝓝 (0 : Z), ∀ v, Tangent (C.pts x) v → ¬ Rotational (C.pts x) v →
      ∃ a : Z, ∃ A : skew, a ≠ 0 ∧
        ∀ i, v i = fderiv ℝ C.pts x a i + A.val (C.pts x i) := by
  filter_upwards [C.total_surj,C.pts_reg.eventually (by decide)] with x hx reg
  intro v t nr
  obtain ⟨a,⟨b,A⟩,ev⟩ := hx v
  have w (i) : v i = fderiv ℝ C.pts x a i + A.val (C.pts x i) := by
    have eq : v i = fderiv ℝ C.pts x a i +
        (b i • C.pts x i + A.val (C.pts x i)) := congrFun ev.symm i
    have sk := A.property (C.pts x i) (C.pts x i)
    rw [real_inner_comm (C.pts x i)] at sk
    have h := t i
    rw [eq,inner_add_right,inner_add_right,C.velocity_orth x a reg,real_inner_smul_right,
      real_inner_self_eq_norm_sq,C.unit x i] at h
    rw [eq,show b i = 0 by linarith,zero_smul,zero_add]
  refine ⟨a,A,fun z => nr ⟨A.val.toLinearMap,A.property,fun i => ?_⟩,w⟩
  rw [w,z,map_zero,Pi.zero_apply,zero_add]
  rfl

end Coords

variable {n : ℕ}

lemma sphere_zero (X v : Points n) : sphericalPath X v 0 = X :=
  funext fun i => Circle.p_zero X v i

lemma sphere_deriv (X v : Points n) : HasDerivAt (sphericalPath X v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Circle.q_zero] using Circle.hasDerivAt_sphericalPath_apply X v i 0

lemma sphere_reg (X v : Points n) : ContDiff ℝ 2 (sphericalPath X v) := by
  apply contDiff_pi.mpr
  intro i
  unfold sphericalPath
  fun_prop

variable {Y v : Points 7} {f : ℝ → ℝ}

def value (f : ℝ → ℝ) (Y : Points 7) : ℝ := Energy (dot f) Y

lemma low_tangent (hf : ContDiff ℝ 2 f) (m : Minimum (dot f) Y)
    (t : Tangent Y v) : fderiv ℝ (value f) Y v = 0 := by
  have hm : IsLocalMin (fun s => value f (sphericalPath Y v s)) (0 : ℝ) := by
    filter_upwards [(circle_variation _ f Y v hf.contDiffOn m.1 t).1] with s hs
    rw [sphere_zero]
    exact m.2 _ hs
  have a : ContDiffAt ℝ 2 (value f) Y := (energy_smooth hf).contDiffAt
  exact hm.hasDerivAt_eq_zero
    ((a.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (sphere_deriv Y v) (sphere_zero Y v).symm)

private lemma radial_accel {c : ℝ → Points 7}
    (hc : ContDiffAt ℝ 2 c 0) (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y)
    (dc : HasDerivAt c v 0) (i : Fin 7) :
    ⟪Y i,deriv (deriv c) 0 i⟫ + ‖v i‖^2 = 0 := by
  have eq : (fun s => ⟪c s i,deriv c s i⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [hc.eventually (by decide)] with t ht
    have d := hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i
    have a := d.inner ℝ d
    have e : (fun s => ⟪c s i,c s i⟫) = fun _ : ℝ => (1:ℝ) := by
      funext s; rw [real_inner_self_eq_norm_sq,uc s i,one_pow]
    rw [e] at a
    have z := a.unique (hasDerivAt_const _ _)
    rw [real_inner_comm (c t i)] at z
    linarith
  have hd : ContDiffAt ℝ 1 (deriv c) 0 := hc.derivWithin (by decide)
  have a := (hasDerivAt_pi.mp dc i).inner ℝ
    (hasDerivAt_pi.mp (hd.differentiableAt (by decide)).hasDerivAt i)
  have z := a.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
  simpa only [c0,dc.deriv,real_inner_self_eq_norm_sq] using z

/-- At a constrained minimum all unit curves with the same velocity
have the second derivative specified by the spherical path formula. -/
lemma curve_dd (hf : ContDiff ℝ 2 f) (m : Minimum (dot f) Y)
    (tv : Tangent Y v) {c : ℝ → Points 7} (hc : ContDiffAt ℝ 2 c 0)
    (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y) (dc : HasDerivAt c v 0) :
    deriv (deriv (fun t => value f (c t))) 0 = secondVar f Y v := by
  have hr := (sphere_reg Y v).contDiffAt (x := 0)
  have ur (t : ℝ) : UnitPoints (sphericalPath Y v t) :=
    fun i => Circle.sphericalPath_norm Y v m.1 tv i t
  have dr := sphere_deriv Y v
  have e := sphere_zero Y v
  have hF : ContDiffAt ℝ 2 (value f) Y := (energy_smooth hf).contDiffAt
  have a : deriv (deriv (fun t => value f (sphericalPath Y v t))) 0 = secondVar f Y v :=
    (circle_variation _ f Y v hf.contDiffOn m.1 tv).2.2.deriv
  rw [← a,(chain_dd hF hc c0 dc).deriv,(chain_dd hF hr e dr).deriv]
  apply congrArg (hessAt (value f) Y v + ·)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply low_tangent hf m
  intro i
  rw [Pi.sub_apply,inner_sub_right]
  linarith only [radial_accel hc uc c0 dc i,radial_accel hr ur e dr i]

namespace Coords

variable (C : Coords)

def moving (x a : Z) (A : skew) (t : ℝ) (i : Fin 7) :=
  exp (t • A.val) (C.pts (x+t • a) i)

private lemma moving_smooth (x a : Z) (c : ContDiffAt ℝ 2 C.pts x) (A : skew) :
    ContDiffAt ℝ 2 (C.moving x a A) 0 := by
  have p : ContDiffAt ℝ 2 C.pts (x+(0:ℝ) • a) := by simpa using c
  have q := p.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => x+t • a) 0 by fun_prop)
  have er : ContDiffAt ℝ 2 (fun t : ℝ => exp (t • A.val)) 0 :=
    (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
      (show ContDiffAt ℝ 2 (fun t : ℝ => t • A.val) 0 by fun_prop)
  exact contDiffAt_pi.mpr fun i => er.clm_apply (contDiffAt_pi.mp q i)

lemma moving_shape (x a : Z) (A : skew) (t : ℝ) :
    shape (C.moving x a A t) = shape (C.pts (x+t • a)) := by
  let R := exp (t • A.val)
  have hr (p : E) : ‖R p‖ = ‖p‖ := by
    have z := exp_inner (t • A) p p
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp z
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hr⟩).toLinearIsometryEquiv rfl
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

lemma moving_unit (x a : Z) (A : skew) (t : ℝ) :
    UnitPoints (C.moving x a A t) := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp (C.moving_shape x a A t)
  intro i
  rw [h,Q.norm_map,C.unit _ _]

lemma moving_d (x a : Z) (c : ContDiffAt ℝ 2 C.pts x) (A : skew) (v : Points 7)
    (ev : ∀ i, v i = fderiv ℝ C.pts x a i + A.val (C.pts x i)) :
    HasDerivAt (C.moving x a A) v 0 := by
  have h := (c.differentiableAt (by decide)).hasFDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have z := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply d
  rw [zero_smul ℝ A.val,exp_zero,one_mul] at z
  rw [ev]
  simpa only [moving,Function.comp_apply,zero_smul,add_zero,one_apply_eq_self,add_comm] using z

private lemma scaled_dd {f g : ℝ → ℝ} {p q t : ℝ} (c : ContDiffAt ℝ 2 f 0)
    (e : g =ᶠ[𝓝 0] fun s => p * f s + q) (h : HasDerivAt (deriv f) t 0) :
    deriv (deriv g) 0 = p*t := by
  have a : deriv g =ᶠ[𝓝 0] fun s => p * deriv f s := by
    refine e.deriv.trans ?_
    filter_upwards [c.eventually (by decide)] with s hs
    exact (((hs.differentiableAt (by decide)).hasDerivAt.const_mul p).add_const q).deriv
  exact a.deriv_eq.trans (h.const_mul p).deriv

lemma mix_smooth (H M : ℝ) : ContDiff ℝ 2 (designMix H M) := by
  rw [mix_eq]
  unfold expPot designForce cappedPot
  fun_prop

lemma at_min (h122 : M122) :
    ∀ᶠ x in 𝓝 (0:Z), ∀ H M : ℝ, M ≠ 0 → Minimum (dot (designMix H M)) (C.pts x) →
      fderiv ℝ (C.F H M) x = 0 := by
  filter_upwards [((C.energy_eq h122).and C.config).eventually_nhds] with x h
  intro H M hM m
  have hm : IsLocalMin (C.F H M) x := by
    filter_upwards [h] with y hy
    have a := m.2 _ hy.2
    rw [h.self_of_nhds.1 H M hM,hy.1 H M hM] at a
    linarith
  exact hm.fderiv_eq_zero

lemma lift_hessian (h122 : M122) :
    ∀ᶠ x in 𝓝 (0:Z), ∀ H M : ℝ, M ≠ 0 → Minimum (dot (designMix H M)) (C.pts x) →
      (∀ a, a ≠ 0 → 0 < hessAt (C.F H M) x a) →
      Nondegenerate (designMix H M) (C.pts x) := by
  filter_upwards [C.velocities,C.pts_reg.eventually (by decide),C.F_near,
    (C.energy_eq h122).eventually_nhds] with x lift cx reg rep
  intro H M hM m hess v tv nr
  obtain ⟨a,A,ne,ev⟩ := lift v tv nr
  have d := C.moving_d x a cx A v ev
  have c₀ : C.moving x a A 0 = C.pts x := by
    funext i; rw [moving,zero_smul ℝ A.val,exp_zero,zero_smul,add_zero]; rfl
  have hh := curve_dd (mix_smooth H M) m tv (C.moving_smooth x a cx A)
    (C.moving_unit x a A) c₀ d
  have t : Tendsto (fun s : ℝ => x+s • a) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using (line_d x a 0).continuousAt.tendsto
  have eq : (fun s => value (designMix H M) (C.moving x a A s)) =ᶠ[𝓝 0]
      fun s : ℝ => 1 * C.F H M (x+s • a) + offset M := by
    filter_upwards [t.eventually rep] with s hs
    rw [one_mul,add_comm]
    exact (energy_shape _ (C.moving_shape x a A s)).trans (hs H M hM)
  have c : ContDiffAt ℝ 2 (C.F H M) (x+(0:ℝ) • a) := by simpa using reg H M
  have r : ContDiffAt ℝ 2 (fun s : ℝ => C.F H M (x+s • a)) 0 :=
    c.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => x+t • a) 0 by fun_prop)
  rw [scaled_dd r eq (line_dd (reg H M) a),one_mul] at hh
  exact (hess a ne).trans_eq hh

end Coords

end Sphere.Work.M567
