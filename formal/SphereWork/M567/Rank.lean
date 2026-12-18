import SphereWork.M567.Energy

/-!
# M567：强罚项坐标在截面上满秩

由 M122，强罚项坐标全为零在全等下保持，故在参照的旋转轨道上恒为零，旋转方向的微分为零。
强罚项坐标沿切向的微分是质心的变化与 `dSecond` 的无迹分量；M309 说明二者可任意指定，
故截面上的线性化满射，核为三维，再取三个线性坐标分离这个核。
旋转轨道与切向分解改编自已合并的 `SphereWork/M564/Projection.lean`、`Select.lean`
（@inertia42，PR #853，CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace Module

lemma strong_move (h122 : M122) {X Y : Points 7} (ux : UnitPoints X) (uy : UnitPoints Y)
    (e : shape X = shape Y) (h : strong Y = 0) : strong X = 0 := by
  obtain ⟨a1,a2⟩ := h122 7 X ux
  obtain ⟨b1,b2⟩ := h122 7 Y uy
  have m1 : moment X 1 = moment Y 1 := energy_shape _ e
  have m2 : moment X 2 = moment Y 2 := energy_shape _ e
  have sy : ‖∑ i, Y i‖^2 = 0 := by rw [centroid_eq,h]; simp
  have fy : frameError Y = 0 := by rw [frame_eq uy,h]; simp
  have sx : ‖∑ i, X i‖^2 = 0 := by linarith
  have fx : frameError X = 0 := by linarith
  rw [centroid_eq] at sx
  rw [frame_eq ux] at fx
  have p (i : Fin 8) : 0 ≤ (strong X i)^2 := sq_nonneg _
  funext i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Pi.zero_apply] <;>
    apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp <;>
    linarith [p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7]

abbrev Tan := {w : Points 7 // Tangent B w}

def turns (A : skew) (t : ℝ) (i : Fin 7) := exp (t • A.val) (B i)

lemma turns_zero (A : skew) : turns A 0 = B := by
  funext i; rw [turns,zero_smul ℝ A.val,exp_zero]; rfl

lemma turns_d (A : skew) : HasDerivAt (turns A) (fun i => A.val (B i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply (hasDerivAt_const (0:ℝ) (B i))
  rw [zero_smul ℝ A.val,exp_zero,one_mul,map_zero,add_zero] at h
  exact h

lemma turns_shape (A : skew) (t : ℝ) : shape (turns A t) = shape B := by
  let R := exp (t • A.val)
  have hr (p : E) : ‖R p‖ = ‖p‖ := by
    have z := exp_inner (t • A) p p
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp z
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hr⟩).toLinearIsometryEquiv rfl
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

lemma turns_strong (h122 : M122) (h320 : M320) (A : skew) (t : ℝ) :
    strong (turns A t) = 0 := by
  have hu (i : Fin 7) : ‖turns A t i‖ = 1 := by
    have z := exp_inner (t • A) (B i) (B i)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,(configured h320).2 i] at z
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp z
  exact strong_move h122 hu (configured h320).2 (turns_shape A t)
    (design_strong (design_B h320))

lemma normal_part (v : Tan) : ∃ w : V, ∃ A : skew,
    v.val = w.val + (fun i => A.val (B i)) := by
  obtain ⟨A,h⟩ := project B v.val
  let w : Points 7 := fun i => v.val i - A.val (B i)
  have nw : normalSlice B w := by
    refine ⟨fun i => ?_,?_⟩
    · have e := A.property (B i) (B i)
      rw [real_inner_comm (B i)] at e
      unfold w; rw [inner_sub_right,v.property i]; linarith
    · rintro z ⟨R,r,e⟩
      simp only [e]
      exact h ⟨R.toContinuousLinearMap,r⟩
  exact ⟨⟨w,nw⟩,A,funext fun i => (sub_add_cancel _ _).symm⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Points 7 → W}

def lin (F : Points 7 → W) : V →L[ℝ] W :=
  (fderiv ℝ F B).comp (sectionSpace B).subtypeL

lemma lin_has (h320 : M320) (h : ContDiff ℝ 2 F) :
    HasFDerivAt (F ∘ sliceMap B) (lin F) 0 := by
  have c : HasFDerivAt F (fderiv ℝ F B) (sliceMap B 0) := by
    rw [slice_zero]; exact (h.differentiable (by decide) B).hasFDerivAt
  exact c.comp 0 (slice_strict (configured h320)).hasFDerivAt

lemma restrict_d (h : ContDiff ℝ 2 F) (rot : ∀ A t, F (turns A t) = 0)
    (v : Tan) (w : V) (A : skew) (e : v.val = w.val + fun i => A.val (B i)) :
    fderiv ℝ F B v.val = lin F w := by
  have d := (h.differentiable (by decide) B).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (turns_d A) (turns_zero A).symm
  change HasDerivAt (fun t => F (turns A t)) _ _ at d
  rw [funext (rot A)] at d
  rw [e,map_add,d.unique (hasDerivAt_const _ _),add_zero]; rfl

/-! ## 强罚项坐标的方向导数 -/

/-- `strong` 在 `X` 沿 `w` 的方向导数。 -/
def strongLin (X w : Points 7) : Vec 8 :=
  ![mu w 0, mu w 1, mu w 2,
    (dSecond X w 0 0 - dSecond X w 1 1) / √2,
    (dSecond X w 0 0 + dSecond X w 1 1 - 2 * dSecond X w 2 2) / √6,
    √2 * dSecond X w 0 1, √2 * dSecond X w 0 2, √2 * dSecond X w 1 2]

lemma mu_line (X w : Points 7) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => mu (X + t • w) a) (mu w a) 0 := by
  have e : (fun t : ℝ => mu (X + t • w) a) = fun t => mu X a + t * mu w a := by
    funext t
    simp only [mu,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,Finset.mul_sum]
  rw [e]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (mu w a)).const_add (mu X a)

lemma quad_line (X w : Points 7) (a b : Fin 3) :
    HasDerivAt (fun t : ℝ => quad (X + t • w) a b) (dSecond X w a b) 0 := by
  have e : (fun t : ℝ => quad (X + t • w) a b) =
      fun t => quad X a b + t * dSecond X w a b + t^2 * quad w a b := by
    funext t
    simp only [quad,dSecond,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => quad X a b + t * dSecond X w a b) (dSecond X w a b) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dSecond X w a b)).const_add (quad X a b)
  have h2 : HasDerivAt (fun t : ℝ => t^2 * quad w a b) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const (quad w a b)
  simpa using h1.fun_add h2

lemma strong_line (X w : Points 7) :
    HasDerivAt (fun t : ℝ => strong (X + t • w)) (strongLin X w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact mu_line X w 0
  · exact mu_line X w 1
  · exact mu_line X w 2
  · exact ((quad_line X w 0 0).sub (quad_line X w 1 1)).div_const _
  · exact (((quad_line X w 0 0).add (quad_line X w 1 1)).sub
      ((quad_line X w 2 2).const_mul 2)).div_const _
  · exact (quad_line X w 0 1).const_mul _
  · exact (quad_line X w 0 2).const_mul _
  · exact (quad_line X w 1 2).const_mul _

lemma strong_fderiv (X w : Points 7) : fderiv ℝ strong X w = strongLin X w := by
  have d := (strong_reg.differentiable (by decide) X).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (show HasDerivAt (fun t : ℝ => X + t • w) w 0 by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add X) (by simp)
  exact d.unique (strong_line X w)

/-! ## 满秩与三个自由坐标 -/

private lemma three_on (K : Submodule ℝ V) (dim : finrank ℝ K = 3) :
    ∃ L : V →L[ℝ] Vec 3, ∀ v ∈ K, L v = 0 → v = 0 := by
  have : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  obtain ⟨K',hK'⟩ := Submodule.exists_isCompl K
  let J := Submodule.projectionOnto K K' hK'
  let q : K ≃ₗ[ℝ] Vec 3 := LinearEquiv.ofFinrankEq _ _ (by rw [dim]; simp [Vec])
  refine ⟨(q.toLinearMap.comp J).toContinuousLinearMap,fun v s t => ?_⟩
  let u : K := ⟨v,s⟩
  have eq : J (u : V) = u := Submodule.projectionOnto_apply_left hK' u
  have z : q (J v) = 0 := t
  rw [show v = (u : V) from rfl,eq] at z
  exact congrArg Subtype.val (q.map_eq_zero_iff.mp z)

section onto
variable (h122 : M122) (h309 : M309) (h320 : M320)
include h122 h309 h320

/-- 截面上强罚项坐标的线性化满射（M309）。 -/
lemma strong_onto : Function.Surjective (lin strong) := by
  intro y
  let b : E := xyz (y 0) (y 1) (y 2)
  let p := y 3 * √2
  let q := y 4 * √6
  let A : Form3 := ![![(q/3 + p)/2, y 5/√2, y 6/√2],
    ![y 5/√2, (q/3 - p)/2, y 7/√2], ![y 6/√2, y 7/√2, -(q/3)]]
  have tA : tracelessSym A := by
    refine ⟨fun i j => ?_,?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · simp only [Fin.sum_univ_three,A]
      norm_num
      ring
  obtain ⟨w,tw,sw,dw⟩ := h309 B (design_B h320) b A tA
  obtain ⟨v,R,e⟩ := normal_part ⟨w,tw⟩
  refine ⟨v,?_⟩
  rw [← restrict_d strong_reg (turns_strong h122 h320) ⟨w,tw⟩ v R e,strong_fderiv]
  have m (a : Fin 3) : mu w a = b a := by rw [← sum_apply,sw]
  have s2 : (√2:ℝ) ≠ 0 := by positivity
  have s6 : (√6:ℝ) ≠ 0 := by positivity
  funext i
  fin_cases i <;> simp only [strongLin,dw,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    Matrix.cons_val,m,b,A]
  · rfl
  · rfl
  · rfl
  · simp only [p,q]; field_simp; ring
  · simp only [p,q]; field_simp; ring
  · field_simp
  · field_simp
  · field_simp

lemma kernel_dim : finrank ℝ (LinearMap.ker (lin strong).toLinearMap) = 3 := by
  have e := (lin strong).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (strong_onto h122 h309 h320),finrank_top,dimV h320] at e
  have h : finrank ℝ (Vec 8) = 8 := by simp [Vec]
  omega

/-- 三个线性坐标分离强罚项坐标的核。 -/
theorem select_three : ∃ L : V →L[ℝ] Vec 3, ∀ v : V, lin strong v = 0 → L v = 0 → v = 0 := by
  obtain ⟨L,hL⟩ := three_on _ (kernel_dim h122 h309 h320)
  exact ⟨L,fun v s t => hL v s t⟩

end onto

end Sphere.Work.M567
