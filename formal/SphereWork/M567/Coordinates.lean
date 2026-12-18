import SphereWork.M567.Rank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# M567：参照附近的坐标

截面参数 `v ↦ (strong (sliceMap B v), 0, L v)` 在原点的微分是单射，而两边都是十一维，
由逆函数定理得到局部逆 `J`。坐标 `x = (x₁, 0, y)` 的前八个分量恰为强罚项坐标，
后三个是分离强罚项核的自由坐标；中间的 `Vec 0` 对应 M514 中空的 `T`。
改编自已合并的 `SphereWork/M564/Coordinates.lean`（@inertia42，PR #853，CC BY-NC 4.0），
其逆函数论证又改编自 `SphereWork/M506/Implicit.lean`（@inertia42，PR #836）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module

abbrev Z := MultiCoord 8 0 3

def param (L : V →L[ℝ] Vec 3) (v : V) : Z := (strong (sliceMap B v), 0, L v)

lemma param_reg (h320 : M320) (L : V →L[ℝ] Vec 3) : ContDiff ℝ 2 (param L) :=
  (strong_reg.comp ((slice_smooth (configured h320)).of_le (by decide))).prodMk
    (contDiff_const.prodMk L.contDiff)

lemma param_zero (h320 : M320) (L : V →L[ℝ] Vec 3) : param L 0 = 0 := by
  rw [param,slice_zero,design_strong (design_B h320),map_zero]
  rfl

lemma param_d (h320 : M320) (L : V →L[ℝ] Vec 3) (v : V) :
    fderiv ℝ (param L) 0 v = (lin strong v,0,L v) := by
  have h : HasFDerivAt (param L)
      ((lin strong).prod ((0 : V →L[ℝ] Vec 0).prod L)) 0 :=
    (lin_has h320 strong_reg).prodMk ((hasFDerivAt_const _ _).prodMk L.hasFDerivAt)
  rw [h.fderiv]
  rfl

structure Coords where
  conf : Configuration B
  L : V →L[ℝ] Vec 3
  J : Z → V
  origin : param L 0 = 0
  zero : J 0 = 0
  reg : ContDiffAt ℝ 2 J 0
  left : ∀ᶠ v in 𝓝 (0:V), J (param L v) = v
  right : ∀ᶠ x in 𝓝 (0:Z), param L (J x) = x

theorem exist_coords (h122 : M122) (h309 : M309) (h320 : M320) : Nonempty Coords := by
  obtain ⟨L,hL⟩ := select_three h122 h309 h320
  let D := fderiv ℝ (param L) 0
  have inj : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    change fderiv ℝ (param L) 0 v = 0 at h
    rw [param_d h320] at h
    exact hL v (congrArg Prod.fst h) (congrArg (fun p : Z => p.2.2) h)
  have eq : finrank ℝ V = finrank ℝ Z := by
    rw [dimV h320]
    simp [Z,MultiCoord,Vec,finrank_prod]
  let E := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap inj eq).toContinuousLinearEquiv
  have c := (param_reg h320 L).contDiffAt (x := 0)
  have d : HasFDerivAt (param L) (E : V →L[ℝ] Z) 0 :=
    (c.differentiableAt (by decide)).hasFDerivAt
  have s := c.hasStrictFDerivAt d (by decide)
  let J := s.localInverse (param L) E 0
  have hJ : ContDiffAt ℝ 2 J (param L 0) := c.to_localInverse d (by decide)
  have z : J (param L 0) = 0 := s.localInverse_apply_image
  have r : ∀ᶠ x in 𝓝 (param L 0), param L (J x) = x := s.eventually_right_inverse
  rw [param_zero h320] at hJ z r
  exact ⟨configured h320,L,J,param_zero h320 L,z,hJ,s.eventually_left_inverse,r⟩

namespace Coords

variable (C : Coords)

def pts (x : Z) := sliceMap B (C.J x)

lemma pts_zero : C.pts 0 = B := by rw [pts,C.zero,slice_zero]

lemma pts_reg : ContDiffAt ℝ 2 C.pts 0 :=
  ((slice_smooth C.conf).of_le (by decide)).contDiffAt.comp _ C.reg

lemma unit (x : Z) : UnitPoints (C.pts x) :=
  unit_slice C.conf (show normalSlice B (C.J x).val from (C.J x).property).1

lemma config : ∀ᶠ x in 𝓝 (0 : Z), Configuration (C.pts x) := by
  have t := C.reg.continuousAt.tendsto
  rw [C.zero] at t
  exact t.eventually (slice_config C.conf)

lemma strong_eq : ∀ᶠ x in 𝓝 (0:Z), strong (C.pts x) = x.1 :=
  C.right.mono fun _ h => congrArg Prod.fst h

lemma param_reg' : ContDiff ℝ 2 (param C.L) := by
  have c := C.conf
  refine (strong_reg.comp ((slice_smooth c).of_le (by decide))).prodMk
    (contDiff_const.prodMk C.L.contDiff)

end Coords

end Sphere.Work.M567
