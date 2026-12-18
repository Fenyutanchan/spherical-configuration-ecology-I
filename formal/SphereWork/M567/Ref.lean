import SphereWork.M567.Circle
import SphereWork.M567.Dimension
import SphereWork.M567.Action
import SphereTasks.Part3

/-!
# M567：七点参照、强罚项坐标与二设计

参照 `B = reference7`（M320：互异单位点、二设计、`C2v [1,2,4]`）。二设计的点张成全空间，
故截面 `V` 为十一维。强罚项坐标取质心三个分量与二阶矩无迹部分在标准正交基下的五个分量；
对单位点，前三个的平方和为 `‖S‖²`，后五个的平方和为 `frameError`，全为零当且仅当二设计。
二阶矩的写法与 `strong` 的定义改编自已合并的 `SphereWork/M564/Tensor.lean`、`Strong.lean`
（@inertia42，PR #853，CC BY-NC 4.0）。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

def B : Points 7 := reference7
abbrev V := sectionSpace B

lemma inner_coord (x y : E) : ⟪x,y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]

def mu (X : Points 7) (a : Fin 3) : ℝ := ∑ i, X i a

def quad (X : Points 7) (a b : Fin 3) : ℝ := ∑ i, X i a * X i b

lemma quad_symm (X : Points 7) (a b : Fin 3) : quad X a b = quad X b a := by
  simp only [quad,mul_comm]

lemma trace_quad {X : Points 7} (u : UnitPoints X) :
    quad X 0 0 + quad X 1 1 + quad X 2 2 = 7 := by
  have h (i : Fin 7) : ∑ a, X i a * X i a = 1 := by
    rw [← inner_coord,real_inner_self_eq_norm_sq,u,one_pow]
  have s := congrArg (fun f : Fin 7 → ℝ => ∑ i, f i) (funext h)
  simpa only [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,quad] using s

/-- 二设计的点张成全空间。 -/
lemma design_full {X : Points 7} (h : design7 X) : FullRank X := by
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have h0 (i : Fin 7) : ⟪X i,x⟫ = 0 := hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have hq (a b : Fin 3) : quad X a b = if a = b then 7/3 else 0 := by
    have := h.2.2 a b
    simpa [quad] using this
  have e : ∑ i, ⟪X i,x⟫^2 = x 0^2 * quad X 0 0 + x 1^2 * quad X 1 1 + x 2^2 * quad X 2 2 +
      2*x 0*x 1*quad X 0 1 + 2*x 0*x 2*quad X 0 2 + 2*x 1*x 2*quad X 1 2 := by
    simp only [inner_coord,Fin.sum_univ_three,quad,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,
    hq] at e
  norm_num at e
  have z0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have z1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have z2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  change x = 0
  ext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2

section ref
variable (h320 : M320)
include h320

lemma configured : Configuration B := h320.1

lemma design_B : design7 B := ⟨h320.1.2,h320.2.1⟩

lemma full : FullRank B := design_full (design_B h320)

lemma dimV : Module.finrank ℝ V = 11 := Dim.section_dim (configured h320) (full h320)

lemma base_type : HasType B C2v [1,2,4] := h320.2.2.1

end ref

/-- 后五个分量是二阶矩无迹部分在标准正交基下的坐标。 -/
def strong (X : Points 7) : Vec 8 :=
  ![mu X 0, mu X 1, mu X 2,
    (quad X 0 0 - quad X 1 1) / √2, (quad X 0 0 + quad X 1 1 - 2*quad X 2 2) / √6,
    √2 * quad X 0 1, √2 * quad X 0 2, √2 * quad X 1 2]

lemma component_smooth (i : Fin 7) (a : Fin 3) :
    ContDiff ℝ 2 (fun X : Points 7 => X i a) :=
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj a
  p.contDiff.comp (show ContDiff ℝ 2 (fun X : Points 7 => X i) by fun_prop)

lemma mu_smooth (a) : ContDiff ℝ 2 (fun X : Points 7 => mu X a) :=
  ContDiff.sum fun i _ => component_smooth i a

lemma quad_smooth (a b) : ContDiff ℝ 2 (fun X : Points 7 => quad X a b) :=
  ContDiff.sum fun i _ => (component_smooth i a).mul (component_smooth i b)

lemma strong_reg : ContDiff ℝ 2 strong := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact mu_smooth 0
  · exact mu_smooth 1
  · exact mu_smooth 2
  · exact ((quad_smooth 0 0).sub (quad_smooth 1 1)).div_const _
  · exact (((quad_smooth 0 0).add (quad_smooth 1 1)).sub
      (contDiff_const.mul (quad_smooth 2 2))).div_const _
  · exact contDiff_const.mul (quad_smooth 0 1)
  · exact contDiff_const.mul (quad_smooth 0 2)
  · exact contDiff_const.mul (quad_smooth 1 2)

lemma sum_apply (X : Points 7) (a : Fin 3) : (∑ i, X i) a = mu X a := by
  simp [mu]

lemma centroid_sq (X : Points 7) : ‖∑ i, X i‖^2 = ∑ a, (mu X a)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_coord]
  simp only [sum_apply,sq]

lemma frame_eq {X : Points 7} (u : UnitPoints X) :
    frameError X = (strong X 3)^2 + (strong X 4)^2 + (strong X 5)^2 + (strong X 6)^2 +
      (strong X 7)^2 := by
  have t := trace_quad u
  have e : frameError X = (quad X 0 0 - 7/3)^2 + (quad X 1 1 - 7/3)^2 + (quad X 2 2 - 7/3)^2 +
      2*(quad X 0 1)^2 + 2*(quad X 0 2)^2 + 2*(quad X 1 2)^2 := by
    simp only [frameError,Fin.sum_univ_three]
    rw [show ∑ i, X i 0 * X i 0 = quad X 0 0 from rfl,show ∑ i, X i 0 * X i 1 = quad X 0 1 from rfl,
      show ∑ i, X i 0 * X i 2 = quad X 0 2 from rfl,show ∑ i, X i 1 * X i 0 = quad X 1 0 from rfl,
      show ∑ i, X i 1 * X i 1 = quad X 1 1 from rfl,show ∑ i, X i 1 * X i 2 = quad X 1 2 from rfl,
      show ∑ i, X i 2 * X i 0 = quad X 2 0 from rfl,show ∑ i, X i 2 * X i 1 = quad X 2 1 from rfl,
      show ∑ i, X i 2 * X i 2 = quad X 2 2 from rfl,quad_symm X 1 0,quad_symm X 2 0,
      quad_symm X 2 1]
    norm_num
    ring
  rw [e]
  simp only [strong,Matrix.cons_val]
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  linear_combination ((quad X 0 0 + quad X 1 1 + quad X 2 2 - 7)/3) * t

lemma centroid_eq (X : Points 7) :
    ‖∑ i, X i‖^2 = (strong X 0)^2 + (strong X 1)^2 + (strong X 2)^2 := by
  rw [centroid_sq,Fin.sum_univ_three]
  rfl

/-- 强罚项坐标的加权平方和：前三个权 `α`，后五个权 `β`。 -/
def weights (α β : ℝ) (i : Fin 8) := if i.val < 3 then α else β

lemma strong_weighted {X : Points 7} (u : UnitPoints X) (α β : ℝ) :
    ∑ i, weights α β i * (strong X i)^2 = α * ‖∑ i, X i‖^2 + β * frameError X := by
  rw [centroid_eq,frame_eq u,Fin.sum_univ_eight]
  simp only [weights]
  norm_num
  ring

lemma design_strong {X : Points 7} (h : design7 X) : strong X = 0 := by
  have h1 (a : Fin 3) : mu X a = 0 := by
    rw [← sum_apply,h.2.1]; rfl
  have h2 (a b : Fin 3) : quad X a b = if a = b then 7/3 else 0 := by
    have := h.2.2 a b
    simpa [quad] using this
  funext i
  fin_cases i <;> norm_num [strong,h1,h2]

lemma strong_design {X : Points 7} (u : UnitPoints X) (h : strong X = 0) : design7 X := by
  have c := congrFun h
  have m (a : Fin 3) : mu X a = 0 := by
    fin_cases a
    · exact c 0
    · exact c 1
    · exact c 2
  have d3 : (quad X 0 0 - quad X 1 1) / √2 = 0 := c 3
  have d4 : (quad X 0 0 + quad X 1 1 - 2*quad X 2 2) / √6 = 0 := c 4
  have d5 : √2 * quad X 0 1 = 0 := c 5
  have d6 : √2 * quad X 0 2 = 0 := c 6
  have d7 : √2 * quad X 1 2 = 0 := c 7
  have s2 : (√2:ℝ) ≠ 0 := by positivity
  have s6 : (√6:ℝ) ≠ 0 := by positivity
  have e3 := (div_eq_zero_iff.mp d3).resolve_right s2
  have e4 := (div_eq_zero_iff.mp d4).resolve_right s6
  have e5 := (mul_eq_zero.mp d5).resolve_left s2
  have e6 := (mul_eq_zero.mp d6).resolve_left s2
  have e7 := (mul_eq_zero.mp d7).resolve_left s2
  have t := trace_quad u
  refine ⟨u,?_,?_⟩
  · change ∑ i, X i = 0
    ext a
    rw [sum_apply,m]
    rfl
  · intro a b
    change quad X a b = _
    have q00 : quad X 0 0 = 7/3 := by linarith
    have q11 : quad X 1 1 = 7/3 := by linarith
    have q22 : quad X 2 2 = 7/3 := by linarith
    fin_cases a <;> fin_cases b <;> norm_num [q00,q11,q22,e5,e6,e7,quad_symm X 1 0,
      quad_symm X 2 0,quad_symm X 2 1]

end Sphere.Work.M567
