import SphereWork.M567.Lower

/-!
# M567：罚项模型与自由方向的正曲率

在坐标 `z` 下，能量等于常数加 `momentPenalty (D M) (√M) 0 (rest H M)`，其中
`rest H M z = E_K (pts z) + rem M (pts z)`，极限 `P H z = E_K (pts z)`。
自由坐标轴上 `pts (0, 0, y)` 是二设计，由 M566 的商距离平方增长、`shape_lower`
与坐标的局部利普希茨性，`P H` 沿自由方向二次增长，故一阶导数为零、二阶导数为正。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- 空的 `T`。 -/
def T0 (_ : Z) : Vec 0 := 0

def bcoef (M : ℝ) : ℝ := Real.sqrt M

/-- 一维：二次增长给出正的二阶导数。 -/
lemma growth_hess {g : ℝ → ℝ} {β α : ℝ} (hα : 0 < α) (hc : ContDiffAt ℝ 2 g 0)
    (h2 : HasDerivAt (deriv g) β 0) (grow : ∀ᶠ t in 𝓝 0, g 0 + α * t^2 ≤ g t) :
    deriv g 0 = 0 ∧ 0 < β := by
  have hmin : IsLocalMin g 0 := by
    filter_upwards [grow] with t ht
    nlinarith [sq_nonneg t]
  have d0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  refine ⟨d0,?_⟩
  by_contra hb
  push Not at hb
  have lo := h2.isLittleO
  rw [Asymptotics.isLittleO_iff] at lo
  have e1 := lo (c := α/2) (by positivity)
  have e2 : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g t :=
    (hc.eventually (by decide)).mono fun t h => h.differentiableAt (by decide)
  obtain ⟨r,hr,hall⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and grow))
  have mem (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ r/2) : dist s 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]; linarith
  set t := r/2
  have tp : 0 < t := by positivity
  have cont : ContinuousOn g (Set.Icc 0 t) := fun s hs =>
    ((hall (mem s hs.1 hs.2)).2.1).continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ g (Set.Ioo 0 t) := fun s hs =>
    ((hall (mem s hs.1.le hs.2.le)).2.1).differentiableWithinAt
  obtain ⟨ξ,hξ,eξ⟩ := exists_deriv_eq_slope g tp cont diff
  have bξ := (hall (mem ξ hξ.1.le hξ.2.le)).1
  simp only [d0,sub_zero,Real.norm_eq_abs,smul_eq_mul] at bξ
  rw [abs_of_pos hξ.1] at bξ
  have up : deriv g ξ ≤ α/2 * ξ := by
    have := (abs_le.mp bξ).2
    have : ξ * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.1.le hb
    linarith
  have gt := (hall (mem t tp.le le_rfl)).2.2
  have slope : g t - g 0 = deriv g ξ * t := by
    rw [eξ,sub_zero]; field_simp
  have : g t - g 0 ≤ α/2 * ξ * t := by
    rw [slope]; exact mul_le_mul_of_nonneg_right up tp.le
  have h3 : α/2 * ξ * t ≤ α/2 * t * t := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hξ.2.le (by positivity : 0 ≤ α/2)) tp.le
    linarith
  have h4 : α/2 * t * t < α * t^2 := by nlinarith [mul_pos hα (mul_pos tp tp)]
  linarith

namespace Coords

variable (C : Coords)

def P (H : ℝ) (z : Z) : ℝ := kpot H (C.pts z)

def rest (H M : ℝ) (z : Z) : ℝ := C.P H z + rem M (C.pts z)

def F (H M : ℝ) := momentPenalty (D M) (bcoef M) T0 (C.rest H M)

lemma energy_eq (h122 : M122) :
    ∀ᶠ z in 𝓝 (0:Z), ∀ H M : ℝ, M ≠ 0 →
      Energy (dot (designMix H M)) (C.pts z) = offset M + C.F H M z := by
  filter_upwards [C.strong_eq] with z e
  intro H M hM
  rw [energy_split h122 hM (C.unit z),e]
  simp only [F,momentPenalty,rest,P,T0,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,
    zero_div,add_zero]
  ring

lemma P_reg (H : ℝ) : ContDiffAt ℝ 2 (C.P H) 0 :=
  (kpot_smooth H).contDiffAt.comp _ C.pts_reg

lemma pts_near : ∀ᶠ z in 𝓝 (0:Z), ContDiffAt ℝ 2 C.pts z :=
  C.pts_reg.eventually (by decide)

lemma rest_near : ∀ᶠ z in 𝓝 (0:Z), ∀ H M : ℝ, ContDiffAt ℝ 2 (C.rest H M) z := by
  filter_upwards [C.pts_near] with z hz H M
  exact ((kpot_smooth H).contDiffAt.comp z hz).add ((rem_smooth M).contDiffAt.comp z hz)

lemma F_near : ∀ᶠ z in 𝓝 (0:Z), ∀ H M : ℝ, ContDiffAt ℝ 2 (C.F H M) z := by
  filter_upwards [C.rest_near] with z r H M
  have a : ContDiffAt ℝ 2 (fun x : Z => ∑ i, D M i * x.1 i ^ 2) z := by fun_prop
  have b : ContDiffAt ℝ 2 (fun x : Z => ∑ i, (T0 x i)^2) z := by
    simp only [T0,Finset.univ_eq_empty,Finset.sum_empty]
    exact contDiffAt_const
  exact ((a.div_const _).add ((contDiffAt_const.mul b).div_const _)).add (r H M)

/-- 坐标关于截面参数局部利普希茨。 -/
lemma coord_lower : ∃ K > 0, ∀ᶠ x in 𝓝 (0:Z), ‖x‖ ≤ K * ‖C.J x‖ := by
  have c1 : ContDiffAt ℝ 1 (param C.L) 0 := (C.param_reg'.of_le (by decide)).contDiffAt
  obtain ⟨K,t,ht,lip⟩ := c1.exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  have tJ : Tendsto C.J (𝓝 0) (𝓝 0) := by
    have := C.reg.continuousAt.tendsto
    rwa [C.zero] at this
  filter_upwards [C.right,tJ.eventually ht] with x hr hx
  have h0 : (0:V) ∈ t := mem_of_mem_nhds ht
  have l := lip.norm_sub_le hx h0
  rw [hr,C.origin,sub_zero,sub_zero] at l
  calc ‖x‖ ≤ K * ‖C.J x‖ := l
    _ ≤ (K+1) * ‖C.J x‖ := by gcongr; linarith

section free
variable (h320 : M320) {H c : ℝ} (hc : 0 < c)
  (grow : ∀ X : Points 7, design7 X → kpot H B + c * dist (shape X) (shape B)^2 ≤ kpot H X)
include h320 hc grow

/-- 自由坐标轴上的二次增长。 -/
lemma free_growth : ∃ α > 0, ∀ᶠ x in 𝓝 (0:Z), x.1 = 0 →
    C.P H 0 + α * ‖x‖^2 ≤ C.P H x := by
  obtain ⟨κ,hκ,lo⟩ := shape_lower h320
  obtain ⟨K,hK,cl⟩ := C.coord_lower
  have tJ : Tendsto C.J (𝓝 0) (𝓝 0) := by
    have := C.reg.continuousAt.tendsto
    rwa [C.zero] at this
  refine ⟨c * (κ/K)^2,by positivity,?_⟩
  filter_upwards [C.strong_eq,cl,tJ.eventually lo] with x hs hl hd
  intro h1
  have des : design7 (C.pts x) := strong_design (C.unit x) (by rw [hs,h1])
  have g := grow _ des
  have p0 : C.P H 0 = kpot H B := by rw [P,C.pts_zero]
  rw [p0]
  change kpot H B + c * (κ/K)^2 * ‖x‖^2 ≤ kpot H (C.pts x)
  have a : κ/K * ‖x‖ ≤ dist (shape (C.pts x)) (shape B) := by
    calc κ/K * ‖x‖ ≤ κ/K * (K * ‖C.J x‖) := by gcongr
      _ = κ * ‖C.J x‖ := by field_simp
      _ ≤ _ := hd
  have b : (κ/K * ‖x‖)^2 ≤ dist (shape (C.pts x)) (shape B)^2 :=
    pow_le_pow_left₀ (by positivity) a 2
  nlinarith

lemma P_flat (y : Vec 3) : fderiv ℝ (C.P H) 0 ((0,0,y) : Z) = 0 := by
  obtain ⟨α,hα,gr⟩ := C.free_growth h320 hc grow
  let v : Z := (0,0,y)
  have tl : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (mul_d v 0).continuousAt.tendsto
  have hmin : IsLocalMin (fun t : ℝ => C.P H (t • v)) 0 := by
    filter_upwards [tl.eventually gr] with t ht
    have e1 : (t • v).1 = 0 := by simp [v]
    have := ht e1
    simp only [zero_smul]
    nlinarith [sq_nonneg ‖t • v‖]
  have d := (C.P_reg H).differentiableAt (by decide) |>.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (mul_d v 0) (by simp)
  exact (hmin.hasDerivAt_eq_zero d)

lemma P_pos (y : Vec 3) (ne : y ≠ 0) : 0 < hessAt (C.P H) 0 ((0,0,y) : Z) := by
  obtain ⟨α,hα,gr⟩ := C.free_growth h320 hc grow
  let v : Z := (0,0,y)
  have nv : 0 < ‖v‖ := by
    have : v ≠ 0 := fun h => ne (congrArg (fun p : Z => p.2.2) h)
    exact norm_pos_iff.mpr this
  have tl : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (mul_d v 0).continuousAt.tendsto
  have c2 : ContDiffAt ℝ 2 (fun t : ℝ => C.P H (t • v)) 0 := by
    have p : ContDiffAt ℝ 2 (C.P H) ((0:ℝ) • v) := by simpa using C.P_reg H
    exact ContDiffAt.comp (g := C.P H) (f := fun t : ℝ => t • v) 0 p (by fun_prop)
  have grow1 : ∀ᶠ t in 𝓝 (0:ℝ), C.P H ((0:ℝ) • v) + (α * ‖v‖^2) * t^2 ≤ C.P H (t • v) := by
    filter_upwards [tl.eventually gr] with t ht
    have e1 : (t • v).1 = 0 := by simp [v]
    have := ht e1
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at this
    simp only [zero_smul]
    linarith
  exact (growth_hess (by positivity) c2 (dd_zero (C.P_reg H) v) grow1).2

end free

end Coords

end Sphere.Work.M567
