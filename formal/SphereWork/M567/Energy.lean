import SphereWork.M567.Ref

/-!
# M567：新增指数项的能量分解

记 `ε = M⁻²`。对单位点组，按 M122 把 `2Mε⁻²·E_{e^{εt}}` 的零、一、二阶矩写成常数、
`(M/ε)‖S‖²` 与 `(M/2)·frameError`，余项为 `2Mε⁻²` 乘二阶截断余项；后者由 M124 按
`C/M` 控制任意固定阶导数。于是能量等于常数加强罚项坐标的加权平方和、设计势能量与余项。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

variable {n : ℕ}

lemma energy_add (f g : ℝ → ℝ) (X : Points n) :
    Energy (dot (fun t => f t + g t)) X = Energy (dot f) X + Energy (dot g) X := by
  simp only [Energy,dot,Finset.sum_add_distrib]

lemma energy_smul (a : ℝ) (f : ℝ → ℝ) (X : Points n) :
    Energy (dot (fun t => a * f t)) X = a * Energy (dot f) X := by
  simp only [Energy,dot,Finset.mul_sum]

lemma zeroth (X Y : Points n) : moment X 0 = moment Y 0 := by
  simp only [moment,Energy,dot,pow_zero]

/-- 指数能量按矩展开到二阶。 -/
lemma exp_split (s : ℝ) (X : Points n) :
    Energy (dot (expPot s)) X = expTailEnergy 2 s X +
      (moment X 0 + s * moment X 1 + s^2/2 * moment X 2) := by
  simp only [expTailEnergy,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [Nat.factorial]

/-- 能量对势光滑。 -/
lemma energy_smooth {k : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun X : Points n => Energy (dot f) X) := by
  have a (i : Fin n) : ContDiff ℝ k (fun Y : Points n => Y i) := by fun_prop
  unfold Energy dot
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => hf.comp ((a i).inner ℝ (a j))

lemma tail_smooth {k : WithTop ℕ∞} (p : ℕ) (s : ℝ) :
    ContDiff ℝ k (fun X : Points n => expTailEnergy p s X) := by
  unfold expTailEnergy moment
  refine (energy_smooth (by unfold expPot; fun_prop)).sub ?_
  exact ContDiff.sum fun j _ => contDiff_const.mul (energy_smooth (by fun_prop))

def eps (M : ℝ) : ℝ := 1 / M^2

/-- 余项：`2Mε⁻²` 乘二阶截断余项。 -/
def rem (M : ℝ) (X : Points 7) : ℝ := 2 * M / eps M ^ 2 * expTailEnergy 2 (eps M) X

/-- 设计势。 -/
def kpot (H : ℝ) (X : Points 7) : ℝ := Energy (dot (designForce H)) X

def offset (M : ℝ) : ℝ :=
  2 * M / eps M ^ 2 * moment B 0 - 7 * M / eps M + M * (49/6 - 7/2)

def D (M : ℝ) : Vec 8 := weights (2 * M / eps M) M

lemma mix_eq (H M : ℝ) :
    designMix H M = fun t => 2 * M / eps M ^ 2 * expPot (eps M) t + designForce H t := by
  funext t
  simp only [designMix,eps,expPot]

/-- 能量分解。 -/
lemma energy_split (h122 : M122) {H M : ℝ} (hM : M ≠ 0) {X : Points 7} (u : UnitPoints X) :
    Energy (dot (designMix H M)) X =
      offset M + (∑ i, D M i * (strong X i)^2) / 2 + kpot H X + rem M X := by
  obtain ⟨m1,m2⟩ := h122 7 X u
  have he : eps M ≠ 0 := by unfold eps; positivity
  have w := strong_weighted u (2 * M / eps M) M
  rw [mix_eq,energy_add,energy_smul,exp_split,zeroth X B]
  have k1 : 2 * M / eps M ^ 2 * (expTailEnergy 2 (eps M) X + (moment B 0 + eps M * moment X 1 +
      eps M ^ 2 / 2 * moment X 2)) = 2 * M / eps M ^ 2 * expTailEnergy 2 (eps M) X +
      2 * M / eps M ^ 2 * moment B 0 + 2 * M / eps M * moment X 1 + M * moment X 2 := by
    field_simp
    ring
  rw [k1]
  unfold kpot rem offset D
  rw [w]
  push_cast at m1 m2
  linear_combination (M / eps M) * m1 + M * m2

/-- 余项的导数界（M124）：`‖Dᵏ rem M‖ ≤ 2C/M`。 -/
lemma rem_bound (h124 : M124) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∀ X : Points 7, UnitPoints X →
      ‖iteratedFDeriv ℝ k (rem M) X‖ ≤ 2 * C / M := by
  obtain ⟨C,hC,h⟩ := h124 7 2 k
  refine ⟨C,hC,fun M hM X u => ?_⟩
  have hM0 : 0 < M := by linarith
  have he : 0 < eps M := by unfold eps; positivity
  have he1 : |eps M| ≤ 1 := by
    rw [abs_of_pos he]
    unfold eps
    rw [div_le_one (by positivity)]
    nlinarith
  have b := h (eps M) he1 X u
  have sm : ContDiff ℝ k (expTailEnergy (n := 7) 2 (eps M)) := tail_smooth 2 _
  have e : rem M = (2 * M / eps M ^ 2) • expTailEnergy 2 (eps M) := by
    funext Y; rfl
  rw [e,iteratedFDeriv_const_smul_apply (sm.contDiffAt),norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  calc 2 * M / eps M ^ 2 * ‖iteratedFDeriv ℝ k (expTailEnergy 2 (eps M)) X‖
      ≤ 2 * M / eps M ^ 2 * (C * |eps M| ^ (2+1)) :=
        mul_le_mul_of_nonneg_left b (by positivity)
    _ = 2 * C / M := by
        rw [abs_of_pos he]
        have hm : M ≠ 0 := hM0.ne'
        unfold eps
        rw [show (2:ℕ) + 1 = 3 from rfl]
        field_simp

lemma kpot_smooth {k : WithTop ℕ∞} (H : ℝ) : ContDiff ℝ k (kpot H) := by
  unfold kpot
  exact energy_smooth (by unfold designForce cappedPot; fun_prop)

lemma rem_smooth {k : WithTop ℕ∞} (M : ℝ) : ContDiff ℝ k (rem M) := by
  have e : rem M = fun X => 2 * M / eps M ^ 2 * expTailEnergy 2 (eps M) X := rfl
  rw [e]
  exact contDiff_const.mul (tail_smooth 2 _)

end Sphere.Work.M567
