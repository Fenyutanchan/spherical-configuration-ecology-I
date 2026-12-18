import SphereWork.M732.Fixed

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Even and odd parts of a pair of shifted powers.
    The divided difference is defined at zero width by recurrence. -/

structure Pulse where
  v : ℝ
  w : ℝ
  L : ℝ
  D : ℝ

namespace Pulse

def A (p : Pulse) (n : ℕ) := ((p.v+p.w)^n + (p.v-p.w)^n)/2
def B (p : Pulse) (n : ℕ) := ((p.v+p.w)^n - (p.v-p.w)^n)/2
def R (p : Pulse) : ℕ → ℝ
  | 0 => 0
  | n+1 => p.A n+p.v*p.R n

def total (p : Pulse) (n : ℕ) := p.A n*p.L + p.B n*p.D + p.R n*p.w^2
def Sound (p : Pulse) := |p.w| ≤ p.v
def Ok (p : Pulse) := p.Sound ∧ p.v + |p.w| ≤ 32/25

variable (p : Pulse)

@[simp] lemma A_zero : p.A 0 = 1 := by norm_num [A]
@[simp] lemma B_zero : p.B 0 = 0 := by norm_num [B]
@[simp] lemma R_zero : p.R 0 = 0 := rfl
@[simp] lemma total_zero : p.total 0 = p.L := by simp [total]
lemma total_one : p.total 1 = p.v*p.L+p.w*p.D+p.w^2 := by
  simp [total,A,B,R]
lemma total_two : p.total 2 =
    (p.v*p.v+p.w^2)*p.L+(2*p.v*p.w)*p.D+(p.v*2)*p.w^2 := by
  simp [total,A,B,R]
  ring

lemma A_next (n : ℕ) : p.A (n+1) = p.v*p.A n + p.w*p.B n := by
  unfold A B
  rw [pow_succ,pow_succ]
  ring

lemma B_next (n : ℕ) : p.B (n+1) = p.w*p.A n + p.v*p.B n := by
  unfold A B
  rw [pow_succ,pow_succ]
  ring

lemma B_eq (n : ℕ) : p.B n = p.w*p.R n := by
  induction n with
  | zero => simp
  | succ n ih => rw [B_next,ih,R]; ring

lemma total_eq (n : ℕ) :
    p.total n =
    ((p.v+p.w)^n*(p.L+(p.w+p.D))+(p.v-p.w)^n*(p.L-(p.w+p.D)))/2 := by
  unfold total
  rw [show p.R n*p.w^2 = p.B n*p.w by rw [B_eq];ring]
  unfold A B
  ring

variable {p}

lemma Sound.v0 (h : p.Sound) : 0 ≤ p.v := (abs_nonneg _).trans h

lemma Sound.plus (h : p.Sound) : 0 ≤ p.v+p.w := by
  linarith only [(abs_le.mp h).1]

lemma Sound.minus (h : p.Sound) : 0 ≤ p.v-p.w := by
  linarith only [(abs_le.mp h).2]

lemma Sound.anonneg (h : p.Sound) (n : ℕ) : 0 ≤ p.A n :=
  div_nonneg (add_nonneg (pow_nonneg h.plus _) (pow_nonneg h.minus _)) (by norm_num)

lemma Sound.rnonneg (h : p.Sound) (n : ℕ) : 0 ≤ p.R n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (h.anonneg _) (mul_nonneg h.v0 ih)

lemma Sound.babs (h : p.Sound) (n : ℕ) : |p.B n| ≤ p.A n := by
  unfold B A
  exact abs_le.mpr ⟨by linarith only [pow_nonneg h.plus n],by linarith only [pow_nonneg h.minus n]⟩

lemma Sound.rw (h : p.Sound) (n : ℕ) : |p.w| * p.R n ≤ p.A n := by
  simpa only [B_eq,abs_mul,abs_of_nonneg (h.rnonneg n)] using h.babs n

lemma Sound.alow (h : p.Sound) (n : ℕ) : p.v^n ≤ p.A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',A_next,B_eq,← mul_assoc,← sq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih h.v0)
      (mul_nonneg (sq_nonneg _) (h.rnonneg _))

lemma Sound.ahigh (h : p.Sound) {u : ℝ} (hu : p.v+|p.w| ≤ u) (n : ℕ) : p.A n ≤ u^n := by
  have hp := pow_le_pow_left₀ h.plus ((add_le_add_right (le_abs_self _) _).trans hu) n
  have hm := pow_le_pow_left₀ h.minus
    (show p.v-p.w ≤ u by linarith only [neg_le_abs p.w,hu]) n
  unfold A
  linarith only [hp,hm]

lemma Sound.bhigh (h : p.Sound) {u : ℝ} (hu : p.v+|p.w| ≤ u) (n : ℕ) :
    |p.B n| ≤ u^n/2 := by
  have hp := pow_le_pow_left₀ h.plus ((add_le_add_right (le_abs_self _) _).trans hu) n
  have hm := pow_le_pow_left₀ h.minus
    (show p.v-p.w ≤ u by linarith only [neg_le_abs p.w,hu]) n
  unfold B
  apply abs_le.mpr
  constructor
  · linarith only [hm,pow_nonneg h.plus n]
  · linarith only [hp,pow_nonneg h.minus n]

lemma Sound.rlow (h : p.Sound) (n : ℕ) : (n : ℝ)*p.v^(n-1) ≤ p.R n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp [R,A]
    | succ n ih =>
      rw [R]
      have h₁ := mul_le_mul_of_nonneg_left ih h.v0
      have h₂ := h.alow (n+1)
      push_cast at h₁ ⊢
      rw [pow_succ] at h₂ ⊢
      linarith only [h₁,h₂]

lemma Sound.rhigh (h : p.Sound) {u : ℝ} (hu : p.v+|p.w| ≤ u) (n : ℕ) :
    p.R n ≤ (n : ℝ)*u^(n-1) := by
  have hv : p.v ≤ u := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hu
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp [R,A]
    | succ n ih =>
      rw [R]
      have h₁ := mul_le_mul hv ih (h.rnonneg _) (h.v0.trans hv)
      have h₂ := h.ahigh hu (n+1)
      push_cast at h₁ ⊢
      rw [pow_succ] at h₂ ⊢
      linarith only [h₁,h₂]

end Pulse

end Sphere.Proofs.M732Work
