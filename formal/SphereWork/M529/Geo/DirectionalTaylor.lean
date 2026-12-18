import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

open Filter Set
open scoped Topology BigOperators

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact direction identification on an affine real line, by the
analytic power series at the actual point on the line.
The linear case is adapted from the team's checked M615 Jet, PR 809. -/
lemma analytic_line_deriv {g : V → ℝ} {a v : V} {t : ℝ}
    (ha : AnalyticAt ℝ g (a+t • v)) (n : ℕ) :
    iteratedDeriv n (fun q : ℝ => g (a+q • v)) t =
      iteratedFDeriv ℝ n g (a+t • v) (fun _ => v) := by
  let A : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hA (r : ℝ) : A r = r • v := rfl
  have ht : (a+t • v)+(-a) = A t := by rw [hA]; abel
  obtain ⟨p,hp⟩ := ha
  have htr : HasFPowerSeriesAt (fun w => g (w - -a)) p (A t) := by
    rw [← ht]
    exact hp.comp_sub (-a)
  obtain ⟨r,hr⟩ := htr.compContinuousLinearMap (u := A)
  obtain ⟨s,hs⟩ := hp
  have he : (fun q : ℝ => g (a+q • v)) = (fun w => g (w - -a)) ∘ A := by
    funext q
    simp [hA, Function.comp_def, add_comm]
  rw [he, iteratedDeriv_eq_iteratedFDeriv]
  have h1 : A 1 = v := by simp [hA]
  calc
    _ = n.factorial • ((p.compContinuousLinearMap A) n (fun _ => (1 : ℝ))) :=
      (hr.factorial_smul (1 : ℝ) n).symm
    _ = n.factorial • p n (fun _ => v) := by
      change n.factorial • p n (fun _ => A 1) = _
      rw [h1]
    _ = _ := hs.factorial_smul v n

private lemma line_taylor_eval_three {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 4 f 0) :
    taylorWithinEval f 3 (Icc 0 1) 0 1 =
      f 0 + iteratedDeriv 1 f 0 + iteratedDeriv 2 f 0/2 + iteratedDeriv 3 f 0/6 := by
  have hw (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 4) :
      iteratedDerivWithin k f (Icc 0 1) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ)<1)) (hf.of_le hk) (by norm_num)
  calc
    _ = taylorWithinEval f 2 (Icc 0 1) 0 1 + iteratedDeriv 3 f 0/6 := by
      rw [taylorWithinEval_succ f 2 (Icc 0 1) 0 1, hw 3 (by norm_num)]
      norm_num [Nat.factorial, smul_eq_mul]
      <;> ring
    _ = taylorWithinEval f 1 (Icc 0 1) 0 1 + iteratedDeriv 2 f 0/2 + iteratedDeriv 3 f 0/6 := by
      rw [taylorWithinEval_succ f 1 (Icc 0 1) 0 1, hw 2 (by norm_num)]
      norm_num [Nat.factorial, smul_eq_mul]
      <;> ring
    _ = _ := by
      rw [taylorWithinEval_succ f 0 (Icc 0 1) 0 1, hw 1 (by norm_num), taylor_within_zero_eval]
      norm_num [Nat.factorial, smul_eq_mul]
      <;> ring

lemma line_taylor_bound {f : ℝ → ℝ} {B : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 f t)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 4 f t| ≤ B) :
    |f 1 - (f 0 + iteratedDeriv 1 f 0 + iteratedDeriv 2 f 0/2 + iteratedDeriv 3 f 0/6)| ≤ B/24 := by
  have hc : ContDiffOn ℝ 4 f (Icc 0 1) := fun t ht => (hreg t ht).contDiffWithinAt
  have hcu : ContDiffOn ℝ (3+1) f (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    convert hc using 1 <;> norm_num
  have hr := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 3)
    (x₀ := 0) (x := 1) (by norm_num) hcu
  obtain ⟨t, ht0, hrem⟩ := hr
  have ht : t ∈ Ioo (0 : ℝ) 1 := by simpa only [uIoo_of_le zero_le_one] using ht0
  rw [uIcc_of_le zero_le_one, line_taylor_eval_three (hreg 0 (by norm_num))] at hrem
  have he : f 1 - (f 0 + iteratedDeriv 1 f 0 + iteratedDeriv 2 f 0/2 +
      iteratedDeriv 3 f 0/6) = iteratedDeriv 4 f t/24 := by
    calc
      _ = iteratedDeriv (3+1) f t * (1-(0 : ℝ))^(3+1)/(Nat.factorial (3+1) : ℝ) := hrem
      _ = _ := by norm_num [Nat.factorial]
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ)<24)]
  exact div_le_div_of_nonneg_right (hB t ht) (by norm_num)

lemma localAnalyticTaylor4 {f : V → ℝ} {a : V} (ha : AnalyticAt ℝ f a) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p v : V, ‖p-a‖ < r → ‖v‖ < r →
      let G := fun t : ℝ => f (p+t • v)
      |G 1 - (G 0 + iteratedDeriv 1 G 0 + iteratedDeriv 2 G 0/2 + iteratedDeriv 3 G 0/6)| ≤
        C*‖v‖^4/24 := by
  let C : ℝ := ‖iteratedFDeriv ℝ 4 f a‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : ContinuousAt (iteratedFDeriv ℝ 4 f) a :=
    ((ha.contDiffAt (n := 5)).differentiableAt_iteratedFDeriv (by norm_num)).continuousAt
  have hNorm : ∀ᶠ q in 𝓝 a, ‖iteratedFDeriv ℝ 4 f q‖ < C :=
    hcont.norm.eventually_lt_const (by dsimp [C]; linarith)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hNorm)
  refine ⟨R/2,C,half_pos hR,hC,?_⟩
  intro p v hp hv
  let G := fun t : ℝ => f (p+t • v)
  change |G 1 - (G 0 + iteratedDeriv 1 G 0 + iteratedDeriv 2 G 0/2 +
    iteratedDeriv 3 G 0/6)| ≤ C*‖v‖^4/24
  have hnear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p+t • v ∈ Metric.ball a R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hq : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
    calc
      _ = ‖(p-a) + t • v‖ := by congr 1; abel
      _ ≤ ‖p-a‖ + ‖t • v‖ := norm_add_le _ _
      _ < R := by linarith only [hp,hv,hq]
  apply line_taylor_bound
  · intro t ht
    have hf := (hball _ (hnear t ht)).1
    let A : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hline : AnalyticAt ℝ (fun q : ℝ => p+q • v) t :=
      analyticAt_const.add (A.analyticAt t)
    exact (hf.comp_of_eq hline rfl).contDiffAt
  · intro t ht
    have hf := hball _ (hnear t ⟨ht.1.le,ht.2.le⟩)
    change |iteratedDeriv 4 (fun q : ℝ => f (p+q • v)) t| ≤ C*‖v‖^4
    rw [analytic_line_deriv hf.1, ← Real.norm_eq_abs]
    have hb := (iteratedFDeriv ℝ 4 f (p+t • v)).le_opNorm (fun _ => v)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hb.trans (mul_le_mul_of_nonneg_right hf.2.le (Finset.prod_nonneg fun _ _ => norm_nonneg v))

end

end Sphere.Proofs.M529Work.Geo
