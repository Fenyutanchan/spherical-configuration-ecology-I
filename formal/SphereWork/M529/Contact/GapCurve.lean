import SphereWork.M529.Contact.Curve
import SphereWork.M529.M3.CenterContact2
import SphereWork.M529.Geo.GapSymmetry
import SphereWork.M529.Geo.FeasibleGap
import SphereWork.M529.Geo.AnalyticEnergy
import SphereWork.M529.Geo.PlaneJets
import SphereWork.M529.Branch.Contacts
import Mathlib.Tactic.FunProp

set_option maxHeartbeats 1000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo

/-! ### Smoothness of the gap parametrization -/

private lemma contDiffAt_polar_gap {f g : Vec 3 → ℝ} {x : Vec 3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hpos : 0 < 1 - f x ^ 2) :
    ContDiffAt ℝ 2 (fun z : Vec 3 => polar (f z) (g z)) x := by
  rw [contDiffAt_piLp]
  intro k
  have hsqrt : ContDiffAt ℝ 2 (fun z : Vec 3 => Real.sqrt (1 - f z ^ 2)) x := by
    apply ContDiffAt.sqrt (n := 2)
    · exact contDiffAt_const.sub (hf.pow 2)
    · simpa using hpos.ne'
  fin_cases k <;> simp [polar, xyz]
  · exact hsqrt.mul (hg.cos)
  · exact hsqrt.mul (hg.sin)
  · exact hf

private lemma contDiffAt_gapDepth_gap (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (a : Fin 3) :
    ContDiffAt ℝ 2 (fun z : Vec 3 => gapDepth M (2 * Real.pi / 3 + z a)) 0 := by
  simp only [gapDepth]
  let f : Vec 3 → ℝ := fun z => (1 - M ^ 2) * Real.cos ((2 * Real.pi / 3 + z a) / 2) ^ 2
  change ContDiffAt ℝ 2 (fun z => (f z - M ^ 2) / (f z + M ^ 2)) 0
  have hf : ContDiffAt ℝ 2 f 0 := by dsimp [f]; fun_prop
  have hnum : ContDiffAt ℝ 2 (fun z => f z - M ^ 2) 0 := hf.sub contDiffAt_const
  have hden : ContDiffAt ℝ 2 (fun z => f z + M ^ 2) 0 := hf.add contDiffAt_const
  have hf0 : f 0 = (1 - M ^ 2) * (1/4) := by
    dsimp [f]
    have hc : Real.cos (2 * Real.pi / 3 / 2) = 1 / 2 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    simp only [add_zero]
    rw [hc]
    ring
  have hden0 : f 0 + M ^ 2 ≠ 0 := by
    rw [hf0]
    nlinarith [sq_nonneg M]
  exact ContDiffAt.div hnum hden hden0

lemma contDiffAt_gapPoints (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    ContDiffAt ℝ 2 (fun z : Vec 3 => gapPoints M z) 0 := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_piLp]
  intro k
  have hgd := contDiffAt_gapDepth_gap M hM0 hM1
  have hposM : 0 < 1 - M ^ 2 := by nlinarith
  have hposD (a : Fin 3) : 0 < 1 - (-gapDepth M (2*Real.pi/3 + (0:Vec 3) a)) ^ 2 := by
    have hd0 : 0 < gapDepth M (2*Real.pi/3) := by
      simpa [sectorAngle, sectorDepth, depth] using depth_pos hM0 hM1
    have hd1 : gapDepth M (2*Real.pi/3) < 1 := by
      simpa [sectorAngle, sectorDepth, depth] using depth_lt_one hM0
    simp only [Pi.zero_apply, add_zero, neg_sq]
    nlinarith
  fin_cases i
  · change ContDiffAt ℝ 2 (fun z : Vec 3 => xyz 0 0 1 k) 0
    fin_cases k <;> simp [xyz] <;> fun_prop
  · change ContDiffAt ℝ 2 (fun z : Vec 3 => polar M 0 k) 0
    have h := contDiffAt_polar_gap (x := 0) (f := fun _ : Vec 3 => M) (g := fun _ => 0)
      contDiffAt_const contDiffAt_const (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun z : Vec 3 =>
      polar (-gapDepth M (2 * Real.pi / 3 + z 0)) ((2 * Real.pi / 3 + z 0) / 2) k) 0
    have h := contDiffAt_polar_gap (x := 0)
      (f := fun z : Vec 3 => -gapDepth M (2 * Real.pi / 3 + z 0))
      (g := fun z : Vec 3 => (2 * Real.pi / 3 + z 0) / 2)
      ((contDiffAt_gapDepth_gap M hM0 hM1 0).neg) (by fun_prop) (hposD 0)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun z : Vec 3 =>
      polar M (2 * Real.pi / 3 + z 0) k) 0
    have h := contDiffAt_polar_gap (x := 0) (f := fun _ : Vec 3 => M)
      (g := fun z : Vec 3 => 2 * Real.pi / 3 + z 0)
      contDiffAt_const (by fun_prop) (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun z : Vec 3 =>
      polar (-gapDepth M (2 * Real.pi / 3 + z 1))
        ((2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1) / 2) k) 0
    have h := contDiffAt_polar_gap (x := 0)
      (f := fun z : Vec 3 => -gapDepth M (2 * Real.pi / 3 + z 1))
      (g := fun z : Vec 3 => (2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1) / 2)
      ((contDiffAt_gapDepth_gap M hM0 hM1 1).neg) (by fun_prop) (hposD 1)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun z : Vec 3 =>
      polar M ((2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1)) k) 0
    have h := contDiffAt_polar_gap (x := 0) (f := fun _ : Vec 3 => M)
      (g := fun z : Vec 3 => (2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1))
      contDiffAt_const (by fun_prop) (by simpa using hposM)
    exact ((contDiffAt_piLp (p := 2)).mp h) k
  · change ContDiffAt ℝ 2 (fun z : Vec 3 =>
      polar (-gapDepth M (2 * Real.pi / 3 + z 2))
        ((2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1) + (2 * Real.pi / 3 + z 2) / 2) k) 0
    have h := contDiffAt_polar_gap (x := 0)
      (f := fun z : Vec 3 => -gapDepth M (2 * Real.pi / 3 + z 2))
      (g := fun z : Vec 3 => (2 * Real.pi / 3 + z 0) + (2 * Real.pi / 3 + z 1) + (2 * Real.pi / 3 + z 2) / 2)
      ((contDiffAt_gapDepth_gap M hM0 hM1 2).neg) (by fun_prop) (hposD 2)
    exact ((contDiffAt_piLp (p := 2)).mp h) k

/-- The gap curve through `gapPoints M 0` in direction `z`. -/
def gapCurve (M : ℝ) (z : Vec 3) : ℝ → Points 7 := fun t => gapPoints M (t • z)

lemma gapCurve_contDiffAt (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3) :
    ContDiffAt ℝ 2 (gapCurve M z) 0 := by
  unfold gapCurve
  have hlin : ContDiffAt ℝ 2 (fun t : ℝ => t • z) 0 := by fun_prop
  have hgap0 : ContDiffAt ℝ 2 (fun w : Vec 3 => gapPoints M w) ((0 : ℝ) • z) := by
    simpa using contDiffAt_gapPoints M hM0 hM1
  have hcomp := hgap0.comp (0 : ℝ) hlin
  simpa [Function.comp_def] using hcomp

lemma gapCurve_unit (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3) :
    ∀ t i, ‖gapCurve M z t i‖ = 1 := by
  intro t i
  exact gapPoints_unit hM0 hM1 i

lemma gapCurve_zero (M : ℝ) (z : Vec 3) : gapCurve M z 0 = gapPoints M 0 := by
  simp [gapCurve]

lemma eventually_configuration_of_unit {γ : ℝ → Points 7}
    (hcont : ContinuousAt γ 0) (hcfg0 : Configuration (γ 0))
    (hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖γ t i‖ = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) := by
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin 7, i < j → ⟪γ t i, γ t j⟫ < 1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i < j
    · have hcontij : ContinuousAt (fun t : ℝ => ⟪γ t i, γ t j⟫) 0 := by
        have hi : ContinuousAt (fun t : ℝ => γ t i) 0 :=
          (continuous_apply i).continuousAt.comp hcont
        have hj : ContinuousAt (fun t : ℝ => γ t j) 0 :=
          (continuous_apply j).continuousAt.comp hcont
        exact hi.inner hj
      have h0 : ⟪γ 0 i, γ 0 j⟫ < 1 :=
        Sphere.Proofs.M529Work.M3.Curves.inner_lt_one_of_config (γ 0) hcfg0 hij
      filter_upwards [hcontij.eventually (Iio_mem_nhds h0)] with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun t h => (hij h).elim
  filter_upwards [hunit, hlt] with t ht hlt_t
  refine ⟨fun i j heq => ?_, ht⟩
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 := hlt_t i j h
    rw [heq, real_inner_self_eq_norm_sq, ht j] at h1
    norm_num at h1
  · have h1 := hlt_t j i h
    rw [← heq, real_inner_self_eq_norm_sq, ht i] at h1
    norm_num at h1

lemma gapCurve_eventually_config (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) (z : Vec 3)
    (hcfg0 : Configuration (gapPoints M 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (gapCurve M z t) := by
  have hcont : ContinuousAt (gapCurve M z) 0 := (gapCurve_contDiffAt M hM0 hM1 z).continuousAt
  exact eventually_configuration_of_unit hcont (by simpa [gapCurve_zero] using hcfg0)
    (Filter.Eventually.of_forall fun t => gapCurve_unit M hM0 hM1 z t)


lemma eventually_sectorNear_gap (M z0 : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), sectorNear M (t * z0) = M := by
  have hcont_arg : ContinuousAt (fun t : ℝ => sectorAngle (t * z0) / 2) 0 := by
    unfold sectorAngle
    fun_prop
  have hcos : ContinuousAt (fun t : ℝ => Real.cos (sectorAngle (t * z0) / 2)) 0 :=
    Real.continuous_cos.continuousAt.comp hcont_arg
  have hpos0 : 0 < Real.cos (sectorAngle ((0 : ℝ) * z0) / 2) := by
    have h0 : sectorAngle ((0 : ℝ) * z0) / 2 = Real.pi / 3 := by
      simp [sectorAngle]; ring
    rw [h0, Real.cos_pi_div_three]; norm_num
  filter_upwards [hcos.eventually (Ioi_mem_nhds hpos0)] with t ht
  exact sectorNear_contact hM0 hM1 ht.le

lemma gapCurve_active_eventually (M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ p : {p : Fin 7 × Fin 7 // p ∈ S9f},
      ⟪gapCurve M z t p.1.1, gapCurve M z t p.1.2⟫ = M := by
  have hsum_t : ∀ t : ℝ, (∑ i, (t • z) i) = 0 := by
    intro t
    simp [Pi.smul_apply, ← Finset.mul_sum, hz]
  have hnear (i : Fin 3) :
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), sectorNear M ((t • z) i) = M := by
    simpa [Pi.smul_apply, smul_eq_mul] using eventually_sectorNear_gap M (z i) hM0 hM1
  filter_upwards [hnear 0, hnear 1, hnear 2] with t ht0 ht1 ht2
  intro p
  have hT := gapPair_data M (t • z) (hsum_t t)
  have hp : p.1 = (0,1) ∨ p.1 = (0,3) ∨ p.1 = (0,5) ∨ p.1 = (1,2) ∨ p.1 = (1,6) ∨
      p.1 = (2,3) ∨ p.1 = (3,4) ∨ p.1 = (4,5) ∨ p.1 = (5,6) := by
    simpa [S9f, S9list] using p.2
  change gapPair M (t • z) p.1.1 p.1.2 = M
  rcases hp with h | h | h | h | h | h | h | h | h
  · rw [h]; exact hT.e01
  · rw [h]; exact hT.e03
  · rw [h]; exact hT.e05
  · rw [h]; exact hT.e12.trans ht0
  · rw [h]; exact hT.e16.trans ht2
  · rw [h]; exact hT.e23.trans ht0
  · rw [h]; exact hT.e34.trans ht1
  · rw [h]; exact hT.e45.trans ht1
  · rw [h]; exact hT.e56.trans ht2

lemma softExp_contDiffOn (s : ℝ) : ContDiffOn ℝ 2 (softExp s) (Set.Iio 1) := by
  unfold softExp
  fun_prop

lemma gapCurve_energy_second (s M : ℝ) (hM0 : 0 < M) (hM1 : M < 1/4)
    {z : Vec 3} (hz : (∑ i, z i) = 0) :
    iteratedDeriv 2 (fun t : ℝ => Energy (dot (softExp s)) (gapCurve M z t)) 0 =
      sevenCoef 2 s M / 3 * gapSquare z := by
  let x := z 0
  let y := z 1
  have hz_eq : z = planePoint x y := (planePoint_of_sum z hz).symm
  have hsum_t : ∀ t : ℝ, (∑ i, (t • z) i) = 0 := by
    intro t
    simp [Pi.smul_apply, ← Finset.mul_sum, hz]
  have hfun : (fun t : ℝ => Energy (dot (softExp s)) (gapCurve M z t)) = planeLine s M x y := by
    funext t
    unfold gapCurve planeLine reducedEnergy
    rw [gapEnergy_reduced (softExp s) M (t • z) (hsum_t t)]
    simp only [Pi.smul_apply, smul_eq_mul, hz_eq, planePoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hfun]
  have hc2 := planeCoef_two (m := M) s hM0 hM1 x y
  unfold planeCoef at hc2
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac] at hc2
  have hQ : gapSquare z = x ^ 2 + y ^ 2 + (-x - y) ^ 2 := by
    rw [hz_eq]
    simp [gapSquare, planePoint, Fin.sum_univ_three]
  rw [hQ]
  linear_combination 2 * hc2

end Sphere.Work.M529
