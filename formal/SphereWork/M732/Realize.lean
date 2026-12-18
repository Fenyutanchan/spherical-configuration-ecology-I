import SphereWork.M732.Coordinates

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

private lemma height_base {x : ℝ} (hx : 0 ≤ x) (h : (3/5)^2 ≤ x^2) : 3/5 ≤ x :=
  le_of_sq_le_sq h hx

set_option maxHeartbeats 1000000 in
lemma realize_chart {c a b m h k d s r u e : ℝ}
    (hc : Configuration (chart c a b m h k d s r u e))
    (hl : twoLow c a b m h k d) (hm : MaxLe (chart c a b m h k d s r u e) 0.280)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hx : 0 ≤ u+e) (hy : 0 ≤ u-e) :
    ∃ p : Pose, p.cloud = chart c a b m h k d s r u e ∧
      p.h = h ∧ p.k = k ∧ p.d = d := by
  have unit (x y z : ℝ) (hw : ‖xyz x y z‖=1) : x*x+y*y+z*z=1 := by
    rw [← inner3,real_inner_self_eq_norm_sq,hw,one_pow]
  have h₀ := unit c s 0 (hc.2 0)
  have h₂ := unit a h r (hc.2 2)
  have h₄ := unit (-b+d) (m-k) (u+e) (hc.2 4)
  have h₆ := unit (-b-d) (-m-k) (u-e) (hc.2 6)
  have h₀₂ := hm 0 2 (by decide)
  have h₁₂ := hm 1 2 (by decide)
  have h₄₅ := hm 4 5 (by decide)
  have h₆₇ := hm 6 7 (by decide)
  have h₄₆ := hm 4 6 (by decide)
  have h₀₄ := hm 0 4 (by decide)
  have h₁₆ := hm 1 6 (by decide)
  have h₂₄ := hm 2 4 (by decide)
  have h₂₆ := hm 2 6 (by decide)
  norm_num [chart,inner3] at h₀₂ h₁₂ h₄₅ h₆₇ h₄₆ h₀₄ h₁₆ h₂₄ h₂₆
  have hu : u^2 = 1-b^2-m^2-d^2-k^2-e^2 := by linarith only [h₄,h₆]
  refine ⟨⟨c,a,b,m,h,k,d,s,r,u,e,hl,hs,hr,?_,?_,hu,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · linarith only [h₀]
  · linarith only [h₂]
  · linarith only [h₄,h₆]
  · exact height_base hx (by linarith only [h₄,h₄₅])
  · exact height_base hy (by linarith only [h₆,h₆₇])
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₀₂,h₁₂]
  · linarith only [hu,h₄₆]
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₀₄,h₁₆]
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₂₄,h₂₆]

lemma realize {c a b m h k d : ℝ}
    (hc : Configuration (twoFixed c a b m h k d))
    (hl : twoLow c a b m h k d) (hm : MaxLe (twoFixed c a b m h k d) 0.280) :
    ∃ p : Pose, p.cloud = twoFixed c a b m h k d ∧ p.h = h ∧ p.k = k ∧ p.d = d := by
  let s := Real.sqrt (1-c^2)
  let r := Real.sqrt (1-a^2-h^2)
  let x := Real.sqrt (1-(-b+d)^2-(m-k)^2)
  let y := Real.sqrt (1-(-b-d)^2-(-m-k)^2)
  let u := (x+y)/2
  let e := (x-y)/2
  have hx : u+e=x := by unfold u e;ring
  have hy : u-e=y := by unfold u e;ring
  have he : twoFixed c a b m h k d = chart c a b m h k d s r u e := by
    unfold chart
    rw [hx,hy]
    rfl
  rw [he] at hc hm ⊢
  refine realize_chart hc hl hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [hx];exact Real.sqrt_nonneg _
  · rw [hy];exact Real.sqrt_nonneg _

end Sphere.Proofs.M732Work
