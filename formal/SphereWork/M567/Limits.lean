/- 本文件改编自已合并的 `SphereWork/M564/Limits.lean`（@inertia42，PR #853，
   56ddf1689f3e4fe128d5ae25f27d1fa1088409ad，CC BY-NC 4.0），只改了命名空间与导入；
   以下保留原文件的来源说明。 -/
import SphereWork.M567.Calculus

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma lim_comp {p : ℕ → F →L[ℝ] G} {q : ℕ → E →L[ℝ] F}
    {a : F →L[ℝ] G} {b : E →L[ℝ] F}
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 b)) :
    Tendsto (fun j => (p j).comp (q j)) atTop (𝓝 (a.comp b)) := by
  have c : Continuous (fun v : (F →L[ℝ] G) × (E →L[ℝ] F) => v.1.comp v.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (c.tendsto (a,b)).comp (hp.prodMk_nhds hq)

private lemma deriv2 {x : E} {P : E → ℝ} {W : E → F} {R : F → ℝ}
    (p : ContDiffAt ℝ 2 P x) (w : ContDiffAt ℝ 2 W x) (r : ContDiffAt ℝ 2 R (W x)) :
    let M := ContinuousLinearMap.compL ℝ E F ℝ
    let H := fun y => P y + R (W y)
    fderiv ℝ H x = fderiv ℝ P x + (fderiv ℝ R (W x)).comp (fderiv ℝ W x) ∧
    fderiv ℝ (fderiv ℝ H) x =
      fderiv ℝ (fderiv ℝ P) x +
      ((M (fderiv ℝ R (W x))).comp (fderiv ℝ (fderiv ℝ W) x) +
        (M.flip (fderiv ℝ W x)).comp ((fderiv ℝ (fderiv ℝ R) (W x)).comp (fderiv ℝ W x))) := by
  intro M H
  have e : fderiv ℝ H =ᶠ[𝓝 x] fun y =>
      fderiv ℝ P y + (fderiv ℝ R (W y)).comp (fderiv ℝ W y) := by
    filter_upwards [p.eventually (by decide),w.eventually (by decide),
      w.continuousAt.eventually (r.eventually (by decide))] with y a b c
    exact ((a.differentiableAt (by decide)).hasFDerivAt.add
      ((c.differentiableAt (by decide)).hasFDerivAt.comp y
        (b.differentiableAt (by decide)).hasFDerivAt)).fderiv
  have d := (p.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have b := (w.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have c := (r.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  refine ⟨e.eq_of_nhds,?_⟩
  rw [e.fderiv_eq]
  exact (d.hasFDerivAt.add ((c.hasFDerivAt.comp x
    (w.differentiableAt (by decide)).hasFDerivAt).clm_comp b.hasFDerivAt)).fderiv

/-- Propagate two small derivatives of a remainder through a fixed chart. -/
theorem remainder_limit {z : ℕ → E} {P : E → ℝ} {W : E → F} {R : ℕ → F → ℝ}
    (p : ContDiffAt ℝ 2 P 0) (w : ContDiffAt ℝ 2 W 0) (t : Tendsto z atTop (𝓝 0))
    (r : ∀ᶠ j in atTop, ContDiffAt ℝ 2 (R j) (W (z j)))
    (h : Tendsto (fun j => fderiv ℝ (R j) (W (z j))) atTop (𝓝 0))
    (g : Tendsto (fun j => fderiv ℝ (fderiv ℝ (R j)) (W (z j))) atTop (𝓝 0)) :
    let H := fun j y => P y + R j (W y)
    Tendsto (fun j => fderiv ℝ (H j) (z j)) atTop (𝓝 (fderiv ℝ P 0)) ∧
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (H j)) (z j)) atTop (𝓝 (fderiv ℝ (fderiv ℝ P) 0)) := by
  intro H
  have p1 := p.fderiv_right (m := 1) (by decide)
  have w1 := w.fderiv_right (m := 1) (by decide)
  have a := p1.continuousAt.tendsto.comp t
  have b := w1.continuousAt.tendsto.comp t
  have c := (p1.fderiv_right (m := 0) (by decide)).continuousAt.tendsto.comp t
  have d := (w1.fderiv_right (m := 0) (by decide)).continuousAt.tendsto.comp t
  let M := ContinuousLinearMap.compL ℝ E F ℝ
  have c₁ := a.add (lim_comp h b)
  have c₂ := c.add ((lim_comp ((M.continuous.tendsto 0).comp h) d).add
    (lim_comp ((M.flip.continuous.tendsto _).comp b) (lim_comp g b)))
  simp only [map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,add_zero] at c₁ c₂
  have event := (t.eventually (p.eventually (by decide))).and
    ((t.eventually (w.eventually (by decide))).and r)
  exact ⟨c₁.congr' (event.mono fun _ h => (deriv2 h.1 h.2.1 h.2.2).1.symm),
    c₂.congr' (event.mono fun _ h => (deriv2 h.1 h.2.1 h.2.2).2.symm)⟩

end Sphere.Work.M567
