import SphereWork.M730.Height
import SphereWork.M730.Means

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-!
One reference height is used for all exponents. The fixed point permits the
second quadratic cut to vary continuously with the reference height.
-/

def slopeCap (v : ℝ) :=
  min 2.30 (max (max (0.763 + 10*(v-0.265)) (1.005 + 17.5*(v-0.29)))
    (max (1.215 + 40*(v-0.30)) (1.78 + 110*(v-0.31))))

theorem cap_mono : Monotone slopeCap := by
  intro x y h
  unfold slopeCap
  gcongr

namespace Chart
variable (g : Chart)

def cut₀ := 1.04*g.x^2 + 0.37*g.d^2
def cut₁ (v : ℝ) := slopeCap v * (g.x - 2.08*g.j)^2 + 0.29*g.d^2
def cut (v : ℝ) := min g.cut₀ (g.cut₁ v)

def ref (v : ℝ) :=
  max 0.265 (min (1/3) (max (hStar g.pts) (g.H - g.cut v)))

theorem exists_ref : ∃ v ∈ Icc (0.265:ℝ) (1/3), v = g.ref v := by
  have hc : Continuous (fun v => v - g.ref v) := by
    unfold ref cut cut₁ slopeCap
    fun_prop
  have hl : 0.265 - g.ref 0.265 ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
  have hu : 0 ≤ 1/3 - g.ref (1/3) :=
    sub_nonneg.mpr (max_le (by norm_num) (min_le_left _ _))
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc
    (show (0.265:ℝ) ≤ 1/3 by norm_num) hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hl,hu⟩)
  exact ⟨v,hv,sub_eq_zero.mp he⟩

structure Chosen (v : ℝ) : Prop where
  band : Band v
  star : hStar g.pts ≤ v
  upper : v = 1/3 ∨ g.H - v ≤ g.cut v
  lower : v = 0.265 ∨ g.cut v ≤ g.H - v ∨
    (0 ≤ g.H - v ∧ g.piErr ≤ (2/3 - 2*v) * (g.H - v))

variable {g}

theorem pi_nonneg (g : Chart) : 0 ≤ g.piErr := by
  unfold piErr
  positivity

private theorem star_lower (hg : g.Valid) (v : ℝ) (hs : hStar g.pts = v) :
    0 ≤ g.H - v ∧ g.piErr ≤ (2/3 - 2*v) * (g.H - v) := by
  rw [height hg] at hs
  have hp := pi_nonneg g
  have h := Real.sq_sqrt (by positivity : 0 ≤ (g.H-1/3)^2 + g.piErr)
  have he : (1/3-v)^2 = (g.H-1/3)^2 + g.piErr := by
    rw [← h, ← hs]
    ring
  constructor
  · have hu : 1/3 - g.H ≤ Real.sqrt ((g.H-1/3)^2 + g.piErr) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  · linear_combination -he + sq_nonneg (g.H-v)

theorem choose_height (hg : g.Valid) : ∃ v, g.Chosen v := by
  obtain ⟨v, hv, he⟩ := exists_ref g
  have ht : hStar g.pts ≤ 1/3 := by
    rw [height hg]
    exact sub_le_self _ (Real.sqrt_nonneg _)
  have hs : hStar g.pts ≤ v := by
    rw [he]
    exact le_max_of_le_right (le_min ht (le_max_left _ _))
  refine ⟨v, ⟨hv.1,hv.2⟩, hs, ?_, ?_⟩
  · rcases eq_or_lt_of_le hv.2 with h|h
    · exact Or.inl h
    right
    have hm := (le_max_right _ _).trans he.ge
    change min _ _ ≤ v at hm
    rcases le_total (1/3) (max (hStar g.pts) (g.H-g.cut v)) with h'|h'
    · rw [min_eq_left h'] at hm
      exact (h.not_ge hm).elim
    · rw [min_eq_right h'] at hm
      linarith [(le_max_right _ _).trans hm]
  · rcases eq_or_lt_of_le hv.1 with h|h
    · exact Or.inl h.symm
    right
    have hm : v ≤ max (hStar g.pts) (g.H-g.cut v) := by
      have h' := he.le
      unfold ref at h'
      exact (le_max_iff.mp h').resolve_left h.not_ge |>.trans (min_le_right _ _)
    rcases le_max_iff.mp hm with h'|h'
    · exact Or.inr (star_lower hg v (hs.antisymm h'))
    · exact Or.inl (by linarith)

theorem cut_nonneg {v : ℝ} (hv : Band v) (g : Chart) : 0 ≤ g.cut v := by
  have : 0 ≤ slopeCap v := by
    exact (show (0:ℝ) ≤ slopeCap 0.265 by norm_num [slopeCap]).trans (cap_mono hv.lo)
  unfold cut cut₀ cut₁
  exact le_min (by positivity) (by positivity)

theorem Chosen.nonneg_or_floor {v : ℝ} (hv : g.Chosen v) :
    0 ≤ g.H - v ∨ v = 0.265 := by
  rcases hv.lower with h|h|h
  · exact Or.inr h
  · exact Or.inl ((cut_nonneg hv.band g).trans h)
  · exact Or.inl h.1

end Chart

end Sphere.Proofs.M730Work
