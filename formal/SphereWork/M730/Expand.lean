import SphereWork.M730.Chart

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- The unordered sum on eight labelled points. -/
theorem expand8 (X : Points 8) (f : ℝ → ℝ) :
    Energy (dot (fun x => f (1+x))) X =
      f (1+⟪X 0,X 1⟫) +
      f (1+⟪X 0,X 2⟫) +
      f (1+⟪X 0,X 3⟫) +
      f (1+⟪X 0,X 4⟫) +
      f (1+⟪X 0,X 5⟫) +
      f (1+⟪X 0,X 6⟫) +
      f (1+⟪X 0,X 7⟫) +
      f (1+⟪X 1,X 2⟫) +
      f (1+⟪X 1,X 3⟫) +
      f (1+⟪X 1,X 4⟫) +
      f (1+⟪X 1,X 5⟫) +
      f (1+⟪X 1,X 6⟫) +
      f (1+⟪X 1,X 7⟫) +
      f (1+⟪X 2,X 3⟫) +
      f (1+⟪X 2,X 4⟫) +
      f (1+⟪X 2,X 5⟫) +
      f (1+⟪X 2,X 6⟫) +
      f (1+⟪X 2,X 7⟫) +
      f (1+⟪X 3,X 4⟫) +
      f (1+⟪X 3,X 5⟫) +
      f (1+⟪X 3,X 6⟫) +
      f (1+⟪X 3,X 7⟫) +
      f (1+⟪X 4,X 5⟫) +
      f (1+⟪X 4,X 6⟫) +
      f (1+⟪X 4,X 7⟫) +
      f (1+⟪X 5,X 6⟫) +
      f (1+⟪X 5,X 7⟫) +
      f (1+⟪X 6,X 7⟫) := by
  simp [Energy, dot, Finset.sum_filter, Fin.sum_univ_succ]
  ring

end Sphere.Proofs.M730Work
