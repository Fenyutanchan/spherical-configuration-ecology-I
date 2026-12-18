import SphereTasks.Part4
import SphereTasks.Part7
import SphereWork.M730.Complete

namespace Sphere.Proofs
open Sphere.Tasks
open M730Work

/-!
We prove a slightly stronger alternative. In the original labelling,
outside the second box of twoMid a single reference height works for
all powers from five onwards.

* Chart, Height and Means rewrite the configuration and the affine
  height bound. Select gives a common height by a fixed point.
* Gains through Curvature give row-by-row estimates. Inverse and
  Aggregate give a uniform inverse bound at high powers.
* Digits through Certificate check rational quadratic inequalities.
  Table00 through Table33 contain the multipliers, and Tables assembles
  the closed height intervals and integer ranges.
* Top through Tail treat the lower endpoint with the strict maximum
  hypothesis. Complete applies M428 to pass to the specified truncation.

The height formula is derived here, and we use direct inequalities for
the normalized gains in place of the other two comparison inputs.
-/

theorem verifiedM730 (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) : M730 := by
  clear hM429 hM430 hM431
  intro c a b m h k d
  dsimp only
  intro hc hn hm
  by_cases ho : twoMid c a b m h k d
  · exact Or.inr (.inl ho)
  left
  have hg := Chart.read_valid c a b m h k d hc hn
  rw [← Chart.read_pts] at hc hm ⊢
  exact MatrixBound.comparison hM428 hg hc hm ho

end Sphere.Proofs
