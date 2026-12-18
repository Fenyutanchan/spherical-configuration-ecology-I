import SphereWork.M636.HarmonicGram

namespace Sphere.Work.M636
open scoped BigOperators

/-- Canonical unordered-edge indices in a seven-vertex complete graph. -/
def edgeVal (f : Fin 7 → Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  if i ≤ j then f i j else f j i

/-- The same 21-edge sum as the official Sphere.Energy definition. -/
noncomputable def edgeSum (f : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j

/-- Pointwise majorant on the three identity strata of ordered triples. -/
noncomputable def tripleBound (α β diag b : ℝ) (f : Fin 7 → Fin 7 → ℝ)
    (i j k : Fin 7) : ℝ :=
  if i = j then
    if j = k then diag else b + β * edgeVal f j k
  else if j = k then b + β * edgeVal f i j
  else if k = i then b + β * edgeVal f i j
  else α * (edgeVal f i j + edgeVal f j k + edgeVal f k i)

/-- Exact count of the 343 ordered triples:
7 all-equal, 126 with one pair equal, 210 all distinct.
Each of the 21 unordered edges receives 30 α + 6 β. -/
theorem tripleBound_sum (α β diag b : ℝ) (f : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j, ∑ k, tripleBound α β diag b f i j k) =
      7*diag + 126*b + (30*α + 6*β)*edgeSum f := by
  classical
  simp only [edgeSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    tripleBound, edgeVal]
  norm_num <;> ring

/-- Finite certificate-to-bound algebra, independent of how the pointwise
inequalities are certified and how the PSD positivity is established. -/
theorem energy_lower_of_triples (α β diag b a : ℝ)
    (f : Fin 7 → Fin 7 → ℝ) (F : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hweight : 30*α + 6*β = 1)
    (hPSD : 343*a ≤ ∑ i, ∑ j, ∑ k, F i j k)
    (hpoint : ∀ i j k, F i j k ≤ tripleBound α β diag b f i j k) :
    343*a - 7*diag - 126*b ≤ edgeSum f := by
  have hh : (∑ i, ∑ j, ∑ k, F i j k) ≤
      ∑ i, ∑ j, ∑ k, tripleBound α β diag b f i j k := by
    exact Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hpoint i j k)))
  have hf := hPSD.trans hh
  rw [tripleBound_sum, hweight, one_mul] at hf
  linarith

end Sphere.Work.M636