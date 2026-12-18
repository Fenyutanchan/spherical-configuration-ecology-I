import SphereWork.M730.Certificate

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-- At a closed cut in height either child may supply the estimate.
At a cut in degree, the right child starts at the next integer. -/
def Covered (m : Mode) (p : Panel) :=
  ∀ {g : Chart} {v : ℝ} {n : ℕ}, Region m g v n → p.Contains v n → 0 ≤ score g m v n

namespace Covered

variable {m : Mode} {p : Panel}

theorem leaf (c : Certificate) (hc : c.check m p = true) : Covered m p :=
  fun hr hp => Certificate.sound hr hp hc

theorem height (t : ℕ) (hl : Covered m {p with hi := t})
    (hu : Covered m {p with lo := t}) : Covered m p := by
  intro g v n hr hp
  rcases le_total v (val5 t) with h|h
  · exact hl hr ⟨hp.vlo,h,hp.nlo,hp.nhi⟩
  · exact hu hr ⟨h,hp.vhi,hp.nlo,hp.nhi⟩

theorem power (a : ℕ) (hl : Covered m {p with b := a})
    (hu : Covered m {p with a := a+1}) : Covered m p := by
  intro g v n hr hp
  rcases le_or_gt n a with h|h
  · exact hl hr ⟨hp.vlo,hp.vhi,hp.nlo,.inr h⟩
  · exact hu hr ⟨hp.vlo,hp.vhi,h,hp.nhi⟩

end Covered

end MatrixBound

end Sphere.Proofs.M730Work
