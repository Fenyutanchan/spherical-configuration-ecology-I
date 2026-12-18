import SphereWork.M732.Checker

namespace Sphere.Proofs.M732Work

/-! A cover consists of verified closed cuts. Node and leaf tests are
    separate closed propositions, so the kernel can release reduction
    data as soon as each one has been checked. -/

deriving instance DecidableEq for Seg
deriving instance DecidableEq for Box

inductive Cover : Box → Prop where
  | empty (p : Box) (h : p.trim.valid = false) : Cover p
  | leaf (p : Box) (v : Rates) (h : check p.trim v = true) : Cover p
  | cut (p : Box) (i : Nat) (t : Int) {l r : Box}
      (h : p.trim.left i t = l ∧ p.trim.right i t = r)
      (hl : Cover l) (hr : Cover r) : Cover p

end Sphere.Proofs.M732Work
