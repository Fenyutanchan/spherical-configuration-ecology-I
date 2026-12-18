import SphereWork.M723.Check

/-! # M723：二分的定义展开（不引入 Mathlib，便于内核直接核对） -/

namespace Sphere.Work.M723

theorem split_k0 (o : Co) (j : Nat) (up : Bool) : (o.split j up).k = Nat.add o.k 1 := by
  cases up <;> rfl
theorem split_c_false (o : Co) (j : Nat) : (o.split j false).c = Nat.sub o.c (rad j (Nat.add o.k 1)) := rfl
theorem split_c_true (o : Co) (j : Nat) : (o.split j true).c = Nat.add o.c (rad j (Nat.add o.k 1)) := rfl
theorem split_cm_false (o : Co) (j : Nat) :
    (o.split j false).cm = oadd (omul o.cm (CHo j (Nat.add o.k 1))) (omul o.sm (SHo j (Nat.add o.k 1))) := rfl
theorem split_cm_true (o : Co) (j : Nat) :
    (o.split j true).cm = osub (omul o.cm (CHo j (Nat.add o.k 1))) (omul o.sm (SHo j (Nat.add o.k 1))) := rfl
theorem split_sm_false (o : Co) (j : Nat) :
    (o.split j false).sm = osub (omul o.sm (CHo j (Nat.add o.k 1))) (omul o.cm (SHo j (Nat.add o.k 1))) := rfl
theorem split_sm_true (o : Co) (j : Nat) :
    (o.split j true).sm = oadd (omul o.sm (CHo j (Nat.add o.k 1))) (omul o.cm (SHo j (Nat.add o.k 1))) := rfl
theorem split_cr (o : Co) (j : Nat) (up : Bool) :
    (o.split j up).cr = Nat.add (irad o.cm o.cr (CHo j (Nat.add o.k 1))) (irad o.sm o.sr (SHo j (Nat.add o.k 1))) := by
  cases up <;> rfl
theorem split_sr (o : Co) (j : Nat) (up : Bool) :
    (o.split j up).sr = Nat.add (irad o.sm o.sr (CHo j (Nat.add o.k 1))) (irad o.cm o.cr (SHo j (Nat.add o.k 1))) := by
  cases up <;> rfl

theorem get_split_self0 (s : St) (up : Bool) : ∀ j : Nat, j < 7 → (s.split j up).get j = (s.get j).split j up
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl

theorem get_split_ne0 (s : St) (up : Bool) : ∀ j i : Nat, j < 7 → i < 7 → i ≠ j → (s.split j up).get i = s.get i
  | 0, 1, _, _, _ => rfl | 0, 2, _, _, _ => rfl | 0, 3, _, _, _ => rfl | 0, 4, _, _, _ => rfl
  | 0, 5, _, _, _ => rfl | 0, 6, _, _, _ => rfl
  | 1, 0, _, _, _ => rfl | 1, 2, _, _, _ => rfl | 1, 3, _, _, _ => rfl | 1, 4, _, _, _ => rfl
  | 1, 5, _, _, _ => rfl | 1, 6, _, _, _ => rfl
  | 2, 0, _, _, _ => rfl | 2, 1, _, _, _ => rfl | 2, 3, _, _, _ => rfl | 2, 4, _, _, _ => rfl
  | 2, 5, _, _, _ => rfl | 2, 6, _, _, _ => rfl
  | 3, 0, _, _, _ => rfl | 3, 1, _, _, _ => rfl | 3, 2, _, _, _ => rfl | 3, 4, _, _, _ => rfl
  | 3, 5, _, _, _ => rfl | 3, 6, _, _, _ => rfl
  | 4, 0, _, _, _ => rfl | 4, 1, _, _, _ => rfl | 4, 2, _, _, _ => rfl | 4, 3, _, _, _ => rfl
  | 4, 5, _, _, _ => rfl | 4, 6, _, _, _ => rfl
  | 5, 0, _, _, _ => rfl | 5, 1, _, _, _ => rfl | 5, 2, _, _, _ => rfl | 5, 3, _, _, _ => rfl
  | 5, 4, _, _, _ => rfl | 5, 6, _, _, _ => rfl
  | 6, 0, _, _, _ => rfl | 6, 1, _, _, _ => rfl | 6, 2, _, _, _ => rfl | 6, 3, _, _, _ => rfl
  | 6, 4, _, _, _ => rfl | 6, 5, _, _, _ => rfl
  | 0, 0, _, _, h => absurd rfl h | 1, 1, _, _, h => absurd rfl h | 2, 2, _, _, h => absurd rfl h
  | 3, 3, _, _, h => absurd rfl h | 4, 4, _, _, h => absurd rfl h | 5, 5, _, _, h => absurd rfl h
  | 6, 6, _, _, h => absurd rfl h
  | j + 7, _, hj, _, _ => absurd hj (by omega)
  | _, i + 7, _, hi, _ => absurd hi (by omega)

end Sphere.Work.M723
