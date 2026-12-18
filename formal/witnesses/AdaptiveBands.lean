/- Auxiliary lemmas for the M723 and M729 adaptive witnesses. No imports required. -/
namespace AdaptiveBands

/-- Zero denotes an unbounded endpoint. In M723 only the cube case ends at 63. -/
def Within (b n : Nat) : Prop := b = 0 ∨ n ≤ b

/-- The next left endpoint is implicit. A nonfinal interval must be finite. -/
def Certified (P : Nat → Prop) (stop a : Nat) : List Nat → Prop
  | [] => False
  | b :: bs =>
    (∀ n, a ≤ n → Within b n → P n) ∧
    (if bs.isEmpty then b = stop
     else a ≤ b ∧ b ≠ 0 ∧ Certified P stop (b + 1) bs)

theorem cover {P : Nat → Prop} {stop a : Nat} {ends : List Nat}
    (h : Certified P stop a ends) (n : Nat) (hn : a ≤ n) (ht : Within stop n) : P n := by
  induction ends generalizing a with
  | nil => exact False.elim h
  | cons b bs ih =>
    rw [Certified] at h
    obtain ⟨first, rest⟩ := h
    split at rest
    · exact first n hn (rest.symm ▸ ht)
    · by_cases hb : n ≤ b
      · exact first n hn (Or.inr hb)
      · exact ih rest.2.2 (by omega)

/-- Convert the small norm test to the old integer comparison with
    β = (D / u)^(a−1), q scaled by Q and u scaled by D. -/
theorem norm_bound (a u M D Q : Nat) (h : u ^ a * M ≤ (D * Q) ^ a) :
    (u ^ (a - 1)) ^ a * M ^ (a - 1) ≤ (D ^ (a - 1)) ^ a * Q ^ (a * (a - 1)) := by
  have hh := Nat.pow_le_pow_left h (a - 1)
  rw [Nat.mul_pow, Nat.mul_pow D Q, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul] at hh
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (a - 1) a]
  exact hh

#print axioms cover
#print axioms norm_bound
end AdaptiveBands
