import SphereTasks.Part7

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- The cancellation argument is adapted from SphereWork/M324/Digits.lean,
   @inertia42, PR #858, da29dff0921b35b962a6d451850412da08b4311a, CC BY-NC 4.0.
   Here we change the base and allow a general bound on the test values. -/

/- A finite signed polynomial, with repeated exponents allowed.  A single
integer evaluation detects zero when the sum of all absolute coefficients is
less than the base. This argument does not require nonnegative digits. -/

abbrev Coeffs := List (ℕ × ℤ)
namespace Coeffs

def radix : ℕ := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

def pack (p : Coeffs) : ℤ :=
  (p.map fun a => a.2 * ((radix ^ a.1 : ℕ) : ℤ)).sum

def mass (p : Coeffs) : ℕ := (p.map fun a => a.2.natAbs).sum

def apply (z : ℕ → ℝ) (p : Coeffs) : ℝ := (p.map fun a => (a.2 : ℝ) * z a.1).sum

lemma bound (z : ℕ → ℝ) {u : ℝ} (hz : ∀ i, |z i| ≤ u) (p : Coeffs) :
    |apply z p| ≤ (mass p : ℝ) * u := by
  induction p with
  | nil => simp [apply, mass]
  | cons a p ih =>
    rcases a with ⟨i,a⟩
    simp only [apply, mass, List.map_cons, List.sum_cons, Nat.cast_add, add_mul] at *
    apply (abs_add_le _ _).trans (add_le_add _ ih)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)

private def head (p : Coeffs) : ℤ :=
  (p.map fun a => if a.1 = 0 then a.2 else 0).sum

private def down (p : Coeffs) : Coeffs :=
  p.filterMap fun a => match a.1 with
    | 0 => none
    | n+1 => some (n, a.2)

private lemma head_bound (p : Coeffs) : (head p).natAbs ≤ mass p := by
  induction p with
  | nil => simp [head, mass]
  | cons a l ih =>
    rcases a with ⟨i,a⟩
    cases i <;> simp only [head, mass, List.map_cons, List.sum_cons, ite_true,
      Nat.succ_ne_zero, ite_false, zero_add] at *
    · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    · omega

private lemma down_bound (p : Coeffs) : mass (down p) ≤ mass p := by
  induction p with
  | nil => simp [down, mass]
  | cons a l ih =>
    rcases a with ⟨i,a⟩
    cases i <;> simp [down, mass] at * <;> omega

private lemma split_pack (p : Coeffs) :
    pack p = head p + (radix : ℤ) * pack (down p) := by
  induction p with
  | nil => simp [pack, head, down]
  | cons a l ih =>
    rcases a with ⟨i,a⟩
    cases i <;> simp [pack, down, head, pow_succ] at * <;> rw [ih] <;> ring

private lemma split_apply (p : Coeffs) (z : ℕ → ℝ) :
    apply z p = (head p : ℝ) * z 0 + apply (fun i => z (i+1)) (down p) := by
  induction p with
  | nil => simp [apply, head, down]
  | cons a l ih =>
    rcases a with ⟨i,a⟩
    cases i <;> simp [apply, down, head] at * <;> rw [ih] <;> ring

private lemma vanishes (n : ℕ) (p : Coeffs) (hp : ∀ a ∈ p, a.1 < n)
    (hb : mass p < radix) (he : pack p = 0) (z : ℕ → ℝ) : apply z p = 0 := by
  induction n generalizing p z with
  | zero =>
    cases p with
    | nil => simp [apply]
    | cons a l => exact (Nat.not_lt_zero _ (hp a (by simp))).elim
  | succ n ih =>
    rw [split_pack] at he
    have h0 : head p = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (d := (radix : ℤ)) ⟨-pack (down p), by linarith⟩
      exact lt_of_le_of_lt (head_bound p) hb
    rw [h0, zero_add] at he
    have h1 := (mul_eq_zero.mp he).resolve_left (by norm_num [radix])
    rw [split_apply, h0, Int.cast_zero, zero_mul, zero_add]
    refine ih (down p) ?_ (lt_of_le_of_lt (down_bound p) hb) h1 _
    intro a ha
    obtain ⟨⟨i,c⟩, hi, heq⟩ := List.mem_filterMap.mp ha
    specialize hp (i,c) hi
    cases i with
    | zero => simp at heq
    | succ i =>
      simp only [Option.some.injEq] at heq
      subst a
      exact Nat.lt_of_succ_lt_succ hp

private lemma sum_neg_aux {A : Type} [AddCommGroup A] (p : Coeffs) (f : ℕ × ℤ → A) :
    (p.map fun a => -f a).sum = -(p.map f).sum := by
  induction p with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

theorem cancel (p r : Coeffs) (hb : mass p + mass r < radix)
    (he : pack p = pack r) (z : ℕ → ℝ) : apply z p = apply z r := by
  let t : Coeffs := p ++ r.map (fun a => (a.1, -a.2))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ t, a.1 < n := by
    suffices ∀ l : Coeffs, ∃ n : ℕ, ∀ a ∈ l, a.1 < n from this t
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨a.1 + 1 + n, by
        intro b h
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := hn _ h
          omega⟩
  have h1 : mass t < radix := by simpa [mass, t, Function.comp_def] using hb
  have h2 : pack t = 0 := by
    simp only [pack, Nat.cast_pow] at he
    simp [pack, t, Function.comp_def, neg_mul, sum_neg_aux, he]
  have h := vanishes n t hn h1 h2 z
  simpa [apply, t, Function.comp_def, neg_mul, sum_neg_aux, ← sub_eq_add_neg, sub_eq_zero] using h

end Coeffs

end Sphere.Proofs.M730Work
