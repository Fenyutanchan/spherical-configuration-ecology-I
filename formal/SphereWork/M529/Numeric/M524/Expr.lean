import SphereWork.M529.Numeric.M524.Intervals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Sphere.Work.M524

open Sphere.Work.M524.Reused

/-- Arithmetic expressions in the upper bound m and a fixed exponent s. -/
inductive Expr where
  | m | s
  | rat (p : ℤ) (q : ℕ)
  | plus (a b : Expr)
  | times (a b : Expr)
  | neg (a : Expr)
  | inv (a : Expr)
  | root (a : Expr)
  | exp (a : Expr)

namespace Expr

noncomputable def eval : Expr → ℝ → ℝ → ℝ
  | .m, x, _ => x
  | .s, _, y => y
  | .rat p q, _, _ => (p : ℝ) / q
  | .plus a b, x, y => eval a x y + eval b x y
  | .times a b, x, y => eval a x y * eval b x y
  | .neg a, x, y => -eval a x y
  | .inv a, x, y => (eval a x y)⁻¹
  | .root a, x, y => Real.sqrt (eval a x y)
  | .exp a, x, y => Real.exp (eval a x y)

def value : Expr → IV → IV → IV
  | .m, M, _ => M
  | .s, _, S => S
  | .rat p q, _, _ => ivRat p q
  | .plus a b, M, S => ivAdd (value a M S) (value b M S)
  | .times a b, M, S => ivMul (value a M S) (value b M S)
  | .neg a, M, S => ivNeg (value a M S)
  | .inv a, M, S => ivRecip (value a M S)
  | .root a, M, S => ivRoot (value a M S)
  | .exp a, M, S => ivExp (value a M S)

def diff : Expr → IV → IV → IV
  | .m, _, _ => oneIV
  | .s, _, _ => ivRat 0 1
  | .rat _ _, _, _ => ivRat 0 1
  | .plus a b, M, S => ivAdd (diff a M S) (diff b M S)
  | .times a b, M, S =>
      ivAdd (ivMul (diff a M S) (value b M S)) (ivMul (value a M S) (diff b M S))
  | .neg a, M, S => ivNeg (diff a M S)
  | .inv a, M, S => ivMul (ivNeg (diff a M S)) (ivSq (ivRecip (value a M S)))
  | .root a, M, S => ivMul (diff a M S) (ivRecip (ivScale (ivRoot (value a M S)) 2))
  | .exp a, M, S => ivMul (diff a M S) (ivExp (value a M S))

def good : Expr → IV → IV → Bool
  | .m, _, _ => true
  | .s, _, _ => true
  | .rat _ q, _, _ => decide (0 < q)
  | .plus a b, M, S => good a M S && good b M S
  | .times a b, M, S => good a M S && good b M S
  | .neg a, M, S => good a M S
  | .inv a, M, S => good a M S && decide (0 < (value a M S).1 ∧ 0 < (value a M S).2)
  | .root a, M, S => good a M S &&
      decide (0 < (value a M S).1 ∧ 0 < (value a M S).2 ∧
        0 < (ivScale (ivRoot (value a M S)) 2).1 ∧ 0 < (ivScale (ivRoot (value a M S)) 2).2)
  | .exp a, M, S => good a M S && decide (-32*S_val ≤ (value a M S).1 ∧ (value a M S).2 ≤ 32*S_val)

private lemma positive {I : IV} {x : ℝ} (h : InIV I x) (hp : 0 < I.1) : 0 < x := by
  apply lt_of_iv_lo h
  simpa using (show (0 : ℝ) < (I.1 : ℝ) by exact_mod_cast hp)

theorem sound (e : Expr) {M S : IV} {m s : ℝ}
    (hm : InIV M m) (hs : InIV S s) (he : good e M S = true) :
    ∃ d : ℝ, HasDerivAt (fun x => eval e x s) d m ∧
      InIV (value e M S) (eval e m s) ∧ InIV (diff e M S) d := by
  induction e with
  | m => exact ⟨1, hasDerivAt_id m, hm, inIV_one⟩
  | s => exact ⟨0, hasDerivAt_const m s, hs, by simpa [diff] using (inIV_ivRat (p := 0) (q := 1) (by omega))⟩
  | rat p q =>
    have hq : 0 < q := of_decide_eq_true he
    exact ⟨0, hasDerivAt_const m ((p : ℝ)/q), inIV_ivRat hq,
      by simpa [diff] using (inIV_ivRat (p := 0) (q := 1) (by omega))⟩
  | plus a b ia ib =>
    simp only [good, Bool.and_eq_true] at he
    obtain ⟨A,hA,vA,dA⟩ := ia he.1
    obtain ⟨B,hB,vB,dB⟩ := ib he.2
    exact ⟨A+B, hA.fun_add hB, inIV_ivAdd vA vB, inIV_ivAdd dA dB⟩
  | times a b ia ib =>
    simp only [good, Bool.and_eq_true] at he
    obtain ⟨A,hA,vA,dA⟩ := ia he.1
    obtain ⟨B,hB,vB,dB⟩ := ib he.2
    exact ⟨_, hA.fun_mul hB, inIV_ivMul vA vB,
      inIV_ivAdd (inIV_ivMul dA vB) (inIV_ivMul vA dB)⟩
  | neg a ia =>
    obtain ⟨A,hA,vA,dA⟩ := ia he
    exact ⟨_, hA.fun_neg, inIV_ivNeg vA, inIV_ivNeg dA⟩
  | inv a ia =>
    simp only [good, Bool.and_eq_true] at he
    have hpos : 0 < (value a M S).1 ∧ 0 < (value a M S).2 := of_decide_eq_true he.2
    obtain ⟨A,hA,vA,dA⟩ := ia he.1
    have hx := positive vA hpos.1
    have vr := inIV_recip vA hpos.1 hpos.2
    refine ⟨-A*(eval a m s)⁻¹^2, ?_, vr, inIV_ivMul (inIV_ivNeg dA) (inIV_ivSq vr)⟩
    exact (hA.inv hx.ne').congr_deriv (by field_simp [hx.ne'] <;> ring)
  | root a ia =>
    simp only [good, Bool.and_eq_true] at he
    have hh : 0 < (value a M S).1 ∧ 0 < (value a M S).2 ∧
        0 < (ivScale (ivRoot (value a M S)) 2).1 ∧
        0 < (ivScale (ivRoot (value a M S)) 2).2 := of_decide_eq_true he.2
    obtain ⟨A,hA,vA,dA⟩ := ia he.1
    have hx := positive vA hh.1
    have vr := inIV_root vA hh.1.le hh.2.1.le hx.le
    have vr2 := inIV_ivScale (k := 2) vr
    have vd := inIV_recip vr2 hh.2.2.1 hh.2.2.2
    refine ⟨A / (2*Real.sqrt (eval a m s)), hA.sqrt hx.ne', vr, ?_⟩
    simpa only [diff, Int.cast_ofNat, div_eq_mul_inv] using inIV_ivMul dA vd
  | exp a ia =>
    simp only [good, Bool.and_eq_true] at he
    have hh : -32*S_val ≤ (value a M S).1 ∧ (value a M S).2 ≤ 32*S_val :=
      of_decide_eq_true he.2
    obtain ⟨A,hA,vA,dA⟩ := ia he.1
    have vr := inIV_ivExp vA hh
    exact ⟨A * Real.exp (eval a m s), hA.exp.congr_deriv (by ring), vr, inIV_ivMul dA vr⟩

def powN (a : Expr) : ℕ → Expr
  | 0 => .rat 1 1
  | n+1 => .times (powN a n) a

instance (n : ℕ) : OfNat Expr n := ⟨.rat n 1⟩
instance : Add Expr := ⟨.plus⟩
instance : Mul Expr := ⟨.times⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun a b => .plus a (.neg b)⟩
instance : Div Expr := ⟨fun a b => .times a (.inv b)⟩
instance : Pow Expr ℕ := ⟨powN⟩

@[simp] lemma eval_nat (n : ℕ) (m s : ℝ) : eval (OfNat.ofNat n) m s = n := by
  change ((n : ℤ) : ℝ) / (1 : ℕ) = (n : ℝ)
  simp
@[simp] lemma eval_plus (a b : Expr) (m s : ℝ) : eval (a+b) m s = eval a m s+eval b m s := rfl
@[simp] lemma eval_times (a b : Expr) (m s : ℝ) : eval (a*b) m s = eval a m s*eval b m s := rfl
@[simp] lemma eval_neg (a : Expr) (m s : ℝ) : eval (-a) m s = -eval a m s := rfl
@[simp] lemma eval_sub (a b : Expr) (m s : ℝ) : eval (a-b) m s = eval a m s-eval b m s := by
  change eval a m s + -eval b m s = _
  rw [sub_eq_add_neg]
@[simp] lemma eval_div (a b : Expr) (m s : ℝ) : eval (a/b) m s = eval a m s/eval b m s := by
  change eval a m s * (eval b m s)⁻¹ = _
  rw [div_eq_mul_inv]
@[simp] lemma eval_pow (a : Expr) (n : ℕ) (m s : ℝ) : eval (a^n) m s = (eval a m s)^n := by
  change eval (powN a n) m s = _
  induction n with
  | zero => simp [powN, eval]
  | succ n h => simp [powN, eval, h, pow_succ]

end Expr
end Sphere.Work.M524
