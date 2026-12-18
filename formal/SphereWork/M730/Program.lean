import SphereWork.M730.Middle
import SphereWork.M730.Irrational

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
The sign of the B offset is unknown, so its multiplier is an exact
endpoint. For all the other terms we round down against a nonnegative
feature. The last step subtracts a nonnegative sum of the domain
inequalities.
-/

structure Target where
  r : ℤ
  ah : Fr
  az : Fr
  aj : Fr
  ay : Fr
  bv : Fr
  bb : Fr
  cv : Fr
  cy : Fr
  cp : Fr
  x : Fr
  z : Fr
  pi : Fr
  d : Fr
  cash : Fr

namespace Target

variable (t : Target) (k : Key)

def realVal (g : Chart) :=
  -g.L + dec 12 t.r * (g.B0-g.Q) +
    g.Aweight t.ah.val t.az.val t.aj.val t.ay.val +
    (t.bv.val*g.VB + t.bb.val*g.db^2) +
    (t.cv.val*(2*g.dc^2) + t.cy.val*g.dy^2 + t.cp.val*(g.h^2/2+g.k^2+g.l^2)) +
    (t.x.val*g.x^2 + t.z.val*(g.x-2.08*g.j)^2 + t.pi.val*(24*g.piErr) + t.d.val*g.d^2) +
    t.cash.val

structure Correct : Prop where
  r : 0 ≤ dec 12 t.r
  ah : 0 ≤ t.ah.val
  az : 0 ≤ t.az.val
  bb : 0 ≤ t.bb.val

def term (c : Fr) (f : Form 40) : Form 70 := f.mult 30 (c.down 30)

def program : Form 70 :=
  (-loss).up 70 + ((offset - qUp k).mult 12 t.r).up 70 +
    (term t.ah (aH k) + term t.az aZ + term t.aj aJ + term t.ay (aY k)) +
    (term t.bv (bV k) + term t.bb (bLo k)) +
    (term t.cv (cV k) + term t.cy (cY k) + term t.cp cplus) +
    (term t.x (X.up 40) + term t.z cutSq + term t.pi (pi24 k) + term t.d (D.up 40)) +
    (Form.const 30 (t.cash.down 30)).up 70

def dual : List (Form 40) → List ℕ → Form 70
  | f::fs, a::as => (f.mult 30 (a * (10^16:ℤ))) + dual fs as
  | _,_ => Form.const 70 0

def check (m : Bool) (w : List ℕ) :=
  (t.program k - dual (constraints k m) w).check

theorem dual_nonneg (v : Vec) {fs : List (Form 40)} (hf : Holds v fs) (w : List ℕ) :
    0 ≤ (dual fs w).val v := by
  induction fs generalizing w with
  | nil => simp [dual,dec]
  | cons a as ih =>
    cases w with
    | nil => simp [dual,dec]
    | cons b bs =>
      rw [dual,Form.vadd,Form.vmult]
      obtain ⟨h,ht⟩ := cons_iff.mp hf
      exact add_nonneg (mul_nonneg (by unfold dec; positivity) h) (ih ht bs)

private theorem weighted {a : Fr} {v : Vec} {f : Form 40} {x : ℝ}
    (hx : 0 ≤ x) (h : f.val v = x) : (term a f).val v ≤ a.val*x := by
  rw [term,Form.vmult,h]
  exact mul_le_mul_of_nonneg_right (a.down_le 30) hx

private theorem weighted_le {a : Fr} {v : Vec} {f : Form 40} {x : ℝ}
    (ha : 0 ≤ a.val) (hx : 0 ≤ x) (h : f.val v ≤ x) :
    (term a f).val v ≤ a.val*x := by
  have h₀ : 0 ≤ dec 30 (a.down 30) := by
    have := Fr.down_nonneg ha 30
    unfold dec
    positivity
  rw [term,Form.vmult]
  exact (mul_le_mul_of_nonneg_left h h₀).trans (mul_le_mul_of_nonneg_right (a.down_le 30) hx)

variable {t k} {g : Chart}

theorem lower (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) (ht : t.Correct) :
    (t.program k).val (point g k) ≤ t.realVal g := by
  unfold program realVal Chart.Aweight
  simp only [Form.vadd, Form.vup, Form.vneg, Form.vmult, Form.vsub, Form.vconst,
    value_loss,value_offset]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_)
    (t.cash.down_le 30)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (bound_qUp hg hf hr) _) ht.r)
  · refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact weighted_le ht.ah (by positivity) (bound_aH hf)
    · exact weighted_le ht.az (by positivity) (bound_aZ hg)
    · exact weighted (by positivity) value_aJ
    · exact weighted (sq_nonneg _) (value_aY hf)
  · exact add_le_add (weighted (by unfold Chart.VB; positivity) (value_bV hf))
      (weighted_le ht.bb (sq_nonneg _) (bound_bLo hg hf hr))
  · exact add_le_add (add_le_add (weighted (by positivity) (value_cV hf))
      (weighted (sq_nonneg _) (value_cY hf))) (weighted (by positivity) value_cplus)
  · refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact weighted (sq_nonneg _) rfl
    · exact weighted (sq_nonneg _) value_cutSq
    · exact weighted (mul_nonneg (by norm_num) (Chart.pi_nonneg _)) (value_pi hf)
    · exact weighted (sq_nonneg _) rfl

theorem sound (hg : g.Valid) (hf : k.Fits g) (hr : k.Radius g) (ht : t.Correct)
    (hn : NotMid g) {m : Bool} (hm : m = true → g.t ∈ Icc 0.511 0.55)
    {w : List ℕ} (hc : t.check k m w = true) : 0 ≤ t.realVal g := by
  have h := Form.sound hc (point g k)
  rw [Form.vsub] at h
  exact (dual_nonneg _ (constraints_ok hg hf hr hn hm) w).trans
    ((sub_nonneg.mp h).trans (lower hg hf hr ht))

end Target

end MatrixBound

end Sphere.Proofs.M730Work
