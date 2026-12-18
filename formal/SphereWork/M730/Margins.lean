import SphereWork.M730.Score

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-- A lower bound on the excess in the first row. -/
structure AEst where
  ah : Fr
  az : Fr
  aj : Fr
  ay : Fr
  cash : Fr

/-- A lower bound on the contribution from the height shift. -/
structure EEst where
  x : Fr
  z : Fr
  pi : Fr
  d : Fr
  cash : Fr

def AEst.eval (a : AEst) (g : Chart) :=
  g.Aweight a.ah.val a.az.val a.aj.val a.ay.val + a.cash.val

def EEst.eval (e : EEst) (g : Chart) :=
  e.x.val*g.x^2 + e.z.val*(g.x-2.08*g.j)^2 + e.pi.val*(24*g.piErr) +
    e.d.val*g.d^2 + e.cash.val

namespace Model

variable (b : Model)

def basicA : AEst := ⟨b.ah,b.az,b.aj,b.ay,0⟩

def scaleInv (l u : Fr) : Fr :=
  1 / (5*b.p.topA / (2*(natFr b.p.a-1)) + 6*(l+u))

def inverse (l u : Fr) : AEst :=
  let s := b.scaleInv l u
  ⟨s,s/2,s,s,s*(6*l*u)⟩

def target (r : ℤ) (e : EEst) (a : AEst) : Target :=
  ⟨r,a.ah,a.az,a.aj,a.ay,Fr.fixed 12 r * b.bv,Fr.fixed 12 r * b.bb,
    b.sl * b.cv,b.sl * b.cy,b.sl,e.x,e.z,e.pi,e.d - b.sh,e.cash+a.cash⟩

structure Used (g : Chart) (v : ℝ) (n : ℕ) (a : AEst) : Prop where
  ah : 0 ≤ a.ah.val
  az : 0 ≤ a.az.val
  bound : a.eval g ≤ g.evalA v (b.m.degree n)

variable {b} {g : Chart} {v : ℝ} {n : ℕ}
variable {k : Key} {r : ℤ} {a : AEst} {e : EEst}

theorem basic_used (h : b.Ready g v n) : b.Used g v n b.basicA := by
  refine ⟨Panel.ak_ge h.good h.band _,Panel.ak_ge h.good h.band _,?_⟩
  simpa [basicA,AEst.eval,Aterm] using h.A

theorem inv_used (h : b.Ready g v n) (hm : b.m = .run) {l u : Fr}
    (h₀ : 0 ≤ l.val) (hl : l.val ≤ g.evalA v n) (hu : g.evalA v n ≤ u.val) :
    b.Used g v n (b.inverse l u) := by
  have hn : 2 ≤ n := by have := h.good.a; have := h.good.nlo; omega
  have hs := Chart.inverseA h.band h.reg.valid h.reg.pos hn
  have hp : 0 < (b.p.a:ℝ)-1 := by
    have ha : 5 ≤ (b.p.a:ℝ) := by exact_mod_cast h.good.a
    linarith
  have ht := Panel.topA_ge h.good
  have ht' := h.band.a.trans_le ht
  have hx := h₀.trans hl
  have hy := hx.trans hu
  have hn' : (b.p.a:ℝ) ≤ n := by exact_mod_cast h.good.nlo
  have hk : 5*baseA v/(2*((n:ℝ)-1)) ≤ 5*b.p.topA.val / (2*((b.p.a:ℝ)-1)) := by
    have := h.band.a
    gcongr
  let c := 5*b.p.topA.val / (2*((b.p.a:ℝ)-1)) + 6*(l.val+u.val)
  have hc : 0 < c := by unfold c; positivity
  have hd : g.VA - 2*g.Z^2 + 6*l.val*u.val ≤ c * g.evalA v n := by
    unfold c
    linear_combination hs + mul_le_mul_of_nonneg_right hk hx +
      6 * mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hq : (b.scaleInv l u).val = 1/c := by
    norm_num [scaleInv,c]
  have hq' : 0 ≤ (b.scaleInv l u).val := by rw [hq]; positivity
  refine ⟨hq',?_,?_⟩
  · change 0 ≤ (b.scaleInv l u / 2).val
    rw [Fr.vdiv]
    exact div_nonneg hq' (by norm_num)
  · rw [hm]
    change (b.inverse l u).eval g ≤ g.evalA v n
    have hz := mul_le_mul_of_nonneg_left hd hq'
    rw [← mul_assoc, hq, one_div, inv_mul_cancel₀ hc.ne', one_mul] at hz
    unfold Chart.VA at hz
    simp only [inverse,AEst.eval,Chart.Aweight,Fr.vmul,Fr.vdiv,hq,Fr.vnat]
    push_cast
    linear_combination hz

theorem from_target (h : b.Ready g v n) (hf : k.Fits g) (hr : k.Radius g)
    (hx : 0 ≤ dec 12 r) (he : e.eval g ≤ (b.P r).val * (g.H-v)) (ha : b.Used g v n a)
    {w : List ℕ} (ht : (b.target r e a).check k (b.p.mid b.m) w = true) :
    0 ≤ b.line g v n (dec 12 r) := by
  have hc : (b.target r e a).Correct := by
    refine ⟨hx,ha.ah,ha.az,?_⟩
    change 0 ≤ (Fr.fixed 12 r * b.bb).val
    rw [Fr.vmul,Fr.vfixed]
    exact mul_nonneg hx h.bb_ge
  have hz := Target.sound h.reg.valid hf hr hc h.reg.out
    (Panel.mid_hit h.reg h.good.toContains) ht
  simp only [target,Target.realVal,Fr.vmul,Fr.vfixed,Fr.vsub,Fr.vadd] at hz
  rw [P_eq] at he
  unfold line Bterm Cterm
  unfold EEst.eval at he
  have h₁ := ha.bound
  unfold AEst.eval at h₁
  linear_combination hz + he + h₁

theorem large (h : b.Ready g v n) (hm : b.m = .run)
    (hx : 0 ≤ dec 12 r) (hy : dec 12 r ≤ 0.8) (hs : b.sh.val ≤ 0.5)
    (he : 0 ≤ (b.P r).val) (hl : 0.016 ≤ g.evalA v n) :
    0 ≤ b.line g v n (dec 12 r) := by
  have h₁ : 0 ≤ g.H-v := by
    have hs' := h.sign
    rw [hm] at hs'
    exact hs'
  have hg := h.reg.valid
  have hh := mul_nonneg he h₁
  rw [P_eq] at hh
  have hc := mul_nonneg h.sl_ge h.C_ge
  have hb := mul_le_mul_of_nonneg_left
    ((show -0.0078 ≤ g.B0-g.Q by linarith [hg.bLoss]).trans h.B_ge) hx
  have hd := mul_le_mul_of_nonneg_right hs (sq_nonneg g.d)
  have hn : b.m.degree n = n := by rw [hm]; rfl
  unfold line
  rw [hn]
  linarith only [hl,hg.L_hi,hh,hc,hb,hd,sq_bound hg.d0.le,hy]

end Model

end MatrixBound

end Sphere.Proofs.M730Work
