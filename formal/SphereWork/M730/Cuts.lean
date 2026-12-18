import SphereWork.M730.Margins

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
A sign-dependent choice of the height inequality. In the interior there
are three possible lower bounds, according to the fixed point.
-/
namespace EEst

def cap (v : Fr) := min (230/100)
  (max (max (763/1000+10*(v-265/1000)) (1005/1000+175/10*(v-29/100)))
    (max (1215/1000+40*(v-30/100)) (178/100+110*(v-31/100))))

def divBound (v : Fr) := max (15/1000) (2/3-2*v)

def skip : EEst := ⟨0,0,0,0,0⟩
def cold (p : Fr) : EEst := ⟨0,0,0,0,-(11/1000)*p⟩
def flat (p : Fr) : EEst := ⟨(104/100)*p,0,0,(37/100)*p,0⟩
def tilted (p v : Fr) : EEst := ⟨0,p*cap v,0,(29/100)*p,0⟩
def star (p v : Fr) : EEst := ⟨0,0,p/(24*divBound v),0,0⟩

variable (p v : Fr) (g : Chart)
theorem cap_val : (cap v).val = slopeCap v.val := by
  norm_num [cap,slopeCap]

theorem div_val : (divBound v).val = max (0.015:ℝ) (2/3-2*v.val) := by
  norm_num [divBound]

@[simp] theorem skip_val : skip.eval g = 0 := by norm_num [skip,eval]
theorem cold_val : (cold p).eval g = p.val * (-0.011) := by
  norm_num [cold,eval]
  ring
theorem flat_val : (flat p).eval g = p.val*g.cut₀ := by
  norm_num [flat,eval,Chart.cut₀]
  ring
theorem tilt_val : (tilted p v).eval g = p.val*g.cut₁ v.val := by
  norm_num [tilted,eval,cap_val,Chart.cut₁]
  ring
theorem star_val : (star p v).eval g = p.val * (g.piErr/(divBound v).val) := by
  have hp : 0 < (divBound v).val := by
    rw [div_val]
    exact lt_max_of_lt_left (by norm_num)
  norm_num [star,eval]
  field_simp
end EEst

inductive Rule
  | base
  | tilt
  | zero
  | minus
  | hi
  | twice

namespace Model

variable (b : Model) (r : ℤ)

def part : Rule → EEst
  | .base | .hi => EEst.flat (b.P r)
  | .tilt => EEst.tilted (b.P r) (fix5 b.p.hi)
  | .zero => EEst.skip
  | .minus => EEst.cold (b.P r)
  | .twice => EEst.flat (2*b.P r)

def enabled : Rule → Bool
  | .base => decide (b.m.zone = .core ∧ b.P r ≤ 0)
  | .tilt => decide (b.m.zone = .core ∧ b.p.hi ≤ 33333 ∧ b.P r ≤ 0)
  | .zero => if b.m.nonpos then decide (b.P r ≤ 0) else decide (0 ≤ b.P r)
  | .minus => decide (b.m = .cold ∧ b.P r ≤ 0)
  | .hi => decide (b.m = .high ∧ 0 ≤ b.P r)
  | .twice => decide (b.m = .far ∧ 0 ≤ b.P r)

def Active (g : Chart) (v : ℝ) (e : EEst) : Prop :=
  e.eval g ≤ (b.P r).val * (g.H-v)

variable {b r} {g : Chart} {v : ℝ} {n : ℕ}

private theorem cap_mono' (g : Chart) : Monotone g.cut₁ := by
  intro x y h
  unfold Chart.cut₁
  exact add_le_add_left (mul_le_mul_of_nonneg_right (cap_mono h) (sq_nonneg _)) _

theorem active_single (h : b.Ready g v n) {tag : Rule} (he : b.enabled r tag = true) :
    b.Active r g v (b.part r tag) := by
  have hz := h.reg.zone
  unfold Active
  cases tag with
  | base =>
    norm_num [enabled,Fr.le_val] at he
    rw [he.1] at hz
    rw [part,EEst.flat_val]
    exact mul_le_mul_of_nonpos_left hz.2 he.2
  | tilt =>
    norm_num [enabled,Fr.le_val] at he
    have hv : v < 1/3 := (h.good.vhi.trans (val5_mono he.2.1)).trans_lt
      (by norm_num [val5,dec])
    have hu := h.reg.chosen.upper.resolve_left hv.ne
    rw [part,EEst.tilt_val,fix5_val]
    exact mul_le_mul_of_nonpos_left ((hu.trans (min_le_right _ _)).trans
      (cap_mono' g h.good.vhi)) he.2.2
  | zero =>
    rw [part,EEst.skip_val]
    have hs := h.sign
    unfold enabled at he
    split_ifs at he hs
    · norm_num [Fr.le_val] at he
      exact mul_nonneg_of_nonpos_of_nonpos he hs
    · norm_num [Fr.le_val] at he
      exact mul_nonneg he hs
  | minus =>
    norm_num [enabled,Fr.le_val] at he
    rw [he.1] at hz
    obtain ⟨hv,_⟩ := hz
    have ht := h.reg.cold he.1
    have hh : g.H-v ≤ -0.011 := by
      nlinarith only [hv,ht,h.reg.valid.H_gap,h.reg.valid.t_range.1]
    rw [part,EEst.cold_val]
    exact mul_le_mul_of_nonpos_left hh he.2
  | hi =>
    norm_num [enabled,Fr.le_val] at he
    rw [he.1] at hz
    obtain ⟨_,hl,_⟩ := hz
    rw [part,EEst.flat_val]
    exact mul_le_mul_of_nonneg_left hl he.2
  | twice =>
    norm_num [enabled,Fr.le_val] at he
    rw [he.1] at hz
    obtain ⟨_,hl⟩ := hz
    rw [part,EEst.flat_val,Fr.vmul]
    norm_num
    linear_combination mul_le_mul_of_nonneg_left hl he.2

theorem active_three (h : b.Ready g v n) (hm : b.m = .run) (he : 0 ≤ (b.P r).val) :
    b.Active r g v (EEst.flat (b.P r)) ∨
    b.Active r g v (EEst.tilted (b.P r) (fix5 b.p.lo)) ∨
    b.Active r g v (EEst.star (b.P r) (fix5 b.p.lo)) := by
  have hv := h.reg.run hm
  have hh := h.reg.chosen.lower.resolve_left hv.ne'
  unfold Active
  rw [EEst.flat_val,EEst.tilt_val,EEst.star_val,fix5_val]
  rcases hh with hc|⟨hn,hp⟩
  · rcases min_le_iff.mp hc with hx|hx
    · exact Or.inl (mul_le_mul_of_nonneg_left hx he)
    · exact Or.inr (.inl (mul_le_mul_of_nonneg_left
        ((cap_mono' g h.good.vlo).trans hx) he))
  · right
    right
    have h₁ : 0.015 ≤ (EEst.divBound (fix5 b.p.lo)).val := by
      rw [EEst.div_val]
      exact le_max_left _ _
    have h₂ : 2/3-2*v ≤ (EEst.divBound (fix5 b.p.lo)).val := by
      rw [EEst.div_val,fix5_val]
      exact le_max_of_le_right (by linarith [h.good.vlo])
    apply mul_le_mul_of_nonneg_left _ he
    rw [div_le_iff₀ (by linarith : 0 < (EEst.divBound (fix5 b.p.lo)).val),mul_comm]
    exact hp.trans (mul_le_mul_of_nonneg_right h₂ hn)

end Model

end MatrixBound

end Sphere.Proofs.M730Work
