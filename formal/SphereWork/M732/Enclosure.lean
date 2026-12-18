import SphereWork.M732.Quadratic
import SphereWork.M732.AffineOps

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Form

def Fits (p : Form) (q : Coord) (v : Flow) (t : ℝ) : Prop :=
  ∃ a₁ b₁ c₁ x₁ y₁ z₁ i₁ j₁ k₁, p.a.Fits q a₁ ∧ p.b.Fits q b₁ ∧ p.c.Fits q c₁ ∧ p.x.Fits q x₁ ∧ p.y.Fits q y₁ ∧
    p.z.Fits q z₁ ∧ p.i.Fits q i₁ ∧ p.j.Fits q j₁ ∧ p.k.Fits q k₁ ∧
    t = v.eval a₁ b₁ c₁ x₁ y₁ z₁ i₁ j₁ k₁

variable {p r : Form} {q : Coord} {v : Flow} {t u : ℝ}

lemma Fits.add (h : p.Fits q v t) (k : r.Fits q v u) : (p+r).Fits q v (t+u) := by
  obtain ⟨a₁,b₁,c₁,x₁,y₁,z₁,i₁,j₁,k₁,
    ha₁,hb₁,hc₁,hx₁,hy₁,hz₁,hi₁,hj₁,hk₁,rfl⟩ := h
  obtain ⟨a₂,b₂,c₂,x₂,y₂,z₂,i₂,j₂,k₂,
    ha₂,hb₂,hc₂,hx₂,hy₂,hz₂,hi₂,hj₂,hk₂,rfl⟩ := k
  refine ⟨a₁+a₂,b₁+b₂,c₁+c₂,x₁+x₂,y₁+y₂,z₁+z₂,i₁+i₂,j₁+j₂,k₁+k₂,
    ha₁.add ha₂,hb₁.add hb₂,hc₁.add hc₂,hx₁.add hx₂,hy₁.add hy₂,hz₁.add hz₂,hi₁.add hi₂,hj₁.add hj₂,hk₁.add hk₂,?_⟩
  unfold Flow.eval
  ring

lemma Fits.neg (h : p.Fits q v t) : (-p).Fits q v (-t) := by
  obtain ⟨a₁,b₁,c₁,x₁,y₁,z₁,i₁,j₁,k₁,
    ha₁,hb₁,hc₁,hx₁,hy₁,hz₁,hi₁,hj₁,hk₁,rfl⟩ := h
  refine ⟨-a₁,-b₁,-c₁,-x₁,-y₁,-z₁,-i₁,-j₁,-k₁,
    ha₁.neg,hb₁.neg,hc₁.neg,hx₁.neg,hy₁.neg,hz₁.neg,hi₁.neg,hj₁.neg,hk₁.neg,?_⟩
  unfold Flow.eval
  ring

lemma Fits.sub (h : p.Fits q v t) (k : r.Fits q v u) : (p-r).Fits q v (t-u) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Fits.times (h : p.Fits q v t) (l : ℤ) : (p.times l).Fits q v (t*l) := by
  obtain ⟨a₁,b₁,c₁,x₁,y₁,z₁,i₁,j₁,k₁,
    ha₁,hb₁,hc₁,hx₁,hy₁,hz₁,hi₁,hj₁,hk₁,rfl⟩ := h
  refine ⟨a₁*l,b₁*l,c₁*l,x₁*l,y₁*l,z₁*l,i₁*l,j₁*l,k₁*l,
    ha₁.times l,hb₁.times l,hc₁.times l,hx₁.times l,hy₁.times l,hz₁.times l,hi₁.times l,hj₁.times l,hk₁.times l,?_⟩
  unfold Flow.eval
  ring

lemma Fits.smul {a : Aff} (h : p.Fits q v t) (k : a.Fits q u) : (a*p).Fits q v (u*t) := by
  obtain ⟨a₁,b₁,c₁,x₁,y₁,z₁,i₁,j₁,k₁,
    ha₁,hb₁,hc₁,hx₁,hy₁,hz₁,hi₁,hj₁,hk₁,rfl⟩ := h
  refine ⟨u*a₁,u*b₁,u*c₁,u*x₁,u*y₁,u*z₁,u*i₁,u*j₁,u*k₁,
    k.mul ha₁,k.mul hb₁,k.mul hc₁,k.mul hx₁,k.mul hy₁,k.mul hz₁,k.mul hi₁,k.mul hj₁,k.mul hk₁,?_⟩
  unfold Flow.eval
  ring

lemma zero_fit (q : Coord) (v : Flow) : zero.Fits q v 0 := by
  refine ⟨0,0,0,0,0,0,0,0,0, Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma hh_fit (q : Coord) (v : Flow) : hh.Fits q v (v.h^2) := by
  refine ⟨1,0,0,0,0,0,0,0,0, Aff.one_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma kk_fit (q : Coord) (v : Flow) : kk.Fits q v (v.k^2) := by
  refine ⟨0,1,0,0,0,0,0,0,0, Aff.zero_fit q,Aff.one_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma dd_fit (q : Coord) (v : Flow) : dd.Fits q v (v.d^2) := by
  refine ⟨0,0,1,0,0,0,0,0,0, Aff.zero_fit q,Aff.zero_fit q,Aff.one_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma hk_fit (q : Coord) (v : Flow) : hk.Fits q v (2*v.h*v.k) := by
  refine ⟨0,0,0,1,0,0,0,0,0, Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.one_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma rb_fit (q : Coord) (v : Flow) : rb.Fits q v v.B := by
  refine ⟨0,0,0,0,0,0,1,0,0, Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.one_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma rc_fit (q : Coord) (v : Flow) : rc.Fits q v v.C := by
  refine ⟨0,0,0,0,0,0,0,1,0, Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.one_fit q,Aff.zero_fit q,?_⟩
  simp [Flow.eval]

lemma rm_fit (q : Coord) (v : Flow) : rm.Fits q v v.M := by
  refine ⟨0,0,0,0,0,0,0,0,1, Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,Aff.one_fit q,?_⟩
  simp [Flow.eval]

lemma eye_fit (q : Coord) (v : Flow) : eye.Fits q v v.norm2 :=
  ((hh_fit q v).add (kk_fit q v)).add (dd_fit q v)

lemma square_fit {a b c : Aff} {x y z : ℝ} (ha : a.Fits q x) (hb : b.Fits q y) (hc : c.Fits q z)
    (v : Flow) : (square a b c).Fits q v ((x*v.h+y*v.k+z*v.d)^2) := by
  refine ⟨_,_,_,_,_,_,0,0,0,ha.mul ha,hb.mul hb,hc.mul hc,ha.mul hb,ha.mul hc,hb.mul hc,
    Aff.zero_fit q,Aff.zero_fit q,Aff.zero_fit q,?_⟩
  unfold Flow.eval
  ring

def Under (p : Form) (q : Coord) (v : Flow) (t : ℝ) : Prop :=
  ∃ l, p.Fits q v l ∧ l ≤ t

lemma Fits.under (h : p.Fits q v t) : p.Under q v t := ⟨t,h,le_rfl⟩

lemma Under.mono (h : p.Under q v t) (ht : t ≤ u) : p.Under q v u := by
  obtain ⟨z,hz,hzt⟩ := h
  exact ⟨z,hz,hzt.trans ht⟩

lemma Under.add (h : p.Under q v t) (k : r.Under q v u) : (p+r).Under q v (t+u) := by
  obtain ⟨a,ha,hat⟩ := h
  obtain ⟨b,hb,hbu⟩ := k
  exact ⟨a+b,ha.add hb,add_le_add hat hbu⟩

lemma Under.times (h : p.Under q v t) {l : ℤ} (hl : 0 ≤ l) : (p.times l).Under q v (t*l) := by
  obtain ⟨a,ha,hat⟩ := h
  exact ⟨_,ha.times l,mul_le_mul_of_nonneg_right hat (by exact_mod_cast hl : 0 ≤ (l : ℝ))⟩

lemma Under.smul {a : Aff} (h : p.Under q v t) (k : a.Fits q u) (hu : 0 ≤ u) :
    (a*p).Under q v (u*t) := by
  obtain ⟨l,hl,hlt⟩ := h
  exact ⟨_,hl.smul k,mul_le_mul_of_nonneg_left hlt hu⟩

end Form

end Sphere.Proofs.M732Work
