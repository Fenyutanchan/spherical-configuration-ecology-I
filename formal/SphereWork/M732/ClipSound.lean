import SphereWork.M732.ClipBounds
import SphereWork.M732.Cover

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Box

structure Contains (p : Box) (t : Pose) : Prop where
  hc : p.c.Has t.c
  ha : p.a.Has t.a
  hb : p.b.Has t.b
  hm : p.m.Has t.m
  hh : |t.h| ≤ rv p.h
  hk : |t.k| ≤ rv p.k
  hd : |t.d| ≤ rv p.d

lemma initial (t : Pose) : start.Contains t := by
  constructor
  · norm_num [start,Seg.Has,rv,fac,scale]; exact t.bc
  · norm_num [start,Seg.Has,rv,fac,scale]; exact t.ba
  · norm_num [start,Seg.Has,rv,fac,scale]
    constructor <;> linarith only [t.bb.1,t.bb.2]
  · norm_num [start,Seg.Has,rv,fac,scale]
    constructor <;> linarith only [t.bm.1,t.bm.2]
  · norm_num [start,rv,fac,scale]; exact t.bh
  · norm_num [start,rv,fac,scale]; exact t.bk
  · norm_num [start,rv,fac,scale]; exact t.bd

variable {p : Box} {t : Pose}

lemma Contains.valid (h : p.Contains t) : p.valid = true := by
  have a := rv_nonneg.mp ((abs_nonneg _).trans h.hh)
  have b := rv_nonneg.mp ((abs_nonneg _).trans h.hk)
  have c := rv_nonneg.mp ((abs_nonneg _).trans h.hd)
  simp only [Box.valid,h.hc.good,h.ha.good,h.hb.good,h.hm.good,decide_eq_true a,
    decide_eq_true b,decide_eq_true c,Bool.true_and]

private lemma modulus {i : ℤ} {x : ℝ} (h : |x| ≤ rv i) : (zone i).Has |x| :=
  ⟨by simp [zone],h⟩

private lemma base_mem : base.Has (3/5) := by norm_num [base,Seg.Has,Seg.pt,rv,fac,scale]
private lemma tau_mem : tau.Has (7/25) := by norm_num [tau,Seg.Has,Seg.pt,rv,fac,scale]
private lemma small : rv 1 ≤ 3/5 := by norm_num [rv,fac,scale]
private lemma wide : rv 1 ≤ 2 := by norm_num [rv,fac,scale]
private lemma const32 : (Seg.pt 32000000000000).Has (32/100) := by
  norm_num [Seg.Has,Seg.pt,rv,fac,scale]
private lemma const36 : (Seg.pt 36000000000000).Has (36/100) := by
  norm_num [Seg.Has,Seg.pt,rv,fac,scale]
private lemma const64 : (Seg.pt 64000000000000).Has (64/100) := by
  norm_num [Seg.Has,Seg.pt,rv,fac,scale]

lemma Contains.y (h : p.Contains t) :
    (Seg.pt 32000000000000-(p.b*p.b+p.m*p.m)/2).Has t.wideY :=
  const32.sub (((h.hb.mul h.hb).add (h.hm.mul h.hm)).div Seg.two wide)

lemma Contains.delta (h : p.Contains t) : |t.e| ≤ rv p.delta := by
  rw [Box.delta,rv_min]
  refine le_min (t.e_bound.trans ((h.y.div base_mem small).2)) ?_
  have e := (h.hb.mul (modulus h.hd)).add (h.hm.mul (modulus h.hk))
  exact t.e_small.trans (e.div base_mem small).2

lemma Contains.clip (h : p.Contains t) : p.clip.Contains t := by
  let c := h.hc
  let a := h.ha
  let b := h.hb
  let m := h.hm
  let j := modulus h.hh
  let k := modulus h.hk
  let d := modulus h.hd
  let e := modulus h.delta
  have s : ((1 : Seg)-p.c*p.c).root.Has t.s := by
    rw [t.s_rep]
    exact (Seg.one.sub (c.mul c)).root
  have r := ((Seg.one.sub (a.mul a)).sub (j.mul j)).root
  rw [← t.r_rep] at r
  have u := (((((Seg.one.sub (b.mul b)).sub (m.mul m)).sub (d.mul d)).sub (k.mul k)).sub
    (e.mul e)).root
  rw [← t.u_rep] at u
  have u' := u.raise (base_mem.1.trans t.bu.1)
  have x := (tau_mem.add (b.mul c)).sub (s.mul m)
  have v := ((tau_mem.add (a.mul b)).add (j.mul k)).sub (r.mul u')
  have den := (s.mul b).add (c.mul m)
  have h1 := (tau_mem.sub (c.mul a)).div s t.unit_s
  have d1 := ((s.mul h.y).add (m.mul x)).div den t.unit_den
  have d2 := ((v.add (m.mul j)).add e).div a t.unit_a
  have k1 := ((c.mul h.y).add (b.mul x)).div den t.unit_den
  have lc := (s.mul m).sub tau_mem
  have la := ((r.mul u').sub tau_mem).sub (j.mul k)
  have ml := ((const36.sub (d.mul d)).sub (e.mul e)).root
  unfold Box.clip
  dsimp only
  constructor
  · exact (c.raise ((lc.div b t.unit_b).1.trans t.c_lower)).lower
      (t.c_upper.trans (tau_mem.div a t.unit_a).2)
  · exact (a.raise ((la.div b t.unit_b).1.trans t.a_lower)).lower
      (t.a_upper.trans (tau_mem.div c t.unit_c).2)
  · apply Seg.Has.lower _ (t.b_upper.trans (const64.sub (m.mul m)).root.2)
    apply Seg.Has.raise b
    rw [rv_max]
    exact max_le ((lc.div c t.unit_c).1.trans t.b_aux₁) ((la.div a t.unit_a).1.trans t.b_aux₂)
  · apply Seg.Has.lower (m.raise (ml.1.trans t.m_lower))
    rw [rv_min]
    exact le_min (t.m_aux₁.trans (const64.sub (b.mul b)).root.2)
      (t.m_aux₂.trans ((tau_mem.add (b.mul c)).div s t.unit_s).2)
  · rw [rv_min]
    exact le_min h.hh (t.h_bound.trans h1.2)
  · rw [rv_min]
    exact le_min h.hk (t.k_bound.trans k1.2)
  · rw [rv_min,rv_min]
    exact le_min h.hd (le_min (t.d_bound.trans d1.2) (t.d_aux.trans d2.2))

lemma Contains.trim (h : p.Contains t) : p.trim.Contains t := h.clip.clip.clip.clip

lemma Contains.split (h : p.Contains t) (i : ℕ) (n : ℤ) :
    (p.left i n).Contains t ∨ (p.right i n).Contains t := by
  match i with
  | 0 =>
    rcases le_total t.c (rv n) with h'|h'
    · exact Or.inl { h with hc := h.hc.lower h' }
    · exact Or.inr { h with hc := h.hc.raise h' }
  | 1 =>
    rcases le_total t.a (rv n) with h'|h'
    · exact Or.inl { h with ha := h.ha.lower h' }
    · exact Or.inr { h with ha := h.ha.raise h' }
  | 2 =>
    rcases le_total t.b (rv n) with h'|h'
    · exact Or.inl { h with hb := h.hb.lower h' }
    · exact Or.inr { h with hb := h.hb.raise h' }
  | _+3 =>
    rcases le_total t.m (rv n) with h'|h'
    · exact Or.inl { h with hm := h.hm.lower h' }
    · exact Or.inr { h with hm := h.hm.raise h' }

end Box

lemma Cover.witness {p : Box} {t : Pose} (h : Cover p) (ht : p.Contains t) :
    ∃ (q : Box) (v : Rates), q.Contains t ∧ check q v = true := by
  induction h with
  | empty p he => rw [ht.trim.valid] at he; contradiction
  | leaf p v hv => exact ⟨p.trim,v,ht.trim,hv⟩
  | cut p i n h _ _ ihl ihr =>
    have a := ht.trim.split i n
    rw [h.1,h.2] at a
    exact a.elim ihl ihr

end Sphere.Proofs.M732Work
