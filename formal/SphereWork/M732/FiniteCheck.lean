import SphereWork.M732.JetSound
import SphereWork.M732.AffineCheck

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Form.Under

variable {a : Form} {q : Coord} {v : Flow} {x : ℝ}

lemma twice (h : a.Under q v x) : (a.times 2).Under q v (x*2) := by
  simpa only [Int.cast_ofNat] using h.times (by decide : (0:ℤ) ≤ 2)

lemma four (h : a.Under q v x) : (a.times 4).Under q v (x*4) := by
  simpa only [Int.cast_ofNat] using h.times (by decide : (0:ℤ) ≤ 4)

end Form.Under

namespace Geo

variable {g : Geo} {q : Coord} {t : Trial}

lemma Matches.second (f : g.Matches q t.toPose) (h : t.Admissible) :
    (g.combine Jet.second).Fits q t.flow (t.moment 2) :=
  ((((((((((f.j0.second h.h0).four).add
    ((f.j1.second h.h1).twice)).add
    ((f.j2.second h.h2).twice)).add
    ((f.j3.second h.h3).four)).add
    ((f.j4.second h.h4).four)).add
    (f.j5.second h.h5)).add
    (f.j6.second h.h6)).add
    ((f.j7.second h.h7).twice)).add
    ((f.j8.second h.h8).four)).add
    ((f.j9.second h.h9).four)

lemma Matches.band (f : g.Matches q t.toPose) (h : t.Admissible) {a n b : ℕ}
    (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) :
    (g.combine (Jet.band a b)).Under q t.flow (t.moment n/Qmax^n) := by
  simp only [Trial.moment,add_div,mul_div_right_comm]
  exact ((((((((((f.j0.band h.h0 ha han hnb).four).add
    ((f.j1.band h.h1 ha han hnb).twice)).add
    ((f.j2.band h.h2 ha han hnb).twice)).add
    ((f.j3.band h.h3 ha han hnb).four)).add
    ((f.j4.band h.h4 ha han hnb).four)).add
    (f.j5.band h.h5 ha han hnb)).add
    (f.j6.band h.h6 ha han hnb)).add
    ((f.j7.band h.h7 ha han hnb).twice)).add
    ((f.j8.band h.h8 ha han hnb).four)).add
    ((f.j9.band h.h9 ha han hnb).four)

variable {p : Pose} {v : Rates}

lemma finite_pos (f : g.Matches q p) (h : (v.trial p).Admissible) (hd : p.dir.Active)
    (hc : g.finiteCheck v = true) :
    0 < (v.trial p).first ∧ ∀ n, 2 ≤ n → n < 32 → 0 < (v.trial p).moment n := by
  simp only [finiteCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₈⟩,h₁₂⟩,h₁₇⟩,h₂₂⟩ := hc
  have ft : g.Matches q (v.trial p).toPose := f
  refine ⟨ft.first.full_pos (v := v) (d := p.dir) h₁ hd,?_⟩
  intro n hl hu
  have band {a b : ℕ} (he : (g.combine (Jet.band a b)).checkAt v = true)
      (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) : 0 < (v.trial p).moment n := by
    have hm := (ft.band h ha han hnb).positive (v := v) (d := p.dir) he hd
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos Qpos n)).mp hm
  by_cases a : n = 2
  · subst n
    exact (ft.second h).positive (v := v) (d := p.dir) h₂ hd
  by_cases b : n = 3
  · exact band h₃ (by decide) (by omega) (by omega)
  by_cases c : n = 4
  · exact band h₄ (by decide) (by omega) (by omega)
  by_cases d : n = 5
  · exact band h₅ (by decide) (by omega) (by omega)
  by_cases e : n ≤ 7
  · exact band h₆ (by decide) (by omega) (by omega)
  by_cases i : n ≤ 11
  · exact band h₈ (by decide) (by omega) (by omega)
  by_cases j : n ≤ 16
  · exact band h₁₂ (by decide) (by omega) (by omega)
  by_cases k : n ≤ 21
  · exact band h₁₇ (by decide) (by omega) (by omega)
  exact band h₂₂ (by decide) (by omega) (by omega)

end Geo

end Sphere.Proofs.M732Work
