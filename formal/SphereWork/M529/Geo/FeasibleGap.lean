import SphereWork.M529.Geo.SectorExact
import SphereWork.M529.Geo.Center
import SphereWork.M529.Geo.Cap
import SphereWork.M529.Geo.AnalyticEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs.M529Work.Geo

open Sphere Sphere.Tasks Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

private lemma depthRatio_bounds {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    -1 ≤ (t-m^2)/(t+m^2) ∧ (t-m^2)/(t+m^2) ≤ 1 := by
  have hm2 : 0 < m^2 := sq_pos_of_pos hm
  have hden : 0 < t+m^2 := add_pos_of_nonneg_of_pos ht hm2
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith only [ht]
  · apply (div_le_iff₀ hden).mpr
    linarith only [hm2]

lemma gapDepth_sq_le_one {m θ : ℝ} (hm : 0 < m) (hm' : m < 1/4) :
    gapDepth m θ ^ 2 ≤ 1 := by
  let t := (1-m^2)*Real.cos (θ/2)^2
  have ht : 0 ≤ t := mul_nonneg (by nlinarith only [hm,hm']) (sq_nonneg _)
  obtain ⟨hleft,hright⟩ := depthRatio_bounds hm ht
  change ((t-m^2)/(t+m^2))^2 ≤ 1
  have hp := mul_nonneg (by linarith only [hright] : 0 ≤ 1-(t-m^2)/(t+m^2))
    (by linarith only [hleft] : 0 ≤ 1+(t-m^2)/(t+m^2))
  nlinarith only [hp]

private lemma polar_unit_local {a θ : ℝ} (h : a^2 ≤ 1) : ‖polar a θ‖ = 1 := by
  have hs : ‖polar a θ‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, gapPolarDot, sub_self, Real.cos_zero, mul_one,
      ← sq, Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  nlinarith only [hs, norm_nonneg (polar a θ)]

private lemma gap_fin_seven (i : Fin 7) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
  fin_cases i <;> simp

lemma gapPoints_unit {m : ℝ} {z : Vec 3} (hm : 0 < m) (hm' : m < 1/4)
    (i : Fin 7) : ‖gapPoints m z i‖ = 1 := by
  have hM : m^2 ≤ 1 := by nlinarith only [hm,hm']
  have hL (j : Fin 3) : (-ringDepth m z j)^2 ≤ 1 := by
    rw [neg_sq]
    exact gapDepth_sq_le_one hm hm'
  have hn : polar 1 0 = xyz 0 0 1 := by simp [polar,xyz]
  rcases gap_fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gapP0, ← hn]
    exact polar_unit_local (by norm_num)
  · rw [gapU0]
    exact polar_unit_local hM
  · rw [gapL0]
    exact polar_unit_local (hL 0)
  · rw [gapU1]
    exact polar_unit_local hM
  · rw [gapL1]
    exact polar_unit_local (hL 1)
  · rw [gapU2]
    exact polar_unit_local hM
  · rw [gapL2]
    exact polar_unit_local (hL 2)

private lemma ratio_contact {m u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) :
    let b := (u^2-m^2)/(u^2+m^2)
    Real.sqrt (1-b^2)*u - m*b = m := by
  dsimp
  let b : ℝ := (u^2-m^2)/(u^2+m^2)
  change Real.sqrt (1-b^2)*u - m*b = m
  obtain ⟨hleft,hright⟩ := depthRatio_bounds hm (sq_nonneg u)
  change -1 ≤ b at hleft
  change b ≤ 1 at hright
  have hl : 0 ≤ 1-b := sub_nonneg.mpr hright
  have hr : 0 ≤ 1+b := by linarith only [hleft]
  have hp : 0 ≤ 1-b^2 := by nlinarith only [mul_nonneg hl hr]
  have hD : u^2+m^2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hm))
  have hlin : u^2*(1-b) = m^2*(1+b) := by
    dsimp only [b]
    field_simp [hD] <;> ring
  have hsq : (Real.sqrt (1-b^2)*u)^2 = (m*(1+b))^2 := by
    calc
      _ = u^2*(1-b)*(1+b) := by
        rw [mul_pow, Real.sq_sqrt hp]
        ring
      _ = _ := by rw [hlin, mul_pow] <;> ring
  have ha : 0 ≤ Real.sqrt (1-b^2)*u := mul_nonneg (Real.sqrt_nonneg _) hu
  have hb : 0 ≤ m*(1+b) := mul_nonneg hm.le hr
  have hx : Real.sqrt (1-b^2)*u = m*(1+b) := by
    rcases lt_trichotomy (Real.sqrt (1-b^2)*u) (m*(1+b)) with h | h | h
    · exact False.elim ((pow_lt_pow_left₀ h ha (show (2 : ℕ) ≠ 0 by decide)).ne hsq)
    · exact h
    · exact False.elim ((pow_lt_pow_left₀ h hb (show (2 : ℕ) ≠ 0 by decide)).ne hsq.symm)
  rw [hx]
  ring

lemma sectorNear_contact {m x : ℝ} (hm : 0 < m) (hm' : m < 1/4)
    (hc : 0 ≤ Real.cos (sectorAngle x/2)) : sectorNear m x = m := by
  let v := upperRadius m * Real.cos (sectorAngle x/2)
  have hR : (upperRadius m)^2 = 1-m^2 := Real.sq_sqrt (by nlinarith only [hm,hm'])
  have hv : v^2 = (1-m^2)*Real.cos (sectorAngle x/2)^2 := by
    dsimp only [v]
    rw [mul_pow, hR]
  have hB : sectorDepth m x = (v^2-m^2)/(v^2+m^2) := by
    simp only [sectorDepth,gapDepth,hv]
  have h : Real.sqrt (1-(sectorDepth m x)^2)*v-m*sectorDepth m x = m := by
    rw [hB]
    exact ratio_contact hm (mul_nonneg (Real.sqrt_nonneg _) hc)
  calc
    sectorNear m x = Real.sqrt (1-(sectorDepth m x)^2)*v-m*sectorDepth m x := by
      dsimp [sectorNear,sectorRadius,v]
      ring
    _ = m := h

lemma gapCap_of_sector {m : ℝ} {z : Vec 3} (hz : (∑ i, z i) = 0)
    (hN : ∀ i : Fin 3, -sectorDepth m (z i) ≤ m)
    (hU : ∀ i : Fin 3, sectorUp m (z i) ≤ m)
    (hNear : ∀ i : Fin 3, sectorNear m (z i) ≤ m)
    (hF : ∀ i j k : Fin 3, sectorFar m (z i) (z j) (z k) ≤ m)
    (hLow : ∀ i : Fin 3, lowerChord m z i ≤ m) :
    MaxLe (gapPoints m z) m := by
  have T := gapPair_data m z hz
  intro i j hij
  change gapPair m z i j ≤ m
  rcases gap_fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gap_fin_seven j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd hij (by decide)
  · rw [T.e01] <;> exact le_rfl
  · rw [T.e02]; exact hN 0
  · rw [T.e03] <;> exact le_rfl
  · rw [T.e04]; exact hN 1
  · rw [T.e05] <;> exact le_rfl
  · rw [T.e06]; exact hN 2
  · rw [T.e12]; exact hNear 0
  · rw [T.e13]; exact hU 0
  · rw [T.e14]; exact hF 1 2 0
  · rw [T.e15]; exact hU 2
  · rw [T.e16]; exact hNear 2
  · rw [T.e23]; exact hNear 0
  · rw [T.e24]; exact hLow 2
  · rw [T.e25]; exact hF 0 1 2
  · rw [T.e26]; exact hLow 1
  · rw [T.e34]; exact hNear 1
  · rw [T.e35]; exact hU 1
  · rw [T.e36]; exact hF 2 0 1
  · rw [T.e45]; exact hNear 1
  · rw [T.e46]; exact hLow 0
  · rw [T.e56]; exact hNear 2

lemma eventual_gap_feasible :
    ∀ᶠ p : ℝ×Vec 3 in 𝓝 (codeM,(0 : Vec 3)),
      (∑ i, p.2 i) = 0 → (∀ i : Fin 3, lowerChord p.1 p.2 i ≤ p.1) →
      Configuration (gapPoints p.1 p.2) ∧ MaxLe (gapPoints p.1 p.2) p.1 := by
  filter_upwards [nonactive_gap_nearby] with p hp hsum hlo
  obtain ⟨hm,hq,hn,hu,hf,hc⟩ := hp
  have hh (i : Fin 3) : sectorNear p.1 (p.2 i) ≤ p.1 :=
    (sectorNear_contact hm hq (hc i).le).le
  have hcap := gapCap_of_sector hsum (fun i => (hn i).le) (fun i => (hu i).le)
    hh (fun i j k => (hf i j k).le) hlo
  exact ⟨configOfCap (gapPoints_unit hm hq) hcap (hq.trans (by norm_num)),hcap⟩

end

end Sphere.Proofs.M529Work.Geo
