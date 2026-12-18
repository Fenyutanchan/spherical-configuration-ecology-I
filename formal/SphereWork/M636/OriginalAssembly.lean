import SphereWork.M636.CertificatePolynomial
import SphereWork.M636.GramFeasible
import SphereWork.M636.Pruning
import SphereWork.M636.BipyramidBound
import SphereWork.M636.RepeatedBound

namespace Sphere.Work.M636
open scoped BigOperators RealInnerProductSpace
open Sphere.Tasks

attribute [local irreducible] certPoly

noncomputable def originalAlpha : ℝ := 313416723/10000000000
noncomputable def originalBeta : ℝ := 59749831/6000000000
noncomputable def originalB : ℝ := 710606437/10000000000

def compactDots (u v w : ℝ) : Prop :=
  u ∈ Set.Icc (-9/10) (41/50) ∧ v ∈ Set.Icc (-9/10) (41/50) ∧
    w ∈ Set.Icc (-9/10) (41/50) ∧ 0 ≤ gramDet3 u v w

def distinctBoundAt (u v w : ℝ) : Prop :=
  compactDots u v w →
    certPoly u v w ≤ originalAlpha * (coulombDot u + coulombDot v + coulombDot w)

def distinctPolynomialBound : Prop :=
  ∀ u v w : ℝ, u ≤ v → v ≤ w → distinctBoundAt u v w

def repeatedPolynomialBound : Prop :=
  ∀ t : ℝ, (-9/10:ℝ) ≤ t → t < 1 →
    certPoly 1 t t ≤ originalB + originalBeta*coulombDot t

theorem gramDet3_rot (u v w : ℝ) : gramDet3 v w u = gramDet3 u v w := by
  unfold gramDet3
  ring
theorem gramDet3_swap (u v w : ℝ) : gramDet3 v u w = gramDet3 u v w := by
  unfold gramDet3
  ring

set_option maxHeartbeats 2500000 in
theorem distinct_rot (a b c : ℝ) : distinctBoundAt a b c ↔ distinctBoundAt b c a := by
  unfold distinctBoundAt compactDots
  rw [certPoly_rot a b c, gramDet3_rot a b c]
  rw [show coulombDot b+coulombDot c+coulombDot a =
    coulombDot a+coulombDot b+coulombDot c by ring]
  constructor
  · rintro h ⟨hb,hc,ha,hG⟩
    exact h ⟨ha,hb,hc,hG⟩
  · rintro h ⟨ha,hb,hc,hG⟩
    exact h ⟨hb,hc,ha,hG⟩

set_option maxHeartbeats 2500000 in
theorem distinct_swap (a b c : ℝ) : distinctBoundAt a b c ↔ distinctBoundAt b a c := by
  unfold distinctBoundAt compactDots
  rw [certPoly_swap a b c, gramDet3_swap a b c]
  rw [show coulombDot b+coulombDot a+coulombDot c =
    coulombDot a+coulombDot b+coulombDot c by ring]
  constructor
  · rintro h ⟨hb,ha,hc,hG⟩
    exact h ⟨ha,hb,hc,hG⟩
  · rintro h ⟨ha,hb,hc,hG⟩
    exact h ⟨hb,ha,hc,hG⟩

set_option maxHeartbeats 2500000 in
theorem distinctPerm (h : distinctPolynomialBound) (a b c : ℝ) :
    distinctBoundAt a b c := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact h a b c hab hbc
    · by_cases hac : a ≤ c
      · exact (distinct_rot a b c).2 ((distinct_swap b c a).2
          ((distinct_rot a c b).1 (h a c b hac (le_of_not_ge hbc))))
      · exact (distinct_rot c a b).1 (h c a b (le_of_not_ge hac) hab)
  · by_cases hac : a ≤ c
    · exact (distinct_swap a b c).2 (h b a c (le_of_not_ge hab) hac)
    · by_cases hbc : b ≤ c
      · exact (distinct_rot a b c).2 (h b c a hbc (le_of_not_ge hac))
      · exact (distinct_swap a b c).2 ((distinct_rot c b a).1
          (h c b a (le_of_not_ge hbc) (le_of_not_ge hab)))

theorem energy_eq_edgeCoulomb (X : Sphere.Points 7) (hX : Sphere.Configuration X) :
    Sphere.Energy (Sphere.dot (rieszFamily 1)) X =
      edgeSum (fun i j => coulombDot ⟪X i,X j⟫) := by
  unfold Sphere.Energy edgeSum Sphere.dot
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij := (Finset.mem_filter.mp hj).2
  exact riesz_one_eq_coulombDot _ (unit_inner_range _ _ (hX.2 i) (hX.2 j) (hX.1.ne hij.ne)).2

set_option maxHeartbeats 6000000 in
theorem verified_objective_lower :
    (14455/1000:ℝ) <
      343*certA-7*certPoly 1 1 1-126*originalB := by
  rw [repDelta_identity]
  norm_num [certA, certB, repDelta, repDeltaCoefficients, originalB,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 4500000 in
/-- Stitch the independent original coefficient certificate to the exact
repository statement. Only its two pointwise polynomial obligations are
parameters; no global theorem, imported certificate, or geometric
assumption has been added. -/
theorem m636_of_polynomial_bounds (hD : distinctPolynomialBound) (hR : repeatedPolynomialBound) :
    M636 := by
  intro X hX hlower
  let t := fun (i j : Fin 7) => ⟪X i,X j⟫
  let E := fun (i j : Fin 7) => coulombDot (t i j)
  have hsym (i j) : t i j = t j i := real_inner_comm _ _
  have hself (i) : t i i = 1 := by
    dsimp [t]
    rw [real_inner_self_eq_norm_sq,hX.2 i]
    norm_num
  have hLt (i j) (hij : i ≠ j) : t i j < 1 :=
    (unit_inner_range _ _ (hX.2 i) (hX.2 j) (hX.1.ne hij)).2
  have hL (i j) (hij : i ≠ j) : (-9/10:ℝ) ≤ t i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlower _ ⟨i,j,h,rfl⟩
    rw [hsym]
    exact hlower _ ⟨j,i,h,rfl⟩
  have heval (i j) : edgeVal E i j = E i j := by
    unfold edgeVal
    split
    · rfl
    · exact congrArg coulombDot (hsym j i)
  rw [energy_eq_edgeCoulomb X hX]
  apply bipyramid_energy_upper.trans_le
  change (14453/1000:ℝ) ≤ edgeSum E
  by_cases hbig : ∃ i j, i < j ∧ (41/50:ℝ) ≤ t i j
  · obtain ⟨i,j,hij,ht⟩ := hbig
    have hp := longEdge_prune t
      (fun i j hij => unit_inner_range _ _ (hX.2 i) (hX.2 j) (hX.1.ne hij.ne))
      (edgeDotSum_lower X hX.2) i j hij ht
    exact (by norm_num : (14453/1000:ℝ) ≤ 1449/100).trans (le_of_lt hp)
  have hU (i j) (hij : i ≠ j) : t i j ≤ (41/50:ℝ) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact le_of_lt (lt_of_not_ge (fun e => hbig ⟨i,j,h,e⟩))
    rw [hsym]
    exact le_of_lt (lt_of_not_ge (fun e => hbig ⟨j,i,h,e⟩))
  let F := fun (i j k : Fin 7) => certPoly (t i j) (t i k) (t j k)
  have hp : ∀ i j k, F i j k ≤
      tripleBound originalAlpha originalBeta (certPoly 1 1 1) originalB E i j k := by
    intro i j k
    by_cases h₁ : i = j
    · subst j
      by_cases h₂ : i = k
      · subst k
        simp [F,tripleBound,hself]
      simpa [F,tripleBound,h₂,hself,heval,E,add_comm,mul_comm] using
        hR (t i k) (hL i k h₂) (hLt i k h₂)
    by_cases h₂ : j = k
    · subst k
      simpa [F,tripleBound,h₁,hself,heval,E,← certPoly_rot 1 (t i j) (t i j),add_comm,mul_comm] using
        hR (t i j) (hL i j h₁) (hLt i j h₁)
    by_cases h₃ : k = i
    · subst k
      have ha := hR (t i j) (hL i j h₁) (hLt i j h₁)
      have hre : certPoly (t i j) 1 (t j i) = certPoly 1 (t i j) (t i j) := by
        rw [hsym j i, ← certPoly_rot (t i j) 1 (t i j)]
      simpa [F,tripleBound,h₁,Ne.symm h₁,hself,heval,E,hre,add_comm,mul_comm] using ha
    have H := distinctPerm hD (t i j) (t i k) (t j k)
    have hd := gramDet3_unit_nonneg (X i) (X j) (X k) (hX.2 i) (hX.2 j) (hX.2 k)
    have H' := H ⟨⟨hL i j h₁,hU i j h₁⟩,⟨hL i k (Ne.symm h₃),hU i k (Ne.symm h₃)⟩,
      ⟨hL j k h₂,hU j k h₂⟩,hd⟩
    simpa [F,tripleBound,h₁,h₂,h₃,heval,E,hsym k i,add_comm,add_left_comm,add_assoc] using H'
  have hcert := energy_lower_of_triples originalAlpha originalBeta (certPoly 1 1 1)
    originalB certA E F (by norm_num [originalAlpha,originalBeta]) (certPoly_sum_lower X hX.2) hp
  exact (by norm_num : (14453/1000:ℝ) ≤ 14455/1000).trans (verified_objective_lower.le.trans hcert)

end Sphere.Work.M636