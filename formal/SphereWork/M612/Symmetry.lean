import SphereWork.M612.Actions
import Mathlib.Tactic.FinCases

namespace Sphere.Work.M612

open Sphere Sphere.Tasks Filter Real
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

private lemma twice_energy (f : ℝ → ℝ) (X : Points 7) :
    2 * Energy (dot f) X =
      ∑ i : Fin 7, ∑ j : Fin 7, if i = j then 0 else f ⟪X i,X j⟫ := by
  classical
  unfold Energy dot
  simp only [Finset.sum_filter]
  have hswap : (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f ⟪X i,X j⟫ else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, if j < i then f ⟪X i,X j⟫ else 0 := by
    rw [Finset.sum_comm]
    simp_rw [real_inner_comm]
  rw [two_mul]
  conv_lhs => congr; skip; rw [hswap]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_lt_of_ge hij.le]
  · simp
  · simp [hji, hji.ne.symm, not_lt_of_ge hji.le]

theorem diagonalAction_energy (Q : O) (σ : Equiv.Perm (Fin 7)) (f : ℝ → ℝ) (X : Points 7) :
    Energy (dot f) (diagonalAction Q σ X) = Energy (dot f) X := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [twice_energy,twice_energy]
  simp only [diagonalAction_apply, LinearIsometryEquiv.inner_map_map]
  have h : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0:ℝ) else f ⟪X (σ i),X (σ j)⟫) =
      ∑ i : Fin 7, ∑ j : Fin 7, if σ i = σ j then (0:ℝ) else f ⟪X (σ i),X (σ j)⟫ := by
    simp
  rw [h, Equiv.sum_comp σ (fun i => ∑ j : Fin 7, if i = σ j then (0:ℝ) else f ⟪X i,X (σ j)⟫)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => if i = j then 0 else f ⟪X i,X j⟫)

theorem actionChart {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z))
    (z : ℝ × ℝ) (w : Points 7) :
    diagonalAction Q σ (pentChart z w) = pentChart (T z) (diagonalAction Q σ w) := by
  funext i
  have fpi := congrFun fp i
  have cmi := congrFun (cm z) i
  simp only [diagonalAction_apply] at fpi cmi ⊢
  let u : E := criticalMode z (σ i) + w (σ i)
  have hu : Q u = criticalMode (T z) i + Q (w (σ i)) := by simp [u, cmi]
  change Q ((1 + ‖u‖ ^ 2)⁻¹ • ((1 - ‖u‖ ^ 2) • bipyramid (σ i) + (2:ℝ) • u)) =
    (1 + ‖criticalMode (T z) i + Q (w (σ i))‖ ^ 2)⁻¹ •
      ((1 - ‖criticalMode (T z) i + Q (w (σ i))‖ ^ 2) • bipyramid i +
        (2:ℝ) • (criticalMode (T z) i + Q (w (σ i))))
  rw [← hu, Q.norm_map]
  simp [fpi]

def phaseTurn (a : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (cos a * z.1 - sin a * z.2, sin a * z.1 + cos a * z.2)
  invFun z := (cos a * z.1 + sin a * z.2, -sin a * z.1 + cos a * z.2)
  left_inv z := by
    apply Prod.ext
    · dsimp
      linear_combination z.1 * cos_sq_add_sin_sq a
    · dsimp
      linear_combination z.2 * cos_sq_add_sin_sq a
  right_inv z := by
    apply Prod.ext
    · dsimp
      linear_combination z.1 * cos_sq_add_sin_sq a
    · dsimp
      linear_combination z.2 * cos_sq_add_sin_sq a

def phaseNeg : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (-z.1,-z.2)
  invFun z := (-z.1,-z.2)
  left_inv z := by simp
  right_inv z := by simp

def step : ℝ := 2 * π / 5

def spinIndex : Equiv.Perm (Fin 7) where
  toFun i := if i.val < 2 then i else pentRingIndex (i.val - 2 + 4)
  invFun i := if i.val < 2 then i else pentRingIndex (i.val - 2 + 1)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def reflectIndex : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 1

def spinIso : O := turnIsometry step 1 1 (Or.inl rfl) (Or.inl rfl)
def reflectIso : O := turnIsometry 0 1 (-1) (Or.inl rfl) (Or.inr rfl)

@[simp] theorem spinIso_apply (x : E) : spinIso x = turn step 1 1 x := rfl
@[simp] theorem reflectIso_apply (x : E) : reflectIso x = turn 0 1 (-1) x := rfl

private lemma spinAngle (i : Fin 7) (h : ¬i.val < 2) :
    ∃ m : ℤ, (((spinIndex i).val - 2 : ℕ) : ℝ) * step =
      ((i.val - 2 : ℕ) : ℝ) * step - step + (m : ℝ) * (2 * π) := by
  refine ⟨if i.val=2 then 1 else 0,?_⟩
  fin_cases i <;> (norm_num at h) <;>
    norm_num [spinIndex,pentRingIndex,step] <;> ring

private lemma spinTail (i : Fin 7) (h : ¬i.val < 2) :
    ¬(spinIndex i).val < 2 := by
  change ¬(if i.val < 2 then i else pentRingIndex (i.val-2+4)).val < 2
  rw [if_neg h]
  change ¬2 + (i.val-2+4)%5 < 2
  omega

theorem spinFix : diagonalAction spinIso spinIndex bipyramid = bipyramid := by
  funext i
  rw [diagonalAction_apply]
  by_cases h : i.val < 2
  · rw [spinIso_apply]
    fin_cases i <;> (norm_num at h) <;>
      norm_num [spinIndex,bipyramid,turn,xyz]
  · have h' := spinTail i h
    have ne0 : i.val ≠ 0 := by omega
    have ne1 : i.val ≠ 1 := by omega
    have ne0' : (spinIndex i).val ≠ 0 := by omega
    have ne1' : (spinIndex i).val ≠ 1 := by omega
    obtain ⟨n,angle⟩ := spinAngle i h
    have e : (((spinIndex i).val - 2 : ℕ) : ℝ) * step + step =
        ((i.val - 2 : ℕ) : ℝ) * step + (n : ℝ) * (2 * π) := by linarith
    simp only [spinIso_apply,bipyramid,ne0,ne1,ne0',ne1',if_false]
    change turn step 1 1 (polar 0 ((((spinIndex i).val-2 : ℕ) : ℝ)*step)) =
      polar 0 (((i.val-2 : ℕ) : ℝ)*step)
    rw [show turn step 1 1 (polar 0 ((((spinIndex i).val-2 : ℕ) : ℝ)*step)) =
        polar 0 ((((spinIndex i).val-2 : ℕ) : ℝ)*step+step) by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [turn,polar,xyz,cos_add,sin_add] <;> ring]
    simp [e,polar,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem spinCritical (z : ℝ × ℝ) :
    diagonalAction spinIso spinIndex (criticalMode z) = criticalMode (phaseTurn (2*step) z) := by
  funext i
  rw [diagonalAction_apply]
  by_cases h : i.val < 2
  · have hi : spinIndex i = i := by
      change (if i.val < 2 then i else pentRingIndex (i.val-2+4)) = i
      exact if_pos h
    rw [hi]
    simpa only [criticalMode,if_pos h] using spinIso.map_zero
  · have h' := spinTail i h
    obtain ⟨n,angle⟩ := spinAngle i h
    have e : 2*((((spinIndex i).val-2 : ℕ) : ℝ)*step) =
        2*(((i.val-2 : ℕ) : ℝ)*step) - 2*step + ((2*n : ℤ) : ℝ)*(2*π) := by
      push_cast
      linear_combination 2*angle
    simp only [spinIso_apply,criticalMode,h,h',if_false]
    change turn step 1 1 (xyz 0 0
      (z.1*cos (2*((((spinIndex i).val-2 : ℕ) : ℝ)*step))+
       z.2*sin (2*((((spinIndex i).val-2 : ℕ) : ℝ)*step)))) = _
    rw [e,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turn,phaseTurn,xyz,cos_sub,sin_sub,step] <;> ring

theorem reflectFix : diagonalAction reflectIso reflectIndex bipyramid = bipyramid := by
  funext i
  rw [diagonalAction_apply,reflectIso_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflectIndex,bipyramid,turn,xyz,polar,Equiv.swap_apply_of_ne_of_ne]

theorem reflectCritical (z : ℝ × ℝ) :
    diagonalAction reflectIso reflectIndex (criticalMode z) = criticalMode (phaseNeg z) := by
  funext i
  rw [diagonalAction_apply,reflectIso_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflectIndex,criticalMode,turn,xyz,phaseNeg,Equiv.swap_apply_of_ne_of_ne] <;> ring

theorem localGeometricEqv {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (h : reducedPent f W P) {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (T0 : T 0 = 0) (Tc : ContinuousAt T 0)
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ᶠ z in 𝓝 0, W (T z) = diagonalAction Q σ (W z) := by
  apply localEquivariance h T T0 Tc _ (diagonalAction_norm Q σ) (actionStable T fp cm)
  intro z w
  rw [← actionChart T fp cm, diagonalAction_energy]

end

end Sphere.Work.M612
