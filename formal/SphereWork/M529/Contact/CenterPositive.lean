import SphereWork.M529.Contact.GapCurve
import SphereWork.M529.M3.CenterWeights2
import SphereWork.M529.M3.CenterContact2

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- Quadratic form of the Lagrange multipliers. -/
def pairVar (X : Points 7) (w : Fin 7 → Fin 7 → ℝ) (v : Points 7) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    w i j * (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))

/-- The rotational correction vector appearing when a rotation is added to a velocity. -/
def rotCorr (X v r : Points 7) (A : E →ₗ[ℝ] E) : Points 7 :=
  fun i => -A ((2 : ℝ) • v i + r i) - ⟪r i, (2 : ℝ) • v i + r i⟫ • X i

lemma secondVar_rot_add' {f : ℝ → ℝ} {X v r : Points 7} {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (hR : ∀ i, r i = A (X i))
    (hX : ∀ i, ‖X i‖ = 1) :
    secondVar f X (v + r) = secondVar f X v + firstVar f X (rotCorr X v r A) := by
  let z (i : Fin 7) : E := (2 : ℝ) • v i + r i
  let u (i : Fin 7) : E := -A (z i) - ⟪r i, z i⟫ • X i
  have hu : Tangent X u := by
    intro i
    dsimp only [u]
    simp only [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hX i, one_pow, mul_one]
    rw [hR i]
    linarith only [hA (X i) (z i)]
  have he : secondVar f X (v + r) = secondVar f X v + firstVar f X u := by
    simp only [secondVar, firstVar, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hD : edgeD X (v + r) i j = edgeD X v i j := by
      simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right, hR]
      linarith only [hA (X i) (X j)]
    rw [hD]
    simp only [Pi.add_apply, norm_add_sq_real]
    simp only [edgeD, u, z, inner_sub_left, inner_sub_right, inner_neg_left,
      inner_neg_right, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, real_inner_self_eq_norm_sq]
    have H₁ : -⟪A ((2 : ℝ) • v i + r i), X j⟫ = 2 * ⟪v i, r j⟫ + ⟪r i, r j⟫ := by
      have h := hA ((2 : ℝ) • v i + r i) (X j)
      simp only [← hR j, inner_add_left, real_inner_smul_left] at h
      linarith only [h]
    have H₂ : -⟪X i, A ((2 : ℝ) • v j + r j)⟫ = 2 * ⟪r i, v j⟫ + ⟪r i, r j⟫ := by
      rw [hR i]
      have h := hA (X i) ((2 : ℝ) • v j + r j)
      simp only [inner_add_right, real_inner_smul_right] at h
      linarith only [h]
    rw [H₁, H₂, real_inner_comm (r i) (v i), real_inner_comm (r j) (v j)]
    ring
  unfold rotCorr
  simpa only [u, z] using he

lemma pairB_rot_add (X v r : Points 7) (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (hR : ∀ i, r i = A (X i))
    (hX : ∀ i, ‖X i‖ = 1) (i j : Fin 7) :
    2 * ⟪(v + r) i, (v + r) j⟫ - ⟪X i, X j⟫ * (‖(v + r) i‖ ^ 2 + ‖(v + r) j‖ ^ 2) =
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) +
        edgeD X (rotCorr X v r A) i j := by
  have hxz (k : Fin 7) : ⟪X k, X k⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hX k]; norm_num
  have hAr : ∀ k l : Fin 7, ⟪A (r k), X l⟫ = -⟪r k, r l⟫ := by
    intro k l
    have h := hA (r k) (X l)
    rw [← hR l] at h
    linarith
  have hAv : ∀ k l : Fin 7, ⟪A (v k), X l⟫ = -⟪v k, r l⟫ := by
    intro k l
    have h := hA (v k) (X l)
    rw [← hR l] at h
    linarith
  have hAr' : ∀ k l : Fin 7, ⟪X k, A (r l)⟫ = -⟪r k, r l⟫ := by
    intro k l
    have h := hA (X k) (r l)
    rw [← hR k] at h
    linarith
  have hAv' : ∀ k l : Fin 7, ⟪X k, A (v l)⟫ = -⟪r k, v l⟫ := by
    intro k l
    have h := hA (X k) (v l)
    rw [← hR k] at h
    linarith
  have hma : A ((2 : ℝ) • v i + r i) = A (r i) + (2 : ℝ) • A (v i) := by
    rw [map_add, map_smul]; abel
  have hmb : A ((2 : ℝ) • v j + r j) = A (r j) + (2 : ℝ) • A (v j) := by
    rw [map_add, map_smul]; abel
  simp only [rotCorr, edgeD, Pi.add_apply, norm_add_sq_real,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
  rw [hma, hmb]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hAr i j, hAv i j, hAr' i j, hAv' i j]
  rw [real_inner_comm (r i) (v i), real_inner_comm (r j) (v j)]
  simp only [real_inner_self_eq_norm_sq]
  ring

lemma pairVar_rot_add (X v r : Points 7) (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (hR : ∀ i, r i = A (X i))
    (hX : ∀ i, ‖X i‖ = 1) (w : Fin 7 → Fin 7 → ℝ) :
    pairVar X w (v + r) =
      pairVar X w v + ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * edgeD X (rotCorr X v r A) i j := by
  unfold pairVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairB_rot_add X v r A hA hR hX i j]
  ring

lemma lag_rot_add {f : ℝ → ℝ} {X v r : Points 7} {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (hR : ∀ i, r i = A (X i))
    (hX : ∀ i, ‖X i‖ = 1) (w : Fin 7 → Fin 7 → ℝ) :
    (secondVar f X (v + r) + pairVar X w (v + r)) =
      (secondVar f X v + pairVar X w v) +
        (firstVar f X (rotCorr X v r A) +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            w i j * edgeD X (rotCorr X v r A) i j) := by
  rw [secondVar_rot_add' hA hR hX, pairVar_rot_add X v r A hA hR hX w]
  ring

end Sphere.Work.M529
