import SphereWork.M529.M3.Hessian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere.Tasks

/-- A global minimum is stationary. -/
lemma stationary_of_minimum {n : ℕ} {f : ℝ → ℝ} {X : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    (hmin : Minimum (dot f) X) : Stationary f X := by
  intro v hv
  have hder := Curves.hasDerivAt_energy (f := f) hf hX (v := v)
  have hloc : IsLocalMin (fun s : ℝ => Energy (dot f) (sphericalPath X v s)) 0 := by
    rw [IsLocalMin]
    have h0 : sphericalPath X v 0 = X := by
      funext i
      exact Curves.p_zero X v i
    filter_upwards [Curves.eventually_configuration X v hX hv] with s hs
    rw [h0]
    exact hmin.2 (sphericalPath X v s) hs
  exact (IsLocalMin.hasDerivAt_eq_zero hloc hder).symm ▸ rfl

/-- Hilbert-space realization of the space of velocity fields. -/
abbrev Hilb (n : ℕ) := PiLp 2 (fun _ : Fin n => E)

theorem skew_diag {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (x : E) : ⟪x, A x⟫ = 0 := by
  have h := hA x x
  have eq : ⟪A x, x⟫ = ⟪x, A x⟫ := real_inner_comm _ _
  linarith only [h, eq]

lemma rot_tangent {n : ℕ} {X r : Points n} (hr : Rotational X r) : Tangent X r := by
  obtain ⟨A, hA, hR⟩ := hr
  intro i
  rw [hR]
  exact skew_diag hA _

/-- Orthogonality of a velocity field to all rotational velocities. -/
def rotOrth {n : ℕ} (X : Points n) (u : Points n) : Prop :=
  ∀ r : Points n, Rotational X r → (∑ i, ⟪u i, r i⟫) = 0

lemma rot_add {n : ℕ} {X r : Points n} {f : ℝ → ℝ} (v : Points n)
    (hX : UnitPoints X) (hS : Stationary f X) (hr : Rotational X r) :
    secondVar f X (v + r) = secondVar f X v := by
  obtain ⟨A, hA, hR⟩ := hr
  let z (i : Fin n) : E := (2 : ℝ) • v i + r i
  let u (i : Fin n) : E := -A (z i) - ⟪r i, z i⟫ • X i
  have hu : Tangent X u := by
    intro i
    dsimp only [u]
    simp only [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hX i, one_pow, mul_one]
    rw [hR i]
    linarith only [hA (X i) (z i)]
  have hs := hS u hu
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
  simpa [hs] using he

def rotSpace {n : ℕ} (X : Points n) : Submodule ℝ (Hilb n) where
  carrier := {u | Rotational X u.ofLp}
  zero_mem' := ⟨0, by simp, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨A, hA, h₁⟩ ⟨B, hB, h₂⟩
    refine ⟨A + B, ?_, ?_⟩
    · intro x y
      simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
      linarith only [hA x y, hB x y]
    · intro i
      change a.ofLp i + b.ofLp i = A (X i) + B (X i)
      rw [h₁, h₂]
  smul_mem' := by
    rintro c a ⟨A, hA, h₁⟩
    refine ⟨c • A, ?_, ?_⟩
    · intro x y
      simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        ← mul_add, hA, mul_zero]
    · intro i
      change c • a.ofLp i = c • A (X i)
      rw [h₁]

lemma mem_rotSpace_iff {n : ℕ} {X : Points n} {u : Hilb n} :
    u ∈ rotSpace X ↔ Rotational X u.ofLp := Iff.rfl

/-- Every tangent velocity decomposes as a normal-slice part plus a rotation. -/
lemma normalSlice_decomp {n : ℕ} {X v : Points n} (hv : Tangent X v) :
    ∃ u r : Points n, v = u + r ∧ normalSlice X u ∧ Rotational X r := by
  let K := rotSpace X
  let V : Hilb n := WithLp.toLp 2 v
  let R : Hilb n := K.starProjection V
  let U := V - R
  have hR : R ∈ K := K.orthogonalProjectionOnto V |>.property
  have hU : U ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K := K) V
  have hr : Rotational X R.ofLp := hR
  refine ⟨U.ofLp, R.ofLp, ?_, ⟨?_,?_⟩, hr⟩
  · change v = ((V - R) + R).ofLp
    simp [V]
  · intro i
    change ⟪X i, v i - R.ofLp i⟫ = 0
    simp [inner_sub_right, hv i, rot_tangent hr i]
  · intro w hw
    have hh := Submodule.inner_left_of_mem_orthogonal
      (show WithLp.toLp 2 w ∈ K from hw) hU
    simpa [PiLp.inner_apply] using hh

/-- Nondegeneracy from positivity of the Hessian in a normal-slice chart. -/
lemma nondegenerate_of_hessAt_normChart {n d : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {X : Points n} (hX : Configuration X)
    (hS : Stationary f X)
    (L : Vec d →ₗ[ℝ] Points n) (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice X v})
    (hpos : ∀ y : Vec d, y ≠ 0 →
      0 < hessAt (fun y => Energy (dot f) (normChart X L y)) 0 y) :
    Nondegenerate f X := by
  intro v hv hrot
  obtain ⟨u, r, he, hu, hr⟩ := normalSlice_decomp (X := X) hv
  have hu0 : u ≠ 0 := by
    intro h0
    apply hrot
    have : v = r := by rw [he, h0, zero_add]
    exact this.symm ▸ hr
  have huL : u ∈ Set.range L := by
    rw [hLrange]
    exact hu
  obtain ⟨y, hy⟩ := huL
  have hy0 : y ≠ 0 := by
    intro h0
    apply hu0
    rw [← hy, h0]
    simp
  have hLtan : ∀ z : Vec d, Tangent X (L z) := by
    intro z
    have hz : L z ∈ {v | normalSlice X v} := by
      rw [← hLrange]
      exact ⟨z, rfl⟩
    exact hz.1
  have hvar : secondVar f X (L y) = secondVar f X u := by
    rw [hy]
  have hhess := hessAt_energy_normChart hf hX L hLtan y
  have hposy := hpos y hy0
  rw [hhess, hvar] at hposy
  have hrot' : secondVar f X v = secondVar f X u := by
    have h := rot_add (f := f) (X := X) (r := r) u hX.2 hS hr
    have hv' : v = u + r := he
    rw [hv']
    exact h
  rw [hrot']
  exact hposy

end Sphere.Proofs.M529Work.M3
