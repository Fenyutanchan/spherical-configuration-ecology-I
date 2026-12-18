import SphereWork.M529.Contact.CenterGeom
import SphereWork.M529.Branch.RowFull

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- Evaluation of the eleven vertex contact rows on the tangent space. -/
def rowMap11 (X : Points 7) :
    tanSub X →ₗ[ℝ] ({p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ) where
  toFun u p := edgeD X u.1 p.1.1 p.1.2
  map_add' u v := by
    funext p
    change edgeD X (u.1 + v.1) p.1.1 p.1.2 =
      edgeD X u.1 p.1.1 p.1.2 + edgeD X v.1 p.1.1 p.1.2
    exact edgeD_add X u.1 v.1 p.1.1 p.1.2
  map_smul' c u := by
    funext p
    change edgeD X (c • u.1) p.1.1 p.1.2 = c * edgeD X u.1 p.1.1 p.1.2
    exact edgeD_smul X u.1 c p.1.1 p.1.2

/-- Kernel of the eleven vertex contact rows. -/
def K11 (X : Points 7) : Submodule ℝ (tanSub X) := LinearMap.ker (rowMap11 X)

lemma card_S11f_subtype : Fintype.card {p : Fin 7 × Fin 7 // p ∈ S11f} = 11 := by
  rw [Fintype.card_coe]
  change S11list.toFinset.card = 11
  decide

lemma finrank_K11 {X : Points 7} (hcfg : Configuration X)
    (hsurj : Function.Surjective (rowMap11 X)) :
    Module.finrank ℝ (K11 X) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (rowMap11 X)
  have hrange : LinearMap.range (rowMap11 X) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hcod : Module.finrank ℝ ({p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ) = 11 := by
    rw [Module.finrank_pi]
    simp
    change S11list.toFinset.card = 11
    decide
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ({p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ)) = 11 := by
    rw [finrank_top]
    exact hcod
  rw [hrange] at h
  rw [htop] at h
  rw [finrank_tanSub X hcfg] at h
  change Module.finrank ℝ (LinearMap.ker (rowMap11 X)) = 3
  omega

lemma rotSub_range_le_K11 (X : Points 7) :
    (rotSub X).range ≤ K11 X := by
  intro u hu
  rw [LinearMap.mem_range] at hu
  obtain ⟨a, rfl⟩ := hu
  rw [K11, LinearMap.mem_ker]
  funext p
  change edgeD X (rot X a) p.1.1 p.1.2 = 0
  exact edgeD_rot X a p.1.1 p.1.2

lemma K11_eq_rotSub {X : Points 7} (hcfg : Configuration X) (hfull : FullRank X)
    (hsurj : Function.Surjective (rowMap11 X)) :
    K11 X = (rotSub X).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (rotSub_range_le_K11 X)
  rw [finrank_K11 hcfg hsurj, finrank_rotSub_range hfull]

lemma vertexZ_rowMap11_surj :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Surjective (rowMap11 (vertexZ δ)) := by
  filter_upwards [vertexZ_RowFull, vertexZ_active_eventually] with δ hRF hact
  intro t
  let X := vertexZ δ
  let M := codeM + δ
  let t' : Act X M → ℝ := fun q =>
    t ⟨q.1, (hact q.1.1 q.1.2 q.2.1).mp q.2.2⟩
  obtain ⟨v, hv, hvv⟩ := hRF t'
  refine ⟨⟨v, hv⟩, funext fun p => ?_⟩
  change edgeD (vertexZ δ) v p.1.1 p.1.2 = t p
  let q : Act (vertexZ δ) (codeM + δ) :=
    ⟨p.1, S11f_lt p.1 p.2, (hact p.1.1 p.1.2 (S11f_lt p.1 p.2)).mpr p.2⟩
  have h := hvv q
  have hq : t' q = t p := rfl
  rw [hq] at h
  exact h

/-- If a positive contact-weight system exists, the second-order condition is automatic at
the eleven-contact vertex branch because the active kernel is exactly rotations. -/
lemma positiveContact7_of_vertex_weights {f : ℝ → ℝ} {X : Points 7} {M : ℝ}
    (hcfg : Configuration X) (hfull : FullRank X)
    (hsurj : Function.Surjective (rowMap11 X))
    (hact : ∀ i j : Fin 7, i < j → (⟪X i, X j⟫ = M ↔ (i, j) ∈ S11f))
    (W : Fin 7 → Fin 7 → ℝ)
    (hpos : ∀ i j, i < j → ⟪X i, X j⟫ = M → 0 < W i j)
    (hzero : ∀ i j, i < j → ⟪X i, X j⟫ ≠ M → W i j = 0)
    (hfirst : ∀ v : Points 7, Tangent X v →
      firstVar f X v +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          W i j * edgeD X v i j = 0) :
    positiveContact7 X M f := by
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i j hij
    constructor
    · intro heq; exact hpos i j hij heq
    · intro hne; exact hzero i j hij hne
  · intro v hv; exact hfirst v hv
  · intro v hv hnr hactv
    have hvK : (⟨v, hv⟩ : tanSub X) ∈ K11 X := by
      rw [K11, LinearMap.mem_ker]
      funext p
      change edgeD X v p.1.1 p.1.2 = 0
      exact hactv p.1.1 p.1.2 (S11f_lt p.1 p.2)
        ((hact p.1.1 p.1.2 (S11f_lt p.1 p.2)).mpr p.2)
    rw [K11_eq_rotSub hcfg hfull hsurj] at hvK
    rw [LinearMap.mem_range] at hvK
    obtain ⟨a, ha⟩ := hvK
    exact (hnr ⟨spin a, skew_spin a, fun i => by
      have h := congrArg (fun u : tanSub X => u.1 i) ha
      simpa [rotSub, rot] using h.symm⟩).elim

end Sphere.Work.M529
