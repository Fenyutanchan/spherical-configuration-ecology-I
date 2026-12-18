import SphereWork.M529.Branch.Active

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo

namespace Sphere.Work.M529

lemma S9f_lt : ∀ p ∈ S9f, p.1 < p.2 := by decide
lemma S11f_lt : ∀ p ∈ S11f, p.1 < p.2 := by decide

lemma centerZ_RowFull :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), RowFull (centerZ δ) (codeM + δ) := by
  filter_upwards [centerZ_active_eventually, centerZ_config_cap,
    centerZ_tendsto.eventually eventually_surj_S9] with δ hact hcfg hsurjδ
  intro t
  let t' : {p : Fin 7 × Fin 7 // p ∈ S9f} → ℝ := fun p =>
    t ⟨p.1, S9f_lt p.1 p.2, (hact p.1.1 p.1.2 (S9f_lt p.1 p.2)).mpr p.2⟩
  obtain ⟨v, hv, hvv⟩ := hsurjδ hcfg.1.2 t'
  refine ⟨v, hv, fun q => ?_⟩
  have hmem : q.1 ∈ S9f := (hact q.1.1 q.1.2 q.2.1).mp q.2.2
  have h := hvv ⟨q.1, hmem⟩
  have hqeq : (⟨q.1, S9f_lt q.1 hmem, (hact q.1.1 q.1.2 (S9f_lt q.1 hmem)).mpr hmem⟩ :
      Act (centerZ δ) (codeM + δ)) = q := Subtype.ext rfl
  rw [h]
  change t ⟨q.1, S9f_lt q.1 hmem, (hact q.1.1 q.1.2 (S9f_lt q.1 hmem)).mpr hmem⟩ = t q
  rw [hqeq]

lemma vertexZ_RowFull :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), RowFull (vertexZ δ) (codeM + δ) := by
  filter_upwards [vertexZ_active_eventually, vertexZ_config_cap,
    vertexZ_tendsto.eventually eventually_surj_S11] with δ hact hcfg hsurjδ
  intro t
  let t' : {p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ := fun p =>
    t ⟨p.1, S11f_lt p.1 p.2, (hact p.1.1 p.1.2 (S11f_lt p.1 p.2)).mpr p.2⟩
  obtain ⟨v, hv, hvv⟩ := hsurjδ hcfg.1.2 t'
  refine ⟨v, hv, fun q => ?_⟩
  have hmem : q.1 ∈ S11f := (hact q.1.1 q.1.2 q.2.1).mp q.2.2
  have h := hvv ⟨q.1, hmem⟩
  have hqeq : (⟨q.1, S11f_lt q.1 hmem, (hact q.1.1 q.1.2 (S11f_lt q.1 hmem)).mpr hmem⟩ :
      Act (vertexZ δ) (codeM + δ)) = q := Subtype.ext rfl
  rw [h]
  change t ⟨q.1, S11f_lt q.1 hmem, (hact q.1.1 q.1.2 (S11f_lt q.1 hmem)).mpr hmem⟩ = t q
  rw [hqeq]

end Sphere.Work.M529
