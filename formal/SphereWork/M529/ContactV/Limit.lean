import SphereWork.M529.ContactV.Basic

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

lemma pInner_neg_left (u v : Points 7) : pInner (-u) v = - pInner u v := by
  have h := pInner_add_left (-u) u v
  simp only [neg_add_cancel, pInner_zero_left] at h
  linarith

lemma eq_of_pInner_eq {u v : Points 7} (h : ∀ w : Points 7, pInner u w = pInner v w) : u = v := by
  have hzero : ∀ w : Points 7, pInner (u - v) w = 0 := by
    intro w
    rw [pInner_sub_left, h w, sub_self]
  have h0 : u - v = 0 := pInner_eq_zero_of_forall (u - v) hzero
  exact sub_eq_zero.mp h0

lemma edgeMap_optSeven_injective : Function.Injective (edgeMap optSeven) := by
  intro W V hWV
  funext p0
  let t : S11Idx → ℝ := fun p => if p = p0 then 1 else 0
  obtain ⟨v, hv, hvt⟩ := surj_S11_at_optSeven t
  have h1 := congrArg (fun X : Points 7 => pInner X v) hWV
  rw [pInner_edgeMap, pInner_edgeMap, tangentProj_of_tangent hv] at h1
  have hsumW : ∀ W' : S11Idx → ℝ,
      (∑ q : S11Idx, W' q * edgeD optSeven v q.1.1 q.1.2) = W' p0 := by
    intro W'
    have ht : ∀ q : S11Idx, edgeD optSeven v q.1.1 q.1.2 = t q := fun q => hvt q
    simp_rw [ht]
    unfold t
    rw [Finset.sum_eq_single p0]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; simp at h
  rw [hsumW W, hsumW V] at h1
  exact h1

lemma W0_edgeMap_eq (hM521 : M521) {s : ℝ} (hs : 0 < s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ edgeMap optSeven (W0S11 a b) = - firstRiesz s optSeven := by
  obtain ⟨a, b, ha, hb, _, hforce⟩ := W0S11_solution hM521 hs
  refine ⟨a, b, ha, hb, ?_⟩
  apply eq_of_pInner_eq
  intro w
  rw [pInner_edgeMap, pInner_neg_left, inner_firstRiesz]
  have hv : Tangent optSeven (tangentProj optSeven w) :=
    tangentProj_tangent Sphere.Proofs.M529Work.Numeric.M517_proved.2.2.1 w
  have hf := hforce (tangentProj optSeven w) hv
  linarith

/-- Continuous dependence of solutions, specialized to a filter at `0`. -/
lemma tendsto_solution_of_continuous_filter
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℝ} {A : ℝ → E →L[ℝ] F} {A0 : E →L[ℝ] F} {b : ℝ → F} {b0 : F}
    {u : ℝ → E} {u0 : E}
    (hA : Tendsto A l (𝓝 A0))
    (hb : Tendsto b l (𝓝 b0))
    (hA0 : Function.Injective A0) (hb0 : A0 u0 = b0)
    (hsol : ∀ᶠ t in l, A t (u t) = b t) :
    Tendsto u l (𝓝 u0) := by
  obtain ⟨K, hKpos, hK⟩ :=
    A0.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hA0)
  have hKle : ∀ x : E, ‖x‖ ≤ K * ‖A0 x‖ := fun x => hK.le_mul_norm (map_zero _) x
  have hKnn : 0 ≤ (K : ℝ) := K.2
  let C : ℝ := (K : ℝ) + 1
  have hCpos : 0 < C := by positivity
  have hC : ∀ x : E, ‖x‖ ≤ C * ‖A0 x‖ := fun x =>
    (hKle x).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [hKnn]) (norm_nonneg _))
  have hsmall : ∀ᶠ t in l, C * ‖A t - A0‖ < 1 / 2 := by
    have h1 : Tendsto (fun t : ℝ => C * ‖A t - A0‖) l (𝓝 0) := by
      have hd : Tendsto (fun t : ℝ => A t - A0) l (𝓝 0) := by
        simpa using hA.sub (tendsto_const_nhds (x := A0))
      simpa using hd.norm.const_mul C
    exact h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ t in l,
      ‖u t - u0‖ ≤ 2 * C * (‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖) := by
    filter_upwards [hsmall, hsol] with t hts htu
    have h1 : A t (u t - u0) = b t - A t u0 := by
      rw [map_sub, htu]
    have h2 : A0 (u t - u0) = A t (u t - u0) + (A0 - A t) (u t - u0) := by
      rw [← sub_add_cancel A0 (A t)]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
      abel
    have h3 : ‖A0 (u t - u0)‖ ≤ ‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖ +
        ‖A t - A0‖ * ‖u t - u0‖ := by
      have hA0At : ‖A0 - A t‖ = ‖A t - A0‖ := norm_sub_rev _ _
      have hbt : A t (u t - u0) = (b t - b0) + (A0 - A t) u0 := by
        calc A t (u t - u0) = A t (u t) - A t u0 := by rw [map_sub]
          _ = b t - A t u0 := by rw [htu]
          _ = (b t - b0) + (A0 u0 - A t u0) := by rw [hb0]; abel
          _ = (b t - b0) + (A0 - A t) u0 := by rfl
      have hbt_norm : ‖A t (u t - u0)‖ ≤ ‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖ := by
        rw [hbt]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (ContinuousLinearMap.le_opNorm (A0 - A t) u0).trans ?_
        rw [hA0At]
      have hsec_norm : ‖(A0 - A t) (u t - u0)‖ ≤ ‖A0 - A t‖ * ‖u t - u0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hsum := norm_add_le (A t (u t - u0)) ((A0 - A t) (u t - u0))
      calc ‖A0 (u t - u0)‖ = ‖A t (u t - u0) + (A0 - A t) (u t - u0)‖ := by rw [h2]
        _ ≤ ‖A t (u t - u0)‖ + ‖(A0 - A t) (u t - u0)‖ := hsum
        _ ≤ (‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖) + ‖A0 - A t‖ * ‖u t - u0‖ :=
            add_le_add hbt_norm hsec_norm
        _ = (‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖) + ‖A t - A0‖ * ‖u t - u0‖ := by
            rw [hA0At]
    have h4 : ‖u t - u0‖ ≤ C * (‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖ +
        ‖A t - A0‖ * ‖u t - u0‖) := (hC _).trans (mul_le_mul_of_nonneg_left h3 hCpos.le)
    have h5 : C * ‖A t - A0‖ * ‖u t - u0‖ ≤ (1 / 2) * ‖u t - u0‖ := by
      have := mul_le_mul_of_nonneg_right hts.le (norm_nonneg (u t - u0))
      nlinarith
    nlinarith [norm_nonneg (u t - u0)]
  have hrhs : Tendsto (fun t : ℝ => 2 * C * (‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖)) l (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ‖b t - b0‖) l (𝓝 0) := by
      simpa using (hb.sub (tendsto_const_nhds (x := b0))).norm
    have h2 : Tendsto (fun t : ℝ => ‖A t - A0‖ * ‖u0‖) l (𝓝 0) := by
      have hd : Tendsto (fun t : ℝ => A t - A0) l (𝓝 0) := by
        simpa using hA.sub (tendsto_const_nhds (x := A0))
      simpa using hd.norm.mul_const ‖u0‖
    have h3 : Tendsto (fun t : ℝ => ‖b t - b0‖ + ‖A t - A0‖ * ‖u0‖) l (𝓝 0) := by
      simpa using h1.add h2
    simpa using h3.const_mul (2 * C)
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (u t - u0)) ?_ hrhs
  filter_upwards [hbound] with t ht
  exact ht

lemma eventually_edgeMap_solution (hM521 : M521) (hM523 : M523) (hM527 : M527)
    {s : ℝ} (hs : 0 < s) (hslt : s < sevenThreshold) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ u : S11Idx → ℝ, (∀ q, 0 ≤ u q) ∧
      edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ) := by
  have hcap := vertexWidth_capMin hM523 hM527 hs hslt
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter]))
  filter_upwards [hcap, vertexZ_RowFull, vertexZ_active_eventually, vertexZ_config_cap,
    hsmall] with δ hcapδ hrow hact hcfg hsmallδ
  have hM : codeM + δ < 1 := by linarith [codeM_quarter, hsmallδ]
  obtain ⟨W, hWnn, hWstat⟩ :=
    exists_stationary_weights_nonneg (s := s) (M := codeM + δ) (X := vertexZ δ)
      hs hM hcapδ.1 hrow
  let e : S11Idx ≃ Act (vertexZ δ) (codeM + δ) :=
    { toFun := fun q => ⟨q.1, S11f_lt q.1 q.2,
        (hact q.1.1 q.1.2 (S11f_lt q.1 q.2)).mpr q.2⟩
      invFun := fun a => ⟨a.1, (hact a.1.1 a.1.2 a.2.1).mp a.2.2⟩
      left_inv := fun q => by apply Subtype.ext; rfl
      right_inv := fun a => by apply Subtype.ext; rfl }
  let u : S11Idx → ℝ := fun q => W (e q)
  refine ⟨u, fun q => hWnn (e q), ?_⟩
  apply eq_of_pInner_eq
  intro w
  rw [pInner_edgeMap, pInner_neg_left, inner_firstRiesz]
  have hv : Tangent (vertexZ δ) (tangentProj (vertexZ δ) w) :=
    tangentProj_tangent hcfg.1 w
  have hstat := hWstat (tangentProj (vertexZ δ) w) hv
  have hsum : (∑ q : S11Idx, u q * edgeD (vertexZ δ) (tangentProj (vertexZ δ) w) q.1.1 q.1.2) =
      ∑ a : Act (vertexZ δ) (codeM + δ),
        W a * edgeD (vertexZ δ) (tangentProj (vertexZ δ) w) a.1.1 a.1.2 := by
    rw [← Equiv.sum_comp e (fun a : Act (vertexZ δ) (codeM + δ) =>
      W a * edgeD (vertexZ δ) (tangentProj (vertexZ δ) w) a.1.1 a.1.2)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rfl
  rw [hsum]
  linarith

lemma exists_weight_family (hM521 : M521) (hM523 : M523) (hM527 : M527)
    {s : ℝ} (hs : 0 < s) (hslt : s < sevenThreshold) :
    ∃ (a b : ℝ) (u : ℝ → S11Idx → ℝ), 0 < a ∧ 0 < b ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ q, 0 ≤ u δ q) ∧
        edgeMap (vertexZ δ) (u δ) = - firstRiesz s (vertexZ δ)) ∧
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (W0S11 a b)) := by
  classical
  obtain ⟨a, b, ha, hb, hW0⟩ := W0_edgeMap_eq hM521 hs
  have hsol := eventually_edgeMap_solution hM521 hM523 hM527 hs hslt
  let Q : ℝ → Prop := fun δ => ∃ u : S11Idx → ℝ, (∀ q, 0 ≤ u q) ∧
    edgeMap (vertexZ δ) u = - firstRiesz s (vertexZ δ)
  let u : ℝ → S11Idx → ℝ := fun δ => if h : Q δ then Classical.choose h else 0
  have hsol_u : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ q, 0 ≤ u δ q) ∧
      edgeMap (vertexZ δ) (u δ) = - firstRiesz s (vertexZ δ) := by
    filter_upwards [hsol] with δ hδ
    dsimp [u]
    rw [dif_pos hδ]
    exact Classical.choose_spec hδ
  refine ⟨a, b, u, ha, hb, hsol_u, ?_⟩
  have hA : Tendsto (fun δ : ℝ => edgeMap (vertexZ δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (edgeMap optSeven)) := tendsto_edgeMap_vertexZ
  have hbT : Tendsto (fun δ : ℝ => - firstRiesz s (vertexZ δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (- firstRiesz s optSeven)) := (tendsto_firstRiesz_vertexZ hs.ne').neg
  have hA0 : Function.Injective (edgeMap optSeven) := edgeMap_optSeven_injective
  have hb0 : edgeMap optSeven (W0S11 a b) = - firstRiesz s optSeven := hW0
  have hlim := tendsto_solution_of_continuous_filter hA hbT hA0 hb0
    (hsol_u.mono fun δ h => h.2)
  exact hlim

end Sphere.Work.M529
