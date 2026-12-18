import SphereWork.M529.Contact.CenterGeom
import SphereWork.M529.M3.CenterCoeff
import SphereWork.M529.M3.CenterWeights2
import SphereWork.M529.M3.CenterContact2
import SphereWork.M529.Branch.Active

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- Center weights as a function of `s` and the relaxation `δ`. -/
def centerW (s δ : ℝ) (i j : Fin 7) : ℝ :=
  wCenter s (codeM + δ) (centerB (codeM + δ))
    (Real.sqrt (1 - centerB (codeM + δ) ^ 2) / Real.sqrt (1 - (codeM + δ) ^ 2))
    (Real.sqrt (1 - (codeM + δ) ^ 2) / Real.sqrt (1 - centerB (codeM + δ) ^ 2))
    (Real.sqrt (1 - (codeM + δ) ^ 2))
    (Real.sqrt (1 - centerB (codeM + δ) ^ 2)) i j

lemma inner_second_const_zero {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (i j : Fin 7) {M : ℝ}
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t i, γ t j⟫ = M) :
    2 * ⟪cvel γ i, cvel γ j⟫ + ⟪cacc γ i, γ 0 j⟫ + ⟪γ 0 i, cacc γ j⟫ = 0 := by
  have hconst : (fun t : ℝ => ⟪γ t i, γ t j⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => M := hev
  have hder : (deriv fun t : ℝ => ⟪γ t i, γ t j⟫) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    simpa [deriv_const] using hconst.deriv
  have h0 : HasDerivAt (deriv fun t : ℝ => ⟪γ t i, γ t j⟫) (0 : ℝ) 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq hder
  exact (inner_second_curve hγ i j).unique h0

lemma inner_second_decomp (X g a : Points 7) (i j : Fin 7) :
    2 * ⟪g i, g j⟫ + ⟪a i, X j⟫ + ⟪X i, a j⟫ =
      (2 * ⟪g i, g j⟫ - ⟪X i, X j⟫ * (‖g i‖ ^ 2 + ‖g j‖ ^ 2)) +
        edgeD X (fun k => a k + ‖g k‖ ^ 2 • X k) i j := by
  simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma pairB_eq_neg_ctanAcc {γ : ℝ → Points 7} (hγ : ContDiffAt ℝ 2 γ 0)
    (i j : Fin 7) {M : ℝ}
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t i, γ t j⟫ = M) :
    2 * ⟪cvel γ i, cvel γ j⟫ - ⟪γ 0 i, γ 0 j⟫ * (‖cvel γ i‖ ^ 2 + ‖cvel γ j‖ ^ 2) =
      - edgeD (γ 0) (ctanAcc γ) i j := by
  have h0 := inner_second_const_zero hγ i j hev
  have hdec := inner_second_decomp (γ 0) (cvel γ) (cacc γ) i j
  rw [h0] at hdec
  unfold ctanAcc
  linarith

/-- The `wCenter` support condition: nonzero weights only occur on the nine active edges. -/
lemma wCenter_eq_zero_of_not_active {s M b x y r R : ℝ} {i j : Fin 7}
    (h : ¬ ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6))) :
    wCenter s M b x y r R i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [wCenter]

lemma active_mem_S9f {i j : Fin 7}
    (h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) :
    (i, j) ∈ S9f := by
  simpa [S9f, S9list] using h

/-- `pairVar` with `wCenter` uses the constant cap `M` on the active edges. -/
lemma pairVar_centerW_eq_M {s δ : ℝ} {X : Points 7}
    (hX : X = centerZ δ) (hδ : 0 < δ) (hM1 : codeM + δ < 1/4)
    (v : Points 7) :
    pairVar X (centerW s δ) v =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        centerW s δ i j * (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
  subst hX
  unfold pairVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_filter.mp hj).2
  by_cases hw : centerW s δ i j = 0
  · simp [hw]
  · have hact : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) := by
      by_contra h
      exact hw (by
        apply wCenter_eq_zero_of_not_active
        intro hh
        exact h (by tauto))
    have hinner : ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ :=
      (center_active_iff hδ hM1 i j hij).mpr hact
    change centerW s δ i j * (2 * ⟪v i, v j⟫ - ⟪centerZ δ i, centerZ δ j⟫ *
      (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) = _
    rw [hinner]


lemma center_gap_Q_eq {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hM1 : codeM + δ < 1/4) {z : Vec 3} (hz : (∑ i, z i) = 0)
    (hcfg0 : Configuration (centerZ δ)) :
    secondVar (softExp s) (centerZ δ) (cvel (gapCurve (codeM + δ) z)) +
      pairVar (centerZ δ) (centerW s δ) (cvel (gapCurve (codeM + δ) z)) =
        sevenCoef 2 s (codeM + δ) / 3 * gapSquare z := by
  let M := codeM + δ
  let γ := gapCurve M z
  have hM0 : 0 < M := by dsimp [M]; linarith [codeM_pos_local, hδ]
  have hM1' : M < 1/4 := hM1
  have hγ := gapCurve_contDiffAt M hM0 hM1' z
  have hγ0 : gapCurve M z 0 = centerZ δ := by
    rw [gapCurve_zero M z]
    exact (centerZ_eq_gapPoints δ).symm
  have hcfg0' : Configuration (gapCurve M z 0) := by rw [hγ0]; exact hcfg0
  have hcfg_gap : Configuration (gapPoints M 0) := by
    rw [← centerZ_eq_gapPoints δ]; exact hcfg0
  have hcfg_e : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Configuration (γ t) :=
    gapCurve_eventually_config M hM0 hM1' z hcfg_gap
  have hE := energy_second_curve (softExp_contDiffOn s) hγ hcfg0' hcfg_e
  have hEgap := gapCurve_energy_second s M hM0 hM1' hz
  rw [hγ0] at hE
  have hsumE : secondVar (softExp s) (centerZ δ) (cvel γ) +
      firstVar (softExp s) (centerZ δ) (ctanAcc γ) =
        sevenCoef 2 s M / 3 * gapSquare z := by
    simpa [γ] using hE.symm.trans hEgap
  have htang : Tangent (centerZ δ) (ctanAcc γ) := by
    have ht := cacc_tangent hγ (gapCurve_hunit M hM0 hM1' z)
    rwa [hγ0] at ht
  have hfirst := center_first_order hδ hM1 hs htang
  have hfirst' : firstVar (softExp s) (centerZ δ) (ctanAcc γ) +
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        centerW s δ i j * edgeD (centerZ δ) (ctanAcc γ) i j = 0 := by
    simpa [M, centerW, mul_comm, mul_left_comm, mul_assoc] using hfirst
  have hpv : pairVar (centerZ δ) (centerW s δ) (cvel γ) =
      - ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        centerW s δ i j * edgeD (centerZ δ) (ctanAcc γ) i j := by
    unfold pairVar
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    by_cases hw : centerW s δ i j = 0
    · simp [hw]
    · have hact : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) := by
        by_contra h
        exact hw (by
          apply wCenter_eq_zero_of_not_active
          intro hh
          exact h (by tauto))
      have hmem : (i, j) ∈ S9f := active_mem_S9f hact
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t i, γ t j⟫ = M := by
        filter_upwards [gapCurve_active_eventually M hM0 hM1' hz] with t ht
        exact ht ⟨(i, j), hmem⟩
      have hB := pairB_eq_neg_ctanAcc hγ i j hev
      rw [hγ0] at hB
      calc
        centerW s δ i j * (2 * ⟪cvel γ i, cvel γ j⟫ -
            ⟪centerZ δ i, centerZ δ j⟫ * (‖cvel γ i‖ ^ 2 + ‖cvel γ j‖ ^ 2))
            = centerW s δ i j * (-edgeD (centerZ δ) (ctanAcc γ) i j) := by rw [hB]
        _ = -(centerW s δ i j * edgeD (centerZ δ) (ctanAcc γ) i j) := by ring
  rw [hpv]
  linarith [hsumE, hfirst']


lemma rotCorr_tangent (X v r : Points 7) (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (hR : ∀ i, r i = A (X i))
    (hX : ∀ i, ‖X i‖ = 1) : Tangent X (rotCorr X v r A) := by
  intro i
  dsimp only [rotCorr]
  rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hX i, one_pow, mul_one]
  have h := hA (X i) ((2 : ℝ) • v i + r i)
  rw [← hR i] at h
  linarith

lemma mem_S9f_active {i j : Fin 7} (h : (i, j) ∈ S9f) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) := by
  simpa [S9f, S9list] using h

lemma gapSquare_pos {z : Vec 3} (hz : z ≠ 0) : 0 < gapSquare z := by
  unfold gapSquare
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ z i ^ 2 := fun i _ => sq_nonneg _
  rcases lt_or_eq_of_le (Finset.sum_nonneg hnonneg) with hpos | hzero
  · exact hpos
  · exfalso
    apply hz
    funext i
    have hieq : (fun j : Fin 3 => z j ^ 2) i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm i (Finset.mem_univ i)
      exact this
    exact sq_eq_zero_iff.mp hieq

lemma centerZ_rowMap9_surj :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Surjective (rowMap9 (gapPoints (codeM + δ) 0)) := by
  filter_upwards [centerZ_RowFull, centerZ_active_eventually] with δ hRF hact
  intro t
  let X := centerZ δ
  let M := codeM + δ
  let t' : Act X M → ℝ := fun q =>
    t ⟨q.1, (hact q.1.1 q.1.2 q.2.1).mp q.2.2⟩
  obtain ⟨v, hv, hvv⟩ := hRF t'
  refine ⟨⟨v, ?_⟩, funext fun p => ?_⟩
  · -- tangency transferred to gapPoints
    rw [← centerZ_eq_gapPoints δ]
    exact hv
  · change edgeD (gapPoints (codeM + δ) 0) v p.1.1 p.1.2 = t p
    rw [← centerZ_eq_gapPoints δ]
    let q : Act (centerZ δ) (codeM + δ) :=
      ⟨p.1, S9f_lt p.1 p.2, (hact p.1.1 p.1.2 (S9f_lt p.1 p.2)).mpr p.2⟩
    have h := hvv q
    have hq : t' q = t p := rfl
    rw [hq] at h
    exact h


theorem positiveContact7_center_eventually (hM521 : M521) :
    ∀ s : ℝ, sevenThreshold ≤ s → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      positiveContact7 (centerZ δ) (codeM + δ) (softExp s) := by
  intro s hs
  have hs0 : 0 < s := by
    have hlow : (3.6015637 : ℝ) < sevenThreshold :=
      Sphere.Proofs.M529Work.M3.internal_M523.1
    linarith
  have hposW := center_weights_pos_eventually hM521 hs0
  have hposQ := sevenCoef2_pos_eventually hs
  have hsmallEvent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local]))
  filter_upwards [hposW, hposQ, centerZ_config_cap, centerZ_fullRank,
      centerZ_rowMap9_surj, centerZ_active_eventually, hsmallEvent,
      self_mem_nhdsWithin] with δ hposWδ hposQδ hcfgcap hfull hsurj hact hsmall hδmem
  rw [centerZ_eq_gapPoints δ]
  have hδ : 0 < δ := hδmem
  have hM1 : codeM + δ < 1 / 4 := by linarith
  have hM0 : 0 < codeM + δ := by linarith [codeM_pos_local, hδ]
  have hcfgZ : Configuration (centerZ δ) := hcfgcap.1
  have hcfgGap : Configuration (gapPoints (codeM + δ) 0) := by
    rwa [← centerZ_eq_gapPoints δ]
  have hfullGap : FullRank (gapPoints (codeM + δ) 0) := by
    rwa [← centerZ_eq_gapPoints δ]
  have hsurjGap : Function.Surjective (rowMap9 (gapPoints (codeM + δ) 0)) := hsurj
  refine ⟨centerW s δ, ?_, ?_, ?_⟩
  · intro i j hij
    constructor
    · intro heq
      have heqZ : ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ := by
        rw [centerZ_eq_gapPoints δ]; exact heq
      have hactpat := (center_active_iff hδ hM1 i j hij).mp heqZ
      rcases hactpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp [centerW, wCenter]; exact hposWδ.2
      · dsimp [centerW, wCenter]; exact hposWδ.2
      · dsimp [centerW, wCenter]; exact hposWδ.2
      · dsimp [centerW, wCenter]; exact hposWδ.1
      · dsimp [centerW, wCenter]; exact hposWδ.1
      · dsimp [centerW, wCenter]; exact hposWδ.1
      · dsimp [centerW, wCenter]; exact hposWδ.1
      · dsimp [centerW, wCenter]; exact hposWδ.1
      · dsimp [centerW, wCenter]; exact hposWδ.1
    · intro hne
      have hnot : ¬ ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 5) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 3) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6)) := by
        intro h
        apply hne
        have hZM : ⟪centerZ δ i, centerZ δ j⟫ = codeM + δ :=
          (center_active_iff hδ hM1 i j hij).mpr h
        rw [centerZ_eq_gapPoints δ] at hZM
        exact hZM
      simpa [centerW] using wCenter_eq_zero_of_not_active hnot
  · intro v hv
    have hvZ : Tangent (centerZ δ) v := by rwa [centerZ_eq_gapPoints δ]
    have h := center_first_order hδ hM1 hs0 hvZ
    simpa [centerW, centerZ_eq_gapPoints δ] using h
  · intro v hv hnr hactv
    let X := gapPoints (codeM + δ) 0
    let w := centerW s δ
    have hXZ : X = centerZ δ := (centerZ_eq_gapPoints δ).symm
    have hXunit : ∀ i, ‖X i‖ = 1 := fun i => gapPoints_unit hM0 hM1 i
    have hvK : (⟨v, hv⟩ : tanSub X) ∈ K9 X := by
      rw [K9, LinearMap.mem_ker]
      funext p
      change edgeD X v p.1.1 p.1.2 = 0
      have hinnerZ : ⟪centerZ δ p.1.1, centerZ δ p.1.2⟫ = codeM + δ :=
        (center_active_iff hδ hM1 p.1.1 p.1.2 (S9f_lt p.1 p.2)).mpr (mem_S9f_active p.2)
      have hinner : ⟪X p.1.1, X p.1.2⟫ = codeM + δ := by
        dsimp [X]; rw [← centerZ_eq_gapPoints δ]; exact hinnerZ
      exact hactv p.1.1 p.1.2 (S9f_lt p.1 p.2) hinner
    have hKeq := K9_eq_sup (M := codeM + δ) hM0 hM1 hcfgGap hfullGap hsurjGap
    rw [hKeq] at hvK
    obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.mp hvK
    obtain ⟨z, hz⟩ := hg
    obtain ⟨a, ha⟩ := hr
    have hgval : g.1 = gapDeriv (codeM + δ) z.1 := (congrArg Subtype.val hz).symm
    have hrotval : r.1 = rot X a := (congrArg Subtype.val ha).symm
    have hv_eq : v = gapDeriv (codeM + δ) z.1 + rot X a := by
      rw [← hgval, ← hrotval]
      exact (congrArg Subtype.val hgr).symm
    have hfirstU : firstVar (softExp s) X (rotCorr X (gapDeriv (codeM + δ) z.1)
        (rot X a) (spin a)) +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * edgeD X (rotCorr X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)) i j = 0 := by
      have hu : Tangent X (rotCorr X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)) :=
        rotCorr_tangent X (gapDeriv (codeM + δ) z.1) (rot X a) (spin a)
          (skew_spin a) (fun i => rfl) hXunit
      have huZ : Tangent (centerZ δ) (rotCorr X (gapDeriv (codeM + δ) z.1)
          (rot X a) (spin a)) := by
        rw [← hXZ]; exact hu
      have h := center_first_order hδ hM1 hs0 huZ
      simpa [w, X, centerW, hXZ] using h
    have hrotQ : secondVar (softExp s) X (gapDeriv (codeM + δ) z.1 + rot X a) +
        pairVar X w (gapDeriv (codeM + δ) z.1 + rot X a) =
        secondVar (softExp s) X (gapDeriv (codeM + δ) z.1) +
          pairVar X w (gapDeriv (codeM + δ) z.1) := by
      have hlag := lag_rot_add (f := softExp s) (X := X) (v := gapDeriv (codeM + δ) z.1)
        (r := rot X a) (A := spin a) (w := w) (skew_spin a) (fun i => rfl) hXunit
      rw [hlag]
      have hz0 := hfirstU
      rw [hz0, add_zero]
    have hz_ne : z.1 ≠ 0 := by
      intro hz0
      apply hnr
      refine ⟨spin a, skew_spin a, fun i => ?_⟩
      rw [hv_eq, hz0, map_zero, zero_add]
      rfl
    have hQv : secondVar (softExp s) X v + pairVar X w v =
        sevenCoef 2 s (codeM + δ) / 3 * gapSquare z.1 := by
      rw [hv_eq, hrotQ]
      have hcvel : gapDeriv (codeM + δ) z.1 = cvel (gapCurve (codeM + δ) z.1) :=
        (cvel_gapCurve_eq (codeM + δ) hM0 hM1 z.1).symm
      rw [hcvel]
      have hQ := center_gap_Q_eq (s := s) (δ := δ) hs0 hδ hM1 z.2 hcfgZ
      simpa [X, w, centerW, centerZ_eq_gapPoints δ] using hQ
    have hpvM : pairVar X w v =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
      dsimp [w]
      exact pairVar_centerW_eq_M (s := s) (δ := δ) (X := X) hXZ hδ hM1 v
    rw [← hpvM]
    rw [hQv]
    exact mul_pos (div_pos hposQδ (by norm_num)) (gapSquare_pos hz_ne)

end Sphere.Work.M529
