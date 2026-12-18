import SphereWork.M529.Contact.CenterPositive
import SphereWork.M529.Branch.Stationary
import SphereWork.M529.Branch.Cap
import SphereWork.M529.Branch.RowFull

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- Product inner product on configuration space. -/
def pInner (u v : Points 7) : ℝ := ∑ i : Fin 7, ⟪u i, v i⟫

lemma pInner_add_left (u v w : Points 7) : pInner (u + v) w = pInner u w + pInner v w := by
  simp [pInner, inner_add_left, Finset.sum_add_distrib]

lemma pInner_add_right (u v w : Points 7) : pInner u (v + w) = pInner u v + pInner u w := by
  simp [pInner, inner_add_right, Finset.sum_add_distrib]

lemma pInner_smul_left (c : ℝ) (u v : Points 7) : pInner (c • u) v = c * pInner u v := by
  simp [pInner, real_inner_smul_left, Finset.mul_sum]

lemma pInner_smul_right (c : ℝ) (u v : Points 7) : pInner u (c • v) = c * pInner u v := by
  simp [pInner, real_inner_smul_right, Finset.mul_sum]

lemma pInner_zero_left (v : Points 7) : pInner (0 : Points 7) v = 0 := by simp [pInner]
lemma pInner_zero_right (u : Points 7) : pInner u (0 : Points 7) = 0 := by simp [pInner]

lemma pInner_sub_left (u v w : Points 7) : pInner (u - v) w = pInner u w - pInner v w := by
  simp [pInner, inner_sub_left, Finset.sum_sub_distrib]

lemma pInner_sub_right (u v w : Points 7) : pInner u (v - w) = pInner u v - pInner u w := by
  simp [pInner, inner_sub_right, Finset.sum_sub_distrib]

lemma pInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → Points 7) (v : Points 7) :
    pInner (∑ i ∈ s, u i) v = ∑ i ∈ s, pInner (u i) v := by
  simp only [pInner, Finset.sum_apply, sum_inner]
  rw [Finset.sum_comm]

lemma pInner_sum_right {ι : Type*} (s : Finset ι) (u : Points 7) (v : ι → Points 7) :
    pInner u (∑ i ∈ s, v i) = ∑ i ∈ s, pInner u (v i) := by
  simp only [pInner, Finset.sum_apply, inner_sum]
  rw [Finset.sum_comm]

lemma pInner_eq_zero_of_forall (u : Points 7) (h : ∀ v : Points 7, pInner u v = 0) : u = 0 := by
  funext i
  have h1 := h (fun j => if j = i then u i else 0)
  have hsum : pInner u (fun j => if j = i then u i else 0) = ⟪u i, u i⟫ := by
    unfold pInner
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  rw [hsum] at h1
  exact inner_self_eq_zero.mp h1

/-- Orthogonal projection onto the tangent space of a unit configuration. -/
def tangentProj (X v : Points 7) : Points 7 :=
  fun i => v i - (⟪X i, v i⟫ : ℝ) • X i

lemma tangentProj_tangent {X : Points 7} (hX : Configuration X) (v : Points 7) :
    Tangent X (tangentProj X v) := by
  intro i
  simp only [tangentProj]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hX.2 i]
  norm_num

lemma tangentProj_of_tangent {X v : Points 7} (hv : Tangent X v) :
    tangentProj X v = v := by
  funext i
  simp [tangentProj, hv i]

/-- Riesz vector for the projected edge derivative functional. -/
def edgeRiesz (X : Points 7) (a b : Fin 7) : Points 7 :=
  fun k =>
    (if k = a then X b - (⟪X a, X b⟫ : ℝ) • X a else 0) +
    (if k = b then X a - (⟪X a, X b⟫ : ℝ) • X b else 0)

lemma sum_inner_ite_pair {a b : Fin 7} (hab : a ≠ b) (A B : E) (v : Points 7) :
    (∑ k : Fin 7, ⟪(if k = a then A else 0) + (if k = b then B else 0), v k⟫) =
      ⟪A, v a⟫ + ⟪B, v b⟫ := by
  simp only [inner_add_left, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Ne.symm hab]
    · intro k _ hk; simp [hk]
    · intro h; simp at h
  · intro k _ hk; simp [hk]
  · intro h; simp at h

lemma inner_edgeRiesz (X v : Points 7) {a b : Fin 7} (hab : a ≠ b) :
    pInner (edgeRiesz X a b) v = edgeD X (tangentProj X v) a b := by
  unfold pInner edgeRiesz edgeD tangentProj
  rw [show (∑ k : Fin 7, ⟪(if k = a then X b - (⟪X a, X b⟫ : ℝ) • X a else 0) +
      (if k = b then X a - (⟪X a, X b⟫ : ℝ) • X b else 0), v k⟫) =
      ⟪X b - (⟪X a, X b⟫ : ℝ) • X a, v a⟫ +
      ⟪X a - (⟪X a, X b⟫ : ℝ) • X b, v b⟫ from
    sum_inner_ite_pair hab _ _ v]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (X b) (v a)]
  ring

/-- Riesz vector for the first variation applied to the projected velocity. -/
def firstRiesz (s : ℝ) (X : Points 7) : Points 7 :=
  fun k => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ((if k = i then deriv (softExp s) ⟪X i, X j⟫ • (X j - (⟪X i, X j⟫ : ℝ) • X i) else 0) +
     (if k = j then deriv (softExp s) ⟪X i, X j⟫ • (X i - (⟪X i, X j⟫ : ℝ) • X j) else 0))

lemma inner_firstRiesz (s : ℝ) (X v : Points 7) :
    pInner (firstRiesz s X) v = firstVar (softExp s) X (tangentProj X v) := by
  have hrepr : firstRiesz s X =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (fun k : Fin 7 =>
          (if k = i then deriv (softExp s) ⟪X i, X j⟫ • (X j - (⟪X i, X j⟫ : ℝ) • X i) else 0) +
          (if k = j then deriv (softExp s) ⟪X i, X j⟫ • (X i - (⟪X i, X j⟫ : ℝ) • X j) else 0)) := by
    funext k
    simp [firstRiesz, Finset.sum_apply]
  rw [hrepr, pInner_sum_left]
  simp_rw [pInner_sum_left]
  unfold firstVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_filter.mp hj).2
  have hne : i ≠ j := ne_of_lt hij
  simp only [pInner]
  rw [sum_inner_ite_pair hne]
  simp only [edgeD, tangentProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (X j) (v i)]
  ring

/-- Convert the `Act` row-full property at `vertexZ` to the fixed set `S11f`. -/
lemma rowFull_S11_of_vertexZ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ t : {p : Fin 7 × Fin 7 // p ∈ S11f} → ℝ,
      ∃ v : Points 7, Tangent (vertexZ δ) v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S11f},
          edgeD (vertexZ δ) v p.1.1 p.1.2 = t p := by
  filter_upwards [vertexZ_RowFull, vertexZ_active_eventually] with δ hrow hact
  intro t
  let t' : Act (vertexZ δ) (codeM + δ) → ℝ := fun q =>
    t ⟨q.1, (hact q.1.1 q.1.2 q.2.1).mp q.2.2⟩
  obtain ⟨v, hv, hvt⟩ := hrow t'
  refine ⟨v, hv, fun p => ?_⟩
  have hmem : p.1 ∈ S11f := p.2
  have h := hvt ⟨p.1, S11f_lt p.1 hmem, (hact p.1.1 p.1.2 (S11f_lt p.1 hmem)).mpr hmem⟩
  simpa [t'] using h

/-- The twelve-contact multiplier pattern extended by zero on `(2,4),(2,6)`. -/
def W0S11Amb (a b : ℝ) (p : Fin 7 × Fin 7) : ℝ :=
  if p = (0,1) ∨ p = (0,3) ∨ p = (0,5) then a
  else if p = (1,2) ∨ p = (1,6) ∨ p = (2,3) ∨ p = (3,4) ∨
      p = (4,5) ∨ p = (5,6) then b
  else 0

def W0S11 (a b : ℝ) (p : {p : Fin 7 × Fin 7 // p ∈ S11f}) : ℝ :=
  W0S11Amb a b p.1

lemma sum_W0S11 (a b : ℝ) (v : Points 7) :
    (∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f},
        W0S11 a b p * edgeD optSeven v p.1.1 p.1.2) =
      a * (edgeD optSeven v 0 1 + edgeD optSeven v 0 3 + edgeD optSeven v 0 5) +
      b * (edgeD optSeven v 1 2 + edgeD optSeven v 3 2 + edgeD optSeven v 3 4 +
        edgeD optSeven v 5 4 + edgeD optSeven v 5 6 + edgeD optSeven v 1 6) := by
  change (∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f},
    W0S11Amb a b p.1 * edgeD optSeven v p.1.1 p.1.2) = _
  rw [Finset.sum_coe_sort (f := fun p : Fin 7 × Fin 7 =>
    W0S11Amb a b p * edgeD optSeven v p.1 p.2)]
  change (∑ p ∈ S11list.toFinset,
    W0S11Amb a b p * edgeD optSeven v p.1 p.2) = _
  rw [List.sum_toFinset (fun p : Fin 7 × Fin 7 =>
    W0S11Amb a b p * edgeD optSeven v p.1 p.2) (l := S11list) (by decide)]
  simp [S11list, W0S11Amb]
  rw [edgeD_symm optSeven v 2 3, edgeD_symm optSeven v 4 5]
  ring

lemma W0S11_solution (hM521 : M521) {s : ℝ} (hs : 0 < s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ p : {p : Fin 7 × Fin 7 // p ∈ S11f},
        (p.1 ∈ S9f → 0 < W0S11 a b p) ∧
        (p.1 = (2,4) ∨ p.1 = (2,6) → W0S11 a b p = 0)) ∧
      (∀ v : Points 7, Tangent optSeven v →
        firstVar (softExp s) optSeven v +
          ∑ p : {p : Fin 7 × Fin 7 // p ∈ S11f},
            W0S11 a b p * edgeD optSeven v p.1.1 p.1.2 = 0) := by
  obtain ⟨a, b, ha, hb, hforce⟩ := hM521 s hs
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have hp' : p.1 = (0,1) ∨ p.1 = (0,3) ∨ p.1 = (0,5) ∨ p.1 = (1,2) ∨
          p.1 = (1,6) ∨ p.1 = (2,3) ∨ p.1 = (3,4) ∨ p.1 = (4,5) ∨ p.1 = (5,6) := by
        simpa [S9f, S9list] using hp
      rcases hp' with h | h | h | h | h | h | h | h | h <;> simp [W0S11, W0S11Amb, h, ha, hb]
    · intro hp
      rcases hp with h | h <;> simp [W0S11, W0S11Amb, h]
  · intro v hv
    rw [sum_W0S11]
    have hf := hforce v hv
    unfold sevenForce at hf
    simpa [add_assoc] using hf


lemma deriv_softExp_eq {s : ℝ} (hs : s ≠ 0) :
    deriv (softExp s) = fun t : ℝ => Real.exp (s * t) := by
  funext t
  have h0 := (((hasDerivAt_id t).const_mul s).exp.sub_const 1).div_const s
  have h : HasDerivAt (softExp s) (Real.exp (s * t)) t := by
    refine h0.congr_deriv ?_
    simp only [id, mul_one]
    field_simp [hs]
  exact h.deriv

lemma firstRiesz_eq_sum_edgeRiesz (s : ℝ) (X : Points 7) :
    firstRiesz s X = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      deriv (softExp s) ⟪X i, X j⟫ • edgeRiesz X i j := by
  funext k
  unfold firstRiesz
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [edgeRiesz, Pi.add_apply, smul_add]

@[fun_prop]
lemma continuousAt_edgeRiesz (X0 : Points 7) {a b : Fin 7} (hab : a ≠ b) :
    ContinuousAt (fun X : Points 7 => edgeRiesz X a b) X0 := by
  refine continuousAt_pi.mpr fun k => ?_
  unfold edgeRiesz
  by_cases hka : k = a
  · subst k
    have hkb : a ≠ b := hab
    simp [hkb]
    fun_prop
  · by_cases hkb : k = b
    · subst k
      have hka' : b ≠ a := Ne.symm hab
      simp [hka, hka']
      fun_prop
    · simp [hka, hkb]
      exact continuousAt_const

lemma ContinuousAt.finset_sum' {ι : Type*} {α : Type*} [TopologicalSpace α]
    {β : Type*} [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {x : α}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  rw [ContinuousAt]
  exact tendsto_finsetSum s (fun i hi => h i hi)

lemma continuousAt_firstRiesz {s : ℝ} (hs : s ≠ 0) (X0 : Points 7) :
    ContinuousAt (fun X : Points 7 => firstRiesz s X) X0 := by
  have hfun : (fun X : Points 7 => firstRiesz s X) =
      fun X => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv (softExp s) ⟪X i, X j⟫ • edgeRiesz X i j := by
    funext X; exact firstRiesz_eq_sum_edgeRiesz s X
  rw [hfun, deriv_softExp_eq hs]
  apply ContinuousAt.finset_sum' Finset.univ
  intro i _
  apply ContinuousAt.finset_sum'
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have h1 : ContinuousAt (fun X : Points 7 => Real.exp (s * ⟪X i, X j⟫)) X0 := by fun_prop
  have h2 : ContinuousAt (fun X : Points 7 => edgeRiesz X i j) X0 :=
    continuousAt_edgeRiesz X0 (ne_of_lt hij)
  exact h1.smul h2

abbrev S11Idx := {p : Fin 7 × Fin 7 // p ∈ S11f}

/-- Linear map from multipliers on `S11f` to the Riesz vector of the projected rows. -/
def edgeMap (X : Points 7) : (S11Idx → ℝ) →L[ℝ] Points 7 :=
  LinearMap.toContinuousLinearMap
  { toFun := fun W => (fun i : Fin 7 => (∑ q : S11Idx, (W q) • (edgeRiesz X q.1.1 q.1.2 i)))
    map_add' := by
      intro W V; funext i
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c W; funext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [smul_smul, mul_comm] }

lemma edgeMap_apply (X : Points 7) (W : S11Idx → ℝ) (i : Fin 7) :
    edgeMap X W i = ∑ q : S11Idx, W q • edgeRiesz X q.1.1 q.1.2 i := rfl

lemma pInner_edgeMap (X v : Points 7) (W : S11Idx → ℝ) :
    pInner (edgeMap X W) v = ∑ q : S11Idx, W q * edgeD X (tangentProj X v) q.1.1 q.1.2 := by
  unfold pInner
  have h1 : (∑ i : Fin 7, ⟪edgeMap X W i, v i⟫) =
      ∑ i : Fin 7, ∑ q : S11Idx, ⟪W q • edgeRiesz X q.1.1 q.1.2 i, v i⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edgeMap_apply, sum_inner]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  change pInner (W q • edgeRiesz X q.1.1 q.1.2) v = _
  rw [pInner_smul_left, inner_edgeRiesz X v (ne_of_lt (S11f_lt q.1 q.2))]

lemma opNorm_edgeMap_sub_le (X Y : Points 7) :
    ‖edgeMap X - edgeMap Y‖ ≤
      ∑ q : S11Idx, ‖edgeRiesz X q.1.1 q.1.2 - edgeRiesz Y q.1.1 q.1.2‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun q _ => norm_nonneg _)
  intro W
  rw [ContinuousLinearMap.sub_apply]
  have hbound : ∀ i : Fin 7,
      ‖edgeMap X W i - edgeMap Y W i‖ ≤
        ‖W‖ * ∑ q : S11Idx, ‖edgeRiesz X q.1.1 q.1.2 - edgeRiesz Y q.1.1 q.1.2‖ := by
    intro i
    have heq : edgeMap X W i - edgeMap Y W i =
        ∑ q : S11Idx, W q • (edgeRiesz X q.1.1 q.1.2 i -
          edgeRiesz Y q.1.1 q.1.2 i) := by
      rw [edgeMap_apply, edgeMap_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [smul_sub]
    rw [heq]
    calc
      ‖∑ q : S11Idx, W q • (edgeRiesz X q.1.1 q.1.2 i -
          edgeRiesz Y q.1.1 q.1.2 i)‖
          ≤ ∑ q : S11Idx, ‖W q • (edgeRiesz X q.1.1 q.1.2 i -
              edgeRiesz Y q.1.1 q.1.2 i)‖ := norm_sum_le _ _
      _ ≤ ∑ q : S11Idx, ‖W‖ * ‖edgeRiesz X q.1.1 q.1.2 - edgeRiesz Y q.1.1 q.1.2‖ := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm W q)
          (norm_le_pi_norm (edgeRiesz X q.1.1 q.1.2 - edgeRiesz Y q.1.1 q.1.2) i)
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖W‖ * ∑ q : S11Idx, ‖edgeRiesz X q.1.1 q.1.2 - edgeRiesz Y q.1.1 q.1.2‖ := by
        rw [Finset.mul_sum]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simpa [mul_comm] using hbound i

lemma tendsto_edgeMap_vertexZ :
    Tendsto (fun δ : ℝ => edgeMap (vertexZ δ)) (𝓝[>] (0 : ℝ)) (𝓝 (edgeMap optSeven)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ q : S11Idx,
      Tendsto (fun δ : ℝ => ‖edgeRiesz (vertexZ δ) q.1.1 q.1.2 -
        edgeRiesz optSeven q.1.1 q.1.2‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro q
    have hcont := continuousAt_edgeRiesz optSeven (ne_of_lt (S11f_lt q.1 q.2))
    have hZ : Tendsto (fun δ : ℝ => edgeRiesz (vertexZ δ) q.1.1 q.1.2)
        (𝓝[>] (0 : ℝ)) (𝓝 (edgeRiesz optSeven q.1.1 q.1.2)) :=
      hcont.tendsto.comp vertexZ_tendsto
    have hsub := hZ.sub (tendsto_const_nhds (x := edgeRiesz optSeven q.1.1 q.1.2))
    simpa using hsub.norm
  have hsum : Tendsto (fun δ : ℝ => ∑ q : S11Idx,
      ‖edgeRiesz (vertexZ δ) q.1.1 q.1.2 - edgeRiesz optSeven q.1.1 q.1.2‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset S11Idx)
      (fun q _ => hnorm q)
  refine squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) ?_ hsum
  filter_upwards with δ
  exact opNorm_edgeMap_sub_le (vertexZ δ) optSeven

lemma tendsto_firstRiesz_vertexZ {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun δ : ℝ => firstRiesz s (vertexZ δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (firstRiesz s optSeven)) :=
  (continuousAt_firstRiesz hs optSeven).tendsto.comp vertexZ_tendsto


end Sphere.Work.M529
