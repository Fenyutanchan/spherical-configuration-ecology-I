import SphereWork.M529.Branch.Rigidity
import SphereWork.M529.Branch.FullRank
import SphereWork.M529.Core.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work
open Sphere.Proofs.M529Work.Numeric
open Sphere.Proofs.M529Work.M1Rigidity

set_option maxHeartbeats 1200000

namespace Sphere.Work.M529

private lemma table_inner {b : ℝ} (T : Table optSeven codeM b) :
    ⟪optSeven 0, optSeven 1⟫ = codeM ∧ ⟪optSeven 0, optSeven 3⟫ = codeM ∧
    ⟪optSeven 0, optSeven 5⟫ = codeM ∧ ⟪optSeven 1, optSeven 2⟫ = codeM ∧
    ⟪optSeven 1, optSeven 6⟫ = codeM ∧ ⟪optSeven 2, optSeven 3⟫ = codeM ∧
    ⟪optSeven 2, optSeven 4⟫ = codeM ∧ ⟪optSeven 2, optSeven 6⟫ = codeM ∧
    ⟪optSeven 3, optSeven 4⟫ = codeM ∧ ⟪optSeven 4, optSeven 5⟫ = codeM ∧
    ⟪optSeven 4, optSeven 6⟫ = codeM ∧ ⟪optSeven 5, optSeven 6⟫ = codeM :=
  ⟨T.h01, T.h03, T.h05, T.h12, T.h16, T.h23, T.h24, T.h26, T.h34, T.h45, T.h46, T.h56⟩

def S12list : List (Fin 7 × Fin 7) :=
  [(0,1),(0,3),(0,5),(1,2),(1,6),(2,3),(2,4),(2,6),(3,4),(4,5),(4,6),(5,6)]

def S9list : List (Fin 7 × Fin 7) :=
  [(0,1),(0,3),(0,5),(1,2),(1,6),(2,3),(3,4),(4,5),(5,6)]

def S11list : List (Fin 7 × Fin 7) :=
  [(0,1),(0,3),(0,5),(1,2),(1,6),(2,3),(2,4),(2,6),(3,4),(4,5),(5,6)]

def C12f : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ ⟪optSeven p.1, optSeven p.2⟫ = codeM)

def S12f : Finset (Fin 7 × Fin 7) := S12list.toFinset
def S9f : Finset (Fin 7 × Fin 7) := S9list.toFinset
def S11f : Finset (Fin 7 × Fin 7) := S11list.toFinset

private lemma S12_subset_C12 {b : ℝ} (T : Table optSeven codeM b) : S12f ⊆ C12f := by
  intro p hp
  have hp' : p = (0,1) ∨ p = (0,3) ∨ p = (0,5) ∨ p = (1,2) ∨ p = (1,6) ∨
      p = (2,3) ∨ p = (2,4) ∨ p = (2,6) ∨ p = (3,4) ∨ p = (4,5) ∨ p = (4,6) ∨ p = (5,6) := by
    simpa [S12f, S12list] using hp
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h01⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h03⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h05⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h12⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h16⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h23⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h24⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h26⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h34⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h45⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h46⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simpa using T.h56⟩

lemma S12f_eq_C12 : S12f = C12f := by
  obtain ⟨b, x, y, r, R, W, F, hr, H, T⟩ := assembly M517_proved
  have hc12 : C12f.card = 12 := by
    have hset : (C12f : Set (Fin 7 × Fin 7)) =
        {e : Fin 7 × Fin 7 | e.1 < e.2 ∧ ⟪optSeven e.1, optSeven e.2⟫ = codeM} := by
      ext p; simp [C12f]
    have h := M517_proved.2.2.2.2.2
    rw [← hset] at h
    simpa [Set.ncard_coe_finset] using h
  exact Finset.eq_of_subset_of_card_le (S12_subset_C12 T) (by
    have hcard : S12f.card = 12 := by decide
    rw [hcard, hc12])


open Classical in
/-- The twelve contact edges at the coding configuration. -/
abbrev Edge12 := {p : Fin 7 × Fin 7 // p ∈ S12f}

lemma card_Edge12 : Fintype.card Edge12 = 12 := by
  classical
  change Fintype.card ↥S12f = 12
  rw [Fintype.card_coe]
  decide

lemma S12f_eq_nine_eleven : S12f = S9f ∪ {(2,4), (2,6), (4,6)} := by decide
lemma S12f_eq_eleven_one : S12f = S11f ∪ {(4,6)} := by decide

lemma mem_S9f_of_mem_S12f {p : Fin 7 × Fin 7} (hp : p ∈ S12f) (h : p ≠ (2,4)) (h' : p ≠ (4,6))
    (h'' : p ≠ (2,6)) : p ∈ S9f := by
  have hmem : p ∈ S9f ∪ {(2,4), (2,6), (4,6)} := by rwa [← S12f_eq_nine_eleven]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  tauto

lemma mem_S11f_of_mem_S12f {p : Fin 7 × Fin 7} (hp : p ∈ S12f) (h : p ≠ (4,6)) :
    p ∈ S11f := by
  have hmem : p ∈ S11f ∪ {(4,6)} := by rwa [← S12f_eq_eleven_one]
  simp only [Finset.mem_union, Finset.mem_singleton] at hmem
  tauto

/-- Edge derivative as a linear functional on the tangent space at `optSeven`. -/
def rowFn (p : Fin 7 × Fin 7) : tanSub optSeven →ₗ[ℝ] ℝ where
  toFun v := edgeD optSeven v.1 p.1 p.2
  map_add' v w := by
    change edgeD optSeven (v.1 + w.1) p.1 p.2 =
      edgeD optSeven v.1 p.1 p.2 + edgeD optSeven w.1 p.1 p.2
    simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right]
    ring
  map_smul' c v := by
    change edgeD optSeven (c • v.1) p.1 p.2 = c * edgeD optSeven v.1 p.1 p.2
    simp only [edgeD, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    ring

/-- Evaluation map of the twelve coding contacts. -/
def contactEval : tanSub optSeven →ₗ[ℝ] (Edge12 → ℝ) where
  toFun v p := rowFn p.1 v
  map_add' v w := by funext p; exact (rowFn p.1).map_add v w
  map_smul' c v := by funext p; exact (rowFn p.1).map_smul c v

lemma contactEval_apply (v : tanSub optSeven) (p : Edge12) :
    contactEval v p = edgeD optSeven v.1 p.1.1 p.1.2 := rfl

/-- Rotation velocity as a tangent vector. -/
def rotL : E →ₗ[ℝ] tanSub optSeven where
  toFun a := ⟨rot optSeven a, tangent_rot optSeven a⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    simp [rot, map_add]
  map_smul' c a := by
    apply Subtype.ext
    funext i
    simp [rot, map_smul]

lemma rotL_injective : Function.Injective rotL := by
  intro a b h
  apply rot_inj optSeven_fullRank
  exact congrArg Subtype.val h

lemma range_rotL_eq_ker_contactEval :
    LinearMap.range rotL = LinearMap.ker contactEval := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    funext p
    exact edgeD_rot optSeven a p.1.1 p.1.2
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hc : ∀ i j : Fin 7, i < j → ⟪optSeven i, optSeven j⟫ = codeM →
        edgeD optSeven v.1 i j = 0 := by
      intro i j hij he
      have hp : (i,j) ∈ S12f := by
        rw [S12f_eq_C12]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, he⟩
      have h := congrFun hv ⟨(i,j), hp⟩
      simpa [contactEval, rowFn] using h
    have hr := optSeven_contact_rigid v.1 v.2 hc
    rcases hr with ⟨A, hA, hv⟩
    refine ⟨extract A, ?_⟩
    apply Subtype.ext
    funext i
    change spin (extract A) (optSeven i) = v.1 i
    rw [spin_extract hA]
    exact (hv i).symm

lemma finrank_tanSub_optSeven : Module.finrank ℝ (tanSub optSeven) = 14 := by
  have h : tanSub optSeven = LinearMap.ker (radial optSeven) := by
    ext v
    change Tangent optSeven v ↔ v ∈ LinearMap.ker (radial optSeven)
    rw [← radial_ker]
  rw [h]
  simpa using tangent_dim (X := optSeven) M517_proved.2.2.1.2

lemma finrank_ker_contactEval : Module.finrank ℝ (LinearMap.ker contactEval) = 3 := by
  rw [← range_rotL_eq_ker_contactEval]
  rw [LinearMap.finrank_range_of_inj rotL_injective]
  simp [E]

lemma finrank_range_contactEval : Module.finrank ℝ (LinearMap.range contactEval) = 11 := by
  have h := LinearMap.finrank_range_add_finrank_ker contactEval
  rw [finrank_ker_contactEval, finrank_tanSub_optSeven] at h
  omega

/-- Coefficient vector of the unique (up to scalar) relation among the twelve contact rows. -/
noncomputable def relCoeff (b x y : ℝ) (p : Edge12) : ℝ :=
  let α := 2 * b + codeM * x
  let γ := (2 * codeM + b * y) / (3 * b)
  if p.1 = (0, 1) ∨ p.1 = (0, 3) ∨ p.1 = (0, 5) then α
  else if p.1 = (2, 4) ∨ p.1 = (2, 6) ∨ p.1 = (4, 6) then γ
  else 1

lemma sum_S12_split (G : Fin 7 × Fin 7 → ℝ) :
    (∑ p : Edge12, G p.1) =
      (G (0,1) + G (0,3) + G (0,5)) +
      (G (1,2) + G (2,3) + G (3,4) + G (4,5) + G (5,6) + G (1,6)) +
      (G (2,4) + G (2,6) + G (4,6)) := by
  classical
  rw [Finset.sum_coe_sort]
  have h := List.sum_toFinset (fun p : Fin 7 × Fin 7 => G p) (l := S12list) (by decide)
  change ∑ p ∈ S12list.toFinset, G p = _
  rw [h]
  simp [S12list]
  ring

lemma sum_pair_row_values (v : tanSub optSeven) :
    (∑ p : Edge12, edgeD optSeven v.1 p.1.1 p.1.2) =
      (edgeD optSeven v.1 0 1 + edgeD optSeven v.1 0 3 + edgeD optSeven v.1 0 5) +
      (edgeD optSeven v.1 1 2 + edgeD optSeven v.1 2 3 + edgeD optSeven v.1 3 4 +
        edgeD optSeven v.1 4 5 + edgeD optSeven v.1 5 6 + edgeD optSeven v.1 1 6) +
      (edgeD optSeven v.1 2 4 + edgeD optSeven v.1 2 6 + edgeD optSeven v.1 4 6) := by
  exact sum_S12_split (fun p => edgeD optSeven v.1 p.1 p.2)


/-- Extension of `relCoeff` to all ordered pairs. -/
noncomputable def relCoeffAll (b x y : ℝ) (p : Fin 7 × Fin 7) : ℝ :=
  let α := 2 * b + codeM * x
  let γ := (2 * codeM + b * y) / (3 * b)
  if p = (0, 1) ∨ p = (0, 3) ∨ p = (0, 5) then α
  else if p = (2, 4) ∨ p = (2, 6) ∨ p = (4, 6) then γ
  else 1

lemma relCoeff_eq_all (b x y : ℝ) (p : Edge12) :
    relCoeff b x y p = relCoeffAll b x y p.1 := rfl

/-- Linear map sending coefficients to the corresponding combination of contact rows. -/
def relMap : (Edge12 → ℝ) →ₗ[ℝ] (tanSub optSeven →ₗ[ℝ] ℝ) where
  toFun c := ∑ p : Edge12, c p • rowFn p.1
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma dualMap_coord (p : Edge12) :
    contactEval.dualMap (LinearMap.proj p) = rowFn p.1 := by
  ext v
  rfl

lemma dual_eq_sum_coord (φ : Module.Dual ℝ (Edge12 → ℝ)) :
    φ = ∑ p : Edge12, φ (Pi.single p 1) • LinearMap.proj p := by
  apply LinearMap.ext
  intro c
  rw [LinearMap.pi_apply_eq_sum_univ φ c]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsingle : (fun j : Edge12 => if p = j then (1 : ℝ) else 0) = Pi.single p 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [hsingle]
  ring

lemma range_relMap_eq :
    LinearMap.range relMap = LinearMap.range contactEval.dualMap := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine ⟨∑ p : Edge12, c p • LinearMap.proj p, ?_⟩
    apply LinearMap.ext
    intro v
    have h1 : contactEval.dualMap (∑ p : Edge12, c p • LinearMap.proj p) v =
        ∑ p : Edge12, c p * edgeD optSeven v.1 p.1.1 p.1.2 := by
      simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [contactEval, rowFn]
    have h2 : relMap c v = ∑ p : Edge12, c p * edgeD optSeven v.1 p.1.1 p.1.2 := by
      simp only [relMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
        LinearMap.smul_apply, rowFn, smul_eq_mul]
    rw [h1, h2]
  · rintro _ ⟨φ, rfl⟩
    refine ⟨fun p => φ (Pi.single p 1), ?_⟩
    apply LinearMap.ext
    intro v
    have h1 : relMap (fun p => φ (Pi.single p 1)) v =
        ∑ p : Edge12, φ (Pi.single p 1) * edgeD optSeven v.1 p.1.1 p.1.2 := by
      simp only [relMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
        LinearMap.smul_apply, rowFn, smul_eq_mul]
    rw [h1]
    have h2 := congrArg (fun ψ : Module.Dual ℝ (Edge12 → ℝ) => ψ (contactEval v))
      (dual_eq_sum_coord φ)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at h2
    rw [show (contactEval.dualMap φ) v = φ (contactEval v) from rfl]
    change (∑ p : Edge12, φ (Pi.single p 1) * contactEval v p) = φ (contactEval v)
    exact h2.symm

lemma finrank_range_relMap : Module.finrank ℝ (LinearMap.range relMap) = 11 := by
  rw [range_relMap_eq]
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range contactEval]
  exact finrank_range_contactEval

lemma finrank_ker_relMap : Module.finrank ℝ (LinearMap.ker relMap) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker relMap
  rw [finrank_range_relMap] at h
  have hdom : Module.finrank ℝ (Edge12 → ℝ) = 12 := by
    rw [Module.finrank_pi, card_Edge12]
  rw [hdom] at h
  omega

lemma relCoeff_mem_ker {b x y : ℝ} (hb : 0 < b) (H : Rings optSeven codeM b x y) :
    relCoeff b x y ∈ LinearMap.ker relMap := by
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro v
  have hsum : ∑ p : Edge12, relCoeff b x y p * edgeD optSeven v.1 p.1.1 p.1.2 =
      (2 * b + codeM * x) * northRow optSeven v.1 +
      crossRow optSeven v.1 + ((2 * codeM + b * y) / (3 * b)) * lowerRow optSeven v.1 := by
    have hsplit := sum_S12_split (fun p : Fin 7 × Fin 7 =>
      relCoeffAll b x y p * edgeD optSeven v.1 p.1 p.2)
    rw [show (∑ p : Edge12, relCoeff b x y p * edgeD optSeven v.1 p.1.1 p.1.2) =
        ∑ p : Edge12, relCoeffAll b x y p.1 * edgeD optSeven v.1 p.1.1 p.1.2 by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [relCoeff_eq_all]]
    rw [hsplit]
    simp [relCoeffAll, northRow, crossRow, lowerRow]
    ring
  have h1 : relMap (relCoeff b x y) v = ∑ p : Edge12, relCoeff b x y p * edgeD optSeven v.1 p.1.1 p.1.2 := by
    simp only [relMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, rowFn, smul_eq_mul]
  rw [h1, hsum]
  have hcross := H.crossD v.2
  have hlower := H.lowerD v.2
  rw [hcross, hlower]
  field_simp [hb.ne']
  ring
  simp


lemma S9f_subset_S12f : S9f ⊆ S12f := by decide
lemma S11f_subset_S12f : S11f ⊆ S12f := by decide

/-- Extending a coefficient function by zero from a subset of `S12f`. -/
lemma sum_extend_subset {S : Finset (Fin 7 × Fin 7)} (hS : S ⊆ S12f)
    (c : {p : Fin 7 × Fin 7 // p ∈ S} → ℝ) :
    (∑ p : Edge12, (if h : p.1 ∈ S then c ⟨p.1, h⟩ else 0) • rowFn p.1) =
      ∑ p : {p : Fin 7 × Fin 7 // p ∈ S}, c p • rowFn p.1 := by
  classical
  rw [Finset.sum_coe_sort S12f (fun x : Fin 7 × Fin 7 =>
    (if h : x ∈ S then c ⟨x, h⟩ else 0) • rowFn x)]
  have hR : (∑ p : {p : Fin 7 × Fin 7 // p ∈ S}, c p • rowFn p.1) =
      ∑ x ∈ S, (if h : x ∈ S then c ⟨x, h⟩ else 0) • rowFn x := by
    rw [← Finset.sum_coe_sort S (fun x : Fin 7 × Fin 7 =>
      (if h : x ∈ S then c ⟨x, h⟩ else 0) • rowFn x)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [p.2]
  rw [hR]
  have hzero : ∑ x ∈ S12f \ S,
      ((if h : x ∈ S then c ⟨x, h⟩ else 0) • rowFn x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_sdiff] at hx
    simp [hx.2]
  rw [← Finset.sum_sdiff hS, hzero, zero_add]

/-- A subset of the twelve contact rows is independent as soon as it omits an edge
where the relation coefficient is nonzero. -/
lemma row_linearIndependent_subset {S : Finset (Fin 7 × Fin 7)} (hS : S ⊆ S12f)
    {b x y : ℝ} (hb : 0 < b) (H : Rings optSeven codeM b x y)
    (hne : ∀ p : Fin 7 × Fin 7, p ∈ S12f → relCoeffAll b x y p ≠ 0)
    {pdrop : Fin 7 × Fin 7} (hpdrop : pdrop ∈ S12f) (hnot : pdrop ∉ S) :
    LinearIndependent ℝ (fun p : {p : Fin 7 × Fin 7 // p ∈ S} => rowFn p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : Edge12 → ℝ := fun p =>
    if h : p.1 ∈ S then c ⟨p.1, h⟩ else 0
  have hc' : c' ∈ LinearMap.ker relMap := by
    rw [LinearMap.mem_ker]
    change (∑ p : Edge12, c' p • rowFn p.1) = 0
    have hsum : (∑ p : Edge12, c' p • rowFn p.1) =
        ∑ p : {p : Fin 7 × Fin 7 // p ∈ S}, c p • rowFn p.1 := by
      exact sum_extend_subset hS c
    rw [hsum]
    exact hc
  -- identify the kernel with the span of the explicit relation
  let r0 : Edge12 → ℝ := relCoeff b x y
  have hr0 : r0 ∈ LinearMap.ker relMap := relCoeff_mem_ker hb H
  have hr0ne : r0 ≠ 0 := by
    intro h0
    have hp0 : (0,1) ∈ S12f := by decide
    have := congrFun h0 ⟨(0,1), hp0⟩
    have hne0 := hne (0,1) hp0
    change relCoeff b x y ⟨(0,1), hp0⟩ = 0 at this
    exact hne0 this
  have hspan : Submodule.span ℝ {r0} = LinearMap.ker relMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hr0
    · rw [finrank_span_singleton hr0ne, finrank_ker_relMap]
  have hmem : c' ∈ Submodule.span ℝ {r0} := by rwa [hspan]
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hmem
  -- evaluate at pdrop
  have hc'drop : c' ⟨pdrop, hpdrop⟩ = 0 := by
    simp only [c']
    rw [dif_neg hnot]
  have hlam0 : lam = 0 := by
    have h := congrFun hlam ⟨pdrop, hpdrop⟩
    rw [hc'drop] at h
    change lam * r0 ⟨pdrop, hpdrop⟩ = 0 at h
    have hne0 : r0 ⟨pdrop, hpdrop⟩ ≠ 0 := hne pdrop hpdrop
    exact (mul_eq_zero.mp h).resolve_right hne0
  intro p
  have hp : p.1 ∈ S := p.2
  have h := congrFun hlam ⟨p.1, by exact hS hp⟩
  rw [hlam0, zero_smul] at h
  have hc'p : c' ⟨p.1, hS hp⟩ = c p := by
    simp only [c']
    rw [dif_pos hp]
  rw [← hc'p, ← h]
  rfl

end Sphere.Work.M529
