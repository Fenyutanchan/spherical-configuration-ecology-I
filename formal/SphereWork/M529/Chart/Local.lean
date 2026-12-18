import SphereTasks.Part1B
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter Module

namespace Sphere.Proofs
open Sphere.Tasks

namespace M130Aux

variable {n : ℕ}

lemma map_rank {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ U]
    (T : Submodule ℝ U) (f : U →ₗ[ℝ] V) :
    finrank ℝ (T.map f) + finrank ℝ (T ⊓ f.ker : Submodule ℝ U) = finrank ℝ T := by
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective T.subtype T.subtype_injective
      (f.ker.comap T.subtype)).finrank_eq,Submodule.map_comap_subtype] at h
  exact h

def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

lemma radial_ker (X v : Points n) :
    v ∈ (radial X).ker ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

lemma tangent_dim {X : Points n} (hx : Configuration X) :
    finrank ℝ (radial X).ker = 2*n := by
  have surj : Function.Surjective (radial X) := by
    intro r
    refine ⟨fun i => r i • X i,?_⟩
    funext i
    simp [radial,real_inner_smul_right,hx.2]
  have h := (radial X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at h
  simp [Points,E,finrank_pi_fintype] at h
  exact Nat.add_left_cancel (h.trans (by ring))

def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

lemma skew_spin (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def extract (A : E →ₗ[ℝ] E) : E :=
  xyz (A (xyz 0 1 0) 2) (A (xyz 0 0 1) 0) (A (xyz 1 0 0) 1)

lemma extract_spin (w : E) : extract (spin w) = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [extract,spin,xyz]

lemma spin_extract {A : E →ₗ[ℝ] E} (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) :
    spin (extract A) = A := by
  let e₀ := xyz 1 0 0
  let e₁ := xyz 0 1 0
  let e₂ := xyz 0 0 1
  have diag0 := ha e₀ e₀
  have diag1 := ha e₁ e₁
  have diag2 := ha e₂ e₂
  have h01 := ha e₀ e₁
  have h12 := ha e₁ e₂
  have h20 := ha e₂ e₀
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at diag0 diag1 diag2 h01 h12 h20
  apply LinearMap.ext
  intro x
  have h0 := ha e₀ x
  have h1 := ha e₁ x
  have h2 := ha e₂ x
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at h0 h1 h2
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin,extract,xyz]
  · linear_combination -h0 + x 0*diag0 + x 2*h20
  · linear_combination -h1 + x 1*diag1 + x 0*h01
  · linear_combination -h2 + x 2*diag2 + x 1*h12

def rot (X : Points n) : E →ₗ[ℝ] Points n where
  toFun w i := spin w (X i)
  map_add' x y := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a v := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

lemma rot_mem {X v : Points n} :
    v ∈ (rot X).range ↔ Rotational X v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨spin w,skew_spin w,fun _ => rfl⟩
  · rintro ⟨A,ha,hv⟩
    refine ⟨extract A,?_⟩
    ext i : 1
    change spin (extract A) (X i) = v i
    rw [spin_extract ha,hv]

lemma rot_inj {X : Points n} (hX : FullRank X) : Function.Injective (rot X) := by
  intro w z h
  have hs : spin w = spin z := LinearMap.ext_on_range hX (fun i => congrFun h i)
  exact (extract_spin w).symm.trans ((congrArg extract hs).trans (extract_spin z))

lemma rot_sub (X : Points n) : (rot X).range ≤ (radial X).ker := by
  intro v hv
  obtain ⟨A,ha,hv⟩ := rot_mem.mp hv
  apply (radial_ker X v).mpr
  intro i
  rw [hv]
  have ht := ha (X i) (X i)
  rw [real_inner_comm (X i)] at ht
  linarith

variable {X v : Points n}

def moment (X : Points n) : Points n →ₗ[ℝ] (E →ₗ[ℝ] ℝ) where
  toFun v :=
    { toFun := fun w => ∑ i,⟪v i,rot X w i⟫
      map_add' := by
        intro x y
        simp [inner_add_right,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [real_inner_smul_right,Finset.mul_sum] }
  map_add' v w := by
    ext x
    simp [inner_add_left,Finset.sum_add_distrib]
  map_smul' a v := by
    ext x
    simp [real_inner_smul_left,Finset.mul_sum]

def normal (X : Points n) := (radial X).ker ⊓ (moment X).ker

lemma normal_iff : v ∈ normal X ↔ normalSlice X v := by
  refine and_congr (radial_ker X v) ⟨?_,?_⟩
  · intro h w hw
    obtain ⟨u,rfl⟩ := rot_mem.mpr hw
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) u
  · intro h
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun w => h _
      (rot_mem.mp ⟨w,rfl⟩))

lemma self_zero (h : ∑ i,⟪v i,v i⟫ = 0) : v = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => real_inner_self_nonneg (x := v i))).mp h
  funext i
  exact inner_self_eq_zero.mp (hz i (Finset.mem_univ i))

lemma normal_dim (hc : Configuration X) (hx : FullRank X) :
    finrank ℝ (normal X) + 3 = 2*n := by
  let D := (moment X).comp (rot X)
  have hinj : Function.Injective D := by
    intro w z h
    have he : D (w-z) = 0 := by rw [map_sub,h,sub_self]
    have hs : rot X (w-z) = 0 := self_zero (LinearMap.congr_fun he (w-z))
    rw [map_sub] at hs
    exact rot_inj hx (sub_eq_zero.mp hs)
  have hlo : 3 ≤ finrank ℝ ((radial X).ker.map (moment X)) := by
    have he : D.range ≤ (radial X).ker.map (moment X) := by
      unfold D
      rw [LinearMap.range_comp]
      exact Submodule.map_mono (rot_sub X)
    have h := Submodule.finrank_mono he
    rw [LinearMap.finrank_range_of_inj hinj] at h
    simpa [E] using h
  have hhi := Submodule.finrank_le ((radial X).ker.map (moment X))
  rw [finrank_linearMap,finrank_self,mul_one] at hhi
  have hm : finrank ℝ ((radial X).ker.map (moment X)) = 3 :=
    le_antisymm (by simpa [E] using hhi) hlo
  have h := map_rank (radial X).ker (moment X)
  rw [hm,tangent_dim hc,add_comm] at h
  exact h

lemma shape_coordinates (hc : Configuration X) (hx : FullRank X) :
    ∃ L : Vec (2*n-3) →ₗ[ℝ] Points n,
      Function.Injective L ∧ Set.range L = {v | normalSlice X v} := by
  have h := normal_dim hc hx
  let e : Vec (2*n-3) ≃ₗ[ℝ] (normal X) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [← h,Nat.add_sub_cancel];simp [Vec])
  refine ⟨(normal X).subtype.comp e.toLinearMap,
    (normal X).subtype_injective.comp e.injective,?_⟩
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact normal_iff.mp (e z).property
  · intro hv
    let u : normal X := ⟨v,normal_iff.mpr hv⟩
    exact ⟨e.symm u,congrArg Subtype.val (e.apply_symm_apply u)⟩

-- Differentiability at the origin of the radial chart must be strict.
-- Work directly with the first order remainders of sine and cosine.
def dir (v : E) := ‖v‖⁻¹ • v

lemma dir_norm (v : E) : ‖dir v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [dir,h]
  simp [dir,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma dir_eq (v : E) : ‖v‖ • dir v = v := by
  by_cases h : v = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma dir_sub (u v : E) : ‖v‖ * ‖dir u - dir v‖ ≤ 2 * ‖u-v‖ := by
  have he : ‖v‖ • (dir u - dir v) = (‖v‖ - ‖u‖) • dir u + (u-v) := by
    rw [smul_sub,sub_smul,dir_eq,dir_eq]
    module
  have hh : ‖v‖ * ‖dir u - dir v‖ = ‖‖v‖ • (dir u - dir v)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg v)]
  rw [hh,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hh := mul_le_of_le_one_right (norm_nonneg (‖v‖ - ‖u‖)) (dir_norm u)
  rw [Real.norm_eq_abs] at hh ⊢
  have he' := abs_norm_sub_norm_le v u
  rw [norm_sub_rev v u] at he'
  linarith

def point (x v : E) := Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v

lemma point_zero (x : E) : point x 0 = x := by simp [point]

lemma point_remainder (x v : E) :
    point x v - v = Real.cos ‖v‖ • x + (Real.sin ‖v‖ - ‖v‖) • dir v := by
  rw [sub_smul,dir_eq,point,div_eq_mul_inv,mul_smul,← add_sub_assoc]
  rfl

lemma small_lip (f : ℝ → ℝ) (hf : HasStrictDerivAt f 0 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ‖f p.1 - f p.2‖ ≤ c * ‖p.1 - p.2‖ := by
  have h := hf.hasStrictFDerivAt
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at h
  simpa using h hc

lemma point_deriv (x : E) (hx : ‖x‖ = 1) :
    HasStrictFDerivAt (point x) (ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h : 0 < c / 4 := by positivity
  have hcos : HasStrictDerivAt Real.cos 0 0 := by simpa using Real.hasStrictDerivAt_cos 0
  let g (r : ℝ) := Real.sin r - r
  have hsin : HasStrictDerivAt g 0 0 := by
    simpa [g,Pi.sub_def] using (Real.hasStrictDerivAt_sin 0).sub (hasStrictDerivAt_id (𝕜 := ℝ) 0)
  have hn : Tendsto (fun p : E × E => (‖p.1‖,‖p.2‖)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using (continuous_fst.norm.prodMk continuous_snd.norm).tendsto ((0:E),(0:E))
  have hz : Tendsto (fun p : E × E => (‖p.2‖,(0:ℝ))) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using (continuous_snd.norm.prodMk (continuous_const (y := (0:ℝ)))).tendsto ((0:E),(0:E))
  filter_upwards [hn.eventually (small_lip _ hcos h),hn.eventually (small_lip g hsin h),
    hz.eventually (small_lip g hsin h)] with p h₁ h₂ h₃
  rcases p with ⟨u,v⟩
  have he : point x u - point x v - (u-v) =
      (Real.cos ‖u‖ - Real.cos ‖v‖) • x +
      ((g ‖u‖ - g ‖v‖) • dir u + g ‖v‖ • (dir u - dir v)) := by
    rw [sub_sub_sub_comm,point_remainder,point_remainder]
    unfold g
    module
  change ‖point x u - point x v - (u-v)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul,hx,mul_one]
  have hh : ‖‖u‖ - ‖v‖‖ ≤ ‖u-v‖ := by rw [Real.norm_eq_abs];exact abs_norm_sub_norm_le _ _
  have e₁ := h₁.trans (mul_le_mul_of_nonneg_left hh h.le)
  have e₂ := (mul_le_of_le_one_right (norm_nonneg (g ‖u‖ - g ‖v‖)) (dir_norm u)).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hh h.le))
  have hg0 : g 0 = 0 := by simp [g]
  simp only [hg0,sub_zero,Real.norm_of_nonneg (norm_nonneg v)] at h₃
  have e₃ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg (dir u - dir v))
  have e₄ := mul_le_mul_of_nonneg_left (dir_sub u v) h.le
  dsimp only at *
  linarith

lemma point_norm {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x,v⟫ = 0) : ‖point x v‖ = 1 := by
  by_cases h : v = 0
  · rwa [h,point_zero]
  have hn := norm_ne_zero_iff.mpr h
  have hs : ‖point x v‖^2 = 1 := by
    rw [point,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hv,
      norm_smul,norm_smul,hx,mul_one,mul_zero,mul_zero,mul_zero,add_zero,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,sq_abs,div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn),add_comm]
    exact Real.sin_sq_add_cos_sq _
  nlinarith [norm_nonneg (point x v)]

lemma onSlice_eq (X v : Points n) (i : Fin n) : onSlice X v i = point (X i) (v i) := by
  simp [onSlice,sphericalPath,point]

abbrev Mat := E →L[ℝ] E

def spinM : E →ₗ[ℝ] Mat where
  toFun w := (spin w).toContinuousLinearMap
  map_add' w z := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a w := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

def spinL := spinM.toContinuousLinearMap

def adj : Mat →L[ℝ] Mat :=
  (ContinuousLinearMap.adjoint : Mat ≃ₗᵢ[ℝ] Mat).toContinuousLinearEquiv.toContinuousLinearMap

lemma adj_inner (A : Mat) (x y : E) : ⟪adj A x,y⟫ = ⟪x,A y⟫ :=
  ContinuousLinearMap.adjoint_inner_left A y x

lemma adj_right (A : Mat) (x y : E) : ⟪x,adj A y⟫ = ⟪A x,y⟫ :=
  ContinuousLinearMap.adjoint_inner_right A x y

lemma split_skew (A : Mat) (w : E) (h : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (he : A + spinL w = 0) : A = 0 ∧ w = 0 := by
  have hz : spin w = 0 := by
    apply LinearMap.ext
    intro x
    have ht (y : E) : A y + spin w y = 0 :=
      congrArg (fun B : Mat => B y) he
    have h1 := h x (spin w x)
    have h2 := skew_spin w x (spin w x)
    rw [eq_neg_of_add_eq_zero_left (ht x),eq_neg_of_add_eq_zero_left (ht _),
      inner_neg_left,inner_neg_right] at h1
    exact inner_self_eq_zero.mp (by change ⟪spin w x,spin w x⟫ = 0;linarith)
  have hw : w = 0 := by
    rw [← extract_spin w,hz]
    simp [extract,xyz]
  rw [hw,map_zero,add_zero] at he
  exact ⟨he,hw⟩

-- Keep the rotation as a free matrix rather than a three-angle chart.
-- The symmetric part of the last equation imposes orthogonality and a
-- dummy spin variable fills its three missing skew components.
abbrev Dom (n : ℕ) := Mat × Vec (2*n-3) × Vec n × E
abbrev Cod (n : ℕ) := Points n × Mat
abbrev BasisMap (n : ℕ) := Vec (2*n-3) →ₗ[ℝ] Points n

def Q (u : Dom n) : Mat := 1 + u.1

def chart (X : Points n) (L : BasisMap n) (u : Dom n) : Cod n :=
  (fun i => Q u ((1+u.2.2.1 i) • point (X i) (L u.2.1 i)),
    (adj (Q u)).comp (Q u) - 1 + spinL u.2.2.2)

lemma adj_one : adj 1 = 1 := ContinuousLinearMap.adjoint_one

lemma Q_zero : Q (0 : Dom n) = 1 := by simp [Q]

lemma chart_zero (X : Points n) (L : BasisMap n) : chart X L 0 = (X,0) := by
  simp [chart,Q_zero,adj_one,point_zero]
  exact sub_self (1 : Mat)

def fstM : Dom n →L[ℝ] Mat := ContinuousLinearMap.fst ℝ _ _
def coord : Dom n →L[ℝ] Vec (2*n-3) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def scale : Dom n →L[ℝ] Vec n :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def aux : Dom n →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

lemma Q_deriv : HasStrictFDerivAt (@Q n) fstM 0 :=
  fstM.hasStrictFDerivAt.const_add 1

lemma chart_deriv_1 (hc : Configuration X) (L : BasisMap n) (i : Fin n) :
    ∃ H : Dom n →L[ℝ] E, HasStrictFDerivAt (fun u => (chart X L u).1 i) H 0 ∧
      ∀ u,H u = L u.2.1 i + u.2.2.1 i • X i + u.1 (X i) := by
  let S : Dom n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp scale
  let V : Dom n →L[ℝ] E :=
    (ContinuousLinearMap.proj i).comp (L.toContinuousLinearMap.comp coord)
  have hv : HasStrictFDerivAt (point (X i)) (ContinuousLinearMap.id ℝ E) (V 0) := by
    rw [map_zero]
    exact point_deriv _ (hc.2 i)
  have h := (Q_deriv (n := n)).clm_apply ((S.hasStrictFDerivAt.const_add 1).smul
    (hv.comp (0 : Dom n) V.hasStrictFDerivAt))
  refine ⟨_,h,fun u => ?_⟩
  simp only [Q_zero,map_zero,point_zero,add_zero,one_smul,
    add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,one_apply_eq_self,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.flip_apply]
  change V u + S u • X i + fstM u ((1 + S 0) • point (X i) (V 0)) = _
  rw [map_zero,map_zero,add_zero,point_zero,one_smul]
  rfl

lemma chart_deriv_2 (X : Points n) (L : BasisMap n) :
    ∃ H : Dom n →L[ℝ] Mat, HasStrictFDerivAt (fun u => (chart X L u).2) H 0 ∧
      ∀ u,H u = u.1 + adj u.1 + spinL u.2.2.2 := by
  have h := ((adj.hasStrictFDerivAt.comp (0 : Dom n) Q_deriv).clm_comp
    Q_deriv).sub_const (1 : Mat)
  have h' := h.add (spinL.hasStrictFDerivAt.comp (0 : Dom n) aux.hasStrictFDerivAt)
  refine ⟨_,h',fun u => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  simp only [Q_zero,adj_one,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,one_apply_eq_self]
  rfl

lemma chart_deriv (hc : Configuration X) (L : BasisMap n) :
    ∃ H : Dom n →L[ℝ] Cod n, HasStrictFDerivAt (chart X L) H 0 ∧
      (∀ u i,(H u).1 i = L u.2.1 i + u.2.2.1 i • X i + u.1 (X i)) ∧
      ∀ u,(H u).2 = u.1 + adj u.1 + spinL u.2.2.2 := by
  choose F hf ef using chart_deriv_1 hc L
  obtain ⟨G,hg,eg⟩ := chart_deriv_2 X L
  have h : HasStrictFDerivAt (fun u => (chart X L u).1) (ContinuousLinearMap.pi F) 0 :=
    (hasStrictFDerivAt_pi (φ := fun i u => (chart X L u).1 i)).mpr hf
  exact ⟨_,h.prodMk hg,fun u i => ef i u,eg⟩

variable {L : BasisMap n}

lemma chart_linear_zero (hc : Configuration X) (hx : FullRank X)
    (hl : Function.Injective L) (hn : ∀ z,normalSlice X (L z))
    (u : Dom n)
    (h : ∀ i,L u.2.1 i + u.2.2.1 i • X i + u.1 (X i) = 0)
    (he : u.1 + adj u.1 + spinL u.2.2.2 = 0) : u = 0 := by
  have hsym (x y : E) : ⟪(u.1 + adj u.1) x,y⟫ = ⟪x,(u.1 + adj u.1) y⟫ := by
    rw [add_apply,add_apply,
      inner_add_left,inner_add_right,adj_inner,adj_right,add_comm]
  obtain ⟨ha,hw⟩ := split_skew _ _ hsym he
  have hs (x y : E) : ⟪u.1 x,y⟫ + ⟪x,u.1 y⟫ = 0 := by
    rw [← adj_inner,← inner_add_left,← add_apply,ha]
    simp
  have hr : u.2.2.1 = 0 := by
    funext i
    have h₁ := hs (X i) (X i)
    rw [real_inner_comm (X i)] at h₁
    have h₂ := congrArg (fun y : E => ⟪X i,y⟫) (h i)
    simp only [inner_add_right,(hn _).1 i,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hc.2 i,inner_zero_right] at h₂
    change u.2.2.1 i = 0
    linarith
  have hrot : Rotational X (L u.2.1) := by
    refine ⟨-u.1.toLinearMap,?_,fun i => ?_⟩
    · intro x y
      change ⟪-u.1 x,y⟫ + ⟪x,-u.1 y⟫ = 0
      rw [inner_neg_left,inner_neg_right,← neg_add,hs,neg_zero]
    · have hi := h i
      rw [hr,Pi.zero_apply,zero_smul,add_zero] at hi
      exact eq_neg_of_add_eq_zero_left hi
  have hv := self_zero ((hn _).2 _ hrot)
  have hz : u.2.1 = 0 := hl (hv.trans (map_zero L).symm)
  have hm : u.1 = 0 := by
    have hh : u.1.toLinearMap = 0 := LinearMap.ext_on_range hx (fun i => by
      have hi := h i
      rw [hr,Pi.zero_apply,zero_smul,add_zero,hv,Pi.zero_apply,zero_add] at hi
      exact hi)
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun hh x
  exact Prod.ext hm (Prod.ext hz (Prod.ext hr hw))

lemma inverse_chart (hc : Configuration X) (hx : FullRank X)
    (hl : Function.Injective L) (hn : ∀ z,normalSlice X (L z)) :
    ∃ e : Dom n ≃L[ℝ] Cod n, HasStrictFDerivAt (chart X L) (e : Dom n →L[ℝ] Cod n) 0 := by
  obtain ⟨H,hH,hf,hg⟩ := chart_deriv hc L
  have hi : Function.Injective H := by
    intro x y h
    have hz : H (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (chart_linear_zero hc hx hl hn (x-y)
      (fun i => by rw [← hf,hz];rfl) (by rw [← hg,hz];rfl))
  have hd : finrank ℝ (Dom n) = finrank ℝ (Cod n) := by
    have h := normal_dim hc hx
    simp only [Dom,Cod,finrank_prod,Vec,finrank_pi,Points,finrank_pi_fintype,
      Fintype.card_fin]
    have hE : finrank ℝ E = 3 := by simp [E]
    simp [hE]
    omega
  have hs : Function.Surjective H :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := H.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,hH⟩

lemma orthogonal (A : Mat) (w : E) (h : (adj A).comp A - 1 + spinL w = 0) :
    ∃ R : O,∀ x,R x = A x := by
  have hs (x y : E) : ⟪((adj A).comp A - 1) x,y⟫ = ⟪x,((adj A).comp A - 1) y⟫ := by
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      one_apply_eq_self,inner_sub_left,inner_sub_right,adj_inner]
    rw [adj_right]
  have he := sub_eq_zero.mp (split_skew _ _ hs h).1
  have hn (x : E) : ‖A x‖ = ‖x‖ := by
    have ht : ⟪A x,A x⟫ = ⟪x,x⟫ := by
      rw [← adj_inner]
      change ⟪(adj A).comp A x,x⟫ = _
      rw [he,one_apply_eq_self]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ht
    nlinarith [norm_nonneg (A x),norm_nonneg x]
  let R : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap,hn⟩
  have hr : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := R.toLinearMap)).mp R.injective
  exact ⟨LinearIsometryEquiv.ofSurjective R hr,fun _ => rfl⟩

def matrix (R : O) : Mat := R.toContinuousLinearEquiv.toContinuousLinearMap

lemma orth_matrix (R : O) : (adj (matrix R)).comp (matrix R) = 1 := by
  have he : adj (matrix R) = matrix R.symm := R.adjoint_eq_symm
  rw [he]
  exact ContinuousLinearMap.ext fun x => R.symm_apply_apply x

abbrev Params (n : ℕ) := O × Vec (2*n-3)

def enc (p : Params n) : Dom n := (matrix p.1 - 1,p.2,0,0)

lemma enc_inj : Function.Injective (@enc n) := by
  intro p q h
  have h1 : matrix p.1 - 1 = matrix q.1 - 1 := congrArg Prod.fst h
  have h2 : p.2 = q.2 := congrArg (fun z : Dom n => z.2.1) h
  refine Prod.ext (LinearIsometryEquiv.ext fun x => ?_) h2
  exact congrArg (fun A : Mat => A x) (sub_left_inj.mp h1)

def good (X Y : Points n) (L : BasisMap n) (r : ℝ) (p : Params n) : Prop :=
  ‖p.2‖ < r ∧ (∀ x, ‖x‖ = 1 → dist (p.1 x) x < r) ∧
    ∀ i,Y i = p.1 (onSlice X (L p.2) i)

variable {Y : Points n} {r : ℝ} {p : Params n}

lemma chart_enc (h : good X Y L r p) : chart X L (enc p) = (Y,0) := by
  have hq : Q (enc p) = matrix p.1 := by rw [Q,enc];simp
  rw [chart,hq,orth_matrix]
  refine Prod.ext (funext fun i => ?_) ?_
  · have hi := h.2.2 i
    rw [onSlice_eq] at hi
    simp only [enc,Pi.zero_apply,add_zero,one_smul]
    exact hi.symm
  · simp [enc]

lemma enc_norm (hr : 0 < r) (h : good X Y L r p) : ‖enc p‖ ≤ r := by
  have hu : ‖matrix p.1 - 1‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hr.le
    intro x hx
    have hh := h.2.1 x hx
    rw [dist_eq_norm] at hh
    exact hh.le
  simp only [enc,Prod.norm_def,max_le_iff,norm_zero]
  exact ⟨hu,h.1.le,hr.le,hr.le⟩

lemma decode (hc : Configuration X) (hn : ∀ z,normalSlice X (L z)) (hy : Configuration Y)
    (hr : r ≤ 1) {u : Dom n} (hu : ‖u‖ < r) (he : chart X L u = (Y,0)) :
    ∃ p : Params n,good X Y L r p := by
  obtain ⟨R,hR⟩ := orthogonal (Q u) u.2.2.2 (congrArg Prod.snd he)
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at hu
  simp only [max_lt_iff] at hu
  refine ⟨(R,u.2.1),hu.2.1,?_,?_⟩
  · intro x hx
    change dist (R x) x < r
    rw [dist_eq_norm,hR,Q,add_apply,one_apply_eq_self,
      add_sub_cancel_left]
    exact (u.1.le_opNorm x).trans_lt (by rw [hx,mul_one];exact hu.1)
  intro i
  have hi : Q u ((1+u.2.2.1 i) • point (X i) (L u.2.1 i)) = Y i :=
    congrFun (congrArg Prod.fst he) i
  rw [← hR] at hi
  have hpos : 0 < 1 + u.2.2.1 i := by
    have hh : ‖u.2.2.1 i‖ < 1 := (norm_le_pi_norm _ i).trans_lt (hu.2.2.1.trans_le hr)
    rw [Real.norm_eq_abs,abs_lt] at hh
    linarith [hh.1]
  have hlen := congrArg norm hi
  rw [R.norm_map,norm_smul,point_norm (hc.2 i) ((hn _).1 i),hy.2 i,mul_one,
    Real.norm_of_nonneg hpos.le] at hlen
  rw [hlen,one_smul] at hi
  rw [onSlice_eq]
  exact hi.symm

lemma local_chart (hc : Configuration X) (hx : FullRank X)
    (hl : Function.Injective L) (hn : ∀ z,normalSlice X (L z)) :
    ∃ r δ : ℝ,0 < r ∧ 0 < δ ∧ ∀ Y : Points n,Configuration Y → dist X Y < δ →
      ∃! p : Params n,good X Y L r p := by
  obtain ⟨e,h⟩ := inverse_chart hc hx hl hn
  obtain ⟨ρ,hρ,hleft⟩ := Metric.eventually_nhds_iff.mp h.eventually_left_inverse
  let r := min (ρ/2) 1
  have hr : 0 < r := lt_min (half_pos hρ) zero_lt_one
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have near : ∀ᶠ z : Cod n in 𝓝 (chart X L 0),
      ∃ u,‖u‖ < r ∧ chart X L u = z := by
    rw [← h.map_nhds_eq_of_equiv,eventually_map]
    filter_upwards [Metric.ball_mem_nhds (0 : Dom n) hr] with u hu
    exact ⟨u,by simpa using hu,rfl⟩
  rw [chart_zero] at near
  have ht : Tendsto (fun Y : Points n => (Y,(0 : Mat))) (𝓝 X) (𝓝 (X,0)) :=
    (continuous_id.prodMk continuous_const).tendsto X
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (ht.eventually near)
  refine ⟨r,δ,hr,hδ,fun Y hy hd => ?_⟩
  obtain ⟨u,hu,he⟩ := hnear (y := Y) (by rwa [dist_comm])
  obtain ⟨p,hp⟩ := decode hc hn hy (min_le_right _ _) hu he
  refine ⟨p,hp,fun q hq => enc_inj ?_⟩
  have hl' (z : Params n) (hz : good X Y L r z) :
      h.localInverse (chart X L) e 0 (Y,0) = enc z := by
    have hm : dist (enc z) 0 < ρ := by
      rw [dist_zero_right]
      exact (enc_norm hr hz).trans_lt hrρ
    simpa only [chart_enc hz] using hleft hm
  exact (hl' q hq).symm.trans (hl' p hp)

end M130Aux

open M130Aux

theorem verifiedM130 (hM129 : M129) : M130 := by
  intro n X hc hx
  obtain ⟨L,hl,he⟩ := shape_coordinates hc hx
  have hn (z) : normalSlice X (L z) := by
    change L z ∈ {v | normalSlice X v}
    rw [← he]
    exact ⟨z,rfl⟩
  obtain ⟨r,δ,hr,hδ,h⟩ := local_chart hc hx hl hn
  exact ⟨L,r,δ,hl,he,hr,hδ,h⟩

end Sphere.Proofs
