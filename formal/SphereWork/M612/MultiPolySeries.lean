import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Operator.Prod

noncomputable section
open scoped Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M1

/-- Multi-indices of total degree `M` in `n` variables. -/
def multiIndices (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
    (fun α => ∑ i, α i = M)

lemma mem_multiIndices {n M : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndices n M ↔ (∀ i, α i ≤ M) ∧ ∑ i, α i = M := by
  simp [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

/-- A canonical enumeration of the `M` slots determined by a multi-index. -/
noncomputable def canonicalEquiv (n : ℕ) (α : Fin n → ℕ) (M : ℕ)
    (hα : ∑ i, α i = M) :
    (Σ i : Fin n, Fin (α i)) ≃ Fin M :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simp [hα])

noncomputable def canonicalMap (n : ℕ) (α : Fin n → ℕ) (M : ℕ)
    (hα : ∑ i, α i = M) : Fin M → Fin n :=
  fun k => (canonicalEquiv n α M hα).symm k |>.1

lemma canonicalMap_prod (n : ℕ) (α : Fin n → ℕ) (M : ℕ)
    (hα : ∑ i, α i = M) (x : Fin n → ℝ) :
    ∏ k : Fin M, x (canonicalMap n α M hα k) = ∏ i, x i ^ α i := by
  have h1 : ∏ k : Fin M, x (canonicalMap n α M hα k) =
      ∏ p : (Σ i : Fin n, Fin (α i)), x p.1 := by
    rw [Fintype.prod_equiv (canonicalEquiv n α M hα).symm
      (fun k : Fin M => x (canonicalMap n α M hα k))
      (fun p : (Σ i : Fin n, Fin (α i)) => x p.1)]
    intro k
    rfl
  rw [h1, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.prod_const]

/-- The monomial multilinear map attached to a slot map `g : Fin M → Fin n`. -/
def monoMap (n M : ℕ) (g : Fin M → Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin M => Fin n → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ).compContinuousLinearMap
    (fun k => (ContinuousLinearMap.proj (g k) : (Fin n → ℝ) →L[ℝ] ℝ))

lemma monoMap_apply_diag (n M : ℕ) (g : Fin M → Fin n) (x : Fin n → ℝ) :
    monoMap n M g (fun _ : Fin M => x) = ∏ k : Fin M, x (g k) := by
  simp only [monoMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i hi
  rfl

lemma monoMap_norm_le (n M : ℕ) (g : Fin M → Fin n) :
    ‖monoMap n M g‖ ≤ 1 := by
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ‖ = 1 :=
    ContinuousMultilinearMap.norm_mkPiAlgebraFin
  have hproj : ∀ k : Fin M,
      ‖(ContinuousLinearMap.proj (g k) : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    intro k
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
    change ‖x (g k)‖ ≤ 1 * ‖x‖
    simpa using norm_le_pi_norm x (g k)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [hmk, one_mul]
  have hprod : ∏ k : Fin M,
      ‖(ContinuousLinearMap.proj (g k) : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    classical
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 := hproj a
        have hsa : 0 ≤ ∏ k ∈ s,
            ‖(ContinuousLinearMap.proj (g k) : (Fin n → ℝ) →L[ℝ] ℝ)‖ :=
          Finset.prod_nonneg (fun _ _ => norm_nonneg _)
        have ha0 : 0 ≤ ‖(ContinuousLinearMap.proj (g a) : (Fin n → ℝ) →L[ℝ] ℝ)‖ :=
          norm_nonneg _
        nlinarith
  simpa using hprod

/-- The formal multilinear series of total degree `M` associated to coefficients `c`. -/
noncomputable def series (n : ℕ) (c : (Fin n → ℕ) → ℝ) (M : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin M => Fin n → ℝ) ℝ :=
  ∑ α ∈ multiIndices n M,
    if hα : ∑ i, α i = M then
      c α • monoMap n M (canonicalMap n α M hα)
    else 0

lemma series_apply_diag (n : ℕ) (c : (Fin n → ℕ) → ℝ) (M : ℕ) (x : Fin n → ℝ) :
    series n c M (fun _ : Fin M => x) =
      ∑ α ∈ multiIndices n M, c α * ∏ i, x i ^ α i := by
  simp only [series, ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α hαmem
  have hα := (mem_multiIndices.mp hαmem).2
  rw [dif_pos hα, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    monoMap_apply_diag, canonicalMap_prod]

lemma multiIndices_card_le (n M : ℕ) :
    (multiIndices n M).card ≤ (M + 1) ^ n := by
  calc (multiIndices n M).card
      ≤ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).card :=
        Finset.card_filter_le _ _
    _ = ∏ _i : Fin n, (Finset.range (M + 1)).card := Fintype.card_piFinset _
    _ = (M + 1) ^ n := by simp

lemma fourVar_growth : ∀ M : ℕ, ((M + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ M := by
  intro M
  induction M with
  | zero => norm_num
  | succ k ih =>
      have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have h2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        rw [hk2, hk1]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      calc ((k + 1 + 1 : ℕ) : ℝ) ^ 4
          = ((k + 2 : ℕ) : ℝ) ^ 4 := by push_cast; ring
        _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
        _ = 16 * ((k + 1 : ℕ) : ℝ) ^ 4 := by ring
        _ ≤ 16 * (16 : ℝ) ^ k := by gcongr
        _ = (16 : ℝ) ^ (k + 1) := by rw [pow_succ']

/-- Analyticity of a four-variable power series with exponentially bounded coefficients. -/
theorem analyticAt_of_fourVarSeries
    (c : (Fin 4 → ℕ) → ℝ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ α : Fin 4 → ℕ,
      |c α| ≤ C * R ^ (-(∑ i, α i : ℤ))) :
    ∃ F : (Fin 4 → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ x : Fin 4 → ℝ, ‖x‖ < R / 64 →
        F x = ∑' M : ℕ,
          ∑ α ∈ multiIndices 4 M, c α * ∏ i, x i ^ α i := by
  let p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ := series 4 c
  have hnorm : ∀ M : ℕ, ‖p M‖ ≤ C * (16 / R) ^ M := by
    intro M
    have hterm : ∀ α ∈ multiIndices 4 M,
        ‖(if hα : ∑ i, α i = M then
            c α • monoMap 4 M (canonicalMap 4 α M hα) else 0)‖ ≤
          C * R ^ (-(M : ℤ)) := by
      intro α hαmem
      have hα := (mem_multiIndices.mp hαmem).2
      rw [dif_pos hα]
      have hmono := monoMap_norm_le 4 M (canonicalMap 4 α M hα)
      have hsumz : (∑ i : Fin 4, ((α i : ℕ) : ℤ)) = (M : ℤ) := by
        rw [← Nat.cast_sum, hα]
      have hc := hbound α
      rw [hsumz] at hc
      calc ‖c α • monoMap 4 M (canonicalMap 4 α M hα)‖
          = |c α| * ‖monoMap 4 M (canonicalMap 4 α M hα)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |c α| * 1 := by gcongr
        _ = |c α| := by ring
        _ ≤ C * R ^ (-(M : ℤ)) := hc
    have hcard := multiIndices_card_le 4 M
    have hcardR : ((multiIndices 4 M).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hcard
    have hgeom : ((M + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ M := fourVar_growth M
    calc ‖p M‖
        ≤ ∑ α ∈ multiIndices 4 M,
            ‖(if hα : ∑ i, α i = M then
                c α • monoMap 4 M (canonicalMap 4 α M hα) else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α ∈ multiIndices 4 M, C * R ^ (-(M : ℤ)) :=
          Finset.sum_le_sum hterm
      _ = ((multiIndices 4 M).card : ℝ) * (C * R ^ (-(M : ℤ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M + 1 : ℕ) : ℝ) ^ 4 * (C * R ^ (-(M : ℤ))) := by
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ ≤ (16 : ℝ) ^ M * (C * R ^ (-(M : ℤ))) := by
          exact mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = C * (16 / R) ^ M := by
          have hpow : R ^ (-(M : ℤ)) = (R ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
          rw [hpow, div_pow]
          field_simp [hR.ne']
  have hle_pow : ∀ M : ℕ, (M + 1 : ℝ) ≤ (4 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => norm_num
    | succ n ih =>
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        push_cast
        nlinarith
  have hnorm64 : ∀ M : ℕ, ‖p M‖ ≤ C * (16 / R) ^ M := hnorm
  have hratio16 : (16 / R) * (R / 64) = 1 / 4 := by
    field_simp [hR.ne']; ring
  have hs : Summable fun M : ℕ => ‖p M‖ * (R / 64) ^ M := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun M => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
        (by norm_num : (1/4 : ℝ) < 1)).mul_left C)
    calc ‖p M‖ * (R / 64) ^ M
        ≤ (C * (16 / R) ^ M) * (R / 64) ^ M :=
            mul_le_mul_of_nonneg_right (hnorm64 M) (by positivity)
      _ = C * ((16 / R) * (R / 64)) ^ M := by
            rw [mul_pow, mul_assoc]
      _ = C * (1 / 4 : ℝ) ^ M := by rw [hratio16]
  let r : NNReal := ⟨R / 64, by positivity⟩
  have hrpos : 0 < (r : ℝ) := by change 0 < R / 64; positivity
  have hrad : (↑r : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hs
  have hradpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hrpos) hrad
  refine ⟨p.sum, (FormalMultilinearSeries.hasFPowerSeriesOnBall p hradpos).analyticAt, ?_⟩
  intro x hx
  show p.sum x = _
  rw [show p.sum x = ∑' M : ℕ, p M (fun _ : Fin M => x) from rfl]
  apply tsum_congr
  intro M
  exact series_apply_diag 4 c M x


/-- The explicit four-variable series determined by the coefficient family `c`. -/
def fourVarSeries (c : (Fin 4 → ℕ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑' M : ℕ, ∑ α ∈ multiIndices 4 M, c α * ∏ i, x i ^ α i

theorem analyticAt_fourVarSeries
    (c : (Fin 4 → ℕ) → ℝ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ α : Fin 4 → ℕ,
      |c α| ≤ C * R ^ (-(∑ i, α i : ℤ))) :
    AnalyticAt ℝ (fourVarSeries c) 0 := by
  obtain ⟨F, hF, hEq⟩ := analyticAt_of_fourVarSeries c hC hR hbound
  refine hF.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) (by positivity : 0 < R / 64)] with x hx
  exact hEq x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)


/-- Standard basis vector of `Fin m → ℝ`. -/
def stdBasis (m : ℕ) (i : Fin m) : Fin m → ℝ := Pi.single i (1 : ℝ)

lemma sum_smul_stdBasis {m : ℕ} (x : Fin m → ℝ) :
    (∑ i : Fin m, x i • stdBasis m i) = x := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, stdBasis, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    simp [Ne.symm hbj]
  · intro hj
    simp at hj

/-- The fibre-count multi-index of a slot map. -/
def countFn (m n : ℕ) (g : Fin n → Fin m) : Fin m → ℕ :=
  fun i => (Finset.univ.filter (fun k : Fin n => g k = i)).card

/-- Coefficients of the monomial expansion of a continuous multilinear form. -/
def diagCoeffFin (m n : ℕ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin m → ℝ)) ℝ)
    (α : Fin m → ℕ) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
    D (fun k => stdBasis m (g k))

/-- Full monomial expansion of a continuous multilinear form on `Fin m → ℝ`
evaluated on the diagonal. -/
lemma diag_expand_fin {m n : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin m → ℝ)) ℝ)
    (x : Fin m → ℝ) :
    D (fun _ : Fin n => x) =
      ∑ α ∈ multiIndices m n,
        diagCoeffFin m n D α * ∏ i, x i ^ α i := by
  classical
  have hsum : (fun _ : Fin n => x) =
      fun k : Fin n => ∑ i : Fin m, x i • stdBasis m i := by
    funext k
    exact (sum_smul_stdBasis x).symm
  rw [hsum, D.map_sum_finset
    (g := fun (_ : Fin n) (i : Fin m) => x i • stdBasis m i)
    (A := fun _ : Fin n => Finset.univ)]
  rw [Fintype.piFinset_univ]
  have hprod_fiber : ∀ g : Fin n → Fin m,
      (∏ k : Fin n, x (g k)) = ∏ i : Fin m, x i ^ countFn m n g i := by
    intro g
    rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) g (fun i => x i)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.prod_const]
    rfl
  have hterm : ∀ g : Fin n → Fin m,
      D (fun k => x (g k) • stdBasis m (g k)) =
        (∏ i : Fin m, x i ^ countFn m n g i) *
          D (fun k => stdBasis m (g k)) := by
    intro g
    rw [D.map_smul_univ, smul_eq_mul, hprod_fiber g]
  have hstep : (∑ g : Fin n → Fin m,
        D (fun k => x (g k) • stdBasis m (g k))) =
      ∑ g : Fin n → Fin m,
        (∏ i : Fin m, x i ^ countFn m n g i) *
          D (fun k => stdBasis m (g k)) := by
    apply Finset.sum_congr rfl
    intro g hg
    exact hterm g
  rw [hstep]
  have hmap : ∀ g ∈ (Finset.univ : Finset (Fin n → Fin m)),
      countFn m n g ∈ multiIndices m n := by
    intro g hg
    rw [mem_multiIndices]
    constructor
    · intro i
      exact (Finset.card_filter_le _ _).trans (by simp)
    · have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (f := g)
        (t := (Finset.univ : Finset (Fin m)))
        (by intro x hx; simp)
      simpa [countFn] using h.symm
  rw [← Finset.sum_fiberwise_of_maps_to hmap
    (fun g : Fin n → Fin m =>
      (∏ i : Fin m, x i ^ countFn m n g i) * D (fun k => stdBasis m (g k)))]
  apply Finset.sum_congr rfl
  intro α hα
  have hconst : ∀ g ∈ (Finset.univ : Finset (Fin n → Fin m)).filter
        (fun g => countFn m n g = α),
      (∏ i : Fin m, x i ^ countFn m n g i) * D (fun k => stdBasis m (g k)) =
        (∏ i : Fin m, x i ^ α i) * D (fun k => stdBasis m (g k)) := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    rw [hg']
  have hdiag : diagCoeffFin m n D α =
      ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
        D (fun k => stdBasis m (g k)) := rfl
  rw [hdiag, Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  exact mul_comm _ _

end Sphere.Work.M612.M1
