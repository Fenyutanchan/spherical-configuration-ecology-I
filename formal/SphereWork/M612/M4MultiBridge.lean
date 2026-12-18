import SphereWork.M612.MultiPolySeries

noncomputable section
open scoped Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M4
open Sphere.Work.M612.M1

lemma norm_stdBasis {m : ℕ} (i : Fin m) : ‖stdBasis m i‖ = 1 := by
  simpa [stdBasis] using (Pi.norm_single (G := fun _ : Fin m => ℝ) (i := i) (y := (1 : ℝ)))

/-- Crude bound on the monomial coefficients of a continuous multilinear form. -/
lemma abs_diagCoeffFin_le (m n : ℕ) (D : ContinuousMultilinearMap ℝ
    (fun _ : Fin n => (Fin m → ℝ)) ℝ) (α : Fin m → ℕ) :
    |diagCoeffFin m n D α| ≤ (m : ℝ) ^ n * ‖D‖ := by
  unfold diagCoeffFin
  have h1 : |∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
      D (fun k => stdBasis m (g k))| ≤
      ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
        ‖D (fun k => stdBasis m (g k))‖ := by
    simpa [Real.norm_eq_abs] using
      (Finset.abs_sum_le_sum_abs
        (f := fun g : Fin n → Fin m => D (fun k => stdBasis m (g k)))
        (s := Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α)))
  refine h1.trans ?_
  have h2 : ∀ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
      ‖D (fun k => stdBasis m (g k))‖ ≤ ‖D‖ := by
    intro g hg
    refine (ContinuousMultilinearMap.le_opNorm D _).trans ?_
    have hprod : (∏ k : Fin n, ‖stdBasis m (g k)‖) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      exact norm_stdBasis (g k)
    rw [hprod, mul_one]
  calc ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α),
        ‖D (fun k => stdBasis m (g k))‖
      ≤ ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin m => countFn m n g = α), ‖D‖ :=
        Finset.sum_le_sum h2
    _ ≤ ∑ g : Fin n → Fin m, ‖D‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro g hg hnot
        positivity
    _ = (Fintype.card (Fin n → Fin m) : ℝ) * ‖D‖ := by simp
    _ = (m : ℝ) ^ n * ‖D‖ := by
        simp [Fintype.card_fin]

/-- The bound in `analyticAt_of_fourVarSeries` can be converted to a power series
on a positive ball for the explicit `series 4 c`. -/
theorem fourVarSeries_hasFPowerSeriesOnBall
    (c : (Fin 4 → ℕ) → ℝ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ α : Fin 4 → ℕ,
      |c α| ≤ C * R ^ (-(∑ i, α i : ℤ))) :
    ∃ r : NNReal, 0 < r ∧
      HasFPowerSeriesOnBall (fourVarSeries c) (series 4 c) 0 r := by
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
  have hs : Summable fun M : ℕ => ‖p M‖ * (R / 64) ^ M := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun M => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
        (by norm_num : (1/4 : ℝ) < 1)).mul_left C)
    have hratio : (16 / R) * (R / 64) = 1 / 4 := by
      field_simp [hR.ne']; ring
    calc ‖p M‖ * (R / 64) ^ M
        ≤ (C * (16 / R) ^ M) * (R / 64) ^ M :=
            mul_le_mul_of_nonneg_right (hnorm M) (by positivity)
      _ = C * ((16 / R) * (R / 64)) ^ M := by
            rw [mul_pow, mul_assoc]
      _ = C * (1 / 4 : ℝ) ^ M := by rw [hratio]
  let r : NNReal := ⟨R / 64, by positivity⟩
  have hrpos : 0 < (r : ℝ) := by change 0 < R / 64; positivity
  have hrad : (↑r : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hs
  have hradpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hrpos) hrad
  refine ⟨r, hrpos, ?_⟩
  have hball0 : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall p hradpos
  have hball : HasFPowerSeriesOnBall p.sum p 0 (r : ENNReal) :=
    hball0.mono (by exact_mod_cast hrpos) hrad
  have hfun : p.sum = fourVarSeries c := by
    funext x
    show (∑' M : ℕ, p M (fun _ : Fin M => x)) = _
    apply tsum_congr
    intro M
    exact series_apply_diag 4 c M x
  rw [hfun] at hball
  exact hball

end Sphere.Work.M612.M4
