import SphereTasks.Part6
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Operator.Prod

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Work.M612.M3
open Sphere Sphere.Tasks

/-- One monomial term in the polarization of `s^a v^b`: choose `a` slots to use the first
coordinate, the remaining slots use the second coordinate. -/
def oneTerm (M : ℕ) (S : Finset (Fin M)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin M => ℝ × ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ).compContinuousLinearMap
    (fun i => if i ∈ S then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma oneTerm_apply (M : ℕ) (S : Finset (Fin M)) (x : Fin M → ℝ × ℝ) :
    oneTerm M S x = ∏ i : Fin M, if i ∈ S then (x i).1 else (x i).2 := by
  simp only [oneTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> rfl

lemma oneTerm_diag (M : ℕ) (S : Finset (Fin M)) (s v : ℝ) :
    oneTerm M S (fun _ => (s, v)) = s ^ S.card * v ^ (M - S.card) := by
  rw [oneTerm_apply]
  rw [Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not]
  have hcard : (Finset.univ \ S : Finset (Fin M)).card = M - S.card := by
    rw [Finset.card_sdiff]
    simp
  rw [Finset.prod_const, Finset.prod_const, hcard]

lemma norm_oneTerm_le (M : ℕ) (S : Finset (Fin M)) : ‖oneTerm M S‖ ≤ 1 := by
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ‖ = 1 :=
    ContinuousMultilinearMap.norm_mkPiAlgebraFin
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ)
    (fun i : Fin M => if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
      else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ))
  refine hcomp.trans ?_
  have hfac : ∀ i : Fin M, ‖if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
      else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    intro i
    split_ifs
    · simpa using ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    · simpa using ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hprod : (∏ i : Fin M, ‖if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
      else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖) ≤ 1 := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin M)) (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha]
    have h0 : 0 ≤ ‖if a ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
        else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖ := norm_nonneg _
    have h1 : 0 ≤ ∏ i ∈ s, ‖if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
        else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖ :=
      Finset.prod_nonneg (fun i hi => norm_nonneg _)
    nlinarith [hfac a]
  calc ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ M ℝ‖ *
      ∏ i : Fin M, ‖if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
        else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖
      = 1 * (∏ i : Fin M, ‖if i ∈ S then (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)
        else (ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ)‖) := by rw [hmk]
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 1 := by norm_num

/-- Polarization of the monomial `s^a v^b` (with `a + b = M`). -/
def monoPolar (M a b : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℝ × ℝ) ℝ :=
  if h : a + b = M then
    (Nat.choose M a : ℝ)⁻¹ •
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, oneTerm M S
  else 0

lemma monoPolar_apply_diag {M a b : ℕ} (h : a + b = M) (s v : ℝ) :
    monoPolar M a b (fun _ => (s, v)) = s ^ a * v ^ b := by
  simp only [monoPolar, dif_pos h, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.sum_apply, smul_eq_mul, oneTerm_diag]
  have hcard : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, S.card = a :=
    fun S hS => (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl (fun S hS => by rw [hcard S hS])]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose : (Nat.choose M a : ℝ) ≠ 0 := by
    have hle : a ≤ M := by omega
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hM : M - a = b := by omega
  rw [hM]
  field_simp [hchoose]

lemma norm_monoPolar_le {M a b : ℕ} (h : a + b = M) : ‖monoPolar M a b‖ ≤ 1 := by
  simp only [monoPolar, dif_pos h]
  have hchoose : (0 : ℝ) ≤ (Nat.choose M a : ℝ)⁻¹ := by positivity
  refine (NormedSpace.norm_smul_le ((Nat.choose M a : ℝ)⁻¹)
    (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, oneTerm M S)).trans ?_
  have hsum : ‖∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, oneTerm M S‖ ≤
      (Nat.choose M a : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, ‖oneTerm M S‖
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a, (1 : ℝ) :=
          Finset.sum_le_sum (fun S hS => norm_oneTerm_le M S)
      _ = ((Finset.univ : Finset (Fin M)).powersetCard a).card := by simp
      _ = Nat.choose M a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc |(Nat.choose M a : ℝ)⁻¹| * ‖∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
        oneTerm M S‖
      ≤ |(Nat.choose M a : ℝ)⁻¹| * (Nat.choose M a : ℝ) := by
        gcongr
    _ = 1 := by
      rw [abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose M a : ℝ))]
      have hchoose : (Nat.choose M a : ℝ) ≠ 0 := by
        have hle : a ≤ M := by omega
        exact_mod_cast (Nat.choose_pos hle).ne'
      field_simp [hchoose]

/-- Formal series associated to a two-variable homogeneous polynomial coefficient family
`d M l` (coefficient of `s^(M-l) v^l` in homogeneous degree `M`). -/
def polySeries (d : ℕ → ℕ → ℝ) (M : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin M => ℝ × ℝ) ℝ :=
  ∑ l ∈ Finset.range (M+1), d M l • monoPolar M (M-l) l

lemma polySeries_apply_diag (d : ℕ → ℕ → ℝ) (M : ℕ) (s v : ℝ) :
    polySeries d M (fun _ => (s, v)) = ∑ l ∈ Finset.range (M+1), d M l * s ^ (M-l) * v ^ l := by
  simp only [polySeries, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [monoPolar_apply_diag (by have := Finset.mem_range.mp hl; omega : M - l + l = M)]
  ring

/-- If the coefficients of a homogeneous two-variable series are exponentially bounded, then the
series defines a real-analytic function near the origin. -/
theorem analyticAt_of_polySeries
    (d : ℕ → ℕ → ℝ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hbound : ∀ M l, l ≤ M → |d M l| ≤ C * R ^ (-(M : ℤ))) :
    ∃ F : ℝ × ℝ → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ x : ℝ × ℝ, ‖x‖ < R / 8 →
        F x = ∑' M : ℕ, ∑ l ∈ Finset.range (M+1), d M l * x.1 ^ (M-l) * x.2 ^ l := by
  let p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := polySeries d
  have hle_pow : ∀ M : ℕ, (M + 1 : ℝ) ≤ (4 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => norm_num
    | succ n ih =>
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        push_cast
        nlinarith
  have hnorm : ∀ M : ℕ, ‖p M‖ ≤ C * (R / 4) ^ (-(M : ℤ)) := by
    intro M
    have hterm : ∀ l ∈ Finset.range (M+1),
        ‖(d M l) • monoPolar M (M-l) l‖ ≤ |d M l| := by
      intro l hl
      refine (NormedSpace.norm_smul_le (d M l) (monoPolar M (M-l) l)).trans ?_
      have h1 : ‖monoPolar M (M-l) l‖ ≤ 1 :=
        norm_monoPolar_le (by have := Finset.mem_range.mp hl; omega)
      calc |d M l| * ‖monoPolar M (M-l) l‖ ≤ |d M l| * 1 := by gcongr
        _ = |d M l| := by ring
    have hpow : (R / 4) ^ (-(M : ℤ)) = (4 : ℝ) ^ M * R ^ (-(M : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
      field_simp [hR.ne']
    calc ‖p M‖ = ‖∑ l ∈ Finset.range (M+1), d M l • monoPolar M (M-l) l‖ := rfl
      _ ≤ ∑ l ∈ Finset.range (M+1), ‖(d M l) • monoPolar M (M-l) l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (M+1), |d M l| := Finset.sum_le_sum hterm
      _ ≤ ∑ l ∈ Finset.range (M+1), C * R ^ (-(M : ℤ)) := by
          apply Finset.sum_le_sum
          intro l hl
          exact hbound M l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      _ = (M+1 : ℝ) * (C * R ^ (-(M : ℤ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (4 : ℝ)^M * (C * R ^ (-(M : ℤ))) := by
          exact mul_le_mul_of_nonneg_right (hle_pow M) (by positivity)
      _ = C * (R / 4) ^ (-(M : ℤ)) := by rw [hpow]; ring
  let r : NNReal := ⟨R / 8, by positivity⟩
  have hrpos : 0 < (r : ℝ) := by
    change 0 < R / 8
    positivity
  have hratio : (r : ℝ) / (R / 4) = 1 / 2 := by
    change (R / 8) / (R / 4) = 1 / 2
    field_simp [hR.ne']
    ring
  have hs : Summable fun M : ℕ => ‖p M‖ * (r : ℝ) ^ M := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun M => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).mul_left C)
    calc ‖p M‖ * (r : ℝ) ^ M ≤ (C * (R / 4) ^ (-(M : ℤ))) * (r : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right (hnorm M) (pow_nonneg (NNReal.coe_nonneg r) M)
      _ = C * (1 / 2 : ℝ) ^ M := by
          have hpow2 : (R / 4) ^ (-(M : ℤ)) = (4 / R) ^ M := by
            rw [show (R / 4) ^ (-(M : ℤ)) = ((R / 4) ^ M)⁻¹ by
              rw [zpow_neg, zpow_natCast]]
            rw [← inv_pow, inv_div]
          have h4r : (4 : ℝ) / R * (r : ℝ) = 1 / 2 := by
            change 4 / R * (R / 8) = 1 / 2
            field_simp [hR.ne']
            ring
          rw [hpow2, mul_assoc, ← mul_pow, h4r]
  have hrad : (↑r : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hs
  have hradpos : 0 < p.radius := lt_of_lt_of_le
    (by exact_mod_cast hrpos) hrad
  refine ⟨p.sum, (FormalMultilinearSeries.hasFPowerSeriesOnBall p hradpos).analyticAt, ?_⟩
  intro x hx
  have hxr : ‖x‖ < (r : ℝ) := by
    have : (r : ℝ) = R / 8 := rfl
    simpa [this] using hx
  show p.sum x = _
  rw [show p.sum x = ∑' M : ℕ, p M (fun _ : Fin M => x) from rfl]
  apply tsum_congr
  intro M
  simpa [p, polySeries] using polySeries_apply_diag d M x.1 x.2

end Sphere.Work.M612.M3
