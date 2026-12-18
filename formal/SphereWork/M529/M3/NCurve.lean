import SphereWork.M529.M3.NormChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M529Work.M3
open Sphere.Tasks

/-- Scalar radial factor `(1 + q t^2)^(-1/2)`. -/
def rfun (q t : ℝ) : ℝ := (1 + q * t ^ 2) ^ (-(1 / 2) : ℝ)

lemma rfun_zero (q : ℝ) : rfun q 0 = 1 := by
  simp [rfun]

lemma one_add_sq_pos {q t : ℝ} (hq : 0 ≤ q) : 0 < 1 + q * t ^ 2 := by
  have : 0 ≤ q * t ^ 2 := mul_nonneg hq (sq_nonneg t)
  linarith

lemma hasDerivAt_rfun {q t : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (rfun q)
      ((2 * q * t) * (-(1 / 2) : ℝ) * (1 + q * t ^ 2) ^ (-(1 / 2) - 1 : ℝ)) t := by
  have hf : HasDerivAt (fun s : ℝ => 1 + q * s ^ 2) (2 * q * t) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun s : ℝ => q * s ^ 2) (q * (2 * t)) t := h1.const_mul q
    have h3 : HasDerivAt (fun s : ℝ => 1 + q * s ^ 2) (0 + q * (2 * t)) t :=
      (hasDerivAt_const t (1 : ℝ)).add h2
    convert h3 using 1
    ring
  have hne : (1 + q * t ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos hq)
  have h := hf.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl hne)
  change HasDerivAt (fun y : ℝ => (1 + q * y ^ 2) ^ (-(1 / 2) : ℝ)) _ t
  convert h using 1

lemma deriv_rfun {q t : ℝ} (hq : 0 ≤ q) :
    deriv (rfun q) t =
      (2 * q * t) * (-(1 / 2) : ℝ) * (1 + q * t ^ 2) ^ (-(1 / 2) - 1 : ℝ) :=
  (hasDerivAt_rfun hq).deriv

lemma deriv_rfun_zero (q : ℝ) (hq : 0 ≤ q) : deriv (rfun q) 0 = 0 := by
  rw [deriv_rfun hq]
  ring

lemma hasDerivAt_deriv_rfun_zero (q : ℝ) (hq : 0 ≤ q) :
    HasDerivAt (deriv (rfun q)) (-q) 0 := by
  have hfun : deriv (rfun q) = fun t : ℝ =>
      -(q * t) * (1 + q * t ^ 2) ^ (-(3 / 2) : ℝ) := by
    funext t
    rw [deriv_rfun hq]
    have hpow : (1 + q * t ^ 2) ^ (-(1 / 2) - 1 : ℝ) =
        (1 + q * t ^ 2) ^ (-(3 / 2) : ℝ) := by congr 1; norm_num
    rw [hpow]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => -(q * t)) (-q) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => q * t) q 0 := by
      simpa [id] using (hasDerivAt_id (0 : ℝ)).const_mul q
    simpa [Pi.neg_def] using h0.neg
  have hbase : HasDerivAt (fun t : ℝ => (1 + q * t ^ 2) ^ (-(3 / 2) : ℝ)) 0 0 := by
    have hf : HasDerivAt (fun s : ℝ => 1 + q * s ^ 2) (2 * q * 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have h2 : HasDerivAt (fun s : ℝ => q * s ^ 2) (q * (2 * 0)) 0 := h1.const_mul q
      have h3 : HasDerivAt (fun s : ℝ => 1 + q * s ^ 2) (0 + q * (2 * 0)) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add h2
      convert h3 using 1
      ring
    have hne : (1 + q * 0 ^ 2) ≠ 0 := by
      have := one_add_sq_pos (q := q) (t := 0) hq
      simpa using (ne_of_gt this)
    have h := hf.rpow_const (p := (-(3 / 2) : ℝ)) (Or.inl hne)
    simpa using h
  have h := hlin.mul hbase
  convert h using 1
  simp [Real.one_rpow]

/-- Normalized affine curve on the unit sphere in one coordinate. -/
def ncurve {n : ℕ} (X w : Points n) (i : Fin n) (t : ℝ) : E :=
  (‖X i + t • w i‖)⁻¹ • (X i + t • w i)

/-- Explicit derivative formula for `ncurve`. -/
def ncurveD {n : ℕ} (X w : Points n) (i : Fin n) (t : ℝ) : E :=
  rfun (‖w i‖ ^ 2) t • w i +
    ((2 * ‖w i‖ ^ 2 * t) * (-(1 / 2) : ℝ) *
      (1 + ‖w i‖ ^ 2 * t ^ 2) ^ (-(1 / 2) - 1 : ℝ)) • (X i + t • w i)

lemma norm_sq_ncurve_base {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1)
    (horth : ⟪X i, w i⟫ = 0) (t : ℝ) :
    ‖X i + t • w i‖ ^ 2 = 1 + ‖w i‖ ^ 2 * t ^ 2 := by
  rw [norm_add_sq_real, hX, real_inner_smul_right, horth, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
  ring_nf

lemma ncurve_eq_rfun {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1)
    (horth : ⟪X i, w i⟫ = 0) (t : ℝ) :
    ncurve X w i t = rfun (‖w i‖ ^ 2) t • (X i + t • w i) := by
  have hsq := norm_sq_ncurve_base hX horth t
  have hq : 0 ≤ ‖w i‖ ^ 2 := sq_nonneg _
  have hpos : 0 < 1 + ‖w i‖ ^ 2 * t ^ 2 := one_add_sq_pos hq
  have hn : ‖X i + t • w i‖ = Real.sqrt (1 + ‖w i‖ ^ 2 * t ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hinv : (‖X i + t • w i‖)⁻¹ = rfun (‖w i‖ ^ 2) t := by
    rw [hn, Real.sqrt_eq_rpow, rfun]
    rw [← Real.rpow_neg hpos.le (1 / 2 : ℝ)]
  simp only [ncurve, hinv]

lemma ncurve_hasDerivAt {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1)
    (horth : ⟪X i, w i⟫ = 0) (t : ℝ) :
    HasDerivAt (ncurve X w i) (ncurveD X w i t) t := by
  have hq : 0 ≤ ‖w i‖ ^ 2 := sq_nonneg _
  have hfun : ncurve X w i = fun s : ℝ => rfun (‖w i‖ ^ 2) s • (X i + s • w i) := by
    funext s
    exact ncurve_eq_rfun hX horth s
  rw [hfun]
  have hu : HasDerivAt (fun s : ℝ => X i + s • w i) (w i) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • w i) (w i) t := by
      simpa using ((hasDerivAt_id t).smul_const (w i))
    exact h1.const_add (X i)
  have h := (hasDerivAt_rfun hq).smul hu
  have hEq : (fun s : ℝ => rfun (‖w i‖ ^ 2) s • (X i + s • w i)) =ᶠ[𝓝 t]
      (rfun (‖w i‖ ^ 2) • fun s : ℝ => X i + s • w i) :=
    Eventually.of_forall fun s => rfl
  exact h.congr_of_eventuallyEq hEq

lemma ncurve_zero {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1) :
    ncurve X w i 0 = X i := by
  simp [ncurve, hX]

lemma ncurve_deriv_zero {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1)
    (horth : ⟪X i, w i⟫ = 0) :
    deriv (ncurve X w i) 0 = w i := by
  have hq : 0 ≤ ‖w i‖ ^ 2 := sq_nonneg _
  rw [(ncurve_hasDerivAt hX horth 0).deriv]
  simp [ncurveD, deriv_rfun_zero, hq, rfun_zero]

lemma ncurve_second_zero {X w : Points n} {i : Fin n} (hX : ‖X i‖ = 1)
    (horth : ⟪X i, w i⟫ = 0) :
    HasDerivAt (deriv (ncurve X w i)) (-(‖w i‖ ^ 2) • X i) 0 := by
  have hq : 0 ≤ ‖w i‖ ^ 2 := sq_nonneg _
  have hfun : deriv (ncurve X w i) = ncurveD X w i := by
    funext s
    exact (ncurve_hasDerivAt hX horth s).deriv
  rw [hfun]
  -- ncurveD X w i s = a(s) • (X + s•w) + rfun q s • w, with a(s) = deriv (rfun q) s
  have hfun2 : ncurveD X w i = fun s : ℝ =>
      deriv (rfun (‖w i‖ ^ 2)) s • (X i + s • w i) + rfun (‖w i‖ ^ 2) s • w i := by
    funext s
    simp only [ncurveD, deriv_rfun hq]
    exact add_comm _ _
  rw [hfun2]
  have hu : HasDerivAt (fun s : ℝ => X i + s • w i) (w i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • w i) (w i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w i))
    exact h1.const_add (X i)
  have hd1 : HasDerivAt (fun s : ℝ => deriv (rfun (‖w i‖ ^ 2)) s • (X i + s • w i))
      ((-(‖w i‖ ^ 2)) • X i + deriv (rfun (‖w i‖ ^ 2)) 0 • w i) 0 := by
    have h := (hasDerivAt_deriv_rfun_zero (‖w i‖ ^ 2) hq).smul hu
    convert h using 1
    simp [add_comm]
  have hd2 : HasDerivAt (fun s : ℝ => rfun (‖w i‖ ^ 2) s • w i)
      (deriv (rfun (‖w i‖ ^ 2)) 0 • w i) 0 := by
    have h := (hasDerivAt_rfun (q := ‖w i‖ ^ 2) (t := 0) hq).smul_const (w i)
    have h0 : (2 * ‖w i‖ ^ 2 * (0 : ℝ)) * (-(1 / 2) : ℝ) *
        (1 + ‖w i‖ ^ 2 * (0 : ℝ) ^ 2) ^ (-(1 / 2) - 1 : ℝ) = 0 := by ring
    rw [h0, zero_smul] at h
    simpa [deriv_rfun_zero (‖w i‖ ^ 2) hq] using h
  have h := hd1.add hd2
  convert h using 1
  simp [deriv_rfun_zero, hq]

end Sphere.Proofs.M529Work.M3
