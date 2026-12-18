import SphereWork.M612.M3PolySeries
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option maxHeartbeats 1000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Polynomial Complex

namespace Sphere.Work.M612.M3
open Sphere Sphere.Tasks

/-- The polynomial `T^n * H_n(cos θ, sin θ)` obtained from the coefficients `C k` of
`Σ C k x^k y^(n-k)`, expressed in the variable `T = exp(θ i)`. -/
def trigPoly (n : ℕ) (C : ℕ → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n+1),
    Polynomial.C (C k : ℂ) *
      (((Polynomial.X^2 + 1) * Polynomial.C (1/2 : ℂ))^k *
        ((Polynomial.X^2 - 1) * Polynomial.C (1/(2 * Complex.I) : ℂ))^(n-k))

lemma expI_eq (θ : ℝ) :
    Complex.exp (↑θ * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp [Complex.ofReal_re, Complex.cos_ofReal_re]
  · rw [Complex.exp_ofReal_mul_I_im]; simp [Complex.ofReal_im, Complex.sin_ofReal_re]

lemma expI_ne_zero (θ : ℝ) : Complex.exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _

lemma expI_inv_eq (θ : ℝ) :
    (Complex.exp (↑θ * Complex.I))⁻¹ = Complex.exp ((-↑θ) * Complex.I) := by
  rw [← Complex.exp_neg]; congr 1 <;> ring

lemma trigPoly_eval_exp (n : ℕ) (C : ℕ → ℝ) (θ : ℝ) :
    (trigPoly n C).eval (Complex.exp (↑θ * Complex.I)) =
      (Complex.exp (↑θ * Complex.I))^n *
        ∑ k ∈ Finset.range (n+1), (C k : ℂ) * (Real.cos θ : ℂ)^k * (Real.sin θ : ℂ)^(n-k) := by
  set T := Complex.exp (↑θ * Complex.I)
  have hTne : T ≠ 0 := expI_ne_zero θ
  have hT : T = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := expI_eq θ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos : (T^2 + 1) / (2 * T) = (Real.cos θ : ℂ) := by
    have hmul : T^2 + 1 = 2 * T * (Real.cos θ : ℂ) := by
      rw [hT]
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re, pow_two] <;>
        nlinarith [hcs]
    have hne : (2 : ℂ) * T ≠ 0 := mul_ne_zero (by norm_num) hTne
    rw [div_eq_iff hne]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hsin : (T^2 - 1) / (2 * Complex.I * T) = (Real.sin θ : ℂ) := by
    have hmul : T^2 - 1 = 2 * Complex.I * T * (Real.sin θ : ℂ) := by
      rw [hT]
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re, pow_two] <;>
        nlinarith [hcs]
    have hne : (2 : ℂ) * Complex.I * T ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hTne
    rw [div_eq_iff hne]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  change (Polynomial.evalRingHom T) (trigPoly n C) = _
  simp [trigPoly, map_sum, map_mul, map_pow, Polynomial.evalRingHom]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h1 : (T^2 + 1) * (2⁻¹ : ℂ) = (Real.cos θ : ℂ) * T := by
    rw [← hcos]
    field_simp [hTne]
  have h2 : -((T^2 - 1) * (Complex.I * (2⁻¹ : ℂ))) = (Real.sin θ : ℂ) * T := by
    rw [← hsin]
    field_simp [hTne]
    rw [Complex.I_sq]
    ring
  rw [h1, h2, mul_pow, mul_pow]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpowT : T ^ k * T ^ (n - k) = T ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  calc (C k : ℂ) * ((Real.cos θ : ℂ) ^ k * T ^ k * ((Real.sin θ : ℂ) ^ (n - k) * T ^ (n - k)))
      = (C k : ℂ) * ((Real.cos θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (n - k) * (T ^ k * T ^ (n - k))) := by ring
    _ = (C k : ℂ) * ((Real.cos θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (n - k) * T ^ n) := by rw [hpowT]
    _ = T ^ n * ((C k : ℂ) * (Real.cos θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (n - k)) := by ring


/-- Polynomial with prescribed coefficients `a 0, ..., a N`. -/
def polyFromCoeff (N : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (N+1), Polynomial.monomial j (a j)

lemma coeff_polyFromCoeff (N : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    (polyFromCoeff N a).coeff k = if k ≤ N then a k else 0 := by
  simp only [polyFromCoeff]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ N
  · rw [if_pos hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      rw [Polynomial.coeff_monomial]
      simp [Ne.symm hjk]
    · intro hknot
      exfalso
      exact hknot (Finset.mem_range.mpr (by omega))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_monomial]
    have hjk : j ≠ k := by
      intro e; subst j
      exact hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp [Ne.symm hjk]

lemma eval_polyFromCoeff (N : ℕ) (a : ℕ → ℂ) (T : ℂ) :
    (polyFromCoeff N a).eval T = ∑ j ∈ Finset.range (N+1), a j * T^j := by
  change (Polynomial.evalRingHom T) (polyFromCoeff N a) = _
  simp [polyFromCoeff, map_sum, Polynomial.evalRingHom, Polynomial.eval_monomial]

lemma eq_polyFromCoeff {p : Polynomial ℂ} {N : ℕ} (hp : p.natDegree ≤ N) :
    p = polyFromCoeff N (fun j => p.coeff j) := by
  ext k
  rw [coeff_polyFromCoeff]
  by_cases hk : k ≤ N
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma trigPoly_natDegree_le (n : ℕ) (C : ℕ → ℝ) :
    (trigPoly n C).natDegree ≤ 2 * n := by
  unfold trigPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hA : (((Polynomial.X^2 + 1) * Polynomial.C (1/2 : ℂ) : Polynomial ℂ)).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X^2 + (1 : Polynomial ℂ)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    rw [Polynomial.natDegree_C]
    omega
  have hB : (((Polynomial.X^2 - 1) * Polynomial.C (1/(2 * Complex.I) : ℂ) : Polynomial ℂ)).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X^2 - (1 : Polynomial ℂ)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    rw [Polynomial.natDegree_C]
    omega
  have hkdeg : ((((Polynomial.X^2 + 1) * Polynomial.C (1/2 : ℂ) : Polynomial ℂ))^k).natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := Nat.mul_le_mul_left k hA
    omega
  have hBdeg : ((((Polynomial.X^2 - 1) * Polynomial.C (1/(2 * Complex.I) : ℂ) : Polynomial ℂ))^(n-k)).natDegree ≤ 2 * (n-k) := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := Nat.mul_le_mul_left (n-k) hB
    omega
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  omega

lemma zeta_pow_eq_iff (p q : ℕ) :
    (Complex.exp ((Real.pi : ℂ) * Complex.I / 5)) ^ p =
      (Complex.exp ((Real.pi : ℂ) * Complex.I / 5)) ^ q ↔
        (10 : ℤ) ∣ ((p : ℤ) - (q : ℤ)) := by
  set z : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / 5)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_comm, mul_left_comm] at him
    field_simp [Real.pi_ne_zero] at him
    have h2R : (p : ℝ) - (q : ℝ) = 10 * (k : ℝ) := by
      rw [show (5 : ℝ) * (k : ℝ) * 2 = 10 * (k : ℝ) by ring] at him
      linarith
    refine ⟨k, ?_⟩
    exact_mod_cast h2R
  · rintro ⟨k, hk⟩
    have h2R : (p : ℝ) - (q : ℝ) = 10 * (k : ℝ) := by exact_mod_cast hk
    have h2C : (p : ℂ) - (q : ℂ) = 10 * (k : ℂ) := by exact_mod_cast h2R
    refine ⟨k, ?_⟩
    have hpq : (p : ℂ) = (q : ℂ) + 10 * (k : ℂ) := by linear_combination h2C
    rw [hpq]
    ring

/-- Reverse the coefficients of a degree-`N` polynomial. -/
def flipPoly (N : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  polyFromCoeff N (fun j => p.coeff (N - j))

lemma sum_range_reflect (N : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (N+1), f (N - j)) = ∑ k ∈ Finset.range (N+1), f k := by
  refine Finset.sum_bij (fun j hj => N - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range]
    have := Finset.mem_range.mp hj
    omega
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    omega
  · intro k hk
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    refine ⟨N - k, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro j hj; rfl

lemma eval_flipPoly_circle {p : Polynomial ℂ} {N : ℕ} (hp : p.natDegree ≤ N)
    {T : ℂ} (hT : T ≠ 0) :
    (flipPoly N p).eval T = T^N * p.eval T⁻¹ := by
  rw [flipPoly, eval_polyFromCoeff]
  conv_rhs =>
    rw [eq_polyFromCoeff hp, eval_polyFromCoeff, Finset.mul_sum]
  -- reindex RHS by j = N - k
  rw [← sum_range_reflect N (fun k => T^N * (p.coeff k * (T⁻¹)^k))]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : T^N * (T⁻¹)^(N-j) = T^j := by
    rw [inv_pow, ← pow_sub₀ T hT (Nat.sub_le N j)]
    congr 1
    omega
  rw [← hpow]
  ring

lemma poly_eq_zero_of_eval_exp_eq_zero {p : Polynomial ℂ}
    (h : ∀ θ : ℝ, p.eval (Complex.exp (↑θ * Complex.I)) = 0) : p = 0 := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), p.eval z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hcont : Continuous (fun θ : ℝ => Complex.exp (↑θ * Complex.I)) := by fun_prop
    have htend : Tendsto (fun θ : ℝ => Complex.exp (↑θ * Complex.I)) (𝓝 0) (𝓝 1) := by
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ),
        Complex.exp (↑θ * Complex.I) ∈ Metric.ball (1 : ℂ) ε :=
      htend.eventually (Metric.ball_mem_nhds 1 hεpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let θ : ℝ := min (δ / 2) (min 1 Real.pi)
    have hθpos : 0 < θ := by positivity
    have hθltδ : θ < δ := by
      have h1 : θ ≤ δ / 2 := min_le_left _ _
      linarith
    have hθltpi : θ < Real.pi := by
      have h1 : θ ≤ min 1 Real.pi := min_le_right _ _
      have h2 : θ ≤ 1 := le_trans h1 (min_le_left _ _)
      have h3 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      linarith
    have hdist : dist (Complex.exp (↑θ * Complex.I)) 1 < ε := by
      have hd : dist θ (0 : ℝ) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθpos]; exact hθltδ
      have h := hδ (y := θ) hd
      simpa [Metric.mem_ball, dist_eq_norm] using h
    have hne : Complex.exp (↑θ * Complex.I) ≠ 1 := by
      intro heq
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
      have him := congrArg Complex.im hn
      simp [Complex.mul_im, Complex.ofReal_im, mul_comm] at him
      have h2 : (0 : ℝ) < (n : ℝ) * (2 * Real.pi) := by linarith [hθpos, him]
      have hlt : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθltpi, him]
      have hnpos : 0 < n := by
        by_contra hnonpos
        have hnle : (n : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnonpos
        nlinarith [Real.pi_pos]
      have hnge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      nlinarith [Real.pi_pos]
    let z : ℂ := Complex.exp (↑θ * Complex.I)
    have hzball : z ∈ Metric.ball (1 : ℂ) ε := by
      simpa [z, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hdist
    have hzne : z ∈ ({1} : Set ℂ)ᶜ := by
      simpa [z, Set.mem_compl_iff, Set.mem_singleton_iff] using hne
    exact ⟨z, hball ⟨hzball, hzne⟩, h θ⟩
  have hap : AnalyticOnNhd ℂ (fun z => p.eval z) univ :=
    AnalyticOnNhd.eval_polynomial p
  have hzero : EqOn (fun z => p.eval z) 0 univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hap
      isPreconnected_univ (mem_univ (1 : ℂ)) hfreq
  exact Polynomial.funext (fun z => by simpa using hzero (mem_univ z))

/-- The real trigonometric polynomial attached to coefficients `C k`. -/
def trigValue (n : ℕ) (C : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), C k * Real.cos θ ^ k * Real.sin θ ^ (n-k)

lemma trigPoly_eval_exp_trigValue (n : ℕ) (C : ℕ → ℝ) (θ : ℝ) :
    (trigPoly n C).eval (Complex.exp (↑θ * Complex.I)) =
      (Complex.exp (↑θ * Complex.I))^n * (trigValue n C θ : ℂ) := by
  rw [trigPoly_eval_exp]
  congr 1
  simp [trigValue, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

lemma trigPoly_coeff_rot_eq_zero (n : ℕ) (C : ℕ → ℝ)
    (hrot : ∀ θ : ℝ, trigValue n C (θ + Real.pi / 5) = trigValue n C θ)
    (j : ℕ) (hj : ¬ (10 : ℤ) ∣ ((j : ℤ) - (n : ℤ))) :
    (trigPoly n C).coeff j = 0 := by
  let ζ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / 5)
  have hζT : ∀ θ : ℝ, ζ * Complex.exp (↑θ * Complex.I) =
      Complex.exp (↑(θ + Real.pi / 5) * Complex.I) := by
    intro θ
    simp only [ζ]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hQ : (trigPoly n C).comp (Polynomial.C ζ * Polynomial.X) -
      Polynomial.C (ζ^n) * (trigPoly n C) = 0 := by
    apply poly_eq_zero_of_eval_exp_eq_zero
    intro θ
    have hP1 : (trigPoly n C).eval (ζ * Complex.exp (↑θ * Complex.I)) =
        ζ^n * (trigPoly n C).eval (Complex.exp (↑θ * Complex.I)) := by
      rw [hζT θ, trigPoly_eval_exp_trigValue, hrot θ]
      rw [trigPoly_eval_exp_trigValue]
      conv_lhs => rw [← hζT θ]
      rw [mul_pow]
      ring
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, sub_eq_zero]
    rw [hP1]
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff j) hQ
  simp only [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_C_mul] at hcoeff
  have hmul : (trigPoly n C).coeff j * (ζ^j - ζ^n) = 0 := by
    linear_combination hcoeff
  rcases mul_eq_zero.mp hmul with hzero | hdiff
  · exact hzero
  · exfalso
    apply hj
    have hpow : ζ^j = ζ^n := by linear_combination hdiff
    exact (zeta_pow_eq_iff j n).mp hpow

lemma trigPoly_coeff_reflect (n : ℕ) (C : ℕ → ℝ)
    (hmir : ∀ θ : ℝ, trigValue n C (-θ) = trigValue n C θ)
    {j : ℕ} (hj : j ≤ 2 * n) :
    (trigPoly n C).coeff j = (trigPoly n C).coeff (2 * n - j) := by
  let P := trigPoly n C
  have hQ : flipPoly (2 * n) P - P = 0 := by
    apply poly_eq_zero_of_eval_exp_eq_zero
    intro θ
    set T := Complex.exp (↑θ * Complex.I)
    have hTne : T ≠ 0 := expI_ne_zero θ
    have hflip := eval_flipPoly_circle (N := 2 * n) (trigPoly_natDegree_le n C) hTne
    have hTinv : T⁻¹ = Complex.exp (↑(-θ) * Complex.I) := by
      rw [expI_inv_eq θ]
      congr 1
    simp only [Polynomial.eval_sub, sub_eq_zero]
    change (flipPoly (2 * n) (trigPoly n C)).eval T = (trigPoly n C).eval T
    rw [hflip, hTinv, trigPoly_eval_exp_trigValue, trigPoly_eval_exp_trigValue, hmir θ]
    rw [← hTinv]
    have hpow : T ^ (2 * n) * (T⁻¹) ^ n = T ^ n := by
      rw [inv_pow, ← pow_sub₀ T hTne (by omega : n ≤ 2 * n)]
      congr 1
      omega
    calc T ^ (2 * n) * ((T⁻¹) ^ n * (trigValue n C θ : ℂ))
        = (T ^ (2 * n) * (T⁻¹) ^ n) * (trigValue n C θ : ℂ) := by ring
      _ = T ^ n * (trigValue n C θ : ℂ) := by rw [hpow]
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff j) hQ
  simp only [Polynomial.coeff_zero, Polynomial.coeff_sub, sub_eq_zero] at hcoeff
  have hflipcoeff : (flipPoly (2 * n) P).coeff j = P.coeff (2 * n - j) := by
    simp only [flipPoly, coeff_polyFromCoeff, if_pos hj]
  calc (trigPoly n C).coeff j = P.coeff j := rfl
    _ = (flipPoly (2 * n) P).coeff j := hcoeff.symm
    _ = P.coeff (2 * n - j) := hflipcoeff
    _ = (trigPoly n C).coeff (2 * n - j) := rfl

lemma trigPoly_coeff_conj_eq (n : ℕ) (C : ℕ → ℝ)
    (hmir : ∀ θ : ℝ, trigValue n C (-θ) = trigValue n C θ)
    {j : ℕ} (hj : j ≤ 2 * n) :
    (starRingEnd ℂ) ((trigPoly n C).coeff j) = (trigPoly n C).coeff j := by
  let P := trigPoly n C
  let Pstar := P.map (starRingEnd ℂ)
  have hPstar_deg : Pstar.natDegree ≤ 2 * n :=
    (Polynomial.natDegree_map_le).trans (trigPoly_natDegree_le n C)
  have hQ : flipPoly (2 * n) Pstar - P = 0 := by
    apply poly_eq_zero_of_eval_exp_eq_zero
    intro θ
    set T := Complex.exp (↑θ * Complex.I)
    have hTne : T ≠ 0 := expI_ne_zero θ
    have hTconj : (starRingEnd ℂ) T = T⁻¹ := by
      have h1 : (starRingEnd ℂ) T = Complex.exp ((starRingEnd ℂ) (↑θ * Complex.I)) := by
        simp only [T]
        rw [← Complex.exp_conj]
      have harg : (starRingEnd ℂ) (↑θ * Complex.I) = -(↑θ * Complex.I) := by
        simp [Complex.conj_ofReal, Complex.conj_I]
      rw [h1, harg]
      simp only [T]
      rw [Complex.exp_neg]
    have hstarEval : Pstar.eval T⁻¹ = (starRingEnd ℂ) (P.eval T) := by
      have h := Polynomial.eval_map_apply (f := starRingEnd ℂ) (p := P) T
      rw [hTconj] at h
      exact h
    have hflip := eval_flipPoly_circle (N := 2 * n) hPstar_deg hTne
    simp only [Polynomial.eval_sub, sub_eq_zero]
    rw [hflip, hstarEval]
    change T ^ (2 * n) * (starRingEnd ℂ) ((trigPoly n C).eval T) = (trigPoly n C).eval T
    rw [trigPoly_eval_exp_trigValue n C θ]
    have hstarT : (starRingEnd ℂ) T = T⁻¹ := hTconj
    have hstarG : (starRingEnd ℂ) (trigValue n C θ : ℂ) = (trigValue n C θ : ℂ) :=
      Complex.conj_ofReal _
    rw [map_mul, map_pow, hstarT, hstarG]
    have hpow : T ^ (2 * n) * (T⁻¹) ^ n = T ^ n := by
      rw [inv_pow, ← pow_sub₀ T hTne (by omega : n ≤ 2 * n)]
      congr 1
      omega
    calc T ^ (2 * n) * ((T⁻¹) ^ n * (trigValue n C θ : ℂ))
        = (T ^ (2 * n) * (T⁻¹) ^ n) * (trigValue n C θ : ℂ) := by ring
      _ = T ^ n * (trigValue n C θ : ℂ) := by rw [hpow]
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff j) hQ
  simp only [Polynomial.coeff_zero, Polynomial.coeff_sub, sub_eq_zero] at hcoeff
  have hflipcoeff : (flipPoly (2 * n) Pstar).coeff j =
      (starRingEnd ℂ) (P.coeff (2 * n - j)) := by
    simp only [Pstar, flipPoly, coeff_polyFromCoeff, if_pos hj, Polynomial.coeff_map]
  have hrefl : P.coeff j = P.coeff (2 * n - j) := trigPoly_coeff_reflect n C hmir hj
  calc (starRingEnd ℂ) ((trigPoly n C).coeff j) = (starRingEnd ℂ) (P.coeff j) := rfl
    _ = (starRingEnd ℂ) (P.coeff (2 * n - j)) := by rw [hrefl]
    _ = (flipPoly (2 * n) Pstar).coeff j := hflipcoeff.symm
    _ = P.coeff j := hcoeff
    _ = (trigPoly n C).coeff j := rfl

lemma chebC_natDegree_le : ∀ m : ℕ,
    (Polynomial.Chebyshev.C ℝ (m : ℤ)).natDegree ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [Polynomial.Chebyshev.C_zero]
    · simp [Polynomial.Chebyshev.C_one]
    · have hrec := Polynomial.Chebyshev.C_add_two (R := ℝ) (k : ℤ)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hcast, hrec]
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      refine max_le ?_ ?_
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        have h1' := h1
        rw [hcast1] at h1'
        omega
      · omega

lemma chebC_eval_eq_sum (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.C ℝ (m : ℤ)).eval x =
      ∑ l ∈ Finset.range (m + 1), (Polynomial.Chebyshev.C ℝ (m : ℤ)).coeff l * x ^ l := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (chebC_natDegree_le m)) x]

def Rfun (m : ℕ) (s v : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ l ∈ Finset.range (m + 1),
      (Polynomial.Chebyshev.C ℝ (m : ℤ)).coeff l * (2 * v) ^ l * s ^ (5 * (m - l))

lemma Rfun_unit (m : ℕ) (θ : ℝ) :
    Rfun m 1 (Real.cos (10 * θ)) = Real.cos (10 * (m : ℝ) * θ) := by
  unfold Rfun
  simp only [one_pow, mul_one]
  have heval := chebC_eval_eq_sum m (2 * Real.cos (10 * θ))
  rw [Polynomial.Chebyshev.C_two_mul_real_cos] at heval
  rw [← heval]
  have harg : ((m : ℤ) : ℝ) * (10 * θ) = 10 * (m : ℝ) * θ := by push_cast; ring
  rw [harg]
  ring

lemma trigPoly_coeff_eq_ofReal_re (n : ℕ) (C : ℕ → ℝ)
    (hmir : ∀ θ : ℝ, trigValue n C (-θ) = trigValue n C θ)
    {j : ℕ} (hj : j ≤ 2 * n) :
    ((trigPoly n C).coeff j) = (((trigPoly n C).coeff j).re : ℂ) := by
  exact (Complex.conj_eq_iff_re.mp (trigPoly_coeff_conj_eq n C hmir hj)).symm

/-- The symmetric polynomial decomposition of `trigPoly (2m) C` implied by rotation and
reflection invariance. -/
def symmPoly (m : ℕ) (a : ℕ → ℝ) : Polynomial ℂ :=
  Polynomial.C (a (2 * m) : ℂ) * Polynomial.X ^ (2 * m) +
    ∑ k ∈ Finset.Icc 1 (m / 5),
      Polynomial.C (a (2 * m + 10 * k) : ℂ) *
        (Polynomial.X ^ (2 * m + 10 * k) + Polynomial.X ^ (2 * m - 10 * k))

lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (T : ℂ) :
    (∑ i ∈ s, f i).eval T = ∑ i ∈ s, (f i).eval T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

lemma eval_symmPoly (m : ℕ) (a : ℕ → ℝ) (T : ℂ) :
    (symmPoly m a).eval T =
      (a (2 * m) : ℂ) * T ^ (2 * m) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          (a (2 * m + 10 * k) : ℂ) *
            (T ^ (2 * m + 10 * k) + T ^ (2 * m - 10 * k)) := by
  unfold symmPoly
  rw [Polynomial.eval_add, eval_finset_sum_poly]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro k hk
    simp

lemma coeff_symmPoly (m : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (symmPoly m a).coeff j =
      (if j = 2 * m then (a (2 * m) : ℂ) else 0) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          ((if j = 2 * m + 10 * k then (a (2 * m + 10 * k) : ℂ) else 0) +
            (if j = 2 * m - 10 * k then (a (2 * m + 10 * k) : ℂ) else 0)) := by
  unfold symmPoly
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  congr 1
  · simp [Polynomial.coeff_C_mul_X_pow]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    split_ifs <;> ring

lemma coeff_symmPoly_base (m : ℕ) (a : ℕ → ℝ) :
    (symmPoly m a).coeff (2 * m) = (a (2 * m) : ℂ) := by
  rw [coeff_symmPoly]
  have hsum : (∑ k ∈ Finset.Icc 1 (m / 5),
      ((if 2 * m = 2 * m + 10 * k then (a (2 * m + 10 * k) : ℂ) else 0) +
        (if 2 * m = 2 * m - 10 * k then (a (2 * m + 10 * k) : ℂ) else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
    have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
    have h1 : ¬ (2 * m = 2 * m + 10 * k) := by omega
    have h2 : ¬ (2 * m = 2 * m - 10 * k) := by omega
    rw [if_neg h1, if_neg h2]
    ring
  rw [hsum]
  simp

lemma coeff_symmPoly_plus (m : ℕ) (a : ℕ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ m / 5) :
    (symmPoly m a).coeff (2 * m + 10 * k) = (a (2 * m + 10 * k) : ℂ) := by
  rw [coeff_symmPoly]
  have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
  have hbase : ¬ (2 * m + 10 * k = 2 * m) := by omega
  rw [if_neg hbase, zero_add, Finset.sum_eq_single k]
  · have h2 : ¬ (2 * m + 10 * k = 2 * m - 10 * k) := by omega
    rw [if_pos rfl, if_neg h2]
    simp
  · intro k' hk' hne
    have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk').1
    have hk'2 : k' ≤ m / 5 := (Finset.mem_Icc.mp hk').2
    have hmul' : k' * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk'2
    have h1 : ¬ (2 * m + 10 * k = 2 * m + 10 * k') := by omega
    have h2 : ¬ (2 * m + 10 * k = 2 * m - 10 * k') := by omega
    rw [if_neg h1, if_neg h2]
    ring
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) hnot

lemma coeff_symmPoly_minus (m : ℕ) (a : ℕ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ m / 5) :
    (symmPoly m a).coeff (2 * m - 10 * k) = (a (2 * m + 10 * k) : ℂ) := by
  rw [coeff_symmPoly]
  have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
  have hbase : ¬ (2 * m - 10 * k = 2 * m) := by omega
  rw [if_neg hbase, zero_add, Finset.sum_eq_single k]
  · have h1 : ¬ (2 * m - 10 * k = 2 * m + 10 * k) := by omega
    rw [if_neg h1, if_pos rfl]
    simp
  · intro k' hk' hne
    have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk').1
    have hk'2 : k' ≤ m / 5 := (Finset.mem_Icc.mp hk').2
    have hmul' : k' * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk'2
    have h1 : ¬ (2 * m - 10 * k = 2 * m + 10 * k') := by omega
    have h2 : ¬ (2 * m - 10 * k = 2 * m - 10 * k') := by omega
    rw [if_neg h1, if_neg h2]
    ring
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) hnot

lemma trigPoly_even_eq_symmPoly (m : ℕ) (C : ℕ → ℝ)
    (hrot : ∀ θ : ℝ, trigValue (2 * m) C (θ + Real.pi / 5) = trigValue (2 * m) C θ)
    (hmir : ∀ θ : ℝ, trigValue (2 * m) C (-θ) = trigValue (2 * m) C θ) :
    trigPoly (2 * m) C =
      symmPoly m (fun j => ((trigPoly (2 * m) C).coeff j).re) := by
  classical
  let P := trigPoly (2 * m) C
  let a : ℕ → ℝ := fun j => (P.coeff j).re
  ext j
  by_cases hj4 : j ≤ 4 * m
  · by_cases hbase : j = 2 * m
    · subst j
      rw [coeff_symmPoly_base]
      have hb : 2 * m ≤ 2 * (2 * m) := by omega
      exact trigPoly_coeff_eq_ofReal_re (2 * m) C hmir hb
    · by_cases hplus : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m / 5 ∧ j = 2 * m + 10 * k
      · rcases hplus with ⟨k, hk1, hk2, rfl⟩
        rw [coeff_symmPoly_plus m a hk1 hk2]
        have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
        have hb : 2 * m + 10 * k ≤ 2 * (2 * m) := by omega
        exact trigPoly_coeff_eq_ofReal_re (2 * m) C hmir hb
      · by_cases hminus : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m / 5 ∧ j = 2 * m - 10 * k
        · rcases hminus with ⟨k, hk1, hk2, rfl⟩
          rw [coeff_symmPoly_minus m a hk1 hk2]
          have hrefl := trigPoly_coeff_reflect (2 * m) C hmir (j := 2 * m - 10 * k) (by omega)
          have h4 : 2 * (2 * m) - (2 * m - 10 * k) = 2 * m + 10 * k := by omega
          rw [h4] at hrefl
          rw [hrefl]
          have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
          have hb : 2 * m + 10 * k ≤ 2 * (2 * m) := by omega
          exact trigPoly_coeff_eq_ofReal_re (2 * m) C hmir hb
        · -- neither type of coefficient occurs
          have hnotdvd : ¬ (10 : ℤ) ∣ ((j : ℤ) - ((2 * m : ℕ) : ℤ)) := by
            rintro ⟨k, hk⟩
            by_cases hkpos : 0 < k
            · have hkn : 1 ≤ k.toNat := by omega
              have hkn2 : k.toNat ≤ m / 5 := by omega
              exact hplus ⟨k.toNat, hkn, hkn2, by omega⟩
            · by_cases hkneg : k < 0
              · have hkn : 1 ≤ (-k).toNat := by omega
                have hkn2 : (-k).toNat ≤ m / 5 := by omega
                exact hminus ⟨(-k).toNat, hkn, hkn2, by omega⟩
              · have hk0 : k = 0 := by omega
                subst k
                exact hbase (by omega)
          have hPzero : P.coeff j = 0 :=
            trigPoly_coeff_rot_eq_zero (2 * m) C hrot j hnotdvd
          have hRzero : (symmPoly m a).coeff j = 0 := by
            rw [coeff_symmPoly]
            rw [if_neg hbase]
            have hs1 : (∑ k ∈ Finset.Icc 1 (m / 5),
                (if j = 2 * m + 10 * k then (a (2 * m + 10 * k) : ℂ) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              rw [if_neg]
              intro hjk
              exact hplus ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hjk⟩
            have hs2 : (∑ k ∈ Finset.Icc 1 (m / 5),
                (if j = 2 * m - 10 * k then (a (2 * m + 10 * k) : ℂ) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              rw [if_neg]
              intro hjk
              exact hminus ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hjk⟩
            rw [Finset.sum_add_distrib, hs1, hs2, add_zero, zero_add]
          rw [hPzero, hRzero]
  · -- j > 4m
    have hPzero : P.coeff j = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (trigPoly_natDegree_le (2 * m) C) (by omega)
    have hRzero : (symmPoly m a).coeff j = 0 := by
      rw [coeff_symmPoly]
      have hbase : j ≠ 2 * m := by omega
      rw [if_neg hbase]
      have hs1 : (∑ k ∈ Finset.Icc 1 (m / 5),
          (if j = 2 * m + 10 * k then (a (2 * m + 10 * k) : ℂ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hk2 := (Finset.mem_Icc.mp hk).2
        have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
        rw [if_neg]
        omega
      have hs2 : (∑ k ∈ Finset.Icc 1 (m / 5),
          (if j = 2 * m - 10 * k then (a (2 * m + 10 * k) : ℂ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hk2 := (Finset.mem_Icc.mp hk).2
        have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
        rw [if_neg]
        omega
      rw [Finset.sum_add_distrib, hs1, hs2, add_zero, zero_add]
    rw [hPzero, hRzero]

lemma expI_pow_add_inv (m : ℕ) (θ : ℝ) :
    (Complex.exp (↑θ * Complex.I)) ^ m + ((Complex.exp (↑θ * Complex.I)) ^ m)⁻¹ =
      (2 * Real.cos (m * θ) : ℂ) := by
  set T := Complex.exp (↑θ * Complex.I)
  have harg : (↑(m : ℂ)) * (↑θ * Complex.I) = ↑((m : ℝ) * θ) * Complex.I := by
    push_cast; ring
  have hpow : T ^ m = Complex.exp (↑((m : ℝ) * θ) * Complex.I) := by
    rw [show T ^ m = Complex.exp (↑(m : ℂ) * (↑θ * Complex.I)) by rw [Complex.exp_nat_mul]]
    rw [harg]
  have hinv : (Complex.exp (↑((m : ℝ) * θ) * Complex.I))⁻¹ =
      Complex.exp (↑(-((m : ℝ) * θ)) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [hpow, hinv]
  rw [expI_eq ((m : ℝ) * θ), expI_eq (-((m : ℝ) * θ))]
  have hcos : Real.cos (-((m : ℝ) * θ)) = Real.cos ((m : ℝ) * θ) := Real.cos_neg _
  have hsin : Real.sin (-((m : ℝ) * θ)) = -Real.sin ((m : ℝ) * θ) := Real.sin_neg _
  rw [hcos, hsin]
  have hcos' : Real.cos ((m : ℝ) * θ) = Real.cos (m * θ) := by push_cast; ring_nf
  rw [hcos']
  push_cast
  ring

def Qeven (m : ℕ) (C : ℕ → ℝ) (s v : ℝ) : ℝ :=
  let a : ℕ → ℝ := fun j => ((trigPoly (2 * m) C).coeff j).re
  a (2 * m) * s ^ m +
    ∑ k ∈ Finset.Icc 1 (m / 5),
      2 * a (2 * m + 10 * k) * s ^ (m - 5 * k) * Rfun k s v

lemma trigValue_eq_Qeven_unit (m : ℕ) (C : ℕ → ℝ)
    (hrot : ∀ θ : ℝ, trigValue (2 * m) C (θ + Real.pi / 5) = trigValue (2 * m) C θ)
    (hmir : ∀ θ : ℝ, trigValue (2 * m) C (-θ) = trigValue (2 * m) C θ) (θ : ℝ) :
    trigValue (2 * m) C θ = Qeven m C 1 (Real.cos (10 * θ)) := by
  let P := trigPoly (2 * m) C
  let a : ℕ → ℝ := fun j => (P.coeff j).re
  set T := Complex.exp (↑θ * Complex.I)
  have hTne : T ≠ 0 := expI_ne_zero θ
  have hP := trigPoly_even_eq_symmPoly m C hrot hmir
  have hEval : P.eval T =
      (a (2 * m) : ℂ) * T ^ (2 * m) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          (a (2 * m + 10 * k) : ℂ) *
            (T ^ (2 * m + 10 * k) + T ^ (2 * m - 10 * k)) := by
    change (trigPoly (2 * m) C).eval T = _
    rw [hP, eval_symmPoly]
  have hTval : P.eval T = T ^ (2 * m) * (trigValue (2 * m) C θ : ℂ) :=
    trigPoly_eval_exp_trigValue (2 * m) C θ
  have hcancel :
      (trigValue (2 * m) C θ : ℂ) =
        (a (2 * m) : ℂ) +
          ∑ k ∈ Finset.Icc 1 (m / 5),
            (a (2 * m + 10 * k) : ℂ) *
              (T ^ (10 * k) + (T ^ (10 * k))⁻¹) := by
    have hEq := hTval.symm.trans hEval
    have hfact :
        (a (2 * m) : ℂ) * T ^ (2 * m) +
          ∑ k ∈ Finset.Icc 1 (m / 5),
            (a (2 * m + 10 * k) : ℂ) *
              (T ^ (2 * m + 10 * k) + T ^ (2 * m - 10 * k)) =
        T ^ (2 * m) * ((a (2 * m) : ℂ) +
          ∑ k ∈ Finset.Icc 1 (m / 5),
            (a (2 * m + 10 * k) : ℂ) *
              (T ^ (10 * k) + (T ^ (10 * k))⁻¹)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
      have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
      have hle : 10 * k ≤ 2 * m := by omega
      rw [pow_add]
      have hsub : T ^ (2 * m - 10 * k) = T ^ (2 * m) * (T ^ (10 * k))⁻¹ :=
        pow_sub₀ T hTne hle
      rw [hsub]
      ring
    rw [hfact] at hEq
    have hTpow : T ^ (2 * m) ≠ 0 := pow_ne_zero _ hTne
    exact mul_left_cancel₀ hTpow hEq
  have hreal : trigValue (2 * m) C θ =
      a (2 * m) +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          2 * a (2 * m + 10 * k) * Real.cos (10 * k * θ) := by
    apply Complex.ofReal_injective
    rw [hcancel]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hcos := expI_pow_add_inv (10 * k) θ
    have harg : (10 * k : ℕ) * θ = 10 * k * θ := by push_cast; ring
    rw [harg] at hcos
    have hc2 : T ^ (10 * k) + (T ^ (10 * k))⁻¹ =
        (2 * (Real.cos (10 * k * θ) : ℂ)) := by
      simpa [T] using hcos
    rw [hc2]
    push_cast
    ring
  rw [hreal]
  unfold Qeven
  simp only [one_pow, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Rfun_unit k θ]

lemma Rfun_scale (k : ℕ) (t s v : ℝ) :
    Rfun k (t ^ 2 * s) (t ^ 10 * v) = t ^ (10 * k) * Rfun k s v := by
  unfold Rfun
  rw [Finset.mul_sum, Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1 : (2 * t ^ 10 * v) ^ l = 2 ^ l * t ^ (10 * l) * v ^ l := by
    rw [mul_pow, mul_pow, ← pow_mul]
  have h2 : (t ^ 2 * s) ^ (5 * (k - l)) = t ^ (2 * (5 * (k - l))) * s ^ (5 * (k - l)) := by
    rw [mul_pow, ← pow_mul]
  rw [h1, h2]
  have hpow : t ^ (10 * k) = t ^ (10 * l + 2 * (5 * (k - l))) := by
    congr 1
    omega
  rw [hpow, pow_add]
  ring

lemma Qeven_scale (m : ℕ) (C : ℕ → ℝ) (t s v : ℝ) :
    Qeven m C (t ^ 2 * s) (t ^ 10 * v) = t ^ (2 * m) * Qeven m C s v := by
  simp only [Qeven]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul]
    ring
  · apply Finset.sum_congr rfl
    intro k hk
    have hk2 : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
    have hmul : k * 5 ≤ m := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk2
    rw [mul_pow, Rfun_scale k t s v]
    have hpow : t ^ (2 * m) = t ^ (2 * (m - 5 * k) + 10 * k) := by
      congr 1
      omega
    rw [hpow, pow_add]
    ring

lemma tenthHarmonic_eq_re (z : ℝ × ℝ) :
    tenthHarmonic z = ((⟨z.1, z.2⟩ : ℂ) ^ 10).re := by
  simp only [tenthHarmonic]
  have h : (⟨z.1, z.2⟩ : ℂ) = z.1 + z.2 * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  ring

lemma tenthHarmonic_polar (x y : ℝ) :
    tenthHarmonic (x, y) =
      Real.sqrt (x ^ 2 + y ^ 2) ^ 10 *
        Real.cos (10 * Complex.arg (⟨x, y⟩ : ℂ)) := by
  let w : ℂ := ⟨x, y⟩
  by_cases hw : w = 0
  · have hx : x = 0 := congrArg Complex.re hw
    have hy : y = 0 := congrArg Complex.im hw
    subst x; subst y
    norm_num [tenthHarmonic]
  · have hx : x = ‖w‖ * Real.cos (Complex.arg w) := by
      have h := Complex.norm_mul_cos_arg w
      rw [show w.re = x from rfl] at h
      exact h.symm
    have hy : y = ‖w‖ * Real.sin (Complex.arg w) := by
      have h := Complex.norm_mul_sin_arg w
      rw [show w.im = y from rfl] at h
      exact h.symm
    have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      apply Complex.ext
      · rw [show w.re = x from rfl]
        rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact hx
      · rw [show w.im = y from rfl]
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact hy
    have hnorm : x ^ 2 + y ^ 2 = ‖w‖ ^ 2 := by
      rw [hx, hy]
      nlinarith [Real.cos_sq_add_sin_sq (Complex.arg w)]
    have hw_power : w ^ 10 = (‖w‖ : ℂ) ^ 10 *
        Complex.exp (((10 * Complex.arg w : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hw_eq]
      rw [mul_pow]
      have hexp : (Complex.exp ((Complex.arg w : ℂ) * Complex.I)) ^ 10 =
          Complex.exp (((10 * Complex.arg w : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp]
    rw [tenthHarmonic_eq_re]
    change (w ^ 10).re = Real.sqrt (x ^ 2 + y ^ 2) ^ 10 *
      Real.cos (10 * Complex.arg w)
    rw [hw_power]
    rw [show (‖w‖ : ℂ) ^ 10 = ((‖w‖ ^ 10 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    rw [show Real.sqrt (x ^ 2 + y ^ 2) = ‖w‖ by
      rw [hnorm, Real.sqrt_sq_eq_abs, abs_norm]]

lemma diag_expand (n : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)
    (x y : ℝ) :
    D (fun _ => (x, y)) =
      ∑ k ∈ Finset.range (n+1),
        (∑ S ∈ Finset.univ.powersetCard k,
          D (fun i => if i ∈ S then (1, 0) else (0, 1))) * x^k * y^(n-k) := by
  let m : Fin n → ℝ × ℝ := fun _ => x • (1,0)
  let m' : Fin n → ℝ × ℝ := fun _ => y • (0,1)
  have hxy : (fun _ : Fin n => (x, y)) = m + m' := by
    funext i; ext <;> simp [m, m']
  rw [hxy, D.map_add_univ]
  have hsplit : ∀ S : Finset (Fin n),
      D (S.piecewise m m') =
        x^(S.card) * y^(n - S.card) * D (fun i => if i ∈ S then (1,0) else (0,1)) := by
    intro S
    have hvec : S.piecewise m m' =
        fun i => (if i ∈ S then x else y) • (if i ∈ S then (1,0) else (0,1)) := by
      funext i
      by_cases hi : i ∈ S <;> simp [m, m', hi]
    rw [hvec, D.map_smul_univ]
    have hprod : (∏ i : Fin n, if i ∈ S then x else y) = x^(S.card) * y^(n - S.card) := by
      rw [Finset.prod_ite]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not]
      have hcard : (Finset.univ \ S : Finset (Fin n)).card = n - S.card := by
        rw [Finset.card_sdiff]
        simp
      rw [Finset.prod_const, Finset.prod_const, hcard]
    rw [hprod, smul_eq_mul]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      S.card ∈ Finset.range (n+1) := by
    intro S hS
    rw [Finset.mem_range]
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
      (t := Finset.range (n+1)) (g := fun S : Finset (Fin n) => S.card)
      (f := fun S : Finset (Fin n) => D (S.piecewise m m')) hmaps]
  apply Finset.sum_congr rfl
  intro k hk
  have hfilter : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)) =
      Finset.univ.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
  rw [hfilter, Finset.sum_congr rfl (fun S hS => by
    rw [hsplit S, (Finset.mem_powersetCard.mp hS).2])]
  conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  ring


/-- The monomial coefficients of a homogeneous `n`-linear form on `ℝ²`. -/
def diagCoeff (n : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    D (fun i => if i ∈ S then (1, 0) else (0, 1))

lemma Rfun_zero {k : ℕ} (hk : 0 < k) : Rfun k 0 0 = 0 := by
  unfold Rfun
  rw [Finset.sum_eq_zero]
  · ring
  · intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases h : l = k
    · subst l
      simp [hk.ne']
    · have hpos : 5 * (k - l) ≠ 0 := by omega
      simp [h, hpos]

lemma diag_eq_Qeven (m : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) => ℝ × ℝ) ℝ)
    (hrot : ∀ θ : ℝ, trigValue (2 * m) (diagCoeff (2 * m) D) (θ + Real.pi / 5) =
      trigValue (2 * m) (diagCoeff (2 * m) D) θ)
    (hmir : ∀ θ : ℝ, trigValue (2 * m) (diagCoeff (2 * m) D) (-θ) =
      trigValue (2 * m) (diagCoeff (2 * m) D) θ)
    (x y : ℝ) :
    D (fun _ => (x, y)) =
      Qeven m (diagCoeff (2 * m) D) (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) := by
  let C := diagCoeff (2 * m) D
  have hD : D (fun _ => (x, y)) =
      ∑ k ∈ Finset.range (2 * m + 1), C k * x ^ k * y ^ (2 * m - k) := by
    simpa [C, diagCoeff] using diag_expand (2 * m) D x y
  rcases m with _ | m
  · -- n = 0
    have hQ : Qeven 0 C (x ^ 2 + y ^ 2) (tenthHarmonic (x, y)) = C 0 := by
      simp [Qeven, trigPoly]
    rw [hQ, hD]
    simp [C]
  · -- n = 2(m+1)
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    let θ : ℝ := Complex.arg (⟨x, y⟩ : ℂ)
    have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = r := by
      simp [r, Complex.norm_def, Complex.normSq_apply, sq]
    have hx : x = r * Real.cos θ := by
      have h := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
      rw [hnorm, show Complex.arg (⟨x, y⟩ : ℂ) = θ from rfl,
        show (⟨x, y⟩ : ℂ).re = x from rfl] at h
      exact h.symm
    have hy : y = r * Real.sin θ := by
      have h := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
      rw [hnorm, show Complex.arg (⟨x, y⟩ : ℂ) = θ from rfl,
        show (⟨x, y⟩ : ℂ).im = y from rfl] at h
      exact h.symm
    have hH : D (fun _ => (x, y)) =
        r ^ (2 * (m + 1)) * trigValue (2 * (m + 1)) C θ := by
      rw [hD]
      unfold trigValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hx' : x ^ k = r ^ k * Real.cos θ ^ k := by rw [hx, mul_pow]
      have hy' : y ^ (2 * (m + 1) - k) =
          r ^ (2 * (m + 1) - k) * Real.sin θ ^ (2 * (m + 1) - k) := by
        rw [hy, mul_pow]
      rw [hx', hy']
      have hp : r ^ k * r ^ (2 * (m + 1) - k) = r ^ (2 * (m + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      calc C k * (r ^ k * Real.cos θ ^ k) *
            (r ^ (2 * (m + 1) - k) * Real.sin θ ^ (2 * (m + 1) - k))
          = (r ^ k * r ^ (2 * (m + 1) - k)) *
              (C k * Real.cos θ ^ k * Real.sin θ ^ (2 * (m + 1) - k)) := by ring
        _ = r ^ (2 * (m + 1)) *
              (C k * Real.cos θ ^ k * Real.sin θ ^ (2 * (m + 1) - k)) := by rw [hp]
    rw [hH, trigValue_eq_Qeven_unit (m + 1) C hrot hmir θ]
    have hs_val : r ^ 2 = x ^ 2 + y ^ 2 := by
      simp [r, Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
    have hv_val : r ^ 10 * Real.cos (10 * θ) = tenthHarmonic (x, y) := by
      have h := tenthHarmonic_polar x y
      simpa [r, θ] using h.symm
    have hscale := Qeven_scale (m + 1) C r 1 (Real.cos (10 * θ))
    simp only [mul_one, one_pow] at hscale
    -- hscale : Qeven (m+1) C (r^2) (r^10 * cos) = r^(2(m+1)) * Qeven ... 1 cos
    rw [← hscale, hs_val, hv_val]

lemma abs_diagCoeff_le (n : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) (k : ℕ) :
    |diagCoeff n D k| ≤ (Nat.choose n k : ℝ) * ‖D‖ := by
  unfold diagCoeff
  have h1 : |∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      D (fun i => if i ∈ S then (1, 0) else (0, 1))| ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ‖D (fun i => if i ∈ S then (1, 0) else (0, 1))‖ := by
    simpa [Real.norm_eq_abs] using
      (Finset.abs_sum_le_sum_abs (f := fun S : Finset (Fin n) =>
        D (fun i => if i ∈ S then (1, 0) else (0, 1)))
        (s := (Finset.univ : Finset (Fin n)).powersetCard k))
  refine h1.trans ?_
  have h2 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ‖D (fun i => if i ∈ S then (1, 0) else (0, 1))‖ ≤ ‖D‖ := by
    intro S hS
    refine (ContinuousMultilinearMap.le_opNorm D _).trans ?_
    have hprod : (∏ i : Fin n, ‖if i ∈ S then ((1, 0) : ℝ × ℝ) else (0, 1)‖) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      split_ifs <;> simp
    rw [hprod, mul_one]
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ‖D (fun i => if i ∈ S then (1, 0) else (0, 1))‖
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ‖D‖ :=
        Finset.sum_le_sum h2
    _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card * ‖D‖ := by simp
    _ = (Nat.choose n k : ℝ) * ‖D‖ := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma abs_trigValue_le (n : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)
    (θ : ℝ) :
    |trigValue n (diagCoeff n D) θ| ≤ (2 : ℝ) ^ n * ‖D‖ := by
  unfold trigValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |diagCoeff n D k * Real.cos θ ^ k * Real.sin θ ^ (n - k)| ≤
        (Nat.choose n k : ℝ) * ‖D‖ := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc := abs_diagCoeff_le n D k
    have hcos : |Real.cos θ| ^ k ≤ 1 := by
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hsin : |Real.sin θ| ^ (n - k) ≤ 1 := by
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    have hnorm : 0 ≤ ‖D‖ := norm_nonneg _
    calc |diagCoeff n D k * Real.cos θ ^ k * Real.sin θ ^ (n - k)|
        = |diagCoeff n D k| * |Real.cos θ| ^ k * |Real.sin θ| ^ (n - k) := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ ((Nat.choose n k : ℝ) * ‖D‖) * 1 * 1 := by
          gcongr
      _ = (Nat.choose n k : ℝ) * ‖D‖ := by ring
  calc ∑ k ∈ Finset.range (n + 1),
        |diagCoeff n D k * Real.cos θ ^ k * Real.sin θ ^ (n - k)|
      ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * ‖D‖ :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) * ‖D‖ := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ n * ‖D‖ := by
        congr 1
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        simp

lemma trigPoly_coeff_bound (n : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)
    (j : ℕ) :
    ‖(trigPoly n (diagCoeff n D)).coeff j‖ ≤ (2 : ℝ) ^ n * ‖D‖ := by
  let P := trigPoly n (diagCoeff n D)
  let M : ℝ := (2 : ℝ) ^ n * ‖D‖
  have hMnonneg : 0 ≤ M := by positivity
  have hcircle : ∀ x ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|, ‖P.eval x‖ ^ 2 ≤ M ^ 2 := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hxeq : x = Complex.exp (↑(Complex.arg x) * Complex.I) := by
      apply Complex.ext
      · have h := Complex.norm_mul_cos_arg x
        rw [hxnorm, one_mul] at h
        rw [← h]
        simp [Complex.exp_ofReal_mul_I_re]
      · have h := Complex.norm_mul_sin_arg x
        rw [hxnorm, one_mul] at h
        rw [← h]
        simp [Complex.exp_ofReal_mul_I_im]
    have hval := trigPoly_eval_exp_trigValue n (diagCoeff n D) (Complex.arg x)
    have hPx : P.eval x = x ^ n * (trigValue n (diagCoeff n D) (Complex.arg x) : ℂ) := by
      rw [← hxeq] at hval
      simpa [P] using hval
    have htrig := abs_trigValue_le n D (Complex.arg x)
    have hnormval : ‖P.eval x‖ ≤ M := by
      rw [hPx, norm_mul, norm_pow, hxnorm, one_pow, one_mul, Complex.norm_real]
      exact htrig
    nlinarith [norm_nonneg (P.eval x), hMnonneg]
  have hsq : ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 ≤ M ^ 2 := by
    rw [P.sum_sq_norm_coeff_eq_circleAverage]
    have hcont : Continuous (fun x : ℂ => ‖P.eval x‖ ^ 2) := by fun_prop
    have hint : CircleIntegrable (fun x : ℂ => ‖P.eval x‖ ^ 2) 0 1 :=
      hcont.continuousOn.circleIntegrable (by norm_num)
    refine Real.circleAverage_mono_on_of_le_circle hint ?_
    intro x hx
    exact hcircle x (by simpa using hx)
  by_cases hmem : j ∈ P.support
  · have hsingle : ‖P.coeff j‖ ^ 2 ≤ ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 := by
      refine Finset.single_le_sum (s := P.support) (f := fun i => ‖P.coeff i‖ ^ 2) ?_ hmem
      intro i hi
      positivity
    have hle : ‖P.coeff j‖ ^ 2 ≤ M ^ 2 := hsingle.trans hsq
    nlinarith [norm_nonneg (P.coeff j), hMnonneg]
  · have hzero : P.coeff j = 0 := by
      simpa [Polynomial.mem_support_iff] using hmem
    change ‖P.coeff j‖ ≤ M
    simp [hzero, hMnonneg]

end Sphere.Work.M612.M3
