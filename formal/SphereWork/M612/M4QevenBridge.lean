import SphereWork.M612.M3Descent

noncomputable section
open scoped Topology BigOperators
open Filter Set Polynomial

namespace Sphere.Work.M612.M4
open Sphere.Work.M612.M3

/-- Coefficient of `s^(m-5b) v^b` in the Chebyshev regrouping `Qeven m C s v`. -/
def qevenCoeff (m : ℕ) (C : ℕ → ℝ) (b : ℕ) : ℝ :=
  (if b = 0 then ((trigPoly (2 * m) C).coeff (2 * m)).re else 0) +
    (∑ k ∈ Finset.Icc (max 1 b) (m / 5),
      ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
        (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b) * (2 : ℝ) ^ b

lemma Qeven_eq_sum_qevenCoeff (m : ℕ) (C : ℕ → ℝ) (s v : ℝ) :
    Qeven m C s v =
      ∑ b ∈ Finset.range (m / 5 + 1),
        qevenCoeff m C b * s ^ (m - 5 * b) * v ^ b := by
  unfold Qeven
  dsimp only
  set a : ℕ → ℝ := fun j => ((trigPoly (2 * m) C).coeff j).re
  -- split the right-hand side into the base term and the k>=1 double sum
  have hRHS :
      (∑ b ∈ Finset.range (m / 5 + 1),
        qevenCoeff m C b * s ^ (m - 5 * b) * v ^ b) =
      a (2 * m) * s ^ m +
        ∑ k ∈ Finset.Icc 1 (m / 5),
          ∑ l ∈ Finset.range (k + 1),
            a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l *
              (2 : ℝ) ^ l * s ^ (m - 5 * l) * v ^ l := by
    have hq : ∀ b : ℕ,
        qevenCoeff m C b * s ^ (m - 5 * b) * v ^ b =
        (if b = 0 then a (2 * m) else 0) * s ^ (m - 5 * b) * v ^ b +
        ∑ k ∈ Finset.Icc (max 1 b) (m / 5),
          a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
            (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b := by
      intro b
      unfold qevenCoeff
      simp only [a]
      rw [add_mul, add_mul]
      simp only [Finset.sum_mul]
    simp_rw [hq]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- base term
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hb0
        simp [hb0]
      · intro h0
        simp at h0
    · -- double sum: swap the order
      have hfilt : ∀ b : ℕ,
          (∑ k ∈ Finset.Icc (max 1 b) (m / 5),
            a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
              (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b) =
          ∑ k ∈ Finset.range (m / 5 + 1),
            if 1 ≤ k ∧ b ≤ k then
              a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
                (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b
            else 0 := by
        intro b
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp [Finset.mem_Icc, Finset.mem_range]
        omega
      simp_rw [hfilt]
      rw [Finset.sum_comm]
      -- restrict the outer k sum to Icc 1 (m/5)
      have houter :
          (∑ k ∈ Finset.range (m / 5 + 1),
            ∑ b ∈ Finset.range (m / 5 + 1),
              if 1 ≤ k ∧ b ≤ k then
                a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
                  (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b
              else 0) =
          ∑ k ∈ Finset.Icc 1 (m / 5),
            ∑ b ∈ Finset.range (m / 5 + 1),
              if 1 ≤ k ∧ b ≤ k then
                a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
                  (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b
              else 0 := by
        symm
        refine Finset.sum_subset ?hsub ?hzero
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          exact Nat.lt_succ_of_le hk.2
        · intro k hk_range hk_not
          have hk0 : k = 0 := by
            by_contra hkne
            apply hk_not
            have hklt : k < m / 5 + 1 := by simpa [Finset.mem_range] using hk_range
            have hkle : k ≤ m / 5 := Nat.lt_succ_iff.mp hklt
            exact Finset.mem_Icc.mpr ⟨by omega, hkle⟩
          subst k
          simp
      rw [houter]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
      have hinner :
          (∑ b ∈ Finset.range (m / 5 + 1),
            if 1 ≤ k ∧ b ≤ k then
              a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
                (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b
            else 0) =
          ∑ b ∈ Finset.range (k + 1),
            a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b *
              (2 : ℝ) ^ b * s ^ (m - 5 * b) * v ^ b := by
        simp only [hk1, true_and]
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp [Finset.mem_range]
        omega
      rw [hinner]
  rw [hRHS]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
  have h5k : 5 * k ≤ m := by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mp hk_le
    omega
  unfold Rfun
  calc 2 * a (2 * m + 10 * k) * s ^ (m - 5 * k) *
        ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
          (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l * (2 * v) ^ l *
            s ^ (5 * (k - l)))
      = (a (2 * m + 10 * k) * s ^ (m - 5 * k)) *
          ∑ l ∈ Finset.range (k + 1),
            (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l * (2 * v) ^ l *
              s ^ (5 * (k - l)) := by ring
    _ = ∑ l ∈ Finset.range (k + 1),
          (a (2 * m + 10 * k) * s ^ (m - 5 * k)) *
            ((Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l * (2 * v) ^ l *
              s ^ (5 * (k - l))) := by rw [Finset.mul_sum]
    _ = ∑ l ∈ Finset.range (k + 1),
          a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l *
            (2 : ℝ) ^ l * s ^ (m - 5 * l) * v ^ l := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hpow : s ^ (m - 5 * k) * s ^ (5 * (k - l)) = s ^ (m - 5 * l) := by
          rw [← pow_add]
          congr 1
          have h1 : 5 * l ≤ 5 * k := Nat.mul_le_mul_left 5 hl_le
          omega
        calc (a (2 * m + 10 * k) * s ^ (m - 5 * k)) *
              ((Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l * (2 * v) ^ l *
                s ^ (5 * (k - l)))
            = a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l *
                (2 * v) ^ l * (s ^ (m - 5 * k) * s ^ (5 * (k - l))) := by ring
          _ = a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l *
                (2 * v) ^ l * s ^ (m - 5 * l) := by rw [hpow]
          _ = a (2 * m + 10 * k) * (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l *
                (2 : ℝ) ^ l * s ^ (m - 5 * l) * v ^ l := by
              rw [mul_pow]
              ring

lemma abs_trigValue_le_sum (n : ℕ) (C : ℕ → ℝ) (θ : ℝ) :
    |trigValue n C θ| ≤ ∑ k ∈ Finset.range (n + 1), |C k| := by
  unfold trigValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  have hc : |Real.cos θ| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hs : |Real.sin θ| ^ (n - k) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hCnn : 0 ≤ |C k| := abs_nonneg _
  calc |C k| * |Real.cos θ| ^ k * |Real.sin θ| ^ (n - k)
      ≤ |C k| * 1 * 1 := by gcongr
    _ = |C k| := by ring

lemma norm_trigPoly_coeff_le (n : ℕ) (C : ℕ → ℝ) (j : ℕ) :
    ‖(trigPoly n C).coeff j‖ ≤ ∑ k ∈ Finset.range (n + 1), |C k| := by
  let P := trigPoly n C
  let M : ℝ := ∑ k ∈ Finset.range (n + 1), |C k|
  have hMnonneg : 0 ≤ M := by dsimp [M]; positivity
  have hcircle : ∀ x ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|, ‖P.eval x‖ ^ 2 ≤ M ^ 2 := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hxeq : x = Complex.exp (↑(Complex.arg x) * Complex.I) := by
      apply Complex.ext
      · have h := Complex.norm_mul_cos_arg x
        rw [hxnorm, one_mul] at h
        rw [← h]; simp [Complex.exp_ofReal_mul_I_re]
      · have h := Complex.norm_mul_sin_arg x
        rw [hxnorm, one_mul] at h
        rw [← h]; simp [Complex.exp_ofReal_mul_I_im]
    have hval := trigPoly_eval_exp_trigValue n C (Complex.arg x)
    have hPx : P.eval x = x ^ n * (trigValue n C (Complex.arg x) : ℂ) := by
      rw [← hxeq] at hval; simpa [P] using hval
    have htrig : |trigValue n C (Complex.arg x)| ≤ M := by
      simpa [M] using abs_trigValue_le_sum n C (Complex.arg x)
    have hnormval : ‖P.eval x‖ ≤ M := by
      rw [hPx, norm_mul, norm_pow, hxnorm, one_pow, one_mul, Complex.norm_real]; exact htrig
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
      intro i hi; positivity
    have hle : ‖P.coeff j‖ ^ 2 ≤ M ^ 2 := hsingle.trans hsq
    nlinarith [norm_nonneg (P.coeff j), hMnonneg]
  · have hzero : P.coeff j = 0 := by simpa [Polynomial.mem_support_iff] using hmem
    change ‖P.coeff j‖ ≤ M
    simp [hzero, hMnonneg]

lemma abs_trigPoly_coeff_re_le (n : ℕ) (C : ℕ → ℝ) (j : ℕ) :
    |((trigPoly n C).coeff j).re| ≤ ∑ k ∈ Finset.range (n + 1), |C k| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  exact norm_trigPoly_coeff_le n C j

lemma chebC_coeff_abs_le (k l : ℕ) :
    |(Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff l| ≤ 2 * (4 : ℝ) ^ k := by
  induction k using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    rcases k with _ | _ | n
    · have h0 : ((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
      rw [h0, Polynomial.Chebyshev.C_zero]
      change |(Polynomial.C (2 : ℝ)).coeff l| ≤ 2 * (4 : ℝ) ^ 0
      rw [Polynomial.coeff_C]
      split_ifs <;> norm_num
    · have h1 : (((0 + 1 : ℕ) : ℤ)) = (1 : ℤ) := by norm_num
      rw [h1, Polynomial.Chebyshev.C_one]
      change |(Polynomial.X : Polynomial ℝ).coeff l| ≤ 2 * (4 : ℝ) ^ (0 + 1)
      rw [Polynomial.coeff_X]
      split_ifs <;> norm_num
    · have hrec := Polynomial.Chebyshev.C_add_two (R := ℝ) (n : ℤ)
      have hcast : (((n + 2 : ℕ) : ℤ)) = (n : ℤ) + 2 := by push_cast; ring
      rw [hcast, hrec, Polynomial.coeff_sub]
      have hX : ∀ (p : Polynomial ℝ) (l : ℕ),
          (Polynomial.X * p).coeff l =
            if l = 0 then 0 else p.coeff (l - 1) := by
        intro p l
        rcases l with _ | l
        · simp
        · simp [Polynomial.coeff_X_mul]
      rw [hX]
      by_cases hl : l = 0
      · subst l
        simp only [if_true, zero_sub, abs_neg]
        have h1 : |(Polynomial.Chebyshev.C ℝ (n : ℤ)).coeff 0| ≤ 2 * (4 : ℝ) ^ n :=
          ih n (by omega) 0
        have h4 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [abs_nonneg ((Polynomial.Chebyshev.C ℝ (n : ℤ)).coeff 0)]
      · simp only [hl, if_false]
        have h1 : |(Polynomial.Chebyshev.C ℝ (((n + 1 : ℕ) : ℤ))).coeff (l - 1)| ≤
            2 * (4 : ℝ) ^ (n + 1) := by
          simpa using (ih (n + 1) (by omega) (l - 1))
        have h2 : |(Polynomial.Chebyshev.C ℝ (n : ℤ)).coeff l| ≤ 2 * (4 : ℝ) ^ n :=
          ih n (by omega) l
        let A : ℝ := (Polynomial.Chebyshev.C ℝ (((n + 1 : ℕ) : ℤ))).coeff (l - 1)
        let B : ℝ := (Polynomial.Chebyshev.C ℝ (n : ℤ)).coeff l
        have htri : |A - B| ≤ |A| + |B| := abs_sub A B
        have hpos : (0 : ℝ) ≤ 4 ^ n := by positivity
        calc |A - B|
            ≤ |A| + |B| := htri
          _ ≤ 2 * (4 : ℝ) ^ (n + 1) + 2 * (4 : ℝ) ^ n := add_le_add h1 h2
          _ = 2 * (4 : ℝ) ^ n * 5 := by rw [pow_succ]; ring
          _ ≤ 2 * (4 : ℝ) ^ (n + 2) := by
              rw [pow_succ, pow_succ]
              nlinarith [hpos]


lemma abs_qevenCoeff_le (m : ℕ) (C : ℕ → ℝ) (b : ℕ) (hb : b ≤ m) :
    |qevenCoeff m C b| ≤
      (∑ k ∈ Finset.range (2 * m + 1), |C k|) *
        (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by
  set S : ℝ := ∑ k ∈ Finset.range (2 * m + 1), |C k|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  unfold qevenCoeff
  have hbase : |(if b = 0 then ((trigPoly (2 * m) C).coeff (2 * m)).re else 0)| ≤ S := by
    split_ifs
    · simpa [S] using abs_trigPoly_coeff_re_le (2 * m) C (2 * m)
    · simp [hS]
  have hsum : |∑ k ∈ Finset.Icc (max 1 b) (m / 5),
      ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
        (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b| ≤
      S * (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by
    have hterm : ∀ k ∈ Finset.Icc (max 1 b) (m / 5),
        |((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
          (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b| ≤
          S * (2 * (4 : ℝ) ^ (m / 5)) := by
      intro k hk
      have hk2 : k ≤ m / 5 := (Finset.mem_Icc.mp hk).2
      have hak : |((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re| ≤ S := by
        simpa [S] using abs_trigPoly_coeff_re_le (2 * m) C (2 * m + 10 * k)
      have hck : |(Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b| ≤ 2 * (4 : ℝ) ^ k :=
        chebC_coeff_abs_le k b
      have h4k : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (m / 5) :=
        pow_le_pow_right₀ (by norm_num) hk2
      rw [abs_mul]
      calc |((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re| *
            |(Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b|
          ≤ S * (2 * (4 : ℝ) ^ k) := by gcongr
        _ ≤ S * (2 * (4 : ℝ) ^ (m / 5)) := by gcongr
    calc |∑ k ∈ Finset.Icc (max 1 b) (m / 5),
          ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
            (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b|
        ≤ ∑ k ∈ Finset.Icc (max 1 b) (m / 5),
            S * (2 * (4 : ℝ) ^ (m / 5)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = ((Finset.Icc (max 1 b) (m / 5)).card : ℝ) * (S * (2 * (4 : ℝ) ^ (m / 5))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (S * (2 * (4 : ℝ) ^ (m / 5))) := by
          have hcard : (Finset.Icc (max 1 b) (m / 5)).card ≤ m + 1 := by
            have hsub : Finset.Icc (max 1 b) (m / 5) ⊆ Finset.range (m / 5 + 1) := by
              intro x hx
              simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
              omega
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_range] at h1
            exact h1.trans (Nat.succ_le_succ (Nat.div_le_self m 5))
          have hcardR : ((Finset.Icc (max 1 b) (m / 5)).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast hcard
          have hSp : 0 ≤ S * (2 * (4 : ℝ) ^ (m / 5)) := by positivity
          exact mul_le_mul_of_nonneg_right hcardR hSp
      _ ≤ S * (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by
          have h4 : (4 : ℝ) ^ (m / 5) ≤ (4 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) (Nat.div_le_self m 5)
          calc ((m + 1 : ℕ) : ℝ) * (S * (2 * (4 : ℝ) ^ (m / 5)))
              ≤ ((m + 1 : ℕ) : ℝ) * (S * (2 * (4 : ℝ) ^ m)) := by gcongr
            _ = S * (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by push_cast; ring
  have h2b : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hb
  have hsum2 : |(∑ k ∈ Finset.Icc (max 1 b) (m / 5),
      ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
        (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b) * (2 : ℝ) ^ b| ≤
      S * (2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc |∑ k ∈ Finset.Icc (max 1 b) (m / 5),
          ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
            (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b| * (2 : ℝ) ^ b
        ≤ (S * (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m)) * (2 : ℝ) ^ b := by gcongr
      _ ≤ (S * (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m)) * (2 : ℝ) ^ m := by gcongr
      _ = S * (2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by
          have h8 : (8 : ℝ) ^ m = (4 : ℝ) ^ m * (2 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          rw [h8]
          ring
  calc |(if b = 0 then ((trigPoly (2 * m) C).coeff (2 * m)).re else 0) +
        (∑ k ∈ Finset.Icc (max 1 b) (m / 5),
          ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
            (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b) * (2 : ℝ) ^ b|
      ≤ |(if b = 0 then ((trigPoly (2 * m) C).coeff (2 * m)).re else 0)| +
          |(∑ k ∈ Finset.Icc (max 1 b) (m / 5),
            ((trigPoly (2 * m) C).coeff (2 * m + 10 * k)).re *
              (Polynomial.Chebyshev.C ℝ (k : ℤ)).coeff b) * (2 : ℝ) ^ b| :=
        abs_add_le _ _
    _ ≤ S + S * (2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := add_le_add hbase hsum2
    _ = S * (1 + 2 * ((m : ℝ) + 1) * (8 : ℝ) ^ m) := by ring


end Sphere.Work.M612.M4
