import SphereWork.M723.EdgeBase

/-! # M723：十八组内积的仿射下界（每组一条引理）

盒中心 `c.a`、半径 `c.r`，点 `ω` 满足 `|ω j - c.a j| ≤ c.r j`。对每组 `g` 证明
`R.t + Σ R.g_j·(ω j - c.a j) - R.loss ≤ tg_g(ω)`，其中各项是运算图的实数规格。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

/-- 盒内的点。 -/
def InBox (c : Ctr) (ω : Fin 7 → ℝ) : Prop := ∀ j, |ω j - c.a j| ≤ c.r j

/-- 点的七个角。 -/
def angOf (ω : Fin 7 → ℝ) : Ang := ⟨ω 0, ω 1, ω 2, ω 3, ω 4, ω 5, ω 6⟩

variable (c : Ctr)

/-! ## 组合角 -/

lemma cy_v : R.cy c = cos (c.a 4 + c.a 5) := by
  rw [R.cy_eq, cos_add (c.a 4) (c.a 5)]; rfl
lemma sy_v : R.sy c = sin (c.a 4 + c.a 5) := by
  rw [R.sy_eq, sin_add (c.a 4) (c.a 5)]; rfl
lemma cz_v : R.cz c = cos ((c.a 4 + c.a 5) + c.a 6) := by
  rw [R.cz_eq, cy_v c, sy_v c, cos_add ((c.a 4 + c.a 5)) (c.a 6)]; rfl
lemma sz_v : R.sz c = sin ((c.a 4 + c.a 5) + c.a 6) := by
  rw [R.sz_eq, cy_v c, sy_v c, sin_add ((c.a 4 + c.a 5)) (c.a 6)]; rfl
lemma cxpp_v : R.cxpp c = cos (c.a 4 + c.a 2) := by
  rw [R.cxpp_eq, cos_add (c.a 4) (c.a 2)]; rfl
lemma sxpp_v : R.sxpp c = sin (c.a 4 + c.a 2) := by
  rw [R.sxpp_eq, sin_add (c.a 4) (c.a 2)]; rfl
lemma cxmp_v : R.cxmp c = cos (c.a 4 - c.a 2) := by
  rw [R.cxmp_eq, cos_sub (c.a 4) (c.a 2)]; rfl
lemma sxmp_v : R.sxmp c = sin (c.a 4 - c.a 2) := by
  rw [R.sxmp_eq, sin_sub (c.a 4) (c.a 2)]; rfl
lemma cfpq_v : R.cfpq c = cos (c.a 6 + c.a 3) := by
  rw [R.cfpq_eq, cos_add (c.a 6) (c.a 3)]; rfl
lemma sfpq_v : R.sfpq c = sin (c.a 6 + c.a 3) := by
  rw [R.sfpq_eq, sin_add (c.a 6) (c.a 3)]; rfl
lemma cfmq_v : R.cfmq c = cos (c.a 6 - c.a 3) := by
  rw [R.cfmq_eq, cos_sub (c.a 6) (c.a 3)]; rfl
lemma sfmq_v : R.sfmq c = sin (c.a 6 - c.a 3) := by
  rw [R.sfmq_eq, sin_sub (c.a 6) (c.a 3)]; rfl
lemma cypq_v : R.cypq c = cos ((c.a 4 + c.a 5) + c.a 3) := by
  rw [R.cypq_eq, cy_v c, sy_v c, cos_add ((c.a 4 + c.a 5)) (c.a 3)]; rfl
lemma sypq_v : R.sypq c = sin ((c.a 4 + c.a 5) + c.a 3) := by
  rw [R.sypq_eq, cy_v c, sy_v c, sin_add ((c.a 4 + c.a 5)) (c.a 3)]; rfl
lemma cymq_v : R.cymq c = cos ((c.a 4 + c.a 5) - c.a 3) := by
  rw [R.cymq_eq, cy_v c, sy_v c, cos_sub ((c.a 4 + c.a 5)) (c.a 3)]; rfl
lemma symq_v : R.symq c = sin ((c.a 4 + c.a 5) - c.a 3) := by
  rw [R.symq_eq, cy_v c, sy_v c, sin_sub ((c.a 4 + c.a 5)) (c.a 3)]; rfl
lemma cdf_v : R.cdf c = cos (c.a 5 + c.a 6) := by
  rw [R.cdf_eq, cos_add (c.a 5) (c.a 6)]; rfl
lemma sdf_v : R.sdf c = sin (c.a 5 + c.a 6) := by
  rw [R.sdf_eq, sin_add (c.a 5) (c.a 6)]; rfl
lemma cdfpp_v : R.cdfpp c = cos ((c.a 5 + c.a 6) + c.a 2) := by
  rw [R.cdfpp_eq, cdf_v c, sdf_v c, cos_add ((c.a 5 + c.a 6)) (c.a 2)]; rfl
lemma sdfpp_v : R.sdfpp c = sin ((c.a 5 + c.a 6) + c.a 2) := by
  rw [R.sdfpp_eq, cdf_v c, sdf_v c, sin_add ((c.a 5 + c.a 6)) (c.a 2)]; rfl
lemma cdfmp_v : R.cdfmp c = cos ((c.a 5 + c.a 6) - c.a 2) := by
  rw [R.cdfmp_eq, cdf_v c, sdf_v c, cos_sub ((c.a 5 + c.a 6)) (c.a 2)]; rfl
lemma sdfmp_v : R.sdfmp c = sin ((c.a 5 + c.a 6) - c.a 2) := by
  rw [R.sdfmp_eq, cdf_v c, sdf_v c, sin_sub ((c.a 5 + c.a 6)) (c.a 2)]; rfl
lemma cppq_v : R.cppq c = cos (c.a 2 + c.a 3) := by
  rw [R.cppq_eq, cos_add (c.a 2) (c.a 3)]; rfl
lemma sppq_v : R.sppq c = sin (c.a 2 + c.a 3) := by
  rw [R.sppq_eq, sin_add (c.a 2) (c.a 3)]; rfl
lemma cpmq_v : R.cpmq c = cos (c.a 2 - c.a 3) := by
  rw [R.cpmq_eq, cos_sub (c.a 2) (c.a 3)]; rfl
lemma spmq_v : R.spmq c = sin (c.a 2 - c.a 3) := by
  rw [R.spmq_eq, sin_sub (c.a 2) (c.a 3)]; rfl
lemma ca14_v : R.ca14 c = cos (c.a 5 - (c.a 2 + c.a 3)) := by
  rw [R.ca14_eq, cppq_v c, sppq_v c, cos_sub (c.a 5) ((c.a 2 + c.a 3))]; rfl
lemma sa14_v : R.sa14 c = sin (c.a 5 - (c.a 2 + c.a 3)) := by
  rw [R.sa14_eq, cppq_v c, sppq_v c, sin_sub (c.a 5) ((c.a 2 + c.a 3))]; rfl
lemma ca15_v : R.ca15 c = cos (c.a 5 + (c.a 2 + c.a 3)) := by
  rw [R.ca15_eq, cppq_v c, sppq_v c, cos_add (c.a 5) ((c.a 2 + c.a 3))]; rfl
lemma sa15_v : R.sa15 c = sin (c.a 5 + (c.a 2 + c.a 3)) := by
  rw [R.sa15_eq, cppq_v c, sppq_v c, sin_add (c.a 5) ((c.a 2 + c.a 3))]; rfl
lemma ca16_v : R.ca16 c = cos (c.a 5 - (c.a 2 - c.a 3)) := by
  rw [R.ca16_eq, cpmq_v c, spmq_v c, cos_sub (c.a 5) ((c.a 2 - c.a 3))]; rfl
lemma sa16_v : R.sa16 c = sin (c.a 5 - (c.a 2 - c.a 3)) := by
  rw [R.sa16_eq, cpmq_v c, spmq_v c, sin_sub (c.a 5) ((c.a 2 - c.a 3))]; rfl
lemma ca17_v : R.ca17 c = cos (c.a 5 + (c.a 2 - c.a 3)) := by
  rw [R.ca17_eq, cpmq_v c, spmq_v c, cos_add (c.a 5) ((c.a 2 - c.a 3))]; rfl
lemma sa17_v : R.sa17 c = sin (c.a 5 + (c.a 2 - c.a 3)) := by
  rw [R.sa17_eq, cpmq_v c, spmq_v c, sin_add (c.a 5) ((c.a 2 - c.a 3))]; rfl

lemma c2l_v : R.c2l c = cos (2 * c.a 0) := by
  rw [R.c2l_eq, two_mul, cos_add]; rfl
lemma s2l_v : R.s2l c = sin (2 * c.a 0) := by
  rw [R.s2l_eq, two_mul, sin_add]; push_cast; simp only [R.cl, R.sl]; ring
lemma c2m_v : R.c2m c = cos (2 * c.a 1) := by
  rw [R.c2m_eq, two_mul, cos_add]; rfl
lemma s2m_v : R.s2m c = sin (2 * c.a 1) := by
  rw [R.s2m_eq, two_mul, sin_add]; push_cast; simp only [R.cm, R.sm]; ring
lemma c2p_v : R.c2p c = cos (2 * c.a 2) := by
  rw [R.c2p_eq, two_mul, cos_add]; rfl
lemma s2p_v : R.s2p c = sin (2 * c.a 2) := by
  rw [R.s2p_eq, two_mul, sin_add]; push_cast; simp only [R.cp, R.sp]; ring
lemma c2q_v : R.c2q c = cos (2 * c.a 3) := by
  rw [R.c2q_eq, two_mul, cos_add]; rfl
lemma s2q_v : R.s2q c = sin (2 * c.a 3) := by
  rw [R.s2q_eq, two_mul, sin_add]; push_cast; simp only [R.cq, R.sq]; ring

/-! ## 单角组 0–3 -/

lemma single_kind {θ x W val lin loss : ℝ} (hx : |x| ≤ W) (hval : val = cos θ)
    (hlin : lin = -(x * sin θ))
    (hloss : loss = W * W / 2 * max 0 (min (val + W / ((3 : ℕ) : ℝ)) 1)) :
    val + lin - loss ≤ cos (θ + x) := by
  have h := single_lb θ x W hx
  rw [hloss, hval, hlin]; push_cast; linarith

theorem edge0 (hb : InBox c ω) :
    R.c2l c + R.g0_0 c * (ω 0 - c.a 0) - R.loss0 c ≤ (angOf ω).tg 0 := by
  have hx : |2 * (ω 0 - c.a 0)| ≤ ((2 : ℕ) : ℝ) * R.rl c := by
    rw [abs_mul, abs_two]; push_cast; exact mul_le_mul_of_nonneg_left (hb 0) (by norm_num)
  have key := single_kind (θ := 2 * c.a 0) (val := R.c2l c) (lin := R.g0_0 c * (ω 0 - c.a 0))
    (loss := R.loss0 c) hx (c2l_v c)
    (by rw [R.g0_0_eq, s2l_v c]; push_cast; ring) (by rw [R.loss0_eq])
  have e : 2 * c.a 0 + 2 * (ω 0 - c.a 0) = 2 * ω 0 := by ring
  rw [e] at key; exact key

theorem edge1 (hb : InBox c ω) :
    R.c2m c + R.g1_1 c * (ω 1 - c.a 1) - R.loss1 c ≤ (angOf ω).tg 1 := by
  have hx : |2 * (ω 1 - c.a 1)| ≤ ((2 : ℕ) : ℝ) * R.rm c := by
    rw [abs_mul, abs_two]; push_cast; exact mul_le_mul_of_nonneg_left (hb 1) (by norm_num)
  have key := single_kind (θ := 2 * c.a 1) (val := R.c2m c) (lin := R.g1_1 c * (ω 1 - c.a 1))
    (loss := R.loss1 c) hx (c2m_v c)
    (by rw [R.g1_1_eq, s2m_v c]; push_cast; ring) (by rw [R.loss1_eq])
  have e : 2 * c.a 1 + 2 * (ω 1 - c.a 1) = 2 * ω 1 := by ring
  rw [e] at key; exact key

theorem edge2 (hb : InBox c ω) :
    R.c2p c + R.g2_2 c * (ω 2 - c.a 2) - R.loss2 c ≤ (angOf ω).tg 2 := by
  have hx : |2 * (ω 2 - c.a 2)| ≤ ((2 : ℕ) : ℝ) * R.rp c := by
    rw [abs_mul, abs_two]; push_cast; exact mul_le_mul_of_nonneg_left (hb 2) (by norm_num)
  have key := single_kind (θ := 2 * c.a 2) (val := R.c2p c) (lin := R.g2_2 c * (ω 2 - c.a 2))
    (loss := R.loss2 c) hx (c2p_v c)
    (by rw [R.g2_2_eq, s2p_v c]; push_cast; ring) (by rw [R.loss2_eq])
  have e : 2 * c.a 2 + 2 * (ω 2 - c.a 2) = 2 * ω 2 := by ring
  rw [e] at key; exact key

theorem edge3 (hb : InBox c ω) :
    R.c2q c + R.g3_3 c * (ω 3 - c.a 3) - R.loss3 c ≤ (angOf ω).tg 3 := by
  have hx : |2 * (ω 3 - c.a 3)| ≤ ((2 : ℕ) : ℝ) * R.rq c := by
    rw [abs_mul, abs_two]; push_cast; exact mul_le_mul_of_nonneg_left (hb 3) (by norm_num)
  have key := single_kind (θ := 2 * c.a 3) (val := R.c2q c) (lin := R.g3_3 c * (ω 3 - c.a 3))
    (loss := R.loss3 c) hx (c2q_v c)
    (by rw [R.g3_3_eq, s2q_v c]; push_cast; ring) (by rw [R.loss3_eq])
  have e : 2 * c.a 3 + 2 * (ω 3 - c.a 3) = 2 * ω 3 := by ring
  rw [e] at key; exact key

/-! ## 三角组 4、5 -/

theorem edge4 (hM : M432) (hb : InBox c ω) :
    R.t4 c + (R.g4_0 c * (ω 0 - c.a 0) + R.g4_1 c * (ω 1 - c.a 1) +
      R.Gz c * (ω 4 - c.a 4) + R.Gz c * (ω 5 - c.a 5) + R.Gz c * (ω 6 - c.a 6)) - R.loss4 c ≤
      (angOf ω).tg 4 := by
  have hz : |(ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)| ≤ R.rZ c := by
    have := abs_add_three (ω 4 - c.a 4) (ω 5 - c.a 5) (ω 6 - c.a 6)
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6
    show _ ≤ (c.r 4 + c.r 5) + c.r 6; linarith
  have key := triple_lb hM (s := 1) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (w := c.a 1) (u := c.a 4 + c.a 5 + c.a 6) (x := ω 0 - c.a 0) (y := ω 1 - c.a 1)
    (z := (ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)) (R := R.rl c) (S := R.rm c) (W := R.rZ c)
    (hb 0) (hb 1) hz (val := R.t4 c) (g0 := R.g4_0 c) (g1 := R.g4_1 c) (g2 := R.Gz c)
    (first := -R.abcz c) (xy := R.xy4 c) (xz := R.xz4 c) (yz := R.yz4 c) (loss := R.loss4 c)
    (by rw [R.t4_eq, R.abcz_eq, R.ab_eq, R.AB_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.g4_0_eq, R.Ab_eq, R.aB_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.g4_1_eq, R.aB_eq, R.bA_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.Gz_eq, R.ab_eq, sz_v c]; simp only [R.cl, R.cm]; try ring)
    (by rw [R.abcz_eq, R.ab_eq, cz_v c]; simp only [R.cl, R.cm]; try ring)
    (by rw [R.xy4_eq, R.AB_eq, R.ab_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.xz4_eq, R.Ab_eq, sz_v c]; simp only [R.cm, R.sl]; try ring)
    (by rw [R.yz4_eq, R.aB_eq, sz_v c]; simp only [R.cl, R.sm]; try ring)
    (by rw [R.loss4_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e3 : c.a 4 + c.a 5 + c.a 6 + ((ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)) = ω 4 + ω 5 + ω 6 := by ring
  rw [e1, e2, e3] at key
  have htg : (angOf ω).tg 4 = -(cos (ω 0) * cos (ω 1) * cos (ω 4 + ω 5 + ω 6)) + 1 * (sin (ω 0) * sin (ω 1)) := by
    simp [Ang.tg, angOf, Ang.z] <;> ring
  rw [htg]; linarith

theorem edge5 (hM : M432) (hb : InBox c ω) :
    R.t5 c + (R.g5_0 c * (ω 0 - c.a 0) + R.g5_1 c * (ω 1 - c.a 1) +
      R.Gz c * (ω 4 - c.a 4) + R.Gz c * (ω 5 - c.a 5) + R.Gz c * (ω 6 - c.a 6)) - R.loss5 c ≤
      (angOf ω).tg 5 := by
  have hz : |(ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)| ≤ R.rZ c := by
    have := abs_add_three (ω 4 - c.a 4) (ω 5 - c.a 5) (ω 6 - c.a 6)
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6
    show _ ≤ (c.r 4 + c.r 5) + c.r 6; linarith
  have key := triple_lb hM (s := (-1)) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (w := c.a 1) (u := c.a 4 + c.a 5 + c.a 6) (x := ω 0 - c.a 0) (y := ω 1 - c.a 1)
    (z := (ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)) (R := R.rl c) (S := R.rm c) (W := R.rZ c)
    (hb 0) (hb 1) hz (val := R.t5 c) (g0 := R.g5_0 c) (g1 := R.g5_1 c) (g2 := R.Gz c)
    (first := -R.abcz c) (xy := R.xy5 c) (xz := R.xz5 c) (yz := R.yz5 c) (loss := R.loss5 c)
    (by rw [R.t5_eq, R.abcz_eq, R.ab_eq, R.AB_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.g5_0_eq, R.Ab_eq, R.aB_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.g5_1_eq, R.aB_eq, R.bA_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.Gz_eq, R.ab_eq, sz_v c]; simp only [R.cl, R.cm]; try ring)
    (by rw [R.abcz_eq, R.ab_eq, cz_v c]; simp only [R.cl, R.cm]; try ring)
    (by rw [R.xy5_eq, R.AB_eq, R.ab_eq, cz_v c]; simp only [R.cl, R.cm, R.sl, R.sm]; try ring)
    (by rw [R.xz5_eq, R.Ab_eq, sz_v c]; simp only [R.cm, R.sl]; try ring)
    (by rw [R.yz5_eq, R.aB_eq, sz_v c]; simp only [R.cl, R.sm]; try ring)
    (by rw [R.loss5_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e3 : c.a 4 + c.a 5 + c.a 6 + ((ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 6 - c.a 6)) = ω 4 + ω 5 + ω 6 := by ring
  rw [e1, e2, e3] at key
  have htg : (angOf ω).tg 5 = -(cos (ω 0) * cos (ω 1) * cos (ω 4 + ω 5 + ω 6)) + (-1) * (sin (ω 0) * sin (ω 1)) := by
    simp [Ang.tg, angOf, Ang.z] <;> ring
  rw [htg]; linarith

/-! ## 双角组 6–13 -/

theorem edge6 (hM : M432) (hb : InBox c ω) :
    R.h6 c + (R.gk6 c * (ω 0 - c.a 0) + R.n6 c * (ω 4 - c.a 4) + R.gt6 c * (ω 2 - c.a 2)) - R.loss6 c ≤ (angOf ω).tg 6 := by
  have hz : |(ω 4 - c.a 4) + -(ω 2 - c.a 2)| ≤ R.rXP c := by
    show _ ≤ c.r 4 + c.r 2
    have h4 := hb 4; have h2 := hb 2;
    have := abs_add_le ((ω 4 - c.a 4)) (-(ω 2 - c.a 2))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := 1) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (u := c.a 4 - c.a 2) (x := ω 0 - c.a 0) (z := (ω 4 - c.a 4) + -(ω 2 - c.a 2))
    (R := R.rl c) (W := R.rXP c) (hb 0) hz (val := R.h6 c) (gk := R.gk6 c) (ga := R.n6 c)
    (mixed := R.w6 c) (loss := R.loss6 c)
    (by rw [R.h6_eq, cxmp_v c]; simp only [R.cl]; try ring)
    (by rw [R.gk6_eq, R.v6_eq, cxmp_v c]; simp only [R.sl]; try ring)
    (by rw [R.n6_eq, R.u6_eq, sxmp_v c]; simp only [R.cl]; try ring)
    (by rw [R.w6_eq, sxmp_v c]; try simp only [R.sl])
    (by rw [R.loss6_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : c.a 4 - c.a 2 + ((ω 4 - c.a 4) + -(ω 2 - c.a 2)) = ω 4 - ω 2 := by ring
  rw [e1, e2] at key
  have hgt : R.gt6 c = -R.n6 c := rfl
  rw [hgt]
  have htg : (angOf ω).tg 6 = cos (ω 0) * cos (ω 4 - ω 2) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge7 (hM : M432) (hb : InBox c ω) :
    R.h7 c + (R.gk7 c * (ω 0 - c.a 0) + R.n7 c * (ω 4 - c.a 4) + R.n7 c * (ω 2 - c.a 2)) - R.loss7 c ≤ (angOf ω).tg 7 := by
  have hz : |(ω 4 - c.a 4) + (ω 2 - c.a 2)| ≤ R.rXP c := by
    show _ ≤ c.r 4 + c.r 2
    have h4 := hb 4; have h2 := hb 2;
    have := abs_add_le ((ω 4 - c.a 4)) ((ω 2 - c.a 2))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := 1) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (u := c.a 4 + c.a 2) (x := ω 0 - c.a 0) (z := (ω 4 - c.a 4) + (ω 2 - c.a 2))
    (R := R.rl c) (W := R.rXP c) (hb 0) hz (val := R.h7 c) (gk := R.gk7 c) (ga := R.n7 c)
    (mixed := R.w7 c) (loss := R.loss7 c)
    (by rw [R.h7_eq, cxpp_v c]; simp only [R.cl]; try ring)
    (by rw [R.gk7_eq, R.v7_eq, cxpp_v c]; simp only [R.sl]; try ring)
    (by rw [R.n7_eq, R.u7_eq, sxpp_v c]; simp only [R.cl]; try ring)
    (by rw [R.w7_eq, sxpp_v c]; try simp only [R.sl])
    (by rw [R.loss7_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : c.a 4 + c.a 2 + ((ω 4 - c.a 4) + (ω 2 - c.a 2)) = ω 4 + ω 2 := by ring
  rw [e1, e2] at key
  have htg : (angOf ω).tg 7 = cos (ω 0) * cos (ω 4 + ω 2) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge8 (hM : M432) (hb : InBox c ω) :
    R.h8 c + (R.gk8 c * (ω 1 - c.a 1) + R.n8 c * (ω 6 - c.a 6) + R.gt8 c * (ω 3 - c.a 3)) - R.loss8 c ≤ (angOf ω).tg 8 := by
  have hz : |(ω 6 - c.a 6) + -(ω 3 - c.a 3)| ≤ R.rFQ c := by
    show _ ≤ c.r 6 + c.r 3
    have h6 := hb 6; have h3 := hb 3;
    have := abs_add_le ((ω 6 - c.a 6)) (-(ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := 1) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 1) (u := c.a 6 - c.a 3) (x := ω 1 - c.a 1) (z := (ω 6 - c.a 6) + -(ω 3 - c.a 3))
    (R := R.rm c) (W := R.rFQ c) (hb 1) hz (val := R.h8 c) (gk := R.gk8 c) (ga := R.n8 c)
    (mixed := R.w8 c) (loss := R.loss8 c)
    (by rw [R.h8_eq, cfmq_v c]; simp only [R.cm]; try ring)
    (by rw [R.gk8_eq, R.v8_eq, cfmq_v c]; simp only [R.sm]; try ring)
    (by rw [R.n8_eq, R.u8_eq, sfmq_v c]; simp only [R.cm]; try ring)
    (by rw [R.w8_eq, sfmq_v c]; try simp only [R.sm])
    (by rw [R.loss8_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e2 : c.a 6 - c.a 3 + ((ω 6 - c.a 6) + -(ω 3 - c.a 3)) = ω 6 - ω 3 := by ring
  rw [e1, e2] at key
  have hgt : R.gt8 c = -R.n8 c := rfl
  rw [hgt]
  have htg : (angOf ω).tg 8 = cos (ω 1) * cos (ω 6 - ω 3) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge9 (hM : M432) (hb : InBox c ω) :
    R.h9 c + (R.gk9 c * (ω 1 - c.a 1) + R.n9 c * (ω 6 - c.a 6) + R.n9 c * (ω 3 - c.a 3)) - R.loss9 c ≤ (angOf ω).tg 9 := by
  have hz : |(ω 6 - c.a 6) + (ω 3 - c.a 3)| ≤ R.rFQ c := by
    show _ ≤ c.r 6 + c.r 3
    have h6 := hb 6; have h3 := hb 3;
    have := abs_add_le ((ω 6 - c.a 6)) ((ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := 1) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 1) (u := c.a 6 + c.a 3) (x := ω 1 - c.a 1) (z := (ω 6 - c.a 6) + (ω 3 - c.a 3))
    (R := R.rm c) (W := R.rFQ c) (hb 1) hz (val := R.h9 c) (gk := R.gk9 c) (ga := R.n9 c)
    (mixed := R.w9 c) (loss := R.loss9 c)
    (by rw [R.h9_eq, cfpq_v c]; simp only [R.cm]; try ring)
    (by rw [R.gk9_eq, R.v9_eq, cfpq_v c]; simp only [R.sm]; try ring)
    (by rw [R.n9_eq, R.u9_eq, sfpq_v c]; simp only [R.cm]; try ring)
    (by rw [R.w9_eq, sfpq_v c]; try simp only [R.sm])
    (by rw [R.loss9_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e2 : c.a 6 + c.a 3 + ((ω 6 - c.a 6) + (ω 3 - c.a 3)) = ω 6 + ω 3 := by ring
  rw [e1, e2] at key
  have htg : (angOf ω).tg 9 = cos (ω 1) * cos (ω 6 + ω 3) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge10 (hM : M432) (hb : InBox c ω) :
    R.t10 c + (R.v10 c * (ω 0 - c.a 0) + R.u10 c * (ω 4 - c.a 4) + R.u10 c * (ω 5 - c.a 5) + R.gt10 c * (ω 3 - c.a 3)) - R.loss10 c ≤ (angOf ω).tg 10 := by
  have hz : |(ω 4 - c.a 4) + (ω 5 - c.a 5) + -(ω 3 - c.a 3)| ≤ R.rXDQ c := by
    show _ ≤ c.r 4 + c.r 5 + c.r 3
    have h4 := hb 4; have h5 := hb 5; have h3 := hb 3;
    have := abs_add_three ((ω 4 - c.a 4)) ((ω 5 - c.a 5)) (-(ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := (-1)) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (u := (c.a 4 + c.a 5) - c.a 3) (x := ω 0 - c.a 0) (z := (ω 4 - c.a 4) + (ω 5 - c.a 5) + -(ω 3 - c.a 3))
    (R := R.rl c) (W := R.rXDQ c) (hb 0) hz (val := R.t10 c) (gk := R.v10 c) (ga := R.u10 c)
    (mixed := R.w10 c) (loss := R.loss10 c)
    (by rw [R.t10_eq, R.h10_eq, cymq_v c]; simp only [R.cl]; try ring)
    (by rw [R.v10_eq, cymq_v c]; simp only [R.sl]; try ring)
    (by rw [R.u10_eq, symq_v c]; simp only [R.cl]; try ring)
    (by rw [R.w10_eq, symq_v c]; try simp only [R.sl])
    (by rw [R.loss10_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : (c.a 4 + c.a 5) - c.a 3 + ((ω 4 - c.a 4) + (ω 5 - c.a 5) + -(ω 3 - c.a 3)) = ω 4 + ω 5 - ω 3 := by ring
  rw [e1, e2] at key
  have hgt : R.gt10 c = -R.u10 c := rfl
  rw [hgt]
  have htg : (angOf ω).tg 10 = -(cos (ω 0) * cos (ω 4 + ω 5 - ω 3)) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge11 (hM : M432) (hb : InBox c ω) :
    R.t11 c + (R.v11 c * (ω 0 - c.a 0) + R.u11 c * (ω 4 - c.a 4) + R.u11 c * (ω 5 - c.a 5) + R.u11 c * (ω 3 - c.a 3)) - R.loss11 c ≤ (angOf ω).tg 11 := by
  have hz : |(ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 3 - c.a 3)| ≤ R.rXDQ c := by
    show _ ≤ c.r 4 + c.r 5 + c.r 3
    have h4 := hb 4; have h5 := hb 5; have h3 := hb 3;
    have := abs_add_three ((ω 4 - c.a 4)) ((ω 5 - c.a 5)) ((ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := (-1)) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 0) (u := (c.a 4 + c.a 5) + c.a 3) (x := ω 0 - c.a 0) (z := (ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 3 - c.a 3))
    (R := R.rl c) (W := R.rXDQ c) (hb 0) hz (val := R.t11 c) (gk := R.v11 c) (ga := R.u11 c)
    (mixed := R.w11 c) (loss := R.loss11 c)
    (by rw [R.t11_eq, R.h11_eq, cypq_v c]; simp only [R.cl]; try ring)
    (by rw [R.v11_eq, cypq_v c]; simp only [R.sl]; try ring)
    (by rw [R.u11_eq, sypq_v c]; simp only [R.cl]; try ring)
    (by rw [R.w11_eq, sypq_v c]; try simp only [R.sl])
    (by rw [R.loss11_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 0 + (ω 0 - c.a 0) = ω 0 := by ring
  have e2 : (c.a 4 + c.a 5) + c.a 3 + ((ω 4 - c.a 4) + (ω 5 - c.a 5) + (ω 3 - c.a 3)) = ω 4 + ω 5 + ω 3 := by ring
  rw [e1, e2] at key
  have htg : (angOf ω).tg 11 = -(cos (ω 0) * cos (ω 4 + ω 5 + ω 3)) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge12 (hM : M432) (hb : InBox c ω) :
    R.t12 c + (R.v12 c * (ω 1 - c.a 1) + R.u12 c * (ω 5 - c.a 5) + R.u12 c * (ω 6 - c.a 6) + R.gt12 c * (ω 2 - c.a 2)) - R.loss12 c ≤ (angOf ω).tg 12 := by
  have hz : |(ω 5 - c.a 5) + (ω 6 - c.a 6) + -(ω 2 - c.a 2)| ≤ R.rDFP c := by
    show _ ≤ c.r 5 + c.r 6 + c.r 2
    have h5 := hb 5; have h6 := hb 6; have h2 := hb 2;
    have := abs_add_three ((ω 5 - c.a 5)) ((ω 6 - c.a 6)) (-(ω 2 - c.a 2))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := (-1)) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 1) (u := (c.a 5 + c.a 6) - c.a 2) (x := ω 1 - c.a 1) (z := (ω 5 - c.a 5) + (ω 6 - c.a 6) + -(ω 2 - c.a 2))
    (R := R.rm c) (W := R.rDFP c) (hb 1) hz (val := R.t12 c) (gk := R.v12 c) (ga := R.u12 c)
    (mixed := R.w12 c) (loss := R.loss12 c)
    (by rw [R.t12_eq, R.h12_eq, cdfmp_v c]; simp only [R.cm]; try ring)
    (by rw [R.v12_eq, cdfmp_v c]; simp only [R.sm]; try ring)
    (by rw [R.u12_eq, sdfmp_v c]; simp only [R.cm]; try ring)
    (by rw [R.w12_eq, sdfmp_v c]; try simp only [R.sm])
    (by rw [R.loss12_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e2 : (c.a 5 + c.a 6) - c.a 2 + ((ω 5 - c.a 5) + (ω 6 - c.a 6) + -(ω 2 - c.a 2)) = ω 5 + ω 6 - ω 2 := by ring
  rw [e1, e2] at key
  have hgt : R.gt12 c = -R.u12 c := rfl
  rw [hgt]
  have htg : (angOf ω).tg 12 = -(cos (ω 1) * cos (ω 5 + ω 6 - ω 2)) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

theorem edge13 (hM : M432) (hb : InBox c ω) :
    R.t13 c + (R.v13 c * (ω 1 - c.a 1) + R.u13 c * (ω 5 - c.a 5) + R.u13 c * (ω 6 - c.a 6) + R.u13 c * (ω 2 - c.a 2)) - R.loss13 c ≤ (angOf ω).tg 13 := by
  have hz : |(ω 5 - c.a 5) + (ω 6 - c.a 6) + (ω 2 - c.a 2)| ≤ R.rDFP c := by
    show _ ≤ c.r 5 + c.r 6 + c.r 2
    have h5 := hb 5; have h6 := hb 6; have h2 := hb 2;
    have := abs_add_three ((ω 5 - c.a 5)) ((ω 6 - c.a 6)) ((ω 2 - c.a 2))
    try simp only [abs_neg] at this
    linarith
  have key := double_lb hM (t := (-1)) (by first | exact Or.inl rfl | exact Or.inr rfl)
    (v := c.a 1) (u := (c.a 5 + c.a 6) + c.a 2) (x := ω 1 - c.a 1) (z := (ω 5 - c.a 5) + (ω 6 - c.a 6) + (ω 2 - c.a 2))
    (R := R.rm c) (W := R.rDFP c) (hb 1) hz (val := R.t13 c) (gk := R.v13 c) (ga := R.u13 c)
    (mixed := R.w13 c) (loss := R.loss13 c)
    (by rw [R.t13_eq, R.h13_eq, cdfpp_v c]; simp only [R.cm]; try ring)
    (by rw [R.v13_eq, cdfpp_v c]; simp only [R.sm]; try ring)
    (by rw [R.u13_eq, sdfpp_v c]; simp only [R.cm]; try ring)
    (by rw [R.w13_eq, sdfpp_v c]; try simp only [R.sm])
    (by rw [R.loss13_eq]; push_cast; try simp only [zero_div])
  have e1 : c.a 1 + (ω 1 - c.a 1) = ω 1 := by ring
  have e2 : (c.a 5 + c.a 6) + c.a 2 + ((ω 5 - c.a 5) + (ω 6 - c.a 6) + (ω 2 - c.a 2)) = ω 5 + ω 6 + ω 2 := by ring
  rw [e1, e2] at key
  have htg : (angOf ω).tg 13 = -(cos (ω 1) * cos (ω 5 + ω 6 + ω 2)) := by
    simp [Ang.tg, angOf, Ang.y] <;> ring_nf
  rw [htg]; linarith

/-! ## 单角组 14–17 -/

lemma single_neg_kind {α x W val lin loss : ℝ} (hx : |x| ≤ W) (hval : val = -cos α)
    (hlin : lin = x * sin α)
    (hloss : loss = W * W / 2 * max 0 (min (val + W / ((3 : ℕ) : ℝ)) 1)) :
    val + lin - loss ≤ -cos (α + x) := by
  have h := single_kind (θ := α + π) (val := val) (lin := lin) (loss := loss) hx (by rw [hval, cos_add_pi])
    (by rw [hlin, sin_add_pi]; ring) hloss
  rwa [show α + π + x = (α + x) + π by ring, cos_add_pi] at h

theorem edge14 (hb : InBox c ω) :
    R.t14 c + (R.ns14 c * (ω 2 - c.a 2) + R.ns14 c * (ω 3 - c.a 3) + R.sa14 c * (ω 5 - c.a 5)) - R.loss14 c ≤ (angOf ω).tg 14 := by
  have hx : |(ω 5 - c.a 5) + -(ω 2 - c.a 2) + -(ω 3 - c.a 3)| ≤ R.rDPQ c := by
    show _ ≤ c.r 5 + c.r 2 + c.r 3
    have h5 := hb 5; have h2 := hb 2; have h3 := hb 3
    have := abs_add_three ((ω 5 - c.a 5)) (-(ω 2 - c.a 2)) (-(ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := single_neg_kind (α := c.a 5 - (c.a 2 + c.a 3)) (val := R.t14 c)
    (lin := R.ns14 c * (ω 2 - c.a 2) + R.ns14 c * (ω 3 - c.a 3) + R.sa14 c * (ω 5 - c.a 5)) (loss := R.loss14 c) hx
    (by rw [R.t14_eq, ca14_v c])
    (by have hns : R.ns14 c = -R.sa14 c := rfl; rw [hns, sa14_v c]; ring)
    (by rw [R.loss14_eq])
  have e : c.a 5 - (c.a 2 + c.a 3) + ((ω 5 - c.a 5) + -(ω 2 - c.a 2) + -(ω 3 - c.a 3)) = ω 5 - (ω 2 + ω 3) := by ring
  rw [e] at key
  have htg : (angOf ω).tg 14 = -cos (ω 5 - (ω 2 + ω 3)) := by simp [Ang.tg, angOf]
  rw [htg]; exact key

theorem edge15 (hb : InBox c ω) :
    R.t15 c + (R.sa15 c * (ω 2 - c.a 2) + R.sa15 c * (ω 3 - c.a 3) + R.sa15 c * (ω 5 - c.a 5)) - R.loss15 c ≤ (angOf ω).tg 15 := by
  have hx : |(ω 5 - c.a 5) + (ω 2 - c.a 2) + (ω 3 - c.a 3)| ≤ R.rDPQ c := by
    show _ ≤ c.r 5 + c.r 2 + c.r 3
    have h5 := hb 5; have h2 := hb 2; have h3 := hb 3
    have := abs_add_three ((ω 5 - c.a 5)) ((ω 2 - c.a 2)) ((ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := single_neg_kind (α := c.a 5 + (c.a 2 + c.a 3)) (val := R.t15 c)
    (lin := R.sa15 c * (ω 2 - c.a 2) + R.sa15 c * (ω 3 - c.a 3) + R.sa15 c * (ω 5 - c.a 5)) (loss := R.loss15 c) hx
    (by rw [R.t15_eq, ca15_v c])
    (by rw [sa15_v c]; ring)
    (by rw [R.loss15_eq])
  have e : c.a 5 + (c.a 2 + c.a 3) + ((ω 5 - c.a 5) + (ω 2 - c.a 2) + (ω 3 - c.a 3)) = ω 5 + (ω 2 + ω 3) := by ring
  rw [e] at key
  have htg : (angOf ω).tg 15 = -cos (ω 5 + (ω 2 + ω 3)) := by simp [Ang.tg, angOf]
  rw [htg]; exact key

theorem edge16 (hb : InBox c ω) :
    R.t16 c + (R.ns16 c * (ω 2 - c.a 2) + R.sa16 c * (ω 3 - c.a 3) + R.sa16 c * (ω 5 - c.a 5)) - R.loss16 c ≤ (angOf ω).tg 16 := by
  have hx : |(ω 5 - c.a 5) + -(ω 2 - c.a 2) + (ω 3 - c.a 3)| ≤ R.rDPQ c := by
    show _ ≤ c.r 5 + c.r 2 + c.r 3
    have h5 := hb 5; have h2 := hb 2; have h3 := hb 3
    have := abs_add_three ((ω 5 - c.a 5)) (-(ω 2 - c.a 2)) ((ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := single_neg_kind (α := c.a 5 - (c.a 2 - c.a 3)) (val := R.t16 c)
    (lin := R.ns16 c * (ω 2 - c.a 2) + R.sa16 c * (ω 3 - c.a 3) + R.sa16 c * (ω 5 - c.a 5)) (loss := R.loss16 c) hx
    (by rw [R.t16_eq, ca16_v c])
    (by have hns : R.ns16 c = -R.sa16 c := rfl; rw [hns, sa16_v c]; ring)
    (by rw [R.loss16_eq])
  have e : c.a 5 - (c.a 2 - c.a 3) + ((ω 5 - c.a 5) + -(ω 2 - c.a 2) + (ω 3 - c.a 3)) = ω 5 - (ω 2 - ω 3) := by ring
  rw [e] at key
  have htg : (angOf ω).tg 16 = -cos (ω 5 - (ω 2 - ω 3)) := by simp [Ang.tg, angOf]
  rw [htg]; exact key

theorem edge17 (hb : InBox c ω) :
    R.t17 c + (R.sa17 c * (ω 2 - c.a 2) + R.ns17 c * (ω 3 - c.a 3) + R.sa17 c * (ω 5 - c.a 5)) - R.loss17 c ≤ (angOf ω).tg 17 := by
  have hx : |(ω 5 - c.a 5) + (ω 2 - c.a 2) + -(ω 3 - c.a 3)| ≤ R.rDPQ c := by
    show _ ≤ c.r 5 + c.r 2 + c.r 3
    have h5 := hb 5; have h2 := hb 2; have h3 := hb 3
    have := abs_add_three ((ω 5 - c.a 5)) ((ω 2 - c.a 2)) (-(ω 3 - c.a 3))
    try simp only [abs_neg] at this
    linarith
  have key := single_neg_kind (α := c.a 5 + (c.a 2 - c.a 3)) (val := R.t17 c)
    (lin := R.sa17 c * (ω 2 - c.a 2) + R.ns17 c * (ω 3 - c.a 3) + R.sa17 c * (ω 5 - c.a 5)) (loss := R.loss17 c) hx
    (by rw [R.t17_eq, ca17_v c])
    (by have hns : R.ns17 c = -R.sa17 c := rfl; rw [hns, sa17_v c]; ring)
    (by rw [R.loss17_eq])
  have e : c.a 5 + (c.a 2 - c.a 3) + ((ω 5 - c.a 5) + (ω 2 - c.a 2) + -(ω 3 - c.a 3)) = ω 5 + (ω 2 - ω 3) := by ring
  rw [e] at key
  have htg : (angOf ω).tg 17 = -cos (ω 5 + (ω 2 - ω 3)) := by simp [Ang.tg, angOf]
  rw [htg]; exact key

end Sphere.Work.M723

