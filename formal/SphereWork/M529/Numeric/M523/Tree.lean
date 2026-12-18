import SphereWork.M529.Numeric.M523.ExpIV
import SphereWork.M529.Numeric.M523.Series

namespace Sphere.Work.M523

def mIV : IV := (idivDn (21013831273060308 * S_val) 100000000000000000, idivUp (21013831273060309 * S_val) 100000000000000000)
def s3IV : IV := ivSqrtNat 3
def m2IV : IV := ivSq mIV

def qmIV (c0 c1 c2 : ℤ × ℕ) : IV :=
  ivAdd (ivRat c0.1 c0.2) (ivAdd (ivMul (ivRat c1.1 c1.2) mIV) (ivMul (ivRat c2.1 c2.2) m2IV))

def qms3IV (c0 c1 c2 : ℤ × ℕ) : IV := ivMul (qmIV c0 c1 c2) s3IV

def g0IV_0 : IV := mIV
def g0IV_1 : IV := qmIV (-1, 2) (0, 1) (3, 2)
def g0IV_2 : IV := qmIV (-1, 2) (-1, 1) (1, 2)
def g0IV_3 : IV := qmIV (-1, 2) (-2, 1) (3, 2)
def d1IV : IV := ivSub g0IV_0 g0IV_1
def d2IV : IV := ivSub g0IV_0 g0IV_2
def d3IV : IV := ivSub g0IV_0 g0IV_3

def a1IV_0 : IV := qmIV (1, 1) (2, 1) (1, 1)
def a0IV_0 : IV := qmIV (-9, 2) (-10, 1) (9, 2)
def a1IV_1 : IV := qmIV (0, 1) (6, 1) (18, 1)
def a0IV_1 : IV := qmIV (3, 2) (0, 1) (-3, 2)
def a1IV_2 : IV := qmIV (1, 1) (-2, 1) (1, 1)
def a0IV_2 : IV := qmIV (3, 1) (1, 1) (0, 1)
def a1IV_3 : IV := qmIV (-2, 1) (6, 1) (24, 1)
def a0IV_3 : IV := qmIV (-1, 1) (9, 1) (0, 1)

def d_b2_0 : IV := qms3IV (2, 27) (4, 9) (2, 3)
def d_b1_0 : IV := ivSub (qms3IV (1, 1) (2, 3) (-1, 3)) (ivScale a1IV_0 3)
def d_b0_0 : IV := ivSub (qms3IV (-13, 6) (-16, 3) (3, 2)) (ivScale a0IV_0 3)
def d_b2_1 : IV := qms3IV (-10, 3) (8, 1) (30, 1)
def d_b1_1 : IV := ivSub (qms3IV (0, 1) (-2, 1) (-6, 1)) (ivScale a1IV_1 3)
def d_b0_1 : IV := ivSub (qms3IV (1, 2) (0, 1) (-1, 2)) (ivScale a0IV_1 3)
def d_b2_2 : IV := qms3IV (4, 27) (-4, 9) (0, 1)
def d_b1_2 : IV := ivSub (qms3IV (1, 1) (-2, 3) (-1, 3)) (ivScale a1IV_2 3)
def d_b0_2 : IV := ivSub (qms3IV (4, 3) (7, 3) (-1, 1)) (ivScale a0IV_2 3)
def d_b2_3 : IV := qms3IV (40, 9) (-12, 1) (-44, 1)
def d_b1_3 : IV := ivSub (qms3IV (8, 3) (-6, 1) (-22, 1)) (ivScale a1IV_3 3)
def d_b0_3 : IV := ivSub (qms3IV (-1, 3) (1, 1) (-2, 1)) (ivScale a0IV_3 3)

def expArgOk (I : IV) : Bool := decide (-32 * S_val ≤ I.1 ∧ I.2 ≤ 32 * S_val)

def c2EvalIV (I : IV) : IV :=
  let t0 := ivAdd (ivMul a1IV_0 I) a0IV_0
  let t1 := ivMul (ivAdd (ivMul a1IV_1 I) a0IV_1) (ivExp (ivNeg (ivMul d1IV I)))
  let t2 := ivMul (ivAdd (ivMul a1IV_2 I) a0IV_2) (ivExp (ivNeg (ivMul d2IV I)))
  let t3 := ivMul (ivAdd (ivMul a1IV_3 I) a0IV_3) (ivExp (ivNeg (ivMul d3IV I)))
  ivAdd (ivAdd (ivAdd t0 t1) t2) t3

def c2DerivEvalIV (I : IV) : IV :=
  let t1 := ivMul (ivSub a1IV_1 (ivMul d1IV (ivAdd (ivMul a1IV_1 I) a0IV_1))) (ivExp (ivNeg (ivMul d1IV I)))
  let t2 := ivMul (ivSub a1IV_2 (ivMul d2IV (ivAdd (ivMul a1IV_2 I) a0IV_2))) (ivExp (ivNeg (ivMul d2IV I)))
  let t3 := ivMul (ivSub a1IV_3 (ivMul d3IV (ivAdd (ivMul a1IV_3 I) a0IV_3))) (ivExp (ivNeg (ivMul d3IV I)))
  ivAdd (ivAdd (ivAdd a1IV_0 t1) t2) t3

def d32EvalIV (I : IV) : IV :=
  let s2 := ivSq I
  let t0 := ivAdd (ivAdd (ivMul d_b2_0 s2) (ivMul d_b1_0 I)) d_b0_0
  let t1 := ivMul (ivAdd (ivAdd (ivMul d_b2_1 s2) (ivMul d_b1_1 I)) d_b0_1) (ivExp (ivNeg (ivMul d1IV I)))
  let t2 := ivMul (ivAdd (ivAdd (ivMul d_b2_2 s2) (ivMul d_b1_2 I)) d_b0_2) (ivExp (ivNeg (ivMul d2IV I)))
  let t3 := ivMul (ivAdd (ivAdd (ivMul d_b2_3 s2) (ivMul d_b1_3 I)) d_b0_3) (ivExp (ivNeg (ivMul d3IV I)))
  ivAdd (ivAdd (ivAdd t0 t1) t2) t3

def checkAllC2Neg (cur targetHi : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | (a, b) :: [] =>
    decide (a ≤ cur ∧ targetHi ≤ b ∧ (c2EvalIV (a, b)).2 < 0) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b)))
  | (a, b) :: rest =>
    decide (a ≤ cur ∧ (c2EvalIV (a, b)).2 < 0) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b))) &&
    checkAllC2Neg b targetHi rest

def checkAllC2Pos (cur targetHi : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | (a, b) :: [] =>
    decide (a ≤ cur ∧ targetHi ≤ b ∧ 0 < (c2EvalIV (a, b)).1) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b)))
  | (a, b) :: rest =>
    decide (a ≤ cur ∧ 0 < (c2EvalIV (a, b)).1) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b))) &&
    checkAllC2Pos b targetHi rest

def checkAllD32Pos (cur targetHi : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | (a, b) :: [] =>
    decide (a ≤ cur ∧ targetHi ≤ b ∧ 0 < (d32EvalIV (a, b)).1) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b)))
  | (a, b) :: rest =>
    decide (a ≤ cur ∧ 0 < (d32EvalIV (a, b)).1) &&
    expArgOk (ivNeg (ivMul d1IV (a, b))) && expArgOk (ivNeg (ivMul d2IV (a, b))) && expArgOk (ivNeg (ivMul d3IV (a, b))) &&
    checkAllD32Pos b targetHi rest

def leavesNeg : List (ℤ × ℤ) := [(0, 494995145790), (494995145790, 989990291581), (989990291581, 1979980583163), (1979980583163, 2969970874744), (2969970874744, 3959961166326), (3959961166326, 4949951457907), (4949951457907, 5939941749489), (5939941749489, 6929932041070), (6929932041070, 7919922332652), (7919922332652, 9899902915815), (9899902915815, 10889893207396), (10889893207396, 11879883498978), (11879883498978, 12869873790559), (12869873790559, 13859864082141), (13859864082141, 14354859227931), (14354859227931, 14849854373722), (14849854373722, 15097351946617), (15097351946617, 15344849519513), (15344849519513, 15592347092408), (15592347092408, 15716095878856), (15716095878856, 15777970272080), (15777970272080, 15808907468692), (15808907468692, 15824376066998), (15824376066998, 15832110366151), (15832110366151, 15835977515727), (15835977515727, 15837911090515), (15837911090515, 15838877877909), (15838877877909, 15839361271606), (15839361271606, 15839602968455), (15839602968455, 15839723816879), (15839723816879, 15839784241091), (15839784241091, 15839814453197), (15839814453197, 15839829559250), (15839829559250, 15839837112277), (15839837112277, 15839840888790), (15839840888790, 15839842777047), (15839842777047, 15839843721175), (15839843721175, 15839844193239), (15839844193239, 15839844429271), (15839844429271, 15839844665304)]
def leavesPos : List (ℤ × ℤ) := [(15839845544913, 15839845833168), (15839845833168, 15839846121424), (15839846121424, 15839846697936), (15839846697936, 15839847850960), (15839847850960, 15839850157007), (15839850157007, 15839854769102), (15839854769102, 15839863993291), (15839863993291, 15839882441669), (15839882441669, 15839919338425), (15839919338425, 15839993131938), (15839993131938, 15840140718963), (15840140718963, 15840435893013), (15840435893013, 15841026241113), (15841026241113, 15842206937313), (15842206937313, 15844568329713), (15844568329713, 15849291114514), (15849291114514, 15858736684116), (15858736684116, 15877627823319), (15877627823319, 15915410101725), (15915410101725, 15990974658537), (15990974658537, 16142103772161), (16142103772161, 16444361999410), (16444361999410, 17048878453907), (17048878453907, 18257911362902), (18257911362902, 20675977180892), (20675977180892, 25512108816872), (25512108816872, 35184372088832)]
def leavesD32 : List (ℤ × ℤ) := [(0, 137438953472), (137438953472, 274877906944), (274877906944, 412316860416), (412316860416, 549755813888), (549755813888, 824633720832), (824633720832, 1099511627776), (1099511627776, 1374389534720), (1374389534720, 1649267441664), (1649267441664, 1924145348608), (1924145348608, 2199023255552), (2199023255552, 2473901162496), (2473901162496, 2748779069440), (2748779069440, 3298534883328), (3298534883328, 3848290697216), (3848290697216, 4398046511104), (4398046511104, 4947802324992), (4947802324992, 5497558138880), (5497558138880, 6597069766656), (6597069766656, 7696581394432), (7696581394432, 8796093022208), (8796093022208, 10995116277760), (10995116277760, 13194139533312), (13194139533312, 17592186044416), (17592186044416, 21990232555520), (21990232555520, 26388279066624), (26388279066624, 35184372088832), (35184372088832, 52776558133248), (52776558133248, 70368744177664)]

theorem leavesNeg_ok : checkAllC2Neg 0 15839844665304 leavesNeg = true := by decide +kernel
theorem leavesPos_ok : checkAllC2Pos 15839845544913 (8 * S_val) leavesPos = true := by decide +kernel
theorem leavesD32_ok : checkAllD32Pos 0 (16 * S_val) leavesD32 = true := by decide +kernel
theorem derivWin_ok :
    (0 < (c2DerivEvalIV (15839844665303, 15839845544914)).1 ∧
    expArgOk (ivNeg (ivMul d1IV (15839844665303, 15839845544914))) = true ∧
    expArgOk (ivNeg (ivMul d2IV (15839844665303, 15839845544914))) = true ∧
    expArgOk (ivNeg (ivMul d3IV (15839844665303, 15839845544914))) = true) := by decide +kernel

private lemma inIV_m (hM517 : Sphere.Tasks.M517) : InIV mIV Sphere.Tasks.codeM := by
  have hf := isCodeRoot_facts hM517
  exact inIV_bounds (by norm_num) hf.1.le hf.2.1.le

private lemma inIV_m2 (hM517 : Sphere.Tasks.M517) : InIV m2IV (Sphere.Tasks.codeM ^ 2) :=
  inIV_ivSq (inIV_m hM517)

private lemma inIV_s3 : InIV s3IV (Real.sqrt 3) := inIV_ivSqrtNat 3

private lemma inIV_qm (hM517 : Sphere.Tasks.M517) {c0 c1 c2 : ℤ × ℕ} (h0 : 0 < c0.2) (h1 : 0 < c1.2) (h2 : 0 < c2.2) :
    InIV (qmIV c0 c1 c2) ((c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Sphere.Tasks.codeM + (c2.1 : ℝ) / c2.2 * Sphere.Tasks.codeM ^ 2) := by
  unfold qmIV
  have hx := inIV_ivAdd (inIV_ivRat (p := c0.1) h0)
    (inIV_ivAdd (inIV_ivMul (inIV_ivRat (p := c1.1) h1) (inIV_m hM517))
                (inIV_ivMul (inIV_ivRat (p := c2.1) h2) (inIV_m2 hM517)))
  simpa [add_assoc] using hx

private lemma inIV_qms3 (hM517 : Sphere.Tasks.M517) {c0 c1 c2 : ℤ × ℕ} (h0 : 0 < c0.2) (h1 : 0 < c1.2) (h2 : 0 < c2.2) :
    InIV (qms3IV c0 c1 c2) (((c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Sphere.Tasks.codeM + (c2.1 : ℝ) / c2.2 * Sphere.Tasks.codeM ^ 2) * Real.sqrt 3) :=
  inIV_ivMul (inIV_qm hM517 h0 h1 h2) inIV_s3

private lemma inIV_qm_eq (hM517 : Sphere.Tasks.M517) {c0 c1 c2 : ℤ × ℕ} {val : ℝ}
    (h0 : 0 < c0.2) (h1 : 0 < c1.2) (h2 : 0 < c2.2)
    (heq : (c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Sphere.Tasks.codeM + (c2.1 : ℝ) / c2.2 * Sphere.Tasks.codeM ^ 2 = val) :
    InIV (qmIV c0 c1 c2) val := heq ▸ inIV_qm hM517 h0 h1 h2

private lemma inIV_qms3_eq (hM517 : Sphere.Tasks.M517) {c0 c1 c2 : ℤ × ℕ} {val : ℝ}
    (h0 : 0 < c0.2) (h1 : 0 < c1.2) (h2 : 0 < c2.2)
    (heq : ((c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Sphere.Tasks.codeM + (c2.1 : ℝ) / c2.2 * Sphere.Tasks.codeM ^ 2) * Real.sqrt 3 = val) :
    InIV (qms3IV c0 c1 c2) val := heq ▸ inIV_qms3 hM517 h0 h1 h2

private lemma inIV_a10 (hM517 : Sphere.Tasks.M517) : InIV a1IV_0 (A1_0 Sphere.Tasks.codeM) := by
  unfold a1IV_0 A1_0; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a00 (hM517 : Sphere.Tasks.M517) : InIV a0IV_0 (A0_0 Sphere.Tasks.codeM) := by
  unfold a0IV_0 A0_0; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a11 (hM517 : Sphere.Tasks.M517) : InIV a1IV_1 (A1_1 Sphere.Tasks.codeM) := by
  unfold a1IV_1 A1_1; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a01 (hM517 : Sphere.Tasks.M517) : InIV a0IV_1 (A0_1 Sphere.Tasks.codeM) := by
  unfold a0IV_1 A0_1; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a12 (hM517 : Sphere.Tasks.M517) : InIV a1IV_2 (A1_2 Sphere.Tasks.codeM) := by
  unfold a1IV_2 A1_2; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a02 (hM517 : Sphere.Tasks.M517) : InIV a0IV_2 (A0_2 Sphere.Tasks.codeM) := by
  unfold a0IV_2 A0_2; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a13 (hM517 : Sphere.Tasks.M517) : InIV a1IV_3 (A1_3 Sphere.Tasks.codeM) := by
  unfold a1IV_3 A1_3; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
private lemma inIV_a03 (hM517 : Sphere.Tasks.M517) : InIV a0IV_3 (A0_3 Sphere.Tasks.codeM) := by
  unfold a0IV_3 A0_3; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)

private lemma inIV_d1 (hM517 : Sphere.Tasks.M517) : InIV d1IV (d_1 Sphere.Tasks.codeM) := by
  have hg0 : InIV g0IV_0 (g0_0 Sphere.Tasks.codeM) := by unfold g0IV_0 g0_0; simpa using inIV_m hM517
  have hg1 : InIV g0IV_1 (g0_1 Sphere.Tasks.codeM) := by
    unfold g0IV_1 g0_1; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  exact inIV_ivSub hg0 hg1
private lemma inIV_d2 (hM517 : Sphere.Tasks.M517) : InIV d2IV (d_2 Sphere.Tasks.codeM) := by
  have hg0 : InIV g0IV_0 (g0_0 Sphere.Tasks.codeM) := by unfold g0IV_0 g0_0; simpa using inIV_m hM517
  have hg2 : InIV g0IV_2 (g0_2 Sphere.Tasks.codeM) := by
    unfold g0IV_2 g0_2; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  exact inIV_ivSub hg0 hg2
private lemma inIV_d3 (hM517 : Sphere.Tasks.M517) : InIV d3IV (d_3 Sphere.Tasks.codeM) := by
  have hg0 : InIV g0IV_0 (g0_0 Sphere.Tasks.codeM) := by unfold g0IV_0 g0_0; simpa using inIV_m hM517
  have hg3 : InIV g0IV_3 (g0_3 Sphere.Tasks.codeM) := by
    unfold g0IV_3 g0_3; exact inIV_qm_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  exact inIV_ivSub hg0 hg3

private lemma inIV_c2Eval (hM517 : Sphere.Tasks.M517) {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul d1IV I)) = true)
    (h2 : expArgOk (ivNeg (ivMul d2IV I)) = true)
    (h3 : expArgOk (ivNeg (ivMul d3IV I)) = true) :
    InIV (c2EvalIV I) (C2norm Sphere.Tasks.codeM s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d1 hM517) hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d2 hM517) hs)) (by simpa [expArgOk] using h2)
  have he3 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d3 hM517) hs)) (by simpa [expArgOk] using h3)
  unfold c2EvalIV C2norm
  exact inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul (inIV_a10 hM517) hs) (inIV_a00 hM517))
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul (inIV_a11 hM517) hs) (inIV_a01 hM517)) he1))
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul (inIV_a12 hM517) hs) (inIV_a02 hM517)) he2))
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul (inIV_a13 hM517) hs) (inIV_a03 hM517)) he3)

private lemma inIV_c2DerivEval (hM517 : Sphere.Tasks.M517) {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul d1IV I)) = true)
    (h2 : expArgOk (ivNeg (ivMul d2IV I)) = true)
    (h3 : expArgOk (ivNeg (ivMul d3IV I)) = true) :
    InIV (c2DerivEvalIV I) (C2normDeriv Sphere.Tasks.codeM s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d1 hM517) hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d2 hM517) hs)) (by simpa [expArgOk] using h2)
  have he3 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d3 hM517) hs)) (by simpa [expArgOk] using h3)
  unfold c2DerivEvalIV C2normDeriv
  exact inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_a10 hM517)
    (inIV_ivMul (inIV_ivSub (inIV_a11 hM517) (inIV_ivMul (inIV_d1 hM517) (inIV_ivAdd (inIV_ivMul (inIV_a11 hM517) hs) (inIV_a01 hM517)))) he1))
    (inIV_ivMul (inIV_ivSub (inIV_a12 hM517) (inIV_ivMul (inIV_d2 hM517) (inIV_ivAdd (inIV_ivMul (inIV_a12 hM517) hs) (inIV_a02 hM517)))) he2))
    (inIV_ivMul (inIV_ivSub (inIV_a13 hM517) (inIV_ivMul (inIV_d3 hM517) (inIV_ivAdd (inIV_ivMul (inIV_a13 hM517) hs) (inIV_a03 hM517)))) he3)

private lemma inIV_d32Eval (hM517 : Sphere.Tasks.M517) {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul d1IV I)) = true)
    (h2 : expArgOk (ivNeg (ivMul d2IV I)) = true)
    (h3 : expArgOk (ivNeg (ivMul d3IV I)) = true) :
    InIV (d32EvalIV I) (D32norm Sphere.Tasks.codeM s) := by
  have hdb20 : InIV d_b2_0 (B2_0 Sphere.Tasks.codeM (Real.sqrt 3)) := by
    unfold d_b2_0 B2_0; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  have hdb10 : InIV d_b1_0 (B1_0 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A1_0 Sphere.Tasks.codeM) := by
    unfold d_b1_0
    exact inIV_ivSub (by unfold B1_0; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a10 hM517))
  have hdb00 : InIV d_b0_0 (B0_0 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A0_0 Sphere.Tasks.codeM) := by
    unfold d_b0_0
    exact inIV_ivSub (by unfold B0_0; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a00 hM517))
  have hdb21 : InIV d_b2_1 (B2_1 Sphere.Tasks.codeM (Real.sqrt 3)) := by
    unfold d_b2_1 B2_1; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  have hdb11 : InIV d_b1_1 (B1_1 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A1_1 Sphere.Tasks.codeM) := by
    unfold d_b1_1
    exact inIV_ivSub (by unfold B1_1; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a11 hM517))
  have hdb01 : InIV d_b0_1 (B0_1 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A0_1 Sphere.Tasks.codeM) := by
    unfold d_b0_1
    exact inIV_ivSub (by unfold B0_1; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a01 hM517))
  have hdb22 : InIV d_b2_2 (B2_2 Sphere.Tasks.codeM (Real.sqrt 3)) := by
    unfold d_b2_2 B2_2; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  have hdb12 : InIV d_b1_2 (B1_2 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A1_2 Sphere.Tasks.codeM) := by
    unfold d_b1_2
    exact inIV_ivSub (by unfold B1_2; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a12 hM517))
  have hdb02 : InIV d_b0_2 (B0_2 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A0_2 Sphere.Tasks.codeM) := by
    unfold d_b0_2
    exact inIV_ivSub (by unfold B0_2; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a02 hM517))
  have hdb23 : InIV d_b2_3 (B2_3 Sphere.Tasks.codeM (Real.sqrt 3)) := by
    unfold d_b2_3 B2_3; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)
  have hdb13 : InIV d_b1_3 (B1_3 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A1_3 Sphere.Tasks.codeM) := by
    unfold d_b1_3
    exact inIV_ivSub (by unfold B1_3; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a13 hM517))
  have hdb03 : InIV d_b0_3 (B0_3 Sphere.Tasks.codeM (Real.sqrt 3) - 3 * A0_3 Sphere.Tasks.codeM) := by
    unfold d_b0_3
    exact inIV_ivSub (by unfold B0_3; exact inIV_qms3_eq hM517 (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> ring)) (by simpa using inIV_ivScale 3 (inIV_a03 hM517))
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d1 hM517) hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d2 hM517) hs)) (by simpa [expArgOk] using h2)
  have he3 := inIV_ivExp (inIV_ivNeg (inIV_ivMul (inIV_d3 hM517) hs)) (by simpa [expArgOk] using h3)
  have hs2 := inIV_ivSq hs
  unfold d32EvalIV D32norm
  exact inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul hdb20 hs2) (inIV_ivMul hdb10 hs)) hdb00)
    (inIV_ivMul (inIV_ivAdd (inIV_ivAdd (inIV_ivMul hdb21 hs2) (inIV_ivMul hdb11 hs)) hdb01) he1))
    (inIV_ivMul (inIV_ivAdd (inIV_ivAdd (inIV_ivMul hdb22 hs2) (inIV_ivMul hdb12 hs)) hdb02) he2))
    (inIV_ivMul (inIV_ivAdd (inIV_ivAdd (inIV_ivMul hdb23 hs2) (inIV_ivMul hdb13 hs)) hdb03) he3)

private lemma checkAllC2Neg_sound (hM517 : Sphere.Tasks.M517) (ls : List (ℤ × ℤ)) (cur targetHi : ℤ)
    (hdec : checkAllC2Neg cur targetHi ls = true)
    {x : ℝ} (hlo : (cur : ℝ) ≤ (S_nat : ℝ) * x) (hhi : (S_nat : ℝ) * x ≤ (targetHi : ℝ)) :
    C2norm Sphere.Tasks.codeM x < 0 := by
  induction ls generalizing cur with
  | nil => simp [checkAllC2Neg] at hdec
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases rest with
    | nil =>
      simp only [checkAllC2Neg, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨ha, hb, hlt⟩, h1⟩, h2⟩, h3⟩
      have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hhi.trans (by exact_mod_cast hb : (targetHi : ℝ) ≤ b)⟩
      have hval := inIV_c2Eval hM517 hx h1 h2 h3
      have hneg : (S_nat : ℝ) * C2norm Sphere.Tasks.codeM x < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hlt)
      nlinarith only [hneg, S_posR]
    | cons q rest' =>
      simp only [checkAllC2Neg, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨⟨ha, hlt⟩, h1⟩, h2⟩, h3⟩, hrest⟩
      rcases le_or_gt ((S_nat : ℝ) * x) (b : ℝ) with hxb | hbx
      · have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hxb⟩
        have hval := inIV_c2Eval hM517 hx h1 h2 h3
        have hneg : (S_nat : ℝ) * C2norm Sphere.Tasks.codeM x < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hlt)
        nlinarith only [hneg, S_posR]
      · exact ih b hrest hbx.le

private lemma checkAllC2Pos_sound (hM517 : Sphere.Tasks.M517) (ls : List (ℤ × ℤ)) (cur targetHi : ℤ)
    (hdec : checkAllC2Pos cur targetHi ls = true)
    {x : ℝ} (hlo : (cur : ℝ) ≤ (S_nat : ℝ) * x) (hhi : (S_nat : ℝ) * x ≤ (targetHi : ℝ)) :
    0 < C2norm Sphere.Tasks.codeM x := by
  induction ls generalizing cur with
  | nil => simp [checkAllC2Pos] at hdec
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases rest with
    | nil =>
      simp only [checkAllC2Pos, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨ha, hb, hgt⟩, h1⟩, h2⟩, h3⟩
      have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hhi.trans (by exact_mod_cast hb : (targetHi : ℝ) ≤ b)⟩
      have hval := inIV_c2Eval hM517 hx h1 h2 h3
      have hpos : 0 < (S_nat : ℝ) * C2norm Sphere.Tasks.codeM x := lt_of_lt_of_le (by exact_mod_cast hgt) hval.1
      exact (mul_pos_iff_of_pos_left S_posR).mp hpos
    | cons q rest' =>
      simp only [checkAllC2Pos, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨⟨ha, hgt⟩, h1⟩, h2⟩, h3⟩, hrest⟩
      rcases le_or_gt ((S_nat : ℝ) * x) (b : ℝ) with hxb | hbx
      · have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hxb⟩
        have hval := inIV_c2Eval hM517 hx h1 h2 h3
        have hpos : 0 < (S_nat : ℝ) * C2norm Sphere.Tasks.codeM x := lt_of_lt_of_le (by exact_mod_cast hgt) hval.1
        exact (mul_pos_iff_of_pos_left S_posR).mp hpos
      · exact ih b hrest hbx.le

private lemma checkAllD32Pos_sound (hM517 : Sphere.Tasks.M517) (ls : List (ℤ × ℤ)) (cur targetHi : ℤ)
    (hdec : checkAllD32Pos cur targetHi ls = true)
    {x : ℝ} (hlo : (cur : ℝ) ≤ (S_nat : ℝ) * x) (hhi : (S_nat : ℝ) * x ≤ (targetHi : ℝ)) :
    0 < D32norm Sphere.Tasks.codeM x := by
  induction ls generalizing cur with
  | nil => simp [checkAllD32Pos] at hdec
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases rest with
    | nil =>
      simp only [checkAllD32Pos, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨ha, hb, hgt⟩, h1⟩, h2⟩, h3⟩
      have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hhi.trans (by exact_mod_cast hb : (targetHi : ℝ) ≤ b)⟩
      have hval := inIV_d32Eval hM517 hx h1 h2 h3
      have hpos : 0 < (S_nat : ℝ) * D32norm Sphere.Tasks.codeM x := lt_of_lt_of_le (by exact_mod_cast hgt) hval.1
      exact (mul_pos_iff_of_pos_left S_posR).mp hpos
    | cons q rest' =>
      simp only [checkAllD32Pos, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨⟨ha, hgt⟩, h1⟩, h2⟩, h3⟩, hrest⟩
      rcases le_or_gt ((S_nat : ℝ) * x) (b : ℝ) with hxb | hbx
      · have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hxb⟩
        have hval := inIV_d32Eval hM517 hx h1 h2 h3
        have hpos : 0 < (S_nat : ℝ) * D32norm Sphere.Tasks.codeM x := lt_of_lt_of_le (by exact_mod_cast hgt) hval.1
        exact (mul_pos_iff_of_pos_left S_posR).mp hpos
      · exact ih b hrest hbx.le

lemma c2norm_neg_on_lo (hM517 : Sphere.Tasks.M517) {s : ℝ} (h0 : 0 ≤ s) (hhi : s ≤ 3.6015637) :
    C2norm Sphere.Tasks.codeM s < 0 := by
  have hloR : ((0 : ℤ) : ℝ) ≤ (S_nat : ℝ) * s := by simpa using mul_nonneg S_posR.le h0
  have hhiR : (S_nat : ℝ) * s ≤ (15839844665304 : ℤ) := by
    have hu := (inIV_ivRat (p := 36015637) (q := 10000000) (by norm_num)).2
    have hdec : (ivRat 36015637 10000000).2 = 15839844665304 := by decide
    rw [hdec] at hu
    norm_num at hu hhi ⊢
    nlinarith only [hu, hhi, S_posR]
  exact checkAllC2Neg_sound hM517 leavesNeg 0 15839844665304 leavesNeg_ok hloR hhiR

lemma c2norm_pos_on_hi (hM517 : Sphere.Tasks.M517) {s : ℝ} (hlo : 3.6015639 ≤ s) (h8 : s ≤ 8) :
    0 < C2norm Sphere.Tasks.codeM s := by
  have hloR : (15839845544913 : ℤ) ≤ (S_nat : ℝ) * s := by
    have hl := (inIV_ivRat (p := 36015639) (q := 10000000) (by norm_num)).1
    have hdec : (ivRat 36015639 10000000).1 = 15839845544913 := by decide
    rw [hdec] at hl
    norm_num at hl hlo ⊢
    nlinarith only [hl, hlo, S_posR]
  have hhiR : (S_nat : ℝ) * s ≤ ((8 * S_val : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, S_val_eq]
    nlinarith [S_posR]
  exact checkAllC2Pos_sound hM517 leavesPos 15839845544913 (8 * S_val) leavesPos_ok hloR hhiR

lemma c2normDeriv_pos_on_win (hM517 : Sphere.Tasks.M517) {s : ℝ} (hlo : 3.6015637 ≤ s) (hhi : s ≤ 3.6015639) :
    0 < C2normDeriv Sphere.Tasks.codeM s := by
  have hx : InIV (15839844665303, 15839845544914) s := by
    have hdec : (15839844665303, 15839845544914) = (idivDn (36015637 * S_val) 10000000, idivUp (36015639 * S_val) 10000000) := by decide
    rw [hdec]
    exact inIV_bounds (by norm_num) (by norm_num at *; linarith) (by norm_num at *; linarith)
  rcases derivWin_ok with ⟨hpos, h1, h2, h3⟩
  have hval := inIV_c2DerivEval hM517 hx h1 h2 h3
  have hspos : 0 < (S_nat : ℝ) * C2normDeriv Sphere.Tasks.codeM s := lt_of_lt_of_le (by exact_mod_cast hpos) hval.1
  exact (mul_pos_iff_of_pos_left S_posR).mp hspos

lemma d32norm_pos_on_fin (hM517 : Sphere.Tasks.M517) {s : ℝ} (h0 : 0 ≤ s) (h16 : s ≤ 16) :
    0 < D32norm Sphere.Tasks.codeM s := by
  have hloR : ((0 : ℤ) : ℝ) ≤ (S_nat : ℝ) * s := by simpa using mul_nonneg S_posR.le h0
  have hhiR : (S_nat : ℝ) * s ≤ ((16 * S_val : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, S_val_eq]
    nlinarith [S_posR]
  exact checkAllD32Pos_sound hM517 leavesD32 0 (16 * S_val) leavesD32_ok hloR hhiR

end Sphere.Work.M523
