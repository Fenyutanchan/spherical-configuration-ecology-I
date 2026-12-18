import SphereWork.M723.BandCode

/-! # M723：`bandOK` 的逐项命名（生成）

`bandOK` 的每个 `let` 对应一个同参数的定义 `bk_*`，`bandOK_eq` 由定义展开得到。 -/

set_option linter.unusedVariables false

namespace Sphere.Work.M723
open G

def bk_a1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.sub a 1

def bk_Q0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q0 (bk_a1 s cx il ih cube a d)

def bk_Q1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q1 (bk_a1 s cx il ih cube a d)

def bk_Q2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q2 (bk_a1 s cx il ih cube a d)

def bk_Q3 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q3 (bk_a1 s cx il ih cube a d)

def bk_Q4 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q4 (bk_a1 s cx il ih cube a d)

def bk_Q5 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q5 (bk_a1 s cx il ih cube a d)

def bk_Q6 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q6 (bk_a1 s cx il ih cube a d)

def bk_Q7 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q7 (bk_a1 s cx il ih cube a d)

def bk_Q8 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q8 (bk_a1 s cx il ih cube a d)

def bk_Q9 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q9 (bk_a1 s cx il ih cube a d)

def bk_Q10 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q10 (bk_a1 s cx il ih cube a d)

def bk_Q11 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q11 (bk_a1 s cx il ih cube a d)

def bk_Q12 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q12 (bk_a1 s cx il ih cube a d)

def bk_Q13 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q13 (bk_a1 s cx il ih cube a d)

def bk_Q14 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q14 (bk_a1 s cx il ih cube a d)

def bk_Q15 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q15 (bk_a1 s cx il ih cube a d)

def bk_Q16 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q16 (bk_a1 s cx il ih cube a d)

def bk_Q17 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.q17 (bk_a1 s cx il ih cube a d)

def bk_nrm (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Q0 s cx il ih cube a d) d.q0) (Nat.mul (bk_Q1 s cx il ih cube a d) d.q1)) (Nat.mul (bk_Q2 s cx il ih cube a d) d.q2)) (Nat.mul (bk_Q3 s cx il ih cube a d) d.q3)) (Nat.mul 2 (Nat.mul (bk_Q4 s cx il ih cube a d) d.q4))) (Nat.mul 2 (Nat.mul (bk_Q5 s cx il ih cube a d) d.q5))) (Nat.mul 2 (Nat.mul (bk_Q6 s cx il ih cube a d) d.q6))) (Nat.mul 2 (Nat.mul (bk_Q7 s cx il ih cube a d) d.q7))) (Nat.mul 2 (Nat.mul (bk_Q8 s cx il ih cube a d) d.q8))) (Nat.mul 2 (Nat.mul (bk_Q9 s cx il ih cube a d) d.q9))) (Nat.mul 2 (Nat.mul (bk_Q10 s cx il ih cube a d) d.q10))) (Nat.mul 2 (Nat.mul (bk_Q11 s cx il ih cube a d) d.q11))) (Nat.mul 2 (Nat.mul (bk_Q12 s cx il ih cube a d) d.q12))) (Nat.mul 2 (Nat.mul (bk_Q13 s cx il ih cube a d) d.q13))) (Nat.mul (bk_Q14 s cx il ih cube a d) d.q14)) (Nat.mul (bk_Q15 s cx il ih cube a d) d.q15)) (Nat.mul (bk_Q16 s cx il ih cube a d) d.q16)) (Nat.mul (bk_Q17 s cx il ih cube a d) d.q17))

def bk_pa (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.mul d.p (bk_a1 s cx il ih cube a d)

def bk_Y0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q0 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q1 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q2 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y3 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q3 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y4 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q4 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y5 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q5 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y6 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q6 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y7 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q7 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y8 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q8 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y9 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q9 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y10 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q10 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y11 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q11 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y12 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q12 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y13 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft (bk_Q13 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d)))

def bk_Y14 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q14 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y15 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q15 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y16 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q16 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_Y17 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.shiftRight (Nat.shiftLeft (bk_Q17 s cx il ih cube a d) 64) (bk_pa s cx il ih cube a d))

def bk_S (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk_Y0 s cx il ih cube a d) (bk_Y1 s cx il ih cube a d)) (bk_Y2 s cx il ih cube a d)) (bk_Y3 s cx il ih cube a d)) (bk_Y4 s cx il ih cube a d)) (bk_Y5 s cx il ih cube a d)) (bk_Y6 s cx il ih cube a d)) (bk_Y7 s cx il ih cube a d)) (bk_Y8 s cx il ih cube a d)) (bk_Y9 s cx il ih cube a d)) (bk_Y10 s cx il ih cube a d)) (bk_Y11 s cx il ih cube a d)) (bk_Y12 s cx il ih cube a d)) (bk_Y13 s cx il ih cube a d)) (bk_Y14 s cx il ih cube a d)) (bk_Y15 s cx il ih cube a d)) (bk_Y16 s cx il ih cube a d)) (bk_Y17 s cx il ih cube a d))

def bk_E0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) (E0_c s)) (Nat.mul (bk_Y1 s cx il ih cube a d) (E1_c s))) (Nat.mul (bk_Y2 s cx il ih cube a d) (E2_c s))) (Nat.mul (bk_Y3 s cx il ih cube a d) (E3_c s))) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_c s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_c s))) (Nat.mul (bk_Y6 s cx il ih cube a d) (E6_c s))) (Nat.mul (bk_Y7 s cx il ih cube a d) (E7_c s))) (Nat.mul (bk_Y8 s cx il ih cube a d) (E8_c s))) (Nat.mul (bk_Y9 s cx il ih cube a d) (E9_c s))) (Nat.mul (bk_Y10 s cx il ih cube a d) (E10_c s))) (Nat.mul (bk_Y11 s cx il ih cube a d) (E11_c s))) (Nat.mul (bk_Y12 s cx il ih cube a d) (E12_c s))) (Nat.mul (bk_Y13 s cx il ih cube a d) (E13_c s))) (Nat.mul (bk_Y14 s cx il ih cube a d) (E14_c s))) (Nat.mul (bk_Y15 s cx il ih cube a d) (E15_c s))) (Nat.mul (bk_Y16 s cx il ih cube a d) (E16_c s))) (Nat.mul (bk_Y17 s cx il ih cube a d) (E17_c s)))

def bk_E1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) (E0_0 s)) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_0 s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_0 s))) (Nat.mul (bk_Y6 s cx il ih cube a d) (E6_0 s))) (Nat.mul (bk_Y7 s cx il ih cube a d) (E7_0 s))) (Nat.mul (bk_Y8 s cx il ih cube a d) B)) (Nat.mul (bk_Y9 s cx il ih cube a d) B)) (Nat.mul (bk_Y10 s cx il ih cube a d) (E10_0 s))) (Nat.mul (bk_Y11 s cx il ih cube a d) (E11_0 s))) (Nat.mul (bk_Y12 s cx il ih cube a d) B)) (Nat.mul (bk_Y13 s cx il ih cube a d) B)) (Nat.mul (bk_Y14 s cx il ih cube a d) B)) (Nat.mul (bk_Y15 s cx il ih cube a d) B)) (Nat.mul (bk_Y16 s cx il ih cube a d) B)) (Nat.mul (bk_Y17 s cx il ih cube a d) B))

def bk_E2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) (E1_1 s))) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_1 s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_1 s))) (Nat.mul (bk_Y6 s cx il ih cube a d) B)) (Nat.mul (bk_Y7 s cx il ih cube a d) B)) (Nat.mul (bk_Y8 s cx il ih cube a d) (E8_1 s))) (Nat.mul (bk_Y9 s cx il ih cube a d) (E9_1 s))) (Nat.mul (bk_Y10 s cx il ih cube a d) B)) (Nat.mul (bk_Y11 s cx il ih cube a d) B)) (Nat.mul (bk_Y12 s cx il ih cube a d) (E12_1 s))) (Nat.mul (bk_Y13 s cx il ih cube a d) (E13_1 s))) (Nat.mul (bk_Y14 s cx il ih cube a d) B)) (Nat.mul (bk_Y15 s cx il ih cube a d) B)) (Nat.mul (bk_Y16 s cx il ih cube a d) B)) (Nat.mul (bk_Y17 s cx il ih cube a d) B))

def bk_E3 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) (E2_2 s))) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) B)) (Nat.mul (bk_Y5 s cx il ih cube a d) B)) (Nat.mul (bk_Y6 s cx il ih cube a d) (E6_2 s))) (Nat.mul (bk_Y7 s cx il ih cube a d) (E7_2 s))) (Nat.mul (bk_Y8 s cx il ih cube a d) B)) (Nat.mul (bk_Y9 s cx il ih cube a d) B)) (Nat.mul (bk_Y10 s cx il ih cube a d) B)) (Nat.mul (bk_Y11 s cx il ih cube a d) B)) (Nat.mul (bk_Y12 s cx il ih cube a d) (E12_2 s))) (Nat.mul (bk_Y13 s cx il ih cube a d) (E13_2 s))) (Nat.mul (bk_Y14 s cx il ih cube a d) (E14_2 s))) (Nat.mul (bk_Y15 s cx il ih cube a d) (E15_2 s))) (Nat.mul (bk_Y16 s cx il ih cube a d) (E16_2 s))) (Nat.mul (bk_Y17 s cx il ih cube a d) (E17_2 s)))

def bk_E4 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) (E3_3 s))) (Nat.mul (bk_Y4 s cx il ih cube a d) B)) (Nat.mul (bk_Y5 s cx il ih cube a d) B)) (Nat.mul (bk_Y6 s cx il ih cube a d) B)) (Nat.mul (bk_Y7 s cx il ih cube a d) B)) (Nat.mul (bk_Y8 s cx il ih cube a d) (E8_3 s))) (Nat.mul (bk_Y9 s cx il ih cube a d) (E9_3 s))) (Nat.mul (bk_Y10 s cx il ih cube a d) (E10_3 s))) (Nat.mul (bk_Y11 s cx il ih cube a d) (E11_3 s))) (Nat.mul (bk_Y12 s cx il ih cube a d) B)) (Nat.mul (bk_Y13 s cx il ih cube a d) B)) (Nat.mul (bk_Y14 s cx il ih cube a d) (E14_3 s))) (Nat.mul (bk_Y15 s cx il ih cube a d) (E15_3 s))) (Nat.mul (bk_Y16 s cx il ih cube a d) (E16_3 s))) (Nat.mul (bk_Y17 s cx il ih cube a d) (E17_3 s)))

def bk_E5 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_4 s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_4 s))) (Nat.mul (bk_Y6 s cx il ih cube a d) (E6_4 s))) (Nat.mul (bk_Y7 s cx il ih cube a d) (E7_4 s))) (Nat.mul (bk_Y8 s cx il ih cube a d) B)) (Nat.mul (bk_Y9 s cx il ih cube a d) B)) (Nat.mul (bk_Y10 s cx il ih cube a d) (E10_4 s))) (Nat.mul (bk_Y11 s cx il ih cube a d) (E11_4 s))) (Nat.mul (bk_Y12 s cx il ih cube a d) B)) (Nat.mul (bk_Y13 s cx il ih cube a d) B)) (Nat.mul (bk_Y14 s cx il ih cube a d) B)) (Nat.mul (bk_Y15 s cx il ih cube a d) B)) (Nat.mul (bk_Y16 s cx il ih cube a d) B)) (Nat.mul (bk_Y17 s cx il ih cube a d) B))

def bk_E6 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_5 s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_5 s))) (Nat.mul (bk_Y6 s cx il ih cube a d) B)) (Nat.mul (bk_Y7 s cx il ih cube a d) B)) (Nat.mul (bk_Y8 s cx il ih cube a d) B)) (Nat.mul (bk_Y9 s cx il ih cube a d) B)) (Nat.mul (bk_Y10 s cx il ih cube a d) (E10_5 s))) (Nat.mul (bk_Y11 s cx il ih cube a d) (E11_5 s))) (Nat.mul (bk_Y12 s cx il ih cube a d) (E12_5 s))) (Nat.mul (bk_Y13 s cx il ih cube a d) (E13_5 s))) (Nat.mul (bk_Y14 s cx il ih cube a d) (E14_5 s))) (Nat.mul (bk_Y15 s cx il ih cube a d) (E15_5 s))) (Nat.mul (bk_Y16 s cx il ih cube a d) (E16_5 s))) (Nat.mul (bk_Y17 s cx il ih cube a d) (E17_5 s)))

def bk_E7 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (bk_Y0 s cx il ih cube a d) B) (Nat.mul (bk_Y1 s cx il ih cube a d) B)) (Nat.mul (bk_Y2 s cx il ih cube a d) B)) (Nat.mul (bk_Y3 s cx il ih cube a d) B)) (Nat.mul (bk_Y4 s cx il ih cube a d) (E4_6 s))) (Nat.mul (bk_Y5 s cx il ih cube a d) (E5_6 s))) (Nat.mul (bk_Y6 s cx il ih cube a d) B)) (Nat.mul (bk_Y7 s cx il ih cube a d) B)) (Nat.mul (bk_Y8 s cx il ih cube a d) (E8_6 s))) (Nat.mul (bk_Y9 s cx il ih cube a d) (E9_6 s))) (Nat.mul (bk_Y10 s cx il ih cube a d) B)) (Nat.mul (bk_Y11 s cx il ih cube a d) B)) (Nat.mul (bk_Y12 s cx il ih cube a d) (E12_6 s))) (Nat.mul (bk_Y13 s cx il ih cube a d) (E13_6 s))) (Nat.mul (bk_Y14 s cx il ih cube a d) B)) (Nat.mul (bk_Y15 s cx il ih cube a d) B)) (Nat.mul (bk_Y16 s cx il ih cube a d) B)) (Nat.mul (bk_Y17 s cx il ih cube a d) B))

def bk_BS (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.mul B (bk_S s cx il ih cube a d)

def bk_ua (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.pow d.u (bk_a1 s cx il ih cube a d)

def bk_beta (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.div (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 44 (bk_a1 s cx il ih cube a d)) 64)) (Nat.sub (bk_ua s cx il ih cube a d) 1)) (bk_ua s cx il ih cube a d)

def bk_flat (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  cube || Nat.beq il ih

def bk_sp (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_flat s cx il ih cube a d) then 0 else d.sl

def bk_sn (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_flat s cx il ih cube a d) then 0 else 281474976710656

def bk_Cp0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E0 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n0)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p0)

def bk_Cn0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p0)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n0)

def bk_Cp1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E1 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n1)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p1)

def bk_Cn1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p1)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n1)

def bk_Cp2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E2 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n2)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p2)

def bk_Cn2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p2)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n2)

def bk_Cp3 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E3 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n3)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p3)

def bk_Cn3 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p3)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n3)

def bk_Cp4 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E4 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n4)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p4)

def bk_Cn4 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p4)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n4)

def bk_Cp5 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E5 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n5)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p5)

def bk_Cn5 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p5)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n5)

def bk_Cp6 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E6 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n6)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p6)

def bk_Cn6 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p6)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n6)

def bk_Cp7 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_E7 s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.n7)) (Nat.mul (bk_sn s cx il ih cube a d) cx.p7)

def bk_Cn7 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (bk_BS s cx il ih cube a d) 22) (Nat.mul (bk_sp s cx il ih cube a d) cx.p7)) (Nat.mul (bk_sn s cx il ih cube a d) cx.n7)

def bk_lnn (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  hn il

def bk_ldd (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  hd il

def bk_hnn (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  hn ih

def bk_hdd (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  hd ih

def bk_c (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif Nat.blt (bk_sp s cx il ih cube a d) (bk_sn s cx il ih cube a d) then Nat.div (Nat.add (Nat.mul (Nat.sub (bk_sn s cx il ih cube a d) (bk_sp s cx il ih cube a d)) (Nat.sub (Nat.mul cx.maxP (bk_hdd s cx il ih cube a d)) (Nat.add (Nat.mul cx.maxN (bk_hdd s cx il ih cube a d)) (Nat.shiftLeft (bk_hnn s cx il ih cube a d) 110)))) (Nat.sub (bk_hdd s cx il ih cube a d) 1)) (bk_hdd s cx il ih cube a d) else 0

def bk_S86 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.shiftLeft (bk_S s cx il ih cube a d) 86

def bk_lo0p (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.shiftLeft (Nat.mul (bk_beta s cx il ih cube a d) (gridAt il a a)) 42

def bk_hi0p (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.shiftLeft (Nat.mul (bk_beta s cx il ih cube a d) (gridAt ih a a)) 42

def bk_inf (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.beq d.b 0

def bk_eq (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.beq a d.b

def bk_ba (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.sub d.b a

def bk_lo1p (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_inf s cx il ih cube a d) then Nat.div (Nat.add (Nat.mul (bk_S86 s cx il ih cube a d) (bk_lnn s cx il ih cube a d)) (Nat.sub (bk_ldd s cx il ih cube a d) 1)) (bk_ldd s cx il ih cube a d) else bif (bk_eq s cx il ih cube a d) then (bk_lo0p s cx il ih cube a d) else Nat.add (Nat.div (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul (bk_beta s cx il ih cube a d) a) (gridAt il a d.b)) 42) (Nat.sub d.b 1)) d.b) (Nat.div (Nat.add (Nat.mul (bk_S86 s cx il ih cube a d) (Nat.mul (bk_lnn s cx il ih cube a d) (bk_ba s cx il ih cube a d))) (Nat.sub (Nat.mul (bk_ldd s cx il ih cube a d) d.b) 1)) (Nat.mul (bk_ldd s cx il ih cube a d) d.b))

def bk_hi1p (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_inf s cx il ih cube a d) then Nat.div (Nat.add (Nat.mul (bk_S86 s cx il ih cube a d) (bk_hnn s cx il ih cube a d)) (Nat.sub (bk_hdd s cx il ih cube a d) 1)) (bk_hdd s cx il ih cube a d) else bif (bk_eq s cx il ih cube a d) then (bk_hi0p s cx il ih cube a d) else Nat.add (Nat.div (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul (bk_beta s cx il ih cube a d) a) (gridAt ih a d.b)) 42) (Nat.sub d.b 1)) d.b) (Nat.div (Nat.add (Nat.mul (bk_S86 s cx il ih cube a d) (Nat.mul (bk_hnn s cx il ih cube a d) (bk_ba s cx il ih cube a d))) (Nat.sub (Nat.mul (bk_hdd s cx il ih cube a d) d.b) 1)) (Nat.mul (bk_hdd s cx il ih cube a d) d.b))

def bk_x1n (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_inf s cx il ih cube a d) then 0 else bif (bk_eq s cx il ih cube a d) then (bk_S86 s cx il ih cube a d) else Nat.div (Nat.mul (bk_S86 s cx il ih cube a d) a) d.b

def bk_XL (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.shiftLeft (bk_lnn s cx il ih cube a d) 110

def bk_XH (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.shiftLeft (bk_hnn s cx il ih cube a d) 110

def bk_slP0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.div (Nat.mul (bk_sp s cx il ih cube a d) (bk_XL s cx il ih cube a d)) (bk_ldd s cx il ih cube a d)

def bk_slN0 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.div (Nat.add (Nat.mul (bk_sn s cx il ih cube a d) (bk_XL s cx il ih cube a d)) (Nat.sub (bk_ldd s cx il ih cube a d) 1)) (bk_ldd s cx il ih cube a d)

def bk_smP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.mul (bk_sp s cx il ih cube a d) cx.minP) (Nat.mul (bk_sn s cx il ih cube a d) cx.minN)

def bk_smN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (Nat.mul (bk_sp s cx il ih cube a d) cx.minN) (Nat.mul (bk_sn s cx il ih cube a d) cx.minP)

def bk_useM (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.blt (bk_sn s cx il ih cube a d) (bk_sp s cx il ih cube a d) && Nat.blt (Nat.add (bk_smP s cx il ih cube a d) (bk_slN0 s cx il ih cube a d)) (Nat.add (bk_slP0 s cx il ih cube a d) (bk_smN s cx il ih cube a d))

def bk_slP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_useM s cx il ih cube a d) then (bk_smP s cx il ih cube a d) else (bk_slP0 s cx il ih cube a d)

def bk_slN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_useM s cx il ih cube a d) then (bk_smN s cx il ih cube a d) else (bk_slN0 s cx il ih cube a d)

def bk_shP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.div (Nat.mul (bk_sp s cx il ih cube a d) (bk_XH s cx il ih cube a d)) (bk_hdd s cx il ih cube a d)

def bk_shN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.div (Nat.add (Nat.mul (bk_sn s cx il ih cube a d) (bk_XH s cx il ih cube a d)) (Nat.sub (bk_hdd s cx il ih cube a d) 1)) (bk_hdd s cx il ih cube a d)

def bk_aP1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_lo0p s cx il ih cube a d) (bk_slN s cx il ih cube a d)

def bk_aN1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_S86 s cx il ih cube a d) (bk_slP s cx il ih cube a d)

def bk_aP2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_hi0p s cx il ih cube a d) (bk_shN s cx il ih cube a d)

def bk_aN2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_S86 s cx il ih cube a d) (bk_shP s cx il ih cube a d)

def bk_al1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.ble (Nat.add (bk_aP2 s cx il ih cube a d) (bk_aN1 s cx il ih cube a d)) (Nat.add (bk_aP1 s cx il ih cube a d) (bk_aN2 s cx il ih cube a d))

def bk_alP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_al1 s cx il ih cube a d) then (bk_aP1 s cx il ih cube a d) else (bk_aP2 s cx il ih cube a d)

def bk_alN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_al1 s cx il ih cube a d) then (bk_aN1 s cx il ih cube a d) else (bk_aN2 s cx il ih cube a d)

def bk_n1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_eq s cx il ih cube a d) then (bk_S86 s cx il ih cube a d) else (bk_x1n s cx il ih cube a d)

def bk_bP1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_lo1p s cx il ih cube a d) (bk_slN s cx il ih cube a d)

def bk_bN1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_n1 s cx il ih cube a d) (bk_slP s cx il ih cube a d)

def bk_bP2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_hi1p s cx il ih cube a d) (bk_shN s cx il ih cube a d)

def bk_bN2 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  Nat.add (bk_n1 s cx il ih cube a d) (bk_shP s cx il ih cube a d)

def bk_ah1 (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.ble (Nat.add (bk_bP2 s cx il ih cube a d) (bk_bN1 s cx il ih cube a d)) (Nat.add (bk_bP1 s cx il ih cube a d) (bk_bN2 s cx il ih cube a d))

def bk_ahP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_ah1 s cx il ih cube a d) then (bk_bP1 s cx il ih cube a d) else (bk_bP2 s cx il ih cube a d)

def bk_ahN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_ah1 s cx il ih cube a d) then (bk_bN1 s cx il ih cube a d) else (bk_bN2 s cx il ih cube a d)

def bk_mm (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.ble (Nat.add (bk_ahP s cx il ih cube a d) (bk_alN s cx il ih cube a d)) (Nat.add (bk_alP s cx il ih cube a d) (bk_ahN s cx il ih cube a d))

def bk_mP (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_mm s cx il ih cube a d) then (bk_alP s cx il ih cube a d) else (bk_ahP s cx il ih cube a d)

def bk_mN (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  bif (bk_mm s cx il ih cube a d) then (bk_alN s cx il ih cube a d) else (bk_ahN s cx il ih cube a d)

def bk_neg (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk_Cn0 s cx il ih cube a d) (bk_c s cx il ih cube a d)) (Nat.sub (bk_Cn1 s cx il ih cube a d) (bk_Cp1 s cx il ih cube a d))) (Nat.sub (bk_Cn2 s cx il ih cube a d) (bk_Cp2 s cx il ih cube a d))) (Nat.sub (bk_Cn3 s cx il ih cube a d) (bk_Cp3 s cx il ih cube a d))) (Nat.sub (bk_Cn4 s cx il ih cube a d) (bk_Cp4 s cx il ih cube a d))) (Nat.sub (bk_Cn5 s cx il ih cube a d) (bk_Cp5 s cx il ih cube a d))) (Nat.sub (bk_Cn6 s cx il ih cube a d) (bk_Cp6 s cx il ih cube a d))) (Nat.sub (bk_Cn7 s cx il ih cube a d) (bk_Cp7 s cx il ih cube a d)))

/-- 与 `bandOK` 定义相等的命名形式。 -/
def bandOK' (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  Nat.blt 0 d.u && Nat.ble d.u 17592186044416 && Nat.ble 5 a && Nat.ble a 64 && ((bk_inf s cx il ih cube a d) || (Nat.ble a d.b && Nat.ble d.b 64)) && Nat.ble (Nat.mul (Nat.pow d.u a) (bk_nrm s cx il ih cube a d)) (Nat.shiftLeft 1 (Nat.mul (Nat.add 44 d.p) a)) && Nat.blt (Nat.add (bk_neg s cx il ih cube a d) (bk_mP s cx il ih cube a d)) (Nat.add (bk_Cp0 s cx il ih cube a d) (bk_mN s cx il ih cube a d))

theorem bandOK_eq (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) :
    bandOK s cx il ih cube a d = bandOK' s cx il ih cube a d := rfl

end Sphere.Work.M723
