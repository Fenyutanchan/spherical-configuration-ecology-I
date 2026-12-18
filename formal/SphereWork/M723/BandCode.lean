import SphereWork.M723.GeoCode
import SphereWork.M723.GridData

/-! # M723：比较叶的直线式整数计算（生成）

带号量写成一对自然数 `(正部, 负部)`。高度上界 `L` 的分母为 `2^110`，割的分母为 `2^150`。 -/

namespace Sphere.Work.M723
open G

/-- 比较叶的头部：五个高度分量（偏移 `2^46`）与网格上下标。 -/
structure Hd where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  il : Nat
  ih : Nat

/-- 一个次数段：上端 `b`（`0` 为无穷）、精度 `p`、范数因子 `u`、偏移斜率 `sl`、十八个支撑分量。 -/
structure Bd where
  b : Nat
  p : Nat
  u : Nat
  sl : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat
  q15 : Nat
  q16 : Nat
  q17 : Nat

/-- 叶的高度上界 `L` 的系数（成对表示，`j = 0` 为常数项）及其在盒上的最小、最大值。 -/
structure Cx where
  p0 : Nat
  n0 : Nat
  p1 : Nat
  n1 : Nat
  p2 : Nat
  n2 : Nat
  p3 : Nat
  n3 : Nat
  p4 : Nat
  n4 : Nat
  p5 : Nat
  n5 : Nat
  p6 : Nat
  n6 : Nat
  p7 : Nat
  n7 : Nat
  minP : Nat
  minN : Nat
  maxP : Nat
  maxN : Nat

/-- `|v - 2^46|`。 -/
def absV (v : Nat) : Nat := Nat.add (Nat.sub v 70368744177664) (Nat.sub 70368744177664 v)

/-- 半径平方和的提示项（分母 `2^110`，上取整）。 -/
def hintTerm (s : St) : Nat :=
  let r2 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (rad 0 s.l.k) (rad 0 s.l.k)) (Nat.mul (rad 1 s.m.k) (rad 1 s.m.k))) (Nat.mul (rad 2 s.p.k) (rad 2 s.p.k))) (Nat.mul (rad 3 s.q.k) (rad 3 s.q.k))) (Nat.mul (rad 4 s.x.k) (rad 4 s.x.k))) (Nat.mul (rad 5 s.d.k) (rad 5 s.d.k))) (Nat.mul (rad 6 s.f.k) (rad 6 s.f.k)))
  Nat.min 71394081804853879892294324526777 (Nat.div (Nat.add (Nat.mul 7 r2) 1310719) 1310720)

/-- 高度上界 `L = 1/3 + 5·10^-9 - Σ η_i m_i(ξ) + Σ |η_i| ε_i (+ 提示项)`，`η_i = (v_i - 2^46)/2^46`。 -/
def mkCx (s : St) (hint : Bool) (h : Hd) : Cx :=
  let p0 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_c s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_c s)))) (Nat.add (Nat.mul h.v2 B) (Nat.mul 70368744177664 (M2_c s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_c s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_c s)))) (Nat.mul (absV h.v0) (Nat.sub (Er0 s) B))) (Nat.mul (absV h.v1) (Nat.sub (Er1 s) B))) (Nat.mul (absV h.v2) (Nat.sub (Er2 s) B))) (Nat.mul (absV h.v3) (Nat.sub (Er3 s) B))) (Nat.mul (absV h.v4) (Nat.sub (Er4 s) B))) 432691411368273375577899592406358) (bif hint then hintTerm s else 0))
  let n0 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_c s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_c s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v2 (M2_c s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_c s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_c s)) (Nat.mul 70368744177664 B)))
  let p1 := (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_0 s))) (Nat.add (Nat.mul h.v2 B) (Nat.mul 70368744177664 (M2_0 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_0 s))))
  let n1 := (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_0 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v2 (M2_0 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_0 s)) (Nat.mul 70368744177664 B)))
  let p2 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_1 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_1 s)))) (Nat.add (Nat.mul h.v2 B) (Nat.mul 70368744177664 (M2_1 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_1 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_1 s))))
  let n2 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_1 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_1 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v2 (M2_1 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_1 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_1 s)) (Nat.mul 70368744177664 B)))
  let p3 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_2 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_2 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_2 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_2 s))))
  let n3 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_2 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_2 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_2 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_2 s)) (Nat.mul 70368744177664 B)))
  let p4 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_3 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_3 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_3 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_3 s))))
  let n4 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_3 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_3 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_3 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_3 s)) (Nat.mul 70368744177664 B)))
  let p5 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_4 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_4 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_4 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_4 s))))
  let n5 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_4 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_4 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_4 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_4 s)) (Nat.mul 70368744177664 B)))
  let p6 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_5 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_5 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_5 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_5 s))))
  let n6 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_5 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_5 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_5 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_5 s)) (Nat.mul 70368744177664 B)))
  let p7 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 B) (Nat.mul 70368744177664 (M0_6 s))) (Nat.add (Nat.mul h.v1 B) (Nat.mul 70368744177664 (M1_6 s)))) (Nat.add (Nat.mul h.v3 B) (Nat.mul 70368744177664 (M3_6 s)))) (Nat.add (Nat.mul h.v4 B) (Nat.mul 70368744177664 (M4_6 s))))
  let n7 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul h.v0 (M0_6 s)) (Nat.mul 70368744177664 B)) (Nat.add (Nat.mul h.v1 (M1_6 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v3 (M3_6 s)) (Nat.mul 70368744177664 B))) (Nat.add (Nat.mul h.v4 (M4_6 s)) (Nat.mul 70368744177664 B)))
  ⟨p0, n0, p1, n1, p2, n2, p3, n3, p4, n4, p5, n5, p6, n6, p7, n7, p0, (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add n0 (Nat.sub n1 p1)) (Nat.sub n2 p2)) (Nat.sub n3 p3)) (Nat.sub n4 p4)) (Nat.sub n5 p5)) (Nat.sub n6 p6)) (Nat.sub n7 p7)), (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add p0 (Nat.sub p1 n1)) (Nat.sub p2 n2)) (Nat.sub p3 n3)) (Nat.sub p4 n4)) (Nat.sub p5 n5)) (Nat.sub p6 n6)) (Nat.sub p7 n7)), n0⟩

/-- 读一个次数段（`C723.bin` 的编码），返回该段与所占字节数。 -/
def readBand (P : Nat) : Bd × Nat :=
  let p := Nat.land (Nat.shiftRight P 8) 255
  let w0 := Nat.shiftRight P 24
  let mask := Nat.sub (Nat.shiftLeft 1 p) 1
  let tp := Nat.shiftLeft 1 p
  let r0 := Nat.shiftRight w0 94
  let t0 := Nat.land r0 3
  let z0 := Nat.shiftRight r0 2
  let e0 := Nat.beq t0 2
  let q0 := bif e0 then Nat.land z0 mask else bif Nat.beq t0 1 then tp else 0
  let r1 := bif e0 then Nat.shiftRight z0 p else z0
  let t1 := Nat.land r1 3
  let z1 := Nat.shiftRight r1 2
  let e1 := Nat.beq t1 2
  let q1 := bif e1 then Nat.land z1 mask else bif Nat.beq t1 1 then tp else 0
  let r2 := bif e1 then Nat.shiftRight z1 p else z1
  let t2 := Nat.land r2 3
  let z2 := Nat.shiftRight r2 2
  let e2 := Nat.beq t2 2
  let q2 := bif e2 then Nat.land z2 mask else bif Nat.beq t2 1 then tp else 0
  let r3 := bif e2 then Nat.shiftRight z2 p else z2
  let t3 := Nat.land r3 3
  let z3 := Nat.shiftRight r3 2
  let e3 := Nat.beq t3 2
  let q3 := bif e3 then Nat.land z3 mask else bif Nat.beq t3 1 then tp else 0
  let r4 := bif e3 then Nat.shiftRight z3 p else z3
  let t4 := Nat.land r4 3
  let z4 := Nat.shiftRight r4 2
  let e4 := Nat.beq t4 2
  let q4 := bif e4 then Nat.land z4 mask else bif Nat.beq t4 1 then tp else 0
  let r5 := bif e4 then Nat.shiftRight z4 p else z4
  let t5 := Nat.land r5 3
  let z5 := Nat.shiftRight r5 2
  let e5 := Nat.beq t5 2
  let q5 := bif e5 then Nat.land z5 mask else bif Nat.beq t5 1 then tp else 0
  let r6 := bif e5 then Nat.shiftRight z5 p else z5
  let t6 := Nat.land r6 3
  let z6 := Nat.shiftRight r6 2
  let e6 := Nat.beq t6 2
  let q6 := bif e6 then Nat.land z6 mask else bif Nat.beq t6 1 then tp else 0
  let r7 := bif e6 then Nat.shiftRight z6 p else z6
  let t7 := Nat.land r7 3
  let z7 := Nat.shiftRight r7 2
  let e7 := Nat.beq t7 2
  let q7 := bif e7 then Nat.land z7 mask else bif Nat.beq t7 1 then tp else 0
  let r8 := bif e7 then Nat.shiftRight z7 p else z7
  let t8 := Nat.land r8 3
  let z8 := Nat.shiftRight r8 2
  let e8 := Nat.beq t8 2
  let q8 := bif e8 then Nat.land z8 mask else bif Nat.beq t8 1 then tp else 0
  let r9 := bif e8 then Nat.shiftRight z8 p else z8
  let t9 := Nat.land r9 3
  let z9 := Nat.shiftRight r9 2
  let e9 := Nat.beq t9 2
  let q9 := bif e9 then Nat.land z9 mask else bif Nat.beq t9 1 then tp else 0
  let r10 := bif e9 then Nat.shiftRight z9 p else z9
  let t10 := Nat.land r10 3
  let z10 := Nat.shiftRight r10 2
  let e10 := Nat.beq t10 2
  let q10 := bif e10 then Nat.land z10 mask else bif Nat.beq t10 1 then tp else 0
  let r11 := bif e10 then Nat.shiftRight z10 p else z10
  let t11 := Nat.land r11 3
  let z11 := Nat.shiftRight r11 2
  let e11 := Nat.beq t11 2
  let q11 := bif e11 then Nat.land z11 mask else bif Nat.beq t11 1 then tp else 0
  let r12 := bif e11 then Nat.shiftRight z11 p else z11
  let t12 := Nat.land r12 3
  let z12 := Nat.shiftRight r12 2
  let e12 := Nat.beq t12 2
  let q12 := bif e12 then Nat.land z12 mask else bif Nat.beq t12 1 then tp else 0
  let r13 := bif e12 then Nat.shiftRight z12 p else z12
  let t13 := Nat.land r13 3
  let z13 := Nat.shiftRight r13 2
  let e13 := Nat.beq t13 2
  let q13 := bif e13 then Nat.land z13 mask else bif Nat.beq t13 1 then tp else 0
  let r14 := bif e13 then Nat.shiftRight z13 p else z13
  let t14 := Nat.land r14 3
  let z14 := Nat.shiftRight r14 2
  let e14 := Nat.beq t14 2
  let q14 := bif e14 then Nat.land z14 mask else bif Nat.beq t14 1 then tp else 0
  let r15 := bif e14 then Nat.shiftRight z14 p else z14
  let t15 := Nat.land r15 3
  let z15 := Nat.shiftRight r15 2
  let e15 := Nat.beq t15 2
  let q15 := bif e15 then Nat.land z15 mask else bif Nat.beq t15 1 then tp else 0
  let r16 := bif e15 then Nat.shiftRight z15 p else z15
  let t16 := Nat.land r16 3
  let z16 := Nat.shiftRight r16 2
  let e16 := Nat.beq t16 2
  let q16 := bif e16 then Nat.land z16 mask else bif Nat.beq t16 1 then tp else 0
  let r17 := bif e16 then Nat.shiftRight z16 p else z16
  let t17 := Nat.land r17 3
  let z17 := Nat.shiftRight r17 2
  let e17 := Nat.beq t17 2
  let q17 := bif e17 then Nat.land z17 mask else bif Nat.beq t17 1 then tp else 0
  let used := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 94 (bif e0 then Nat.add 2 p else 2)) (bif e1 then Nat.add 2 p else 2)) (bif e2 then Nat.add 2 p else 2)) (bif e3 then Nat.add 2 p else 2)) (bif e4 then Nat.add 2 p else 2)) (bif e5 then Nat.add 2 p else 2)) (bif e6 then Nat.add 2 p else 2)) (bif e7 then Nat.add 2 p else 2)) (bif e8 then Nat.add 2 p else 2)) (bif e9 then Nat.add 2 p else 2)) (bif e10 then Nat.add 2 p else 2)) (bif e11 then Nat.add 2 p else 2)) (bif e12 then Nat.add 2 p else 2)) (bif e13 then Nat.add 2 p else 2)) (bif e14 then Nat.add 2 p else 2)) (bif e15 then Nat.add 2 p else 2)) (bif e16 then Nat.add 2 p else 2)) (bif e17 then Nat.add 2 p else 2))
  (⟨Nat.land P 255, p, Nat.land w0 35184372088831, Nat.land (Nat.shiftRight w0 45) 562949953421311, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17⟩, Nat.add 3 (Nat.div (Nat.add used 7) 8))

/-- 由比较叶的数据读出头部。 -/
def readHd (P : Nat) : Hd :=
  ⟨Nat.land P 281474976710655, Nat.land (Nat.shiftRight P 48) 281474976710655,
   Nat.land (Nat.shiftRight P 96) 281474976710655, Nat.land (Nat.shiftRight P 144) 281474976710655,
   Nat.land (Nat.shiftRight P 192) 281474976710655, Nat.land (Nat.shiftRight P 240) 255,
   Nat.land (Nat.shiftRight P 248) 255⟩

/-- 一个次数段 `[a, b]` 的核对：范数不等式与割在 `[0,1]^8` 上的最小值为正。 -/
def bandOK (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (a : Nat) (d : Bd) : Bool :=
  let a1 := Nat.sub a 1
  let Q0 := Nat.pow d.q0 a1
  let Q1 := Nat.pow d.q1 a1
  let Q2 := Nat.pow d.q2 a1
  let Q3 := Nat.pow d.q3 a1
  let Q4 := Nat.pow d.q4 a1
  let Q5 := Nat.pow d.q5 a1
  let Q6 := Nat.pow d.q6 a1
  let Q7 := Nat.pow d.q7 a1
  let Q8 := Nat.pow d.q8 a1
  let Q9 := Nat.pow d.q9 a1
  let Q10 := Nat.pow d.q10 a1
  let Q11 := Nat.pow d.q11 a1
  let Q12 := Nat.pow d.q12 a1
  let Q13 := Nat.pow d.q13 a1
  let Q14 := Nat.pow d.q14 a1
  let Q15 := Nat.pow d.q15 a1
  let Q16 := Nat.pow d.q16 a1
  let Q17 := Nat.pow d.q17 a1
  let nrm := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Q0 d.q0) (Nat.mul Q1 d.q1)) (Nat.mul Q2 d.q2)) (Nat.mul Q3 d.q3)) (Nat.mul 2 (Nat.mul Q4 d.q4))) (Nat.mul 2 (Nat.mul Q5 d.q5))) (Nat.mul 2 (Nat.mul Q6 d.q6))) (Nat.mul 2 (Nat.mul Q7 d.q7))) (Nat.mul 2 (Nat.mul Q8 d.q8))) (Nat.mul 2 (Nat.mul Q9 d.q9))) (Nat.mul 2 (Nat.mul Q10 d.q10))) (Nat.mul 2 (Nat.mul Q11 d.q11))) (Nat.mul 2 (Nat.mul Q12 d.q12))) (Nat.mul 2 (Nat.mul Q13 d.q13))) (Nat.mul Q14 d.q14)) (Nat.mul Q15 d.q15)) (Nat.mul Q16 d.q16)) (Nat.mul Q17 d.q17))
  let pa := Nat.mul d.p a1
  let Y0 := (Nat.shiftRight (Nat.shiftLeft Q0 64) pa)
  let Y1 := (Nat.shiftRight (Nat.shiftLeft Q1 64) pa)
  let Y2 := (Nat.shiftRight (Nat.shiftLeft Q2 64) pa)
  let Y3 := (Nat.shiftRight (Nat.shiftLeft Q3 64) pa)
  let Y4 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q4 64) pa))
  let Y5 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q5 64) pa))
  let Y6 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q6 64) pa))
  let Y7 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q7 64) pa))
  let Y8 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q8 64) pa))
  let Y9 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q9 64) pa))
  let Y10 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q10 64) pa))
  let Y11 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q11 64) pa))
  let Y12 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q12 64) pa))
  let Y13 := (Nat.mul 2 (Nat.shiftRight (Nat.shiftLeft Q13 64) pa))
  let Y14 := (Nat.shiftRight (Nat.shiftLeft Q14 64) pa)
  let Y15 := (Nat.shiftRight (Nat.shiftLeft Q15 64) pa)
  let Y16 := (Nat.shiftRight (Nat.shiftLeft Q16 64) pa)
  let Y17 := (Nat.shiftRight (Nat.shiftLeft Q17 64) pa)
  let S := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Y0 Y1) Y2) Y3) Y4) Y5) Y6) Y7) Y8) Y9) Y10) Y11) Y12) Y13) Y14) Y15) Y16) Y17)
  let E0 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 (E0_c s)) (Nat.mul Y1 (E1_c s))) (Nat.mul Y2 (E2_c s))) (Nat.mul Y3 (E3_c s))) (Nat.mul Y4 (E4_c s))) (Nat.mul Y5 (E5_c s))) (Nat.mul Y6 (E6_c s))) (Nat.mul Y7 (E7_c s))) (Nat.mul Y8 (E8_c s))) (Nat.mul Y9 (E9_c s))) (Nat.mul Y10 (E10_c s))) (Nat.mul Y11 (E11_c s))) (Nat.mul Y12 (E12_c s))) (Nat.mul Y13 (E13_c s))) (Nat.mul Y14 (E14_c s))) (Nat.mul Y15 (E15_c s))) (Nat.mul Y16 (E16_c s))) (Nat.mul Y17 (E17_c s)))
  let E1 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 (E0_0 s)) (Nat.mul Y1 B)) (Nat.mul Y2 B)) (Nat.mul Y3 B)) (Nat.mul Y4 (E4_0 s))) (Nat.mul Y5 (E5_0 s))) (Nat.mul Y6 (E6_0 s))) (Nat.mul Y7 (E7_0 s))) (Nat.mul Y8 B)) (Nat.mul Y9 B)) (Nat.mul Y10 (E10_0 s))) (Nat.mul Y11 (E11_0 s))) (Nat.mul Y12 B)) (Nat.mul Y13 B)) (Nat.mul Y14 B)) (Nat.mul Y15 B)) (Nat.mul Y16 B)) (Nat.mul Y17 B))
  let E2 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 (E1_1 s))) (Nat.mul Y2 B)) (Nat.mul Y3 B)) (Nat.mul Y4 (E4_1 s))) (Nat.mul Y5 (E5_1 s))) (Nat.mul Y6 B)) (Nat.mul Y7 B)) (Nat.mul Y8 (E8_1 s))) (Nat.mul Y9 (E9_1 s))) (Nat.mul Y10 B)) (Nat.mul Y11 B)) (Nat.mul Y12 (E12_1 s))) (Nat.mul Y13 (E13_1 s))) (Nat.mul Y14 B)) (Nat.mul Y15 B)) (Nat.mul Y16 B)) (Nat.mul Y17 B))
  let E3 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 B)) (Nat.mul Y2 (E2_2 s))) (Nat.mul Y3 B)) (Nat.mul Y4 B)) (Nat.mul Y5 B)) (Nat.mul Y6 (E6_2 s))) (Nat.mul Y7 (E7_2 s))) (Nat.mul Y8 B)) (Nat.mul Y9 B)) (Nat.mul Y10 B)) (Nat.mul Y11 B)) (Nat.mul Y12 (E12_2 s))) (Nat.mul Y13 (E13_2 s))) (Nat.mul Y14 (E14_2 s))) (Nat.mul Y15 (E15_2 s))) (Nat.mul Y16 (E16_2 s))) (Nat.mul Y17 (E17_2 s)))
  let E4 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 B)) (Nat.mul Y2 B)) (Nat.mul Y3 (E3_3 s))) (Nat.mul Y4 B)) (Nat.mul Y5 B)) (Nat.mul Y6 B)) (Nat.mul Y7 B)) (Nat.mul Y8 (E8_3 s))) (Nat.mul Y9 (E9_3 s))) (Nat.mul Y10 (E10_3 s))) (Nat.mul Y11 (E11_3 s))) (Nat.mul Y12 B)) (Nat.mul Y13 B)) (Nat.mul Y14 (E14_3 s))) (Nat.mul Y15 (E15_3 s))) (Nat.mul Y16 (E16_3 s))) (Nat.mul Y17 (E17_3 s)))
  let E5 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 B)) (Nat.mul Y2 B)) (Nat.mul Y3 B)) (Nat.mul Y4 (E4_4 s))) (Nat.mul Y5 (E5_4 s))) (Nat.mul Y6 (E6_4 s))) (Nat.mul Y7 (E7_4 s))) (Nat.mul Y8 B)) (Nat.mul Y9 B)) (Nat.mul Y10 (E10_4 s))) (Nat.mul Y11 (E11_4 s))) (Nat.mul Y12 B)) (Nat.mul Y13 B)) (Nat.mul Y14 B)) (Nat.mul Y15 B)) (Nat.mul Y16 B)) (Nat.mul Y17 B))
  let E6 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 B)) (Nat.mul Y2 B)) (Nat.mul Y3 B)) (Nat.mul Y4 (E4_5 s))) (Nat.mul Y5 (E5_5 s))) (Nat.mul Y6 B)) (Nat.mul Y7 B)) (Nat.mul Y8 B)) (Nat.mul Y9 B)) (Nat.mul Y10 (E10_5 s))) (Nat.mul Y11 (E11_5 s))) (Nat.mul Y12 (E12_5 s))) (Nat.mul Y13 (E13_5 s))) (Nat.mul Y14 (E14_5 s))) (Nat.mul Y15 (E15_5 s))) (Nat.mul Y16 (E16_5 s))) (Nat.mul Y17 (E17_5 s)))
  let E7 := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul Y0 B) (Nat.mul Y1 B)) (Nat.mul Y2 B)) (Nat.mul Y3 B)) (Nat.mul Y4 (E4_6 s))) (Nat.mul Y5 (E5_6 s))) (Nat.mul Y6 B)) (Nat.mul Y7 B)) (Nat.mul Y8 (E8_6 s))) (Nat.mul Y9 (E9_6 s))) (Nat.mul Y10 B)) (Nat.mul Y11 B)) (Nat.mul Y12 (E12_6 s))) (Nat.mul Y13 (E13_6 s))) (Nat.mul Y14 B)) (Nat.mul Y15 B)) (Nat.mul Y16 B)) (Nat.mul Y17 B))
  let BS := Nat.mul B S
  let ua := Nat.pow d.u a1
  let beta := Nat.div (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 44 a1) 64)) (Nat.sub ua 1)) ua
  let flat := cube || Nat.beq il ih
  let sp := bif flat then 0 else d.sl
  let sn := bif flat then 0 else 281474976710656
  let Cp0 := Nat.add (Nat.add (Nat.shiftLeft E0 22) (Nat.mul sp cx.n0)) (Nat.mul sn cx.p0)
  let Cn0 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p0)) (Nat.mul sn cx.n0)
  let Cp1 := Nat.add (Nat.add (Nat.shiftLeft E1 22) (Nat.mul sp cx.n1)) (Nat.mul sn cx.p1)
  let Cn1 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p1)) (Nat.mul sn cx.n1)
  let Cp2 := Nat.add (Nat.add (Nat.shiftLeft E2 22) (Nat.mul sp cx.n2)) (Nat.mul sn cx.p2)
  let Cn2 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p2)) (Nat.mul sn cx.n2)
  let Cp3 := Nat.add (Nat.add (Nat.shiftLeft E3 22) (Nat.mul sp cx.n3)) (Nat.mul sn cx.p3)
  let Cn3 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p3)) (Nat.mul sn cx.n3)
  let Cp4 := Nat.add (Nat.add (Nat.shiftLeft E4 22) (Nat.mul sp cx.n4)) (Nat.mul sn cx.p4)
  let Cn4 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p4)) (Nat.mul sn cx.n4)
  let Cp5 := Nat.add (Nat.add (Nat.shiftLeft E5 22) (Nat.mul sp cx.n5)) (Nat.mul sn cx.p5)
  let Cn5 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p5)) (Nat.mul sn cx.n5)
  let Cp6 := Nat.add (Nat.add (Nat.shiftLeft E6 22) (Nat.mul sp cx.n6)) (Nat.mul sn cx.p6)
  let Cn6 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p6)) (Nat.mul sn cx.n6)
  let Cp7 := Nat.add (Nat.add (Nat.shiftLeft E7 22) (Nat.mul sp cx.n7)) (Nat.mul sn cx.p7)
  let Cn7 := Nat.add (Nat.add (Nat.shiftLeft BS 22) (Nat.mul sp cx.p7)) (Nat.mul sn cx.n7)
  let lnn := hn il
  let ldd := hd il
  let hnn := hn ih
  let hdd := hd ih
  let c := bif Nat.blt sp sn then Nat.div (Nat.add (Nat.mul (Nat.sub sn sp) (Nat.sub (Nat.mul cx.maxP hdd)
      (Nat.add (Nat.mul cx.maxN hdd) (Nat.shiftLeft hnn 110)))) (Nat.sub hdd 1)) hdd else 0
  let S86 := Nat.shiftLeft S 86
  let lo0p := Nat.shiftLeft (Nat.mul beta (gridAt il a a)) 42
  let hi0p := Nat.shiftLeft (Nat.mul beta (gridAt ih a a)) 42
  let inf := Nat.beq d.b 0
  let eq := Nat.beq a d.b
  let ba := Nat.sub d.b a
  let lo1p := bif inf then Nat.div (Nat.add (Nat.mul S86 lnn) (Nat.sub ldd 1)) ldd
    else bif eq then lo0p
    else Nat.add (Nat.div (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul beta a) (gridAt il a d.b)) 42) (Nat.sub d.b 1)) d.b)
      (Nat.div (Nat.add (Nat.mul S86 (Nat.mul lnn ba)) (Nat.sub (Nat.mul ldd d.b) 1)) (Nat.mul ldd d.b))
  let hi1p := bif inf then Nat.div (Nat.add (Nat.mul S86 hnn) (Nat.sub hdd 1)) hdd
    else bif eq then hi0p
    else Nat.add (Nat.div (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul beta a) (gridAt ih a d.b)) 42) (Nat.sub d.b 1)) d.b)
      (Nat.div (Nat.add (Nat.mul S86 (Nat.mul hnn ba)) (Nat.sub (Nat.mul hdd d.b) 1)) (Nat.mul hdd d.b))
  let x1n := bif inf then 0 else bif eq then S86 else Nat.div (Nat.mul S86 a) d.b
  let XL := Nat.shiftLeft lnn 110
  let XH := Nat.shiftLeft hnn 110
  let slP0 := Nat.div (Nat.mul sp XL) ldd
  let slN0 := Nat.div (Nat.add (Nat.mul sn XL) (Nat.sub ldd 1)) ldd
  let smP := Nat.add (Nat.mul sp cx.minP) (Nat.mul sn cx.minN)
  let smN := Nat.add (Nat.mul sp cx.minN) (Nat.mul sn cx.minP)
  let useM := Nat.blt sn sp && Nat.blt (Nat.add smP slN0) (Nat.add slP0 smN)
  let slP := bif useM then smP else slP0
  let slN := bif useM then smN else slN0
  let shP := Nat.div (Nat.mul sp XH) hdd
  let shN := Nat.div (Nat.add (Nat.mul sn XH) (Nat.sub hdd 1)) hdd
  let aP1 := Nat.add lo0p slN
  let aN1 := Nat.add S86 slP
  let aP2 := Nat.add hi0p shN
  let aN2 := Nat.add S86 shP
  let al1 := Nat.ble (Nat.add aP2 aN1) (Nat.add aP1 aN2)
  let alP := bif al1 then aP1 else aP2
  let alN := bif al1 then aN1 else aN2
  let n1 := bif eq then S86 else x1n
  let bP1 := Nat.add lo1p slN
  let bN1 := Nat.add n1 slP
  let bP2 := Nat.add hi1p shN
  let bN2 := Nat.add n1 shP
  let ah1 := Nat.ble (Nat.add bP2 bN1) (Nat.add bP1 bN2)
  let ahP := bif ah1 then bP1 else bP2
  let ahN := bif ah1 then bN1 else bN2
  let mm := Nat.ble (Nat.add ahP alN) (Nat.add alP ahN)
  let mP := bif mm then alP else ahP
  let mN := bif mm then alN else ahN
  let neg := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Cn0 c) (Nat.sub Cn1 Cp1)) (Nat.sub Cn2 Cp2)) (Nat.sub Cn3 Cp3)) (Nat.sub Cn4 Cp4)) (Nat.sub Cn5 Cp5)) (Nat.sub Cn6 Cp6)) (Nat.sub Cn7 Cp7))
  Nat.blt 0 d.u && Nat.ble d.u 17592186044416 && Nat.ble 5 a && Nat.ble a 64 &&
    (inf || (Nat.ble a d.b && Nat.ble d.b 64)) &&
    Nat.ble (Nat.mul (Nat.pow d.u a) nrm) (Nat.shiftLeft 1 (Nat.mul (Nat.add 44 d.p) a)) &&
    Nat.blt (Nat.add neg mP) (Nat.add Cp0 mN)

/-- 依次核对 `n` 个次数段，最后一段止于 `stop`；`P` 为剩余数据。 -/
def bandsOK (s : St) (cx : Cx) (il ih : Nat) (cube : Bool) (stop : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, P, a =>
    let r := readBand P
    let d := r.1
    bandOK s cx il ih cube a d &&
      (bif Nat.beq n 0 then Nat.beq d.b stop
       else Nat.ble a d.b && !(Nat.beq d.b 0) &&
         bandsOK s cx il ih cube stop n (Nat.shiftRight P (Nat.mul 8 r.2)) (Nat.add d.b 1))

end Sphere.Work.M723

