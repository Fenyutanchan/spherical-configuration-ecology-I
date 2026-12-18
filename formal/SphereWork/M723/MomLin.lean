import SphereWork.M723.MomBase

/-!
# M723：五个矩分量的线性化误差

中心角 `x₀ … x₆`（`ℓ, m, p, q, x, d, f`），增量 `d₀ … d₆`（`|dⱼ| ≤ rⱼ`），`y = x+d`、`z = x+d+f`。
* `H = cos ℓ - cos m cos z + cos p cos x - cos q cos y`，误差至多 `er01`；
* `K = -cos m sin z + cos p sin x - cos q sin y`，误差至多 `er01`；
* `R = cos²ℓ + cos²m - 2/3`，误差至多 `r₀² + r₁²`；
* `S = cos²ℓ + cos²m cos 2z + cos 2p cos 2x + cos 2q cos 2y`，`C = cos²m sin 2z + cos 2p sin 2x + cos 2q sin 2y`，
  误差至多 `er34`。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks

lemma abs_add3 {a b c ra rb rc : ℝ} (ha : |a| ≤ ra) (hb : |b| ≤ rb) (hc : |c| ≤ rc) :
    |a + b + c| ≤ ra + rb + rc := (abs_add_three a b c).trans (by linarith)

lemma abs_add2 {a b ra rb : ℝ} (ha : |a| ≤ ra) (hb : |b| ≤ rb) : |a + b| ≤ ra + rb :=
  (abs_add_le a b).trans (by linarith)

lemma abs_two_mul {a r : ℝ} (ha : |a| ≤ r) : |2 * a| ≤ 2 * r := by
  rw [abs_mul, abs_two]; linarith

/-- `cos² (x+d)` 的线性化，误差至多 `r²`。 -/
lemma cos2_lin {x d r : ℝ} (h : |d| ≤ r) :
    |cos (x + d) ^ 2 - (cos x ^ 2 + (-sin (2 * x)) * d)| ≤ r ^ 2 := by
  have t := cos1_approx (2 * x) (2 * d) (2 * r) (abs_two_mul h)
  rw [show 2 * x + 2 * d = 2 * (x + d) by ring] at t
  have e1 : cos (x + d) ^ 2 = (1 + cos (2 * (x + d))) / 2 := by rw [cos_sq (x + d)]; ring
  have e2 : cos x ^ 2 = (1 + cos (2 * x)) / 2 := by rw [cos_sq x]; ring
  rw [e1, e2]
  rw [abs_le] at t ⊢
  constructor <;> nlinarith [t.1, t.2]

variable (hM : M432) {x0 x1 x2 x3 x4 x5 x6 d0 d1 d2 d3 d4 d5 d6 r0 r1 r2 r3 r4 r5 r6 : ℝ}
  (h0 : |d0| ≤ r0) (h1 : |d1| ≤ r1) (h2 : |d2| ≤ r2) (h3 : |d3| ≤ r3) (h4 : |d4| ≤ r4)
  (h5 : |d5| ≤ r5) (h6 : |d6| ≤ r6)
include hM h0 h1 h2 h3 h4 h5 h6

lemma H_lin :
    |(cos (x0 + d0) - cos (x1 + d1) * cos ((x4 + d4) + (x5 + d5) + (x6 + d6)) +
        cos (x2 + d2) * cos (x4 + d4) - cos (x3 + d3) * cos ((x4 + d4) + (x5 + d5))) -
      ((cos x0 - cos x1 * cos (x4 + x5 + x6) + cos x2 * cos x4 - cos x3 * cos (x4 + x5)) +
        (-sin x0) * d0 + (sin x1 * cos (x4 + x5 + x6)) * d1 + (-(sin x2 * cos x4)) * d2 +
        (sin x3 * cos (x4 + x5)) * d3 +
        (cos x1 * sin (x4 + x5 + x6) - cos x2 * sin x4 + cos x3 * sin (x4 + x5)) * d4 +
        (cos x3 * sin (x4 + x5) + cos x1 * sin (x4 + x5 + x6)) * d5 +
        (cos x1 * sin (x4 + x5 + x6)) * d6)| ≤
      (r0 ^ 2 + (r1 + (r4 + r5 + r6)) ^ 2 + (r2 + r4) ^ 2 + (r3 + (r4 + r5)) ^ 2) / 2 := by
  have t1 := cos1_approx x0 d0 r0 h0
  have t2 := cc_approx hM (v := x1) (u := x4 + x5 + x6) (x := d1) (z := d4 + d5 + d6) h1 (abs_add3 h4 h5 h6)
  have t3 := cc_approx hM (v := x2) (u := x4) (x := d2) (z := d4) h2 h4
  have t4 := cc_approx hM (v := x3) (u := x4 + x5) (x := d3) (z := d4 + d5) h3 (abs_add2 h4 h5)
  rw [show x4 + x5 + x6 + (d4 + d5 + d6) = (x4 + d4) + (x5 + d5) + (x6 + d6) by ring] at t2
  rw [show x4 + x5 + (d4 + d5) = (x4 + d4) + (x5 + d5) by ring] at t4
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

lemma K_lin :
    |(-(cos (x1 + d1) * sin ((x4 + d4) + (x5 + d5) + (x6 + d6))) + cos (x2 + d2) * sin (x4 + d4) -
        cos (x3 + d3) * sin ((x4 + d4) + (x5 + d5))) -
      ((-(cos x1 * sin (x4 + x5 + x6)) + cos x2 * sin x4 - cos x3 * sin (x4 + x5)) +
        (sin x1 * sin (x4 + x5 + x6)) * d1 + (-(sin x2 * sin x4)) * d2 + (sin x3 * sin (x4 + x5)) * d3 +
        (-(cos x1 * cos (x4 + x5 + x6)) + cos x2 * cos x4 - cos x3 * cos (x4 + x5)) * d4 +
        (-(cos x3 * cos (x4 + x5)) - cos x1 * cos (x4 + x5 + x6)) * d5 +
        (-(cos x1 * cos (x4 + x5 + x6))) * d6)| ≤
      ((r1 + (r4 + r5 + r6)) ^ 2 + (r2 + r4) ^ 2 + (r3 + (r4 + r5)) ^ 2) / 2 := by
  have t2 := cs_approx hM (v := x1) (u := x4 + x5 + x6) (x := d1) (z := d4 + d5 + d6) h1 (abs_add3 h4 h5 h6)
  have t3 := cs_approx hM (v := x2) (u := x4) (x := d2) (z := d4) h2 h4
  have t4 := cs_approx hM (v := x3) (u := x4 + x5) (x := d3) (z := d4 + d5) h3 (abs_add2 h4 h5)
  rw [show x4 + x5 + x6 + (d4 + d5 + d6) = (x4 + d4) + (x5 + d5) + (x6 + d6) by ring] at t2
  rw [show x4 + x5 + (d4 + d5) = (x4 + d4) + (x5 + d5) by ring] at t4
  rw [abs_le] at t2 t3 t4 ⊢
  constructor <;> nlinarith [t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

lemma R_lin :
    |(cos (x0 + d0) ^ 2 + cos (x1 + d1) ^ 2) - ((cos x0 ^ 2 + cos x1 ^ 2) + (-sin (2 * x0)) * d0 +
        (-sin (2 * x1)) * d1)| ≤ r0 ^ 2 + r1 ^ 2 := by
  have t0 := cos2_lin (x := x0) h0
  have t1 := cos2_lin (x := x1) h1
  rw [abs_le] at t0 t1 ⊢
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2]

lemma S_lin :
    |(cos (x0 + d0) ^ 2 + cos (x1 + d1) ^ 2 * cos (2 * ((x4 + d4) + (x5 + d5) + (x6 + d6))) +
        cos (2 * (x2 + d2)) * cos (2 * (x4 + d4)) + cos (2 * (x3 + d3)) * cos (2 * ((x4 + d4) + (x5 + d5)))) -
      ((cos x0 ^ 2 + cos x1 ^ 2 * cos (2 * (x4 + x5 + x6)) + cos (2 * x2) * cos (2 * x4) +
          cos (2 * x3) * cos (2 * (x4 + x5))) +
        (-sin (2 * x0)) * d0 + (-(sin (2 * x1) * cos (2 * (x4 + x5 + x6)))) * d1 +
        (-(2 * (sin (2 * x2) * cos (2 * x4)))) * d2 + (-(2 * (sin (2 * x3) * cos (2 * (x4 + x5))))) * d3 +
        (-(2 * (cos x1 ^ 2 * sin (2 * (x4 + x5 + x6)) + cos (2 * x2) * sin (2 * x4) +
          cos (2 * x3) * sin (2 * (x4 + x5))))) * d4 +
        (-(2 * (cos x1 ^ 2 * sin (2 * (x4 + x5 + x6)) + cos (2 * x3) * sin (2 * (x4 + x5))))) * d5 +
        (-(2 * (cos x1 ^ 2 * sin (2 * (x4 + x5 + x6))))) * d6)| ≤
      r0 ^ 2 + (r4 + r5 + r6) ^ 2 + (r1 + (r4 + r5 + r6)) ^ 2 + 2 * (r2 + r4) ^ 2 +
        2 * (r3 + (r4 + r5)) ^ 2 := by
  have hz := abs_add3 h4 h5 h6
  have hy := abs_add2 h4 h5
  have t0 := cos2_lin (x := x0) h0
  have ta := cos1_approx (2 * (x4 + x5 + x6)) (2 * (d4 + d5 + d6)) (2 * (r4 + r5 + r6)) (abs_two_mul hz)
  have tb := cc_approx hM (v := 2 * x1) (u := 2 * (x4 + x5 + x6)) (x := 2 * d1) (z := 2 * (d4 + d5 + d6))
    (abs_two_mul h1) (abs_two_mul hz)
  have tc := cc_approx hM (v := 2 * x2) (u := 2 * x4) (x := 2 * d2) (z := 2 * d4) (abs_two_mul h2) (abs_two_mul h4)
  have td := cc_approx hM (v := 2 * x3) (u := 2 * (x4 + x5)) (x := 2 * d3) (z := 2 * (d4 + d5))
    (abs_two_mul h3) (abs_two_mul hy)
  have ez : 2 * (x4 + x5 + x6) + 2 * (d4 + d5 + d6) = 2 * ((x4 + d4) + (x5 + d5) + (x6 + d6)) := by ring
  have ey : 2 * (x4 + x5) + 2 * (d4 + d5) = 2 * ((x4 + d4) + (x5 + d5)) := by ring
  rw [ez] at ta tb; rw [ey] at td
  rw [show 2 * x1 + 2 * d1 = 2 * (x1 + d1) by ring] at tb
  rw [show 2 * x2 + 2 * d2 = 2 * (x2 + d2) by ring, show 2 * x4 + 2 * d4 = 2 * (x4 + d4) by ring] at tc
  rw [show 2 * x3 + 2 * d3 = 2 * (x3 + d3) by ring] at td
  have q1 : cos (x1 + d1) ^ 2 = (1 + cos (2 * (x1 + d1))) / 2 := by rw [cos_sq (x1 + d1)]; ring
  have q2 : cos x1 ^ 2 = (1 + cos (2 * x1)) / 2 := by rw [cos_sq x1]; ring
  rw [q1, q2]
  rw [abs_le] at t0 ta tb tc td ⊢
  constructor <;> linarith [t0.1, t0.2, ta.1, ta.2, tb.1, tb.2, tc.1, tc.2, td.1, td.2]

lemma C_lin :
    |(cos (x1 + d1) ^ 2 * sin (2 * ((x4 + d4) + (x5 + d5) + (x6 + d6))) +
        cos (2 * (x2 + d2)) * sin (2 * (x4 + d4)) + cos (2 * (x3 + d3)) * sin (2 * ((x4 + d4) + (x5 + d5)))) -
      ((cos x1 ^ 2 * sin (2 * (x4 + x5 + x6)) + cos (2 * x2) * sin (2 * x4) +
          cos (2 * x3) * sin (2 * (x4 + x5))) +
        (-(sin (2 * x1) * sin (2 * (x4 + x5 + x6)))) * d1 +
        (-(2 * (sin (2 * x2) * sin (2 * x4)))) * d2 + (-(2 * (sin (2 * x3) * sin (2 * (x4 + x5))))) * d3 +
        (2 * (cos x1 ^ 2 * cos (2 * (x4 + x5 + x6)) + cos (2 * x2) * cos (2 * x4) +
          cos (2 * x3) * cos (2 * (x4 + x5)))) * d4 +
        (2 * (cos x1 ^ 2 * cos (2 * (x4 + x5 + x6)) + cos (2 * x3) * cos (2 * (x4 + x5)))) * d5 +
        (2 * (cos x1 ^ 2 * cos (2 * (x4 + x5 + x6)))) * d6)| ≤
      (r4 + r5 + r6) ^ 2 + (r1 + (r4 + r5 + r6)) ^ 2 + 2 * (r2 + r4) ^ 2 + 2 * (r3 + (r4 + r5)) ^ 2 := by
  have hz := abs_add3 h4 h5 h6
  have hy := abs_add2 h4 h5
  have ta := sin1_approx (2 * (x4 + x5 + x6)) (2 * (d4 + d5 + d6)) (2 * (r4 + r5 + r6)) (abs_two_mul hz)
  have tb := cs_approx hM (v := 2 * x1) (u := 2 * (x4 + x5 + x6)) (x := 2 * d1) (z := 2 * (d4 + d5 + d6))
    (abs_two_mul h1) (abs_two_mul hz)
  have tc := cs_approx hM (v := 2 * x2) (u := 2 * x4) (x := 2 * d2) (z := 2 * d4) (abs_two_mul h2) (abs_two_mul h4)
  have td := cs_approx hM (v := 2 * x3) (u := 2 * (x4 + x5)) (x := 2 * d3) (z := 2 * (d4 + d5))
    (abs_two_mul h3) (abs_two_mul hy)
  have ez : 2 * (x4 + x5 + x6) + 2 * (d4 + d5 + d6) = 2 * ((x4 + d4) + (x5 + d5) + (x6 + d6)) := by ring
  have ey : 2 * (x4 + x5) + 2 * (d4 + d5) = 2 * ((x4 + d4) + (x5 + d5)) := by ring
  rw [ez] at ta tb; rw [ey] at td
  rw [show 2 * x1 + 2 * d1 = 2 * (x1 + d1) by ring] at tb
  rw [show 2 * x2 + 2 * d2 = 2 * (x2 + d2) by ring, show 2 * x4 + 2 * d4 = 2 * (x4 + d4) by ring] at tc
  rw [show 2 * x3 + 2 * d3 = 2 * (x3 + d3) by ring] at td
  have q1 : cos (x1 + d1) ^ 2 = (1 + cos (2 * (x1 + d1))) / 2 := by rw [cos_sq (x1 + d1)]; ring
  have q2 : cos x1 ^ 2 = (1 + cos (2 * x1)) / 2 := by rw [cos_sq x1]; ring
  rw [q1, q2]
  rw [abs_le] at ta tb tc td ⊢
  constructor <;> linarith [ta.1, ta.2, tb.1, tb.2, tc.1, tc.2, td.1, td.2]

end Sphere.Work.M723
