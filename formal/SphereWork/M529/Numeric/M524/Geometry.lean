import SphereWork.M529.Numeric.M524.SeriesBase

namespace Sphere.Work.M524

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks Sphere.Work.M524.Reused Filter

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The generic cap denominator and lower-ring coordinates. The cubic equation
for codeM is deliberately not used: the comparison needs a derivative in m. -/
def capD (m : ℝ) : ℝ := (1 + 3 * m^2) / 4
def b0 (m : ℝ) : ℝ := (1 - 5*m^2) / (1 + 3*m^2)
def r0 (m : ℝ) : ℝ := Real.sqrt (1 - m^2)
def R0 (m : ℝ) : ℝ := Real.sqrt (1 - b0 m ^ 2)
def t1 (m : ℝ) : ℝ := -(1-m^2) * Real.sqrt 3 / 4
def t2 (m : ℝ) : ℝ := (1-m^2) / 4
def b1 (m : ℝ) : ℝ := 2*m^2*t1 m / capD m ^ 2
def b2 (m : ℝ) : ℝ := 2*m^2*t2 m / capD m ^ 2 - 4*m^2*t1 m^2 / capD m ^ 3
def R1 (m : ℝ) : ℝ := -(b0 m * b1 m) / R0 m
def R2 (m : ℝ) : ℝ :=
  -(b1 m ^ 2 + b0 m * b2 m) / R0 m - b0 m ^ 2 * b1 m ^ 2 / R0 m ^ 3

private lemma dmul (m : ℝ) : 0 < 1 + 3*m^2 := by positivity

lemma b_complement (m : ℝ) :
    1 - b0 m ^ 2 = 16*m^2*(1-m^2) / (1+3*m^2)^2 := by
  unfold b0
  field_simp [(dmul m).ne']
  <;> ring

lemma b_inside {m : ℝ} (hm : 0 < m) (hm' : m < 1) : 0 < 1 - b0 m ^ 2 := by
  rw [b_complement]
  have hsq : m^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hm') (show 0 < 1 + m by linarith)]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hsq)) (by positivity)

private lemma bJet_coeff (m : ℝ) (hm : 0 < m) (q : ℝ) :
    (bJet m hm q).c0 = b0 m ∧
    (bJet m hm q).c1 = q * b1 m ∧
    (bJet m hm q).c2 = q^2 * b2 m := by
  dsimp only [bJet, bJetRaw, Jet3.congr, Jet3.smul, Jet3.cosLin, Jet3.mul,
    Jet3.sub, Jet3.add, Jet3.const, Jet3.inv]
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hD : (1-m^2) * ((1/2:ℝ)*(1/2)) + m^2 = capD m := by unfold capD; ring
  rw [hD]
  have hh := (dmul m).ne'
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [b0, b1, b2, t1, t2, capD] <;> field_simp [hh] <;>
    ring_nf <;> simp only [hs] <;> ring

private def jRadius (m : ℝ) (hm : 0 < m) (hm' : m < 1) (q : ℝ) :
    Jet3 (fun v => Real.sqrt (1 - (-gapDepthLinFn m q v)^2)) :=
  let z := negbJet m hm q
  let u := (Jet3.const 1).sub (z.mul z)
  Jet3.congr (fun _ => by simp only [sq]) <| u.sqrt (by
    change 0 < 1 - (-(bJet m hm q).c0 * -(bJet m hm q).c0)
    rw [(bJet_coeff m hm q).1]
    simpa only [neg_mul_neg, sq] using b_inside hm hm')

private lemma rad_coeff (m : ℝ) (hm : 0 < m) (hm' : m < 1) (q : ℝ) :
    (jRadius m hm hm' q).c0 = R0 m ∧
    (jRadius m hm hm' q).c1 = q * R1 m ∧
    (jRadius m hm hm' q).c2 = q^2 * R2 m := by
  dsimp only [jRadius, Jet3.congr, Jet3.sqrt, Jet3.sub, Jet3.mul, Jet3.const, negbJet, Jet3.neg]
  rcases bJet_coeff m hm q with ⟨h0,h1,h2⟩
  simp only [h0, h1, h2, neg_mul_neg, ← sq, neg_sq]
  have hR : 0 < R0 m := Real.sqrt_pos.2 (b_inside hm hm')
  have hRs : R0 m ^ 2 = 1 - b0 m ^ 2 := Real.sq_sqrt (b_inside hm hm').le
  have hsqrt : Real.sqrt (1 - b0 m ^ 2) = R0 m := rfl
  rw [hsqrt, ← hRs]
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp only [R1, R2] <;> field_simp [hR.ne'] <;> ring

private lemma inner_polar_x (z w a b : ℝ) :
    ⟪polar z a, polar w b⟫ =
      z*w + Real.sqrt (1-z^2) * Real.sqrt (1-w^2) * Real.cos (a-b) := by
  simp only [polar, inner_xyz, Real.cos_sub]
  ring

private structure Cyl where
  h : ℝ → ℝ
  a : ℝ
  w : ℝ
  hj : Jet3 h
  rj : Jet3 (fun x => Real.sqrt (1 - h x ^ 2))

private def Cyl.pt (P : Cyl) (v : ℝ) : E := polar (P.h v) (P.a + P.w*v)

private def north : Cyl :=
  ⟨fun _ => 1, 0, 0, Jet3.const 1,
    Jet3.congr (fun _ => by norm_num) (Jet3.const 0)⟩

private def upper (m a w : ℝ) : Cyl :=
  ⟨fun _ => m, a, w, Jet3.const m, Jet3.const (Real.sqrt (1-m^2))⟩

private def lower (m : ℝ) (hm : 0 < m) (hm' : m < 1) (q a w : ℝ) : Cyl :=
  ⟨fun v => -gapDepthLinFn m q v, a, w, negbJet m hm q, jRadius m hm hm' q⟩

private def cylinders (m : ℝ) (hm : 0 < m) (hm' : m < 1) : Fin 7 → Cyl :=
  ![north, upper m 0 0, lower m hm hm' 2 (Real.pi/3) 1,
    upper m (2*Real.pi/3) 2, lower m hm hm' (-1) Real.pi (3/2),
    upper m (4*Real.pi/3) 1, lower m hm hm' (-1) (5*Real.pi/3) (1/2)]

private lemma cyl0 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 0 = north := rfl
private lemma cyl1 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 1 = upper m 0 0 := rfl
private lemma cyl2 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 2 = lower m hm hm' 2 (Real.pi/3) 1 := rfl
private lemma cyl3 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 3 = upper m (2*Real.pi/3) 2 := rfl
private lemma cyl4 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 4 = lower m hm hm' (-1) Real.pi (3/2) := rfl
private lemma cyl5 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 5 = upper m (4*Real.pi/3) 1 := rfl
private lemma cyl6 (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    cylinders m hm hm' 6 = lower m hm hm' (-1) (5*Real.pi/3) (1/2) := rfl

private lemma cyl_matches (m v : ℝ) (hm : 0 < m) (hm' : m < 1) (i : Fin 7) :
    gapLine m v i = (cylinders m hm hm' i).pt v := by
  have h := gapLine_pts_eq m v
  fin_cases i
  · refine h.1.trans ?_
    simp [p0Fn, cyl0, Cyl.pt, north, polar]
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2

private def chordJet (P Q : Cyl) : Jet3 (fun v => ⟪P.pt v,Q.pt v⟫) :=
  Jet3.congr (fun v => by
    simp only [Cyl.pt, inner_polar_x]
    rw [show P.a + P.w*v - (Q.a + Q.w*v) = P.a-Q.a+(P.w-Q.w)*v by ring])
    ((P.hj.mul Q.hj).add ((P.rj.mul Q.rj).mul (Jet3.cosLin (P.a-Q.a) (P.w-Q.w))))

private lemma cc2_div (s : ℝ) (hs : s ≠ 0) {f : ℝ → ℝ} (J : Jet3 f) :
    (Jet3.expScaled s hs J).c2 / 2 =
      ((J.c2+s*J.c1^2)/2) * Real.exp (s*J.c0) := by
  dsimp only [Jet3.expScaled]
  ring

/-- The five nonzero groups of the second coefficient: pole–lower (3),
upper–upper (3), adjacent upper–lower (6), opposite upper–lower (3),
and lower–lower (3). The three pole–upper products are constant in the gap variable. -/
def bulkC2 (m s : ℝ) : ℝ :=
  let b := b0 m
  let r := r0 m
  let R := R0 m
  let d := b1 m
  let e := b2 m
  let p := R1 m
  let q := R2 m
  let u := Real.sqrt 3
  (3*s*d^2 - 3*e)*Real.exp (s*(-b)) +
  ((9/4*r^4)*s + 3/2*r^2)*Real.exp (s*(m^2-r^2/2)) +
  ((3/2*r^2*p^2-3/2*r^2*R*p*u+9/8*r^2*R^2-6*m*r*d*p+3*m*r*R*d*u+6*m^2*d^2)*s+
    (3*r*q-3*r*p*u-3/4*r*R-6*m*e))*Real.exp (s*(r*R/2-m*b)) +
  ((3*r^2*p^2+6*m*r*d*p+3*m^2*d^2)*s+(-3*r*q+9/4*r*R-3*m*e)) *
    Real.exp (s*(-r*R-m*b)) +
  ((3/4*R^2*p^2+3/4*R^3*p*u+9/16*R^4-3*b*R*d*p-3/2*b*R^2*d*u+3*b^2*d^2)*s+
    (3/2*p^2-3*d^2-3*R*q-3/2*R*p*u+3/8*R^2+6*b*e))*Real.exp (s*(b^2-R^2/2))

private lemma c0_pos : Real.cos (0*Real.pi/3) = 1 := by simp
private lemma s0_pos : Real.sin (0*Real.pi/3) = 0 := by simp
private lemma c1_pos : Real.cos (1*Real.pi/3) = 1/2 := by simpa using Real.cos_pi_div_three
private lemma s1_pos : Real.sin (1*Real.pi/3) = Real.sqrt 3/2 := by simpa using Real.sin_pi_div_three
private lemma c2_pos : Real.cos (2*Real.pi/3) = -1/2 := by
  rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] <;> ring
private lemma s2_pos : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
  rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
private lemma c3_pos : Real.cos (3*Real.pi/3) = -1 := by
  rw [show 3*Real.pi/3 = Real.pi by ring, Real.cos_pi]
private lemma s3_pos : Real.sin (3*Real.pi/3) = 0 := by
  rw [show 3*Real.pi/3 = Real.pi by ring, Real.sin_pi]
private lemma c4_pos : Real.cos (4*Real.pi/3) = -1/2 := by
  rw [show 4*Real.pi/3 = Real.pi+Real.pi/3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_three]
  ring
private lemma s4_pos : Real.sin (4*Real.pi/3) = -(Real.sqrt 3/2) := by
  rw [show 4*Real.pi/3 = Real.pi+Real.pi/3 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi,
    Real.sin_pi_div_three]
  ring
private lemma c5_pos : Real.cos (5*Real.pi/3) = 1/2 := by
  rw [show 5*Real.pi/3 = Real.pi+2*Real.pi/3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, c2_pos]
  ring
private lemma s5_pos : Real.sin (5*Real.pi/3) = -(Real.sqrt 3/2) := by
  rw [show 5*Real.pi/3 = Real.pi+2*Real.pi/3 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi, s2_pos]
  ring

private lemma pcos01 : Real.cos ((0)-(0)) = 1 := by
  rw [show (0)-(0) = -(0*Real.pi/3) by ring, Real.cos_neg, c0_pos]
private lemma psin01 : Real.sin ((0)-(0)) = -(0) := by
  rw [show (0)-(0) = -(0*Real.pi/3) by ring, Real.sin_neg, s0_pos]
private lemma pcos02 : Real.cos ((0)-(Real.pi/3)) = 1/2 := by
  rw [show (0)-(Real.pi/3) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin02 : Real.sin ((0)-(Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (0)-(Real.pi/3) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]
private lemma pcos03 : Real.cos ((0)-(2*Real.pi/3)) = -1/2 := by
  rw [show (0)-(2*Real.pi/3) = -(2*Real.pi/3) by ring, Real.cos_neg, c2_pos]
private lemma psin03 : Real.sin ((0)-(2*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (0)-(2*Real.pi/3) = -(2*Real.pi/3) by ring, Real.sin_neg, s2_pos]
private lemma pcos04 : Real.cos ((0)-(Real.pi)) = -1 := by
  rw [show (0)-(Real.pi) = -(3*Real.pi/3) by ring, Real.cos_neg, c3_pos]
private lemma psin04 : Real.sin ((0)-(Real.pi)) = -(0) := by
  rw [show (0)-(Real.pi) = -(3*Real.pi/3) by ring, Real.sin_neg, s3_pos]
private lemma pcos05 : Real.cos ((0)-(4*Real.pi/3)) = -1/2 := by
  rw [show (0)-(4*Real.pi/3) = -(4*Real.pi/3) by ring, Real.cos_neg, c4_pos]
private lemma psin05 : Real.sin ((0)-(4*Real.pi/3)) = -(-(Real.sqrt 3/2)) := by
  rw [show (0)-(4*Real.pi/3) = -(4*Real.pi/3) by ring, Real.sin_neg, s4_pos]
private lemma pcos06 : Real.cos ((0)-(5*Real.pi/3)) = 1/2 := by
  rw [show (0)-(5*Real.pi/3) = -(5*Real.pi/3) by ring, Real.cos_neg, c5_pos]
private lemma psin06 : Real.sin ((0)-(5*Real.pi/3)) = -(-(Real.sqrt 3/2)) := by
  rw [show (0)-(5*Real.pi/3) = -(5*Real.pi/3) by ring, Real.sin_neg, s5_pos]
private lemma pcos12 : Real.cos ((0)-(Real.pi/3)) = 1/2 := by
  rw [show (0)-(Real.pi/3) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin12 : Real.sin ((0)-(Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (0)-(Real.pi/3) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]
private lemma pcos13 : Real.cos ((0)-(2*Real.pi/3)) = -1/2 := by
  rw [show (0)-(2*Real.pi/3) = -(2*Real.pi/3) by ring, Real.cos_neg, c2_pos]
private lemma psin13 : Real.sin ((0)-(2*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (0)-(2*Real.pi/3) = -(2*Real.pi/3) by ring, Real.sin_neg, s2_pos]
private lemma pcos14 : Real.cos ((0)-(Real.pi)) = -1 := by
  rw [show (0)-(Real.pi) = -(3*Real.pi/3) by ring, Real.cos_neg, c3_pos]
private lemma psin14 : Real.sin ((0)-(Real.pi)) = -(0) := by
  rw [show (0)-(Real.pi) = -(3*Real.pi/3) by ring, Real.sin_neg, s3_pos]
private lemma pcos15 : Real.cos ((0)-(4*Real.pi/3)) = -1/2 := by
  rw [show (0)-(4*Real.pi/3) = -(4*Real.pi/3) by ring, Real.cos_neg, c4_pos]
private lemma psin15 : Real.sin ((0)-(4*Real.pi/3)) = -(-(Real.sqrt 3/2)) := by
  rw [show (0)-(4*Real.pi/3) = -(4*Real.pi/3) by ring, Real.sin_neg, s4_pos]
private lemma pcos16 : Real.cos ((0)-(5*Real.pi/3)) = 1/2 := by
  rw [show (0)-(5*Real.pi/3) = -(5*Real.pi/3) by ring, Real.cos_neg, c5_pos]
private lemma psin16 : Real.sin ((0)-(5*Real.pi/3)) = -(-(Real.sqrt 3/2)) := by
  rw [show (0)-(5*Real.pi/3) = -(5*Real.pi/3) by ring, Real.sin_neg, s5_pos]
private lemma pcos23 : Real.cos ((Real.pi/3)-(2*Real.pi/3)) = 1/2 := by
  rw [show (Real.pi/3)-(2*Real.pi/3) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin23 : Real.sin ((Real.pi/3)-(2*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (Real.pi/3)-(2*Real.pi/3) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]
private lemma pcos24 : Real.cos ((Real.pi/3)-(Real.pi)) = -1/2 := by
  rw [show (Real.pi/3)-(Real.pi) = -(2*Real.pi/3) by ring, Real.cos_neg, c2_pos]
private lemma psin24 : Real.sin ((Real.pi/3)-(Real.pi)) = -(Real.sqrt 3/2) := by
  rw [show (Real.pi/3)-(Real.pi) = -(2*Real.pi/3) by ring, Real.sin_neg, s2_pos]
private lemma pcos25 : Real.cos ((Real.pi/3)-(4*Real.pi/3)) = -1 := by
  rw [show (Real.pi/3)-(4*Real.pi/3) = -(3*Real.pi/3) by ring, Real.cos_neg, c3_pos]
private lemma psin25 : Real.sin ((Real.pi/3)-(4*Real.pi/3)) = -(0) := by
  rw [show (Real.pi/3)-(4*Real.pi/3) = -(3*Real.pi/3) by ring, Real.sin_neg, s3_pos]
private lemma pcos26 : Real.cos ((Real.pi/3)-(5*Real.pi/3)) = -1/2 := by
  rw [show (Real.pi/3)-(5*Real.pi/3) = -(4*Real.pi/3) by ring, Real.cos_neg, c4_pos]
private lemma psin26 : Real.sin ((Real.pi/3)-(5*Real.pi/3)) = -(-(Real.sqrt 3/2)) := by
  rw [show (Real.pi/3)-(5*Real.pi/3) = -(4*Real.pi/3) by ring, Real.sin_neg, s4_pos]
private lemma pcos34 : Real.cos ((2*Real.pi/3)-(Real.pi)) = 1/2 := by
  rw [show (2*Real.pi/3)-(Real.pi) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin34 : Real.sin ((2*Real.pi/3)-(Real.pi)) = -(Real.sqrt 3/2) := by
  rw [show (2*Real.pi/3)-(Real.pi) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]
private lemma pcos35 : Real.cos ((2*Real.pi/3)-(4*Real.pi/3)) = -1/2 := by
  rw [show (2*Real.pi/3)-(4*Real.pi/3) = -(2*Real.pi/3) by ring, Real.cos_neg, c2_pos]
private lemma psin35 : Real.sin ((2*Real.pi/3)-(4*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (2*Real.pi/3)-(4*Real.pi/3) = -(2*Real.pi/3) by ring, Real.sin_neg, s2_pos]
private lemma pcos36 : Real.cos ((2*Real.pi/3)-(5*Real.pi/3)) = -1 := by
  rw [show (2*Real.pi/3)-(5*Real.pi/3) = -(3*Real.pi/3) by ring, Real.cos_neg, c3_pos]
private lemma psin36 : Real.sin ((2*Real.pi/3)-(5*Real.pi/3)) = -(0) := by
  rw [show (2*Real.pi/3)-(5*Real.pi/3) = -(3*Real.pi/3) by ring, Real.sin_neg, s3_pos]
private lemma pcos45 : Real.cos ((Real.pi)-(4*Real.pi/3)) = 1/2 := by
  rw [show (Real.pi)-(4*Real.pi/3) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin45 : Real.sin ((Real.pi)-(4*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (Real.pi)-(4*Real.pi/3) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]
private lemma pcos46 : Real.cos ((Real.pi)-(5*Real.pi/3)) = -1/2 := by
  rw [show (Real.pi)-(5*Real.pi/3) = -(2*Real.pi/3) by ring, Real.cos_neg, c2_pos]
private lemma psin46 : Real.sin ((Real.pi)-(5*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (Real.pi)-(5*Real.pi/3) = -(2*Real.pi/3) by ring, Real.sin_neg, s2_pos]
private lemma pcos56 : Real.cos ((4*Real.pi/3)-(5*Real.pi/3)) = 1/2 := by
  rw [show (4*Real.pi/3)-(5*Real.pi/3) = -(1*Real.pi/3) by ring, Real.cos_neg, c1_pos]
private lemma psin56 : Real.sin ((4*Real.pi/3)-(5*Real.pi/3)) = -(Real.sqrt 3/2) := by
  rw [show (4*Real.pi/3)-(5*Real.pi/3) = -(1*Real.pi/3) by ring, Real.sin_neg, s1_pos]

private lemma sum_pairs_seven (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 3 4 + F 3 5 + F 3 6 + F 4 5 + F 4 6 + F 5 6 := by
  simp only [Fin.sum_univ_seven, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]
  norm_num; ring

lemma second_coeff_generic (m s : ℝ) (hm : 0 < m) (hm' : m < 1) (hs : s ≠ 0) :
    sevenCoef 2 s m = bulkC2 m s := by
  let P := cylinders m hm hm'
  let F := fun i j : Fin 7 => Jet3.expScaled s hs (chordJet (P i) (P j))
  let J : Jet3 (fun v => Energy (dot (softExp s)) (gapLine m v)) :=
    Jet3.congr (fun v => by
      unfold Energy dot softExp
      simp only [sum_pairs_seven, cyl_matches m v hm hm'] <;> rfl)
        (((((((((((((((((((((F 0 1).add (F 0 2)).add (F 0 3)).add (F 0 4)).add (F 0 5)).add (F 0 6)).add (F 1 2)).add (F 1 3)).add (F 1 4)).add (F 1 5)).add (F 1 6)).add (F 2 3)).add (F 2 4)).add (F 2 5)).add (F 2 6)).add (F 3 4)).add (F 3 5)).add (F 3 6)).add (F 4 5)).add (F 4 6)).add (F 5 6))
  have hb2 := bJet_coeff m hm 2
  have hbn := bJet_coeff m hm (-1)
  have hr2 := rad_coeff m hm hm' 2
  have hrn := rad_coeff m hm hm' (-1)
  have hs3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have at01 : (chordJet (P 0) (P 1)).c0 = m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos01, r0]
    ring
  have at02 : (chordJet (P 0) (P 2)).c0 = -b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos02, r0]
    ring
  have at03 : (chordJet (P 0) (P 3)).c0 = m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos03, r0]
    ring
  have at04 : (chordJet (P 0) (P 4)).c0 = -b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos04, r0]
    ring
  have at05 : (chordJet (P 0) (P 5)).c0 = m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos05, r0]
    ring
  have at06 : (chordJet (P 0) (P 6)).c0 = -b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos06, r0]
    ring
  have at12 : (chordJet (P 1) (P 2)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos12, r0]
    ring
  have at13 : (chordJet (P 1) (P 3)).c0 = m^2-r0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos13, r0]
    ring
  have at14 : (chordJet (P 1) (P 4)).c0 = -r0 m*R0 m-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos14, r0]
    ring
  have at15 : (chordJet (P 1) (P 5)).c0 = m^2-r0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos15, r0]
    ring
  have at16 : (chordJet (P 1) (P 6)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos16, r0]
    ring
  have at23 : (chordJet (P 2) (P 3)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos23, r0]
    ring
  have at24 : (chordJet (P 2) (P 4)).c0 = b0 m^2-R0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos24, r0]
    ring
  have at25 : (chordJet (P 2) (P 5)).c0 = -r0 m*R0 m-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos25, r0]
    ring
  have at26 : (chordJet (P 2) (P 6)).c0 = b0 m^2-R0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos26, r0]
    ring
  have at34 : (chordJet (P 3) (P 4)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos34, r0]
    ring
  have at35 : (chordJet (P 3) (P 5)).c0 = m^2-r0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos35, r0]
    ring
  have at36 : (chordJet (P 3) (P 6)).c0 = -r0 m*R0 m-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos36, r0]
    ring
  have at45 : (chordJet (P 4) (P 5)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos45, r0]
    ring
  have at46 : (chordJet (P 4) (P 6)).c0 = b0 m^2-R0 m^2/2 := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos46, r0]
    ring
  have at56 : (chordJet (P 5) (P 6)).c0 = r0 m*R0 m/2-m*b0 m := by
    simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, pcos56, r0]
    ring
  unfold sevenCoef
  rw [J.eq_iteratedDeriv_two]
  norm_num [Nat.factorial]
  dsimp only [J, Jet3.congr, Jet3.add]
  simp only [F, add_div, cc2_div, at01, at02, at03, at04, at05, at06, at12, at13, at14, at15, at16, at23, at24, at25, at26, at34, at35, at36, at45, at46, at56]
  simp only [P, cyl0, cyl1, cyl2, cyl3, cyl4, cyl5, cyl6, north, upper, lower, chordJet, Jet3.congr, Jet3.add, Jet3.mul,
       Jet3.cosLin, Jet3.const, Jet3.neg, negbJet, hb2.1, hbn.1, hr2.1, hrn.1, hb2.2.1, hb2.2.2, hbn.2.1, hbn.2.2,
    hr2.2.1, hr2.2.2, hrn.2.1, hrn.2.2,
    pcos01, psin01, pcos02, psin02, pcos03, psin03, pcos04, psin04, pcos05, psin05, pcos06, psin06, pcos12, psin12, pcos13, psin13, pcos14, psin14, pcos15, psin15, pcos16, psin16, pcos23, psin23, pcos24, psin24, pcos25, psin25, pcos26, psin26, pcos34, psin34, pcos35, psin35, pcos36, psin36, pcos45, psin45, pcos46, psin46, pcos56, psin56]
  unfold bulkC2 r0
  ring_nf <;> simp only [hs3] <;> ring

end
end Sphere.Work.M524
