import SphereWork.M529.Numeric.M524.Geometry
import SphereWork.M529.Numeric.M524.Expr
import SphereWork.M529.Numeric.M524.Root

namespace Sphere.Work.M524

noncomputable section
open Sphere.Tasks Sphere.Work.M524.Reused Filter Set Topology
open Expr

def md : Expr := (1+3*Expr.m^2)/4
def mb : Expr := (1-5*Expr.m^2)/(1+3*Expr.m^2)
def mr : Expr := .root (1-Expr.m^2)
def mR : Expr := .root (1-mb^2)
def sq3 : Expr := .root 3
def mt1 : Expr := -(1-Expr.m^2)*sq3/4
def mt2 : Expr := (1-Expr.m^2)/4
def md1 : Expr := 2*Expr.m^2*mt1/md^2
def md2 : Expr := 2*Expr.m^2*mt2/md^2-4*Expr.m^2*mt1^2/md^3
def mr1 : Expr := -(mb*md1)/mR
def mr2 : Expr := -(md1^2+mb*md2)/mR-mb^2*md1^2/mR^3

def c2E : Expr :=
  let m := Expr.m
  let s := Expr.s
  let b := mb
  let r := mr
  let R := mR
  let d := md1
  let e := md2
  let p := mr1
  let q := mr2
  let u := sq3
  (3*s*d^2-3*e)*Expr.exp (s*(-b)) +
  ((9/4*r^4)*s+3/2*r^2)*Expr.exp (s*(m^2-r^2/2)) +
  ((3/2*r^2*p^2-3/2*r^2*R*p*u+9/8*r^2*R^2-6*m*r*d*p+3*m*r*R*d*u+6*m^2*d^2)*s+
    (3*r*q-3*r*p*u-3/4*r*R-6*m*e))*Expr.exp (s*(r*R/2-m*b)) +
  ((3*r^2*p^2+6*m*r*d*p+3*m^2*d^2)*s+(-3*r*q+9/4*r*R-3*m*e)) *
    Expr.exp (s*(-r*R-m*b)) +
  ((3/4*R^2*p^2+3/4*R^3*p*u+9/16*R^4-3*b*R*d*p-3/2*b*R^2*d*u+3*b^2*d^2)*s+
    (3/2*p^2-3*d^2-3*R*q-3/2*R*p*u+3/8*R^2+6*b*e))*Expr.exp (s*(b^2-R^2/2))

def pE (a b c : Expr) : Expr := sq3*a + sq3*b*Expr.m + sq3*c*Expr.m^2
def c3E : Expr :=
  let m := Expr.m
  let s := Expr.s
  (pE (2/27) (4/9) (2/3) * s^2 + pE 1 (2/3) (-1/3) * s + pE (-13/6) (-16/3) (3/2)) *
    Expr.exp (m*s) +
  (pE (-10/3) 8 30 * s^2 + pE 0 (-2) (-6) * s + pE (1/2) 0 (-1/2)) *
    Expr.exp ((-1/2+3/2*m^2)*s) +
  (pE (4/27) (-4/9) 0 * s^2 + pE 1 (-2/3) (-1/3) * s + pE (4/3) (7/3) (-1)) *
    Expr.exp ((-1/2-m+1/2*m^2)*s) +
  (pE (40/9) (-12) (-44) * s^2 + pE (8/3) (-6) (-22) * s + pE (-1/3) 1 (-2)) *
    Expr.exp ((-1/2-2*m+3/2*m^2)*s)

def kE : Expr := sq3*mr*mR/2
def lE : Expr :=
  (1+48*mb*Expr.m/(1+3*Expr.m^2)^2) /
    (3*mb*kE/(4*(Expr.m+mb*mr/(2*mR)))+sq3*mR^2/4)
def normE : Expr := .exp (-(Expr.m*Expr.s))

lemma c2E_eq (m s : ℝ) : Expr.eval c2E m s = bulkC2 m s := by
  simp [c2E, bulkC2, md, mb, mr, mR, sq3, mt1, mt2, md1, md2, mr1, mr2,
    b0, r0, R0, capD, t1, t2, b1, b2, R1, R2, Expr.eval]

lemma c3E_eq (m s : ℝ) : Expr.eval c3E m s = C3formula m s := by
  simp only [c3E, C3formula, pE, sq3, g0_0, g0_1, g0_2, g0_3,
    B2_0, B1_0, B0_0, B2_1, B1_1, B0_1, B2_2, B1_2, B0_2, B2_3, B1_3, B0_3,
    Expr.eval_plus, Expr.eval_times, Expr.eval_sub, Expr.eval_neg, Expr.eval_nat,
    Expr.eval_div, Expr.eval_pow, Expr.eval]
  ring_nf

lemma lE_eq (s : ℝ) : Expr.eval lE codeM s = sevenL := by
  simp [lE, kE, mb, mr, mR, sq3, sevenL, Expr.eval]

lemma normE_eq (m s : ℝ) : Expr.eval normE m s = Real.exp (-m*s) := by
  simp only [normE, Expr.eval]
  congr 1 <;> ring

def xiIV (M S : IV) : IV :=
  ivMul (Expr.value normE M S) (ivSub (Expr.diff c2E M S)
    (ivMul (Expr.value lE M S) (Expr.value c3E M S)))

def c2NormIV (M S : IV) : IV := ivMul (Expr.value normE M S) (Expr.value c2E M S)

lemma sound_xi {M S : IV} {s : ℝ}
    (hM : InIV M codeM) (hS : InIV S s) (hs : s ≠ 0)
    (h₂ : Expr.good c2E M S = true) (h₃ : Expr.good c3E M S = true)
    (hₗ : Expr.good lE M S = true) (hₙ : Expr.good normE M S = true) :
    InIV (xiIV M S) (Real.exp (-codeM*s)*sevenXi s) := by
  have hf := codeM_isRoot
  have hm0 : 0 < codeM := by linarith only [hf.1]
  have hm1 : codeM < 1/2 := by linarith only [hf.2.1]
  obtain ⟨d,hd,_,hD⟩ := Expr.sound c2E hM hS h₂
  obtain ⟨_,_,h3v,_⟩ := Expr.sound c3E hM hS h₃
  obtain ⟨_,_,hLv,_⟩ := Expr.sound lE hM hS hₗ
  obtain ⟨_,_,hNv,_⟩ := Expr.sound normE hM hS hₙ
  -- The identity is generic on an open interval in the cap parameter;
  -- the cubic root identity is used only for the undifferentiated third coefficient.
  have heq : (sevenCoef 2 s) =ᶠ[𝓝 codeM] (fun m => Expr.eval c2E m s) := by
    filter_upwards [Ioo_mem_nhds hm0 (by linarith only [hm1] : codeM < 1)] with x hx
    rw [c2E_eq, second_coeff_generic x s hx.1 hx.2 hs]
  have hd' := (hd.congr_of_eventuallyEq heq).deriv
  rw [c3E_eq, ← (sevenCoef_eq codeM hm0 hm1 hf.2.2 s hs).2] at h3v
  rw [lE_eq] at hLv
  rw [normE_eq] at hNv
  unfold xiIV sevenXi
  rw [hd']
  exact inIV_ivMul hNv (inIV_ivSub hD (inIV_ivMul hLv h3v))

lemma sound_c2norm {M S : IV} {s : ℝ}
    (hM : InIV M codeM) (hS : InIV S s) (hs : s ≠ 0)
    (h₂ : Expr.good c2E M S = true) (hₙ : Expr.good normE M S = true) :
    InIV (c2NormIV M S) (Real.exp (-codeM*s)*sevenCoef 2 s codeM) := by
  have hf := codeM_isRoot
  have hm0 : 0 < codeM := by linarith only [hf.1]
  have hm1 : codeM < 1 := by linarith only [hf.2.1]
  obtain ⟨_,_,h2v,_⟩ := Expr.sound c2E hM hS h₂
  obtain ⟨_,_,hNv,_⟩ := Expr.sound normE hM hS hₙ
  rw [c2E_eq, ← second_coeff_generic codeM s hm0 hm1 hs] at h2v
  rw [normE_eq] at hNv
  exact inIV_ivMul hNv h2v

end
end Sphere.Work.M524
