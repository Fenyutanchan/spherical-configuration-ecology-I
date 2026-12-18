import SphereWork.M612.Expand

/-!
# M610：三个多项式恒等式

在局部坐标下：任意势的一次变分为零；沿临界方向平移时二次变分按 `5 D(f) |z|²` 分离，
交叉项是临界约束的倍数；基础核的二次变分等于九个 Fourier 坐标的分块正定二次型加上两个
旋转约束的倍数。系数中的 `r5² = 5`、`s1² = (5 + r5)/8` 由 `linear_combination` 处理，
其余系数由计算机代数求出后在此逐项核验。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M612
open Sphere Sphere.Tasks

theorem fv_loc (f : ℝ → ℝ) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) :
    firstVar f B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) = 0 := by
  simp only [firstVar, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4,
        ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5,
        ipB_4_6, ipB_5_6]
  generalize deriv f (-1) = dA
  generalize deriv f 0 = dB
  generalize deriv f c1 = dC
  generalize deriv f c2 = dD
  simp only [edgeD, Wloc, B, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_xyz]
  simp only [c1, c2, s2]
  linear_combination (a1*dC*s1/8 - a1*dD*s1/8 + a2*dC*s1/8 - a2*dD*s1/8 - a3*dC*s1/8 + a3*dD*s1/8 -
      a4*dC*s1/8 + a4*dD*s1/8) * r5_sq + (0) * s1_sq

theorem sv_split (f : ℝ → ℝ) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS z1 z2 : ℝ) :
    secondVar f B (Wloc a0 a1 a2 a3 a4 (b0 + z1) (b1 + (z1 * c2 + z2 * s2)) (b2 + (z1 * c1 +
        z2 * -s1)) (b3 + (z1 * c1 + z2 * s1)) (b4 + (z1 * c2 + z2 * -s2)) aN bN aS bS) =
      5 * (iteratedDeriv 2 f 0 - r5 / 2 * (deriv f c1 - deriv f c2)) * (z1 ^ 2 + z2 ^ 2) +
          secondVar f B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) +
      4 * (iteratedDeriv 2 f 0 - r5 / 2 * (deriv f c1 - deriv f c2)) * (z1 * (b0 + c2 * b1 +
          c1 * b2 + c1 * b3 + c2 * b4) + z2 * (s2 * b1 - s1 * b2 + s1 * b3 - s2 * b4)) := by
  simp only [secondVar, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4,
        ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5,
        ipB_4_6, ipB_5_6]
  generalize deriv f (-1) = dA
  generalize deriv f 0 = dB
  generalize deriv f c1 = dC
  generalize deriv f c2 = dD
  generalize iteratedDeriv 2 f (-1) = eA
  generalize iteratedDeriv 2 f 0 = eB
  generalize iteratedDeriv 2 f c1 = eC
  generalize iteratedDeriv 2 f c2 = eD
  simp only [edgeD, Wloc, B, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_xyz, norm_xyz_sq]
  simp only [c1, c2, s2]
  linear_combination (-aN*eB*z1/2 + aS*eB*z1/2 + b1*dC*s1*z2/2 - b1*dC*z1/4 - b1*dD*s1*z2/2 +
      b1*dD*z1/4 + b2*dC*z1/4 - b2*dD*z1/4 + b3*dC*z1/4 - b3*dD*z1/4 - b4*dC*s1*z2/2 - b4*dC*z1/4 +
      b4*dD*s1*z2/2 + b4*dD*z1/4 - dC*r5^2*z2^2/32 - dC*r5*z1^2/8 - dC*r5*z2^2/16 - 5*dC*z2^2/32 +
      dD*r5^2*z2^2/32 + dD*r5*z1^2/8 + dD*r5*z2^2/16 + 5*dD*z2^2/32 + eB*r5*z2^2/8 + eB*z1^2/2 +
      3*eB*z2^2/8) * r5_sq + (-dC*r5^3*z2^2/4 + 3*dC*r5^2*z2^2/4 - 15*dC*r5*z2^2/4 + 5*dC*z2^2/4 +
      dD*r5^3*z2^2/4 - 3*dD*r5^2*z2^2/4 + 15*dD*r5*z2^2/4 - 5*dD*z2^2/4 + eB*r5^2*z2^2 -
      2*eB*r5*z2^2 + 5*eB*z2^2) * s1_sq

theorem sv_inv (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) :
    secondVar invOne B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) =
      8 / 5 * (b0 + b1 + b2 + b3 + b4) ^ 2 + 16 / 5 * (a0 + c1 * a1 + c2 * a2 + c2 * a3 +
          c1 * a4) ^ 2 + 2 * (a0 + c1 * a1 + c2 * a2 + c2 * a3 + c1 * a4) * (bN + bS) +
          16 / 5 * (s1 * a1 + s2 * a2 - s2 * a3 - s1 * a4) ^ 2 - 2 * (s1 * a1 + s2 * a2 - s2 * a3 -
          s1 * a4) * (aN + aS) +
      81 / 10 * ((b0 + c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4) ^ 2 + (s1 * b1 + s2 * b2 - s2 * b3 -
          s1 * b4) ^ 2) + 36 / 5 * ((a0 + c2 * a1 + c1 * a2 + c1 * a3 + c2 * a4) ^ 2 + (s2 * a1 -
          s1 * a2 + s1 * a3 - s2 * a4) ^ 2) +
      11 / 4 * ((aN + aS) ^ 2 + (bN + bS) ^ 2) +
      (-5 / 2 * bN + 5 / 2 * bS - 13 / 2 * (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4)) * (-bN + bS +
          (s1 * b1 + s2 * b2 - s2 * b3 - s1 * b4)) + (5 / 2 * aN - 5 / 2 * aS + 13 / 2 * (b0 +
          c1 * b1 + c2 * b2 + c2 * b3 + c1 * b4)) * (aN - aS - (b0 + c1 * b1 + c2 * b2 + c2 * b3 +
          c1 * b4)) := by
  simp only [secondVar, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4,
        ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5,
        ipB_4_6, ipB_5_6]
  simp only [dv_m1, dv_0, dv_c1, dv_c2, d2_m1, d2_0, d2_c1, d2_c2]
  simp only [edgeD, Wloc, B, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_xyz, norm_xyz_sq]
  simp only [c1, c2, s2]
  linear_combination (-2*a0^2*r5^2/25 - a0^2*r5/25 + 21*a0^2/25 - 3*a0*a1/25 + 2*a0*a2*r5^2/25 +
      a0*a2*r5/25 - 18*a0*a2/25 + 2*a0*a3*r5^2/25 + a0*a3*r5/25 - 18*a0*a3/25 - 3*a0*a4/25 +
      13*a1^2*r5^3/400 + 11*a1^2*r5^2/400 - 131*a1^2*r5/400 + 11*a1^2/400 - a1*a2*r5^4/200 -
      3*a1*a2*r5^3/80 - 47*a1*a2*r5^2/400 - 33*a1*a2*r5/80 + 397*a1*a2/400 + a1*a3*r5^4/200 -
      11*a1*a3*r5^3/400 - 27*a1*a3*r5^2/400 + 271*a1*a3*r5/400 - 163*a1*a3/400 + 2*a1*a4*r5^2/25 +
      11*a1*a4*r5/25 - 13*a1*a4/25 + a2^2*r5^4/100 + 19*a2^2*r5^3/200 + 29*a2^2*r5^2/200 +
      3*a2^2*r5/50 + 89*a2^2/100 - a2*a3*r5^4/50 - 3*a2*a3*r5^3/20 - 67*a2*a3*r5^2/200 -
      7*a2*a3*r5/20 - 329*a2*a3/200 + a2*a4*r5^4/200 - 11*a2*a4*r5^3/400 - 27*a2*a4*r5^2/400 +
      271*a2*a4*r5/400 - 163*a2*a4/400 + a3^2*r5^4/100 + 19*a3^2*r5^3/200 + 29*a3^2*r5^2/200 +
      3*a3^2*r5/50 + 89*a3^2/100 - a3*a4*r5^4/200 - 3*a3*a4*r5^3/80 - 47*a3*a4*r5^2/400 -
      33*a3*a4*r5/80 + 397*a3*a4/400 + 13*a4^2*r5^3/400 + 11*a4^2*r5^2/400 - 131*a4^2*r5/400 +
      11*a4^2/400 + aN^2/2 + aS^2/2 - 2*b0^2/5 - b1^2/2 + 2*b1*b3/5 - b1*b4/5 - b2^2*r5/20 -
      13*b2^2/20 + b2*b3*r5/10 + b2*b3/10 + 2*b2*b4/5 - b3^2*r5/20 - 13*b3^2/20 - b4^2/2 +
      bN^2*r5/8 + 3*bN^2/8 + bS^2*r5/8 + 3*bS^2/8) * r5_sq + (-16*a0^2*r5^3/25 + 72*a0^2*r5^2/25 -
      32*a0^2*r5/25 + 8*a0^2 - 64*a0*a1*r5/25 - 32*a0*a1/5 + 16*a0*a2*r5^3/25 - 72*a0*a2*r5^2/25 +
      96*a0*a2*r5/25 - 8*a0*a2/5 + 16*a0*a3*r5^3/25 - 72*a0*a3*r5^2/25 + 96*a0*a3*r5/25 -
      8*a0*a3/5 - 64*a0*a4*r5/25 - 32*a0*a4/5 + 13*a1^2*r5^4/50 - 22*a1^2*r5^3/25 +
      2*a1^2*r5^2/25 + 88*a1^2*r5/25 + 7*a1^2/10 - a1*a2*r5^5/25 - a1*a2*r5^4/10 -
      6*a1*a2*r5^3/25 - a1*a2*r5^2/5 + 111*a1*a2*r5/25 - 61*a1*a2/10 + a1*a3*r5^5/25 -
      21*a1*a3*r5^4/50 + 34*a1*a3*r5^3/25 - 17*a1*a3*r5^2/25 - 159*a1*a3*r5/25 + 51*a1*a3/10 +
      16*a1*a4*r5^3/25 + 18*a1*a4*r5^2/25 - 64*a1*a4*r5/25 + 6*a1*a4 + 2*a2^2*r5^5/25 +
      9*a2^2*r5^4/25 - 21*a2^2*r5^3/25 + 32*a2^2*r5^2/25 - 7*a2^2*r5/25 - 31*a2^2/5 -
      4*a2*a3*r5^5/25 - 2*a2*a3*r5^4/5 + 3*a2*a3*r5^3/25 + 11*a2*a3*r5^2/5 - 59*a2*a3*r5/25 +
      15*a2*a3 + a2*a4*r5^5/25 - 21*a2*a4*r5^4/50 + 34*a2*a4*r5^3/25 - 17*a2*a4*r5^2/25 -
      159*a2*a4*r5/25 + 51*a2*a4/10 + 2*a3^2*r5^5/25 + 9*a3^2*r5^4/25 - 21*a3^2*r5^3/25 +
      32*a3^2*r5^2/25 - 7*a3^2*r5/25 - 31*a3^2/5 - a3*a4*r5^5/25 - a3*a4*r5^4/10 -
      6*a3*a4*r5^3/25 - a3*a4*r5^2/5 + 111*a3*a4*r5/25 - 61*a3*a4/10 + 13*a4^2*r5^4/50 -
      22*a4^2*r5^3/25 + 2*a4^2*r5^2/25 + 88*a4^2*r5/25 + 7*a4^2/10 - 8*b1^2/5 - 8*b1*b2*r5/5 +
      8*b1*b2/5 + 8*b1*b3*r5/5 - 8*b1*b3/5 + 16*b1*b4/5 - 2*b2^2*r5^2/5 + 4*b2^2*r5/5 - 2*b2^2/5 +
      4*b2*b3*r5^2/5 - 8*b2*b3*r5/5 + 4*b2*b3/5 + 8*b2*b4*r5/5 - 8*b2*b4/5 - 2*b3^2*r5^2/5 +
      4*b3^2*r5/5 - 2*b3^2/5 - 8*b3*b4*r5/5 + 8*b3*b4/5 - 8*b4^2/5 + bN^2*r5^2 - 2*bN^2*r5 +
      5*bN^2 + bS^2*r5^2 - 2*bS^2*r5 + 5*bS^2) * s1_sq

end Sphere.Work.M612
