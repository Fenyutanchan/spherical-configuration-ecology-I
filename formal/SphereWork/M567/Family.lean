import SphereWork.M567.Local

/-!
# M567：半转对称七点族的分组秩

`fam` 是轴上一点 `(x₀,0,0)`、镜面上一对 `(x₁,0,±z₁)` 与一般位置四点 `(x₃,±y₃,±z₃)`。
二十一条边按内积分成八组，组值为 `G`。若八个组值互异，则三个切向场（移动镜面点对、
沿两个方向移动四点组）在第一、二、七组上的分组微分构成非零对角矩阵，故分组秩为 3。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

lemma grouped_expand (X v : Points 7) (t : ℝ) : groupedD X v t =
    (if ⟪X 0,X 1⟫ = t then edgeD X v 0 1 else 0) + (if ⟪X 0,X 2⟫ = t then edgeD X v 0 2 else 0) +
    (if ⟪X 0,X 3⟫ = t then edgeD X v 0 3 else 0) + (if ⟪X 0,X 4⟫ = t then edgeD X v 0 4 else 0) +
    (if ⟪X 0,X 5⟫ = t then edgeD X v 0 5 else 0) + (if ⟪X 0,X 6⟫ = t then edgeD X v 0 6 else 0) +
    (if ⟪X 1,X 2⟫ = t then edgeD X v 1 2 else 0) + (if ⟪X 1,X 3⟫ = t then edgeD X v 1 3 else 0) +
    (if ⟪X 1,X 4⟫ = t then edgeD X v 1 4 else 0) + (if ⟪X 1,X 5⟫ = t then edgeD X v 1 5 else 0) +
    (if ⟪X 1,X 6⟫ = t then edgeD X v 1 6 else 0) + (if ⟪X 2,X 3⟫ = t then edgeD X v 2 3 else 0) +
    (if ⟪X 2,X 4⟫ = t then edgeD X v 2 4 else 0) + (if ⟪X 2,X 5⟫ = t then edgeD X v 2 5 else 0) +
    (if ⟪X 2,X 6⟫ = t then edgeD X v 2 6 else 0) + (if ⟪X 3,X 4⟫ = t then edgeD X v 3 4 else 0) +
    (if ⟪X 3,X 5⟫ = t then edgeD X v 3 5 else 0) + (if ⟪X 3,X 6⟫ = t then edgeD X v 3 6 else 0) +
    (if ⟪X 4,X 5⟫ = t then edgeD X v 4 5 else 0) + (if ⟪X 4,X 6⟫ = t then edgeD X v 4 6 else 0) +
    (if ⟪X 5,X 6⟫ = t then edgeD X v 5 6 else 0) := by
  classical
  unfold groupedD
  simp only [Finset.sum_filter,Fin.sum_univ_seven]
  simp (config := {decide := true}) only [Fin.isValue,false_and,↓reduceIte,true_and,
    add_zero,zero_add]
  ring

lemma xyz_inner (a b c d e f : ℝ) : ⟪xyz a b c,xyz d e f⟫ = a*d + b*e + c*f := by
  rw [inner_coord,Fin.sum_univ_three]; simp [xyz]

/-- 半转对称的七点族。 -/
def fam (x0 x1 z1 x3 y3 z3 : ℝ) : Points 7 :=
  ![xyz x0 0 0,xyz x1 0 z1,xyz x1 0 (-z1),xyz x3 y3 z3,xyz x3 y3 (-z3),
    xyz x3 (-y3) z3,xyz x3 (-y3) (-z3)]

/-- 八个组值。 -/
def G (x0 x1 z1 x3 y3 z3 : ℝ) : Fin 8 → ℝ :=
  ![x0*x1,x0*x3,x1^2 - z1^2,x1*x3 + z1*z3,x1*x3 - z1*z3,x3^2 + y3^2 - z3^2,
    x3^2 - y3^2 + z3^2,x3^2 - y3^2 - z3^2]

section ip
variable (x0 x1 z1 x3 y3 z3 : ℝ)

lemma ip01 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 1⟫ = G x0 x1 z1 x3 y3 z3 0 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip02 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 2⟫ = G x0 x1 z1 x3 y3 z3 0 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip03 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 3⟫ = G x0 x1 z1 x3 y3 z3 1 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip04 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 4⟫ = G x0 x1 z1 x3 y3 z3 1 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip05 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 5⟫ = G x0 x1 z1 x3 y3 z3 1 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip06 : ⟪fam x0 x1 z1 x3 y3 z3 0,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 1 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip12 : ⟪fam x0 x1 z1 x3 y3 z3 1,fam x0 x1 z1 x3 y3 z3 2⟫ = G x0 x1 z1 x3 y3 z3 2 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip13 : ⟪fam x0 x1 z1 x3 y3 z3 1,fam x0 x1 z1 x3 y3 z3 3⟫ = G x0 x1 z1 x3 y3 z3 3 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip14 : ⟪fam x0 x1 z1 x3 y3 z3 1,fam x0 x1 z1 x3 y3 z3 4⟫ = G x0 x1 z1 x3 y3 z3 4 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip15 : ⟪fam x0 x1 z1 x3 y3 z3 1,fam x0 x1 z1 x3 y3 z3 5⟫ = G x0 x1 z1 x3 y3 z3 3 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip16 : ⟪fam x0 x1 z1 x3 y3 z3 1,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 4 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip23 : ⟪fam x0 x1 z1 x3 y3 z3 2,fam x0 x1 z1 x3 y3 z3 3⟫ = G x0 x1 z1 x3 y3 z3 4 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip24 : ⟪fam x0 x1 z1 x3 y3 z3 2,fam x0 x1 z1 x3 y3 z3 4⟫ = G x0 x1 z1 x3 y3 z3 3 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip25 : ⟪fam x0 x1 z1 x3 y3 z3 2,fam x0 x1 z1 x3 y3 z3 5⟫ = G x0 x1 z1 x3 y3 z3 4 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip26 : ⟪fam x0 x1 z1 x3 y3 z3 2,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 3 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip34 : ⟪fam x0 x1 z1 x3 y3 z3 3,fam x0 x1 z1 x3 y3 z3 4⟫ = G x0 x1 z1 x3 y3 z3 5 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip35 : ⟪fam x0 x1 z1 x3 y3 z3 3,fam x0 x1 z1 x3 y3 z3 5⟫ = G x0 x1 z1 x3 y3 z3 6 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip36 : ⟪fam x0 x1 z1 x3 y3 z3 3,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 7 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip45 : ⟪fam x0 x1 z1 x3 y3 z3 4,fam x0 x1 z1 x3 y3 z3 5⟫ = G x0 x1 z1 x3 y3 z3 7 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip46 : ⟪fam x0 x1 z1 x3 y3 z3 4,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 6 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

lemma ip56 : ⟪fam x0 x1 z1 x3 y3 z3 5,fam x0 x1 z1 x3 y3 z3 6⟫ = G x0 x1 z1 x3 y3 z3 5 := by
  simp only [fam,G,Matrix.cons_val,xyz_inner]; ring

end ip

/-- 每条边的内积是某个组值。 -/
lemma ip_mem (x0 x1 z1 x3 y3 z3 : ℝ) (i j : Fin 7) (h : i < j) :
    ∃ k, ⟪fam x0 x1 z1 x3 y3 z3 i,fam x0 x1 z1 x3 y3 z3 j⟫ = G x0 x1 z1 x3 y3 z3 k := by
  fin_cases i <;> fin_cases j
  · exact absurd h (by decide)
  · exact ⟨_,ip01 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip02 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip03 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip04 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip05 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip06 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_,ip12 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip13 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip14 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip15 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip16 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_,ip23 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip24 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip25 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip26 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_,ip34 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip35 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip36 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_,ip45 x0 x1 z1 x3 y3 z3⟩
  · exact ⟨_,ip46 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_,ip56 x0 x1 z1 x3 y3 z3⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- 三个切向场。 -/
def w1 (x1 z1 : ℝ) : Points 7 := ![0,xyz z1 0 (-x1),xyz z1 0 x1,0,0,0,0]
def w2 (x3 z3 : ℝ) : Points 7 :=
  ![0,0,0,xyz z3 0 (-x3),xyz z3 0 x3,xyz z3 0 (-x3),xyz z3 0 x3]
def w3 (y3 z3 : ℝ) : Points 7 :=
  ![0,0,0,xyz 0 z3 (-y3),xyz 0 z3 y3,xyz 0 (-z3) (-y3),xyz 0 (-z3) y3]

section vals
variable {x0 x1 z1 x3 y3 z3 : ℝ}
  (inj : Function.Injective (G x0 x1 z1 x3 y3 z3))
include inj

lemma gd_w1_0 : groupedD (fam x0 x1 z1 x3 y3 z3) (w1 x1 z1) (G x0 x1 z1 x3 y3 z3 0) = 2*x0*z1 := by
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n1,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w1,Matrix.cons_val,xyz_inner,inner_zero_left]
  ring

lemma gd_w2_0 : groupedD (fam x0 x1 z1 x3 y3 z3) (w2 x3 z3) (G x0 x1 z1 x3 y3 z3 0) = 0 := by
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n1,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w2,Matrix.cons_val,inner_zero_left,inner_zero_right]
  ring

lemma gd_w3_0 : groupedD (fam x0 x1 z1 x3 y3 z3) (w3 y3 z3) (G x0 x1 z1 x3 y3 z3 0) = 0 := by
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 0 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n1,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w3,Matrix.cons_val,inner_zero_left,inner_zero_right]
  ring

lemma gd_w1_1 : groupedD (fam x0 x1 z1 x3 y3 z3) (w1 x1 z1) (G x0 x1 z1 x3 y3 z3 1) = 0 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w1,Matrix.cons_val,inner_zero_left,inner_zero_right]
  ring

lemma gd_w2_1 : groupedD (fam x0 x1 z1 x3 y3 z3) (w2 x3 z3) (G x0 x1 z1 x3 y3 z3 1) = 4*x0*z3 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w2,Matrix.cons_val,xyz_inner,inner_zero_left]
  ring

lemma gd_w3_1 : groupedD (fam x0 x1 z1 x3 y3 z3) (w3 y3 z3) (G x0 x1 z1 x3 y3 z3 1) = 0 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n6 : G x0 x1 z1 x3 y3 z3 6 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 1 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n2,n3,n4,n5,n6,n7,↓reduceIte]
  simp only [edgeD,fam,w3,Matrix.cons_val,xyz_inner,inner_zero_left]
  ring

lemma gd_w1_6 : groupedD (fam x0 x1 z1 x3 y3 z3) (w1 x1 z1) (G x0 x1 z1 x3 y3 z3 6) = 0 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n1,n2,n3,n4,n5,n7,↓reduceIte]
  simp only [edgeD,fam,w1,Matrix.cons_val,inner_zero_left,inner_zero_right]
  ring

lemma gd_w2_6 : groupedD (fam x0 x1 z1 x3 y3 z3) (w2 x3 z3) (G x0 x1 z1 x3 y3 z3 6) = 0 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n1,n2,n3,n4,n5,n7,↓reduceIte]
  simp only [edgeD,fam,w2,Matrix.cons_val,xyz_inner]
  ring

lemma gd_w3_6 : groupedD (fam x0 x1 z1 x3 y3 z3) (w3 y3 z3) (G x0 x1 z1 x3 y3 z3 6) = -8*y3*z3 := by
  have n0 : G x0 x1 z1 x3 y3 z3 0 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n1 : G x0 x1 z1 x3 y3 z3 1 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n2 : G x0 x1 z1 x3 y3 z3 2 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n3 : G x0 x1 z1 x3 y3 z3 3 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n4 : G x0 x1 z1 x3 y3 z3 4 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n5 : G x0 x1 z1 x3 y3 z3 5 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  have n7 : G x0 x1 z1 x3 y3 z3 7 ≠ G x0 x1 z1 x3 y3 z3 6 := fun e => absurd (inj e) (by decide)
  rw [grouped_expand,ip01,ip02,ip03,ip04,ip05,ip06,ip12,ip13,ip14,ip15,
    ip16,ip23,ip24,ip25,ip26,ip34,ip35,ip36,ip45,ip46,ip56]
  simp only [n0,n1,n2,n3,n4,n5,n7,↓reduceIte]
  simp only [edgeD,fam,w3,Matrix.cons_val,xyz_inner]
  ring

end vals

lemma tan_w1 (x0 x1 z1 x3 y3 z3 : ℝ) : Tangent (fam x0 x1 z1 x3 y3 z3) (w1 x1 z1) := by
  intro i
  fin_cases i <;> simp [fam,w1,xyz_inner] <;> ring

lemma tan_w2 (x0 x1 z1 x3 y3 z3 : ℝ) : Tangent (fam x0 x1 z1 x3 y3 z3) (w2 x3 z3) := by
  intro i
  fin_cases i <;> simp [fam,w2,xyz_inner] <;> ring

lemma tan_w3 (x0 x1 z1 x3 y3 z3 : ℝ) : Tangent (fam x0 x1 z1 x3 y3 z3) (w3 y3 z3) := by
  intro i
  fin_cases i <;> simp [fam,w3,xyz_inner] <;> ring

/-- 组值互异且四个坐标非零时，分组秩为 3。 -/
theorem fam_rank {x0 x1 z1 x3 y3 z3 : ℝ} (inj : Function.Injective (G x0 x1 z1 x3 y3 z3))
    (hx0 : x0 ≠ 0) (hz1 : z1 ≠ 0) (hz3 : z3 ≠ 0) (hy3 : y3 ≠ 0) :
    EdgeRank (fam x0 x1 z1 x3 y3 z3) 3 := by
  refine ⟨![w1 x1 z1,w2 x3 z3,w3 y3 z3],fun i => ?_,?_⟩
  · fin_cases i
    · exact tan_w1 _ _ _ _ _ _
    · exact tan_w2 _ _ _ _ _ _
    · exact tan_w3 _ _ _ _ _ _
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e (t : ℝ) := congrFun hg t
    simp only [Fin.sum_univ_three,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val,Fin.isValue,Pi.zero_apply] at e
    have a := e (G x0 x1 z1 x3 y3 z3 0)
    have b := e (G x0 x1 z1 x3 y3 z3 1)
    have c := e (G x0 x1 z1 x3 y3 z3 6)
    rw [gd_w1_0 inj,gd_w2_0 inj,gd_w3_0 inj] at a
    rw [gd_w1_1 inj,gd_w2_1 inj,gd_w3_1 inj] at b
    rw [gd_w1_6 inj,gd_w2_6 inj,gd_w3_6 inj] at c
    simp only [mul_zero,add_zero,zero_add] at a b c
    have g0 : g 0 = 0 :=
      (mul_eq_zero.mp a).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero hx0) hz1)
    have g1 : g 1 = 0 :=
      (mul_eq_zero.mp b).resolve_right (mul_ne_zero (mul_ne_zero four_ne_zero hx0) hz3)
    have g2 : g 2 = 0 := by
      have h : g 2 * (8*y3*z3) = 0 := by linear_combination -c
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hy3) hz3)
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2

end Sphere.Work.M567
