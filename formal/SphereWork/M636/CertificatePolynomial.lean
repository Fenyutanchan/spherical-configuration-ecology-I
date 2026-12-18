import SphereWork.M636.GramData

namespace Sphere.Work.M636
open scoped BigOperators RealInnerProductSpace

noncomputable def cheb (i : Fin 8) (x : ℝ) : ℝ := solidCheb x 1 i.val

/-- Basis bilinear form for one harmonic block. -/
noncomputable def gramBlock (k : Fin 8) (u v : ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, (certGram k i j : ℝ) * cheb i u * cheb j v

noncomputable def triangularFeature (k h : Fin 8) (u : ℝ) : ℝ :=
  ∑ i : Fin 8, (certTri k i h : ℝ) * cheb i u

theorem gramBlock_factored (k : Fin 8) (u v : ℝ) :
    gramBlock k u v =
      ∑ h : Fin 8, (certPivot k h : ℝ)*triangularFeature k h u*triangularFeature k h v := by
  let g := fun (i j h : Fin 8) => (certPivot k h : ℝ)*(certTri k i h : ℝ)*
    (certTri k j h : ℝ)*cheb i u*cheb j v
  calc
    gramBlock k u v = ∑ i : Fin 8, ∑ j : Fin 8, ∑ h : Fin 8, g i j h := by
      simp only [gramBlock, g, certGram_ldl_real, Finset.sum_mul]
    _ = ∑ i : Fin 8, ∑ h : Fin 8, ∑ j : Fin 8, g i j h := by
      apply Finset.sum_congr rfl
      intro _ _
      exact Finset.sum_comm
    _ = ∑ h : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, g i j h := Finset.sum_comm
    _ = _ := by
      simp only [triangularFeature, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      ring

/-- Original coefficient polynomial before cyclic symmetrization. -/
noncomputable def certBase (u v w : ℝ) : ℝ :=
  ∑ k : Fin 8, gramBlock k u v * solidCheb (w-u*v) ((1-u^2)*(1-v^2)) k.val

noncomputable def certA : ℝ := 177330599/2500000000 - 1/100000

noncomputable def certPoly (u v w : ℝ) : ℝ :=
  certA + (certBase u v w + certBase v w u + certBase w u v)/3

theorem certBase_swap (u v w : ℝ) : certBase u v w = certBase v u w := by
  unfold certBase
  apply Finset.sum_congr rfl
  intro k _
  rw [gramBlock_factored,gramBlock_factored]
  rw [mul_comm v u, mul_comm (1-v^2) (1-u^2)]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem certPoly_rot (u v w : ℝ) : certPoly v w u = certPoly u v w := by
  unfold certPoly
  ring

theorem certPoly_swap (u v w : ℝ) : certPoly v u w = certPoly u v w := by
  unfold certPoly
  rw [certBase_swap v u w, certBase_swap u w v, certBase_swap w v u]
  ring

theorem certPoly_sum_lower (X : Sphere.Points 7) (hX : ∀ i, ‖X i‖ = 1) :
    343*certA ≤ ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      certPoly ⟪X i,X j⟫ ⟪X i,X k⟫ ⟪X j,X k⟫ := by
  let G := fun (b i j : Fin 7) => certBase ⟪X b,X i⟫ ⟪X b,X j⟫ ⟪X i,X j⟫
  have he (i j k : Fin 7) :
      certPoly ⟪X i,X j⟫ ⟪X i,X k⟫ ⟪X j,X k⟫ =
        certA+(G i j k+G j k i+G k i j)/3 := by
    have hj : G j k i = certBase ⟪X j,X k⟫ ⟪X i,X j⟫ ⟪X i,X k⟫ := by
      dsimp [G]
      rw [real_inner_comm (X i) (X j), real_inner_comm (X i) (X k)]
    have hk : G k i j = certBase ⟪X i,X k⟫ ⟪X j,X k⟫ ⟪X i,X j⟫ := by
      dsimp [G]
      rw [real_inner_comm (X i) (X k), real_inner_comm (X j) (X k)]
    rw [hj,hk]
    unfold certPoly
    dsimp [G]
    ring
  simp_rw [he]
  apply spherical_harmonic_kernel X hX certA
    (fun p : Fin 8 × Fin 8 => p.1.val) (fun p : Fin 8 × Fin 8 => (certPivot p.1 p.2 : ℝ))
    (fun p => by exact_mod_cast certPivot_nonneg p.1 p.2)
    (fun b p i => triangularFeature p.1 p.2 ⟪X b,X i⟫) G
  intro b i j
  dsimp [G]
  unfold certBase
  simp only [Fintype.sum_prod_type, gramBlock_factored, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro h _
  ring

end Sphere.Work.M636