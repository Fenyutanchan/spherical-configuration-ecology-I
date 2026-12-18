import SphereWork.M529.Core.PenaltyOK

/-!
# M529：由正接触乘子得到罚项相容向量

活跃边记作子类型 `Act Z M`。活跃约束的微分组成线性映射 `J`，
秩条件为满行秩（活跃边行在切空间上可取任意值）或满列秩（活跃边微分全为零的切向量只有旋转）。
由 M509 得到相容向量 `y`，从而 `penaltyOK_of` 的两个条件成立。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks

/-- Seven-point version of positive contact multipliers and constrained Hessian. -/
def positiveContact7 (X : Points 7) (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ w : Fin 7 → Fin 7 → ℝ,
    (∀ i j, i < j → (⟪X i,X j⟫ = M → 0 < w i j) ∧ (⟪X i,X j⟫ ≠ M → w i j = 0)) ∧
    (∀ v, Tangent X v → firstVar f X v +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * edgeD X v i j = 0) ∧
    ∀ v, Tangent X v → ¬ Rotational X v →
      (∀ i j, i < j → ⟪X i,X j⟫ = M → edgeD X v i j = 0) →
      0 < secondVar f X v + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * (2*⟪v i,v j⟫ - M*(‖v i‖^2+‖v j‖^2))

/-- 活跃边。 -/
def Act (Z : Points 7) (M : ℝ) : Type := {p : Fin 7 × Fin 7 // p.1 < p.2 ∧ ⟪Z p.1, Z p.2⟫ = M}

noncomputable instance (Z : Points 7) (M : ℝ) : Fintype (Act Z M) := by
  classical
  unfold Act
  infer_instance

/-- 满行秩：活跃边行在切空间上可取任意值。 -/
def RowFull (Z : Points 7) (M : ℝ) : Prop :=
  ∀ t : Act Z M → ℝ, ∃ v : Points 7, Tangent Z v ∧ ∀ p : Act Z M, edgeD Z v p.1.1 p.1.2 = t p

/-- 满列秩：活跃边微分全为零的切向量只有旋转。 -/
def ColFull (Z : Points 7) (M : ℝ) : Prop :=
  ∀ v : Points 7, Tangent Z v → (∀ p : Act Z M, edgeD Z v p.1.1 p.1.2 = 0) → Rotational Z v

theorem edgeD_add (X v w : Points 7) (i j : Fin 7) :
    edgeD X (v + w) i j = edgeD X v i j + edgeD X w i j := by
  simp only [edgeD, Pi.add_apply, inner_add_left, inner_add_right]; ring

theorem edgeD_smul (X v : Points 7) (r : ℝ) (i j : Fin 7) :
    edgeD X (r • v) i j = r * edgeD X v i j := by
  simp only [edgeD, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring

theorem edgeD_sub (X v w : Points 7) (i j : Fin 7) :
    edgeD X (v - w) i j = edgeD X v i j - edgeD X w i j := by
  simp only [edgeD, Pi.sub_apply, inner_sub_left, inner_sub_right]; ring

section main
variable {d : ℕ} {Z : Points 7} {M : ℝ} {L : Vec d →ₗ[ℝ] Points 7}

/-- 活跃边微分组成的线性映射。 -/
def actJ (Z : Points 7) (M : ℝ) (L : Vec d →ₗ[ℝ] Points 7) :
    Vec d →ₗ[ℝ] Vec (Fintype.card (Act Z M)) where
  toFun x a := edgeD Z (L x) ((Fintype.equivFin (Act Z M)).symm a).1.1
    ((Fintype.equivFin (Act Z M)).symm a).1.2
  map_add' x y := by funext a; simp only [map_add, edgeD_add, Pi.add_apply]
  map_smul' r x := by
    funext a; simp only [map_smul, edgeD_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- 在非活跃边为零的二元函数，其上三角和等于活跃边上的和。 -/
theorem sum_act (G : Fin 7 → Fin 7 → ℝ) (hG : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → G i j = 0) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), G i j =
      ∑ a : Fin (Fintype.card (Act Z M)), G ((Fintype.equivFin (Act Z M)).symm a).1.1
        ((Fintype.equivFin (Act Z M)).symm a).1.2 := by
  classical
  rw [Equiv.sum_comp (Fintype.equivFin (Act Z M)).symm (fun p : Act Z M => G p.1.1 p.1.2)]
  have h1 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), G i j =
      ∑ p : Fin 7 × Fin 7, if p.1 < p.2 ∧ ⟪Z p.1, Z p.2⟫ = M then G p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · by_cases he : ⟪Z i, Z j⟫ = M
      · simp [hij, he]
      · simp [hij, he, hG i j hij he]
    · simp [hij]
  rw [h1, ← sum_filter]
  exact (Finset.sum_subtype _ (fun p => by simp) (fun p : Fin 7 × Fin 7 => G p.1 p.2))

theorem normal_of_range (hrange : Set.range L = {v | normalSlice Z v}) (x : Vec d) :
    normalSlice Z (L x) := by
  have h : L x ∈ Set.range L := ⟨x, rfl⟩
  rw [hrange] at h
  exact h

/-- 由正接触乘子与秩条件得到 `penaltyOK_of` 所需的相容向量。 -/
theorem contact_penalty (hM509 : M509) {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcfg : Configuration Z) (hfull : FullRank Z) (hinj : Function.Injective L)
    (hrange : Set.range L = {v | normalSlice Z v})
    (hpc : positiveContact7 Z M f) (hrank : RowFull Z M ∨ ColFull Z M) :
    ∃ y : Vec d,
      (∀ x, firstVar f Z (L x) + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        wP Z L M c y i j * edgeD Z (L x) i j = 0) ∧
      (∀ x, x ≠ 0 → (∀ i j, i < j → ⟪Z i, Z j⟫ = M → edgeD Z (L x) i j = 0) →
        0 < secondVar f Z (L x) + ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
          wP Z L M c y i j * (2 * ⟪L x i, L x j⟫ - M * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2))) := by
  obtain ⟨W, hW, hW1, hW2⟩ := hpc
  set e := (Fintype.equivFin (Act Z M)).symm with he
  set J := actJ Z M L with hJ
  have hJa (x : Vec d) (a : Fin (Fintype.card (Act Z M))) :
      J x a = edgeD Z (L x) (e a).1.1 (e a).1.2 := rfl
  let β : Vec (Fintype.card (Act Z M)) := fun a => W (e a).1.1 (e a).1.2
  have hβ : ∀ a, 0 < β a := fun a => (hW _ _ (e a).2.1).1 (e a).2.2
  have hnorm := normal_of_range hrange
  have hnotrot (x : Vec d) (hx : x ≠ 0) : ¬ Rotational Z (L x) := by
    intro hr
    exact hx (hinj (by rw [normal_rot_zero (hnorm x) hr, map_zero]))
  have hsurj : RowFull Z M → Function.Surjective J := by
    intro hR τ
    obtain ⟨v, hv, hvt⟩ := hR (fun p => τ (e.symm p))
    obtain ⟨w, a, hw, rfl⟩ := tangent_split hcfg hfull hv
    have hwr : w ∈ Set.range L := by rw [hrange]; exact hw
    obtain ⟨x, rfl⟩ := hwr
    refine ⟨x, funext fun b => ?_⟩
    have h := hvt (e b)
    rw [edgeD_add, edgeD_rot, add_zero, Equiv.symm_apply_apply] at h
    rw [hJa]
    exact h
  have hinjJ : ColFull Z M → Function.Injective J := by
    intro hC
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hz : ∀ p : Act Z M, edgeD Z (L x) p.1.1 p.1.2 = 0 := by
      intro p
      have h := congrFun hx (e.symm p)
      rw [hJa, Equiv.apply_symm_apply] at h
      exact h
    by_contra hx0
    exact hnotrot x hx0 (hC (L x) (hnorm x).1 hz)
  obtain ⟨y, hy1, hy2⟩ := hM509 d _ J c β hc hβ
    (hrank.imp hsurj hinjJ)
  have hwP (i j : Fin 7) (hij : i < j) (heq : ⟪Z i, Z j⟫ = M) :
      wP Z L M c y i j = c * Real.exp (edgeD Z (L y) i j) := by
    unfold wP; rw [ite_eq_left ⟨hij, heq⟩]
  have hWz (i j : Fin 7) (hij : i < j) (hne : ⟪Z i, Z j⟫ ≠ M) : W i j = 0 := (hW i j hij).2 hne
  have hwz (i j : Fin 7) (hij : i < j) (hne : ⟪Z i, Z j⟫ ≠ M) : wP Z L M c y i j = 0 :=
    wP_of_not (fun h => hne h.2)
  -- 一阶条件
  have hfirst (x : Vec d) : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      wP Z L M c y i j * edgeD Z (L x) i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), W i j * edgeD Z (L x) i j := by
    rw [sum_act (fun i j => wP Z L M c y i j * edgeD Z (L x) i j)
        (fun i j hij hne => by rw [hwz i j hij hne, zero_mul]),
      sum_act (fun i j => W i j * edgeD Z (L x) i j)
        (fun i j hij hne => by rw [hWz i j hij hne, zero_mul])]
    have h := hy1 x
    simp only [hJa] at h
    rw [← h]
    refine sum_congr rfl fun a _ => ?_
    rw [hwP _ _ (e a).2.1 (e a).2.2]
  refine ⟨y, fun x => ?_, fun x hx hact => ?_⟩
  · rw [hfirst x]
    exact hW1 (L x) (hnorm x).1
  rcases hrank with hR | hC
  · have hall := hy2 (hsurj hR)
    have hsame (i j : Fin 7) (hij : i < j) : wP Z L M c y i j = W i j := by
      by_cases heq : ⟪Z i, Z j⟫ = M
      · rw [hwP i j hij heq]
        let p : Act Z M := ⟨(i, j), hij, heq⟩
        have h := hall (e.symm p)
        rw [hJa, Equiv.apply_symm_apply] at h
        have hb : β (e.symm p) = W i j := by
          show W (e (e.symm p)).1.1 (e (e.symm p)).1.2 = W i j
          rw [Equiv.apply_symm_apply]
        rw [hb] at h
        exact h
      · rw [hwz i j hij heq, hWz i j hij heq]
    have hs : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        wP Z L M c y i j * (2 * ⟪L x i, L x j⟫ - M * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2)) =
        ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        W i j * (2 * ⟪L x i, L x j⟫ - M * (‖L x i‖ ^ 2 + ‖L x j‖ ^ 2)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      rw [hsame i j (mem_filter.mp hj).2]
    rw [hs]
    exact hW2 (L x) (hnorm x).1 (hnotrot x hx) hact
  · exfalso
    refine hnotrot x hx (hC (L x) (hnorm x).1 fun p => ?_)
    exact hact p.1.1 p.1.2 p.2.1 p.2.2

end main

end Sphere.Work.M529
