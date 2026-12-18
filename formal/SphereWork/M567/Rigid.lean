/- 本文件改编自已合并的 `SphereProofs/M129.lean`（@qq290637843，PR #512，
   672dd574577283a4bcedb5c9dff45e262e2bb43a，CC BY-NC 4.0），只把定理改名为 `rigid`
   并改了命名空间；M129 不是本题的输入，故复制其证明而不使用该命题。 -/
import SphereWork.M567.Limits

namespace Sphere.Work.M567
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

theorem rigid : M129 := by
  intro n X v _ hfull htan
  constructor
  · intro hedge
    have hedge_all : ∀ i j : Fin n, ⟪v i, X j⟫ + ⟪X i, v j⟫ = 0 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hedge i j hij
      · have h := htan i
        rw [real_inner_comm] at h
        linarith [htan i, h]
      · have h := hedge j i hij
        unfold edgeD at h
        linarith [h, real_inner_comm (v j) (X i), real_inner_comm (X j) (v i)]
    let T : (Fin n → ℝ) →ₗ[ℝ] E :=
      { toFun := fun c => ∑ i : Fin n, c i • X i
        map_add' := fun c d => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
    let S : (Fin n → ℝ) →ₗ[ℝ] E :=
      { toFun := fun c => ∑ i : Fin n, c i • v i
        map_add' := fun c d => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
    let ind : Fin n → (Fin n → ℝ) := fun i k => if k = i then 1 else 0
    have hT_ind (i : Fin n) : T (ind i) = X i := by
      change (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) • X k) = X i
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have hS_ind (i : Fin n) : S (ind i) = v i := by
      change (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) • v k) = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have hT_range : LinearMap.range T = ⊤ := by
      rw [eq_top_iff]
      have hspan : Submodule.span ℝ (Set.range X) ≤ LinearMap.range T := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        exact ⟨ind i, hT_ind i⟩
      have hfull' : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (Set.range X) := by
        rw [hfull]
      exact hfull'.trans hspan
    have hT_surj : Function.Surjective T := LinearMap.range_eq_top.mp hT_range
    have hpair (c d : Fin n → ℝ) : ⟪S c, T d⟫ + ⟪T c, S d⟫ = 0 := by
      change ⟪∑ i : Fin n, c i • v i, ∑ j : Fin n, d j • X j⟫ +
          ⟪∑ i : Fin n, c i • X i, ∑ j : Fin n, d j • v j⟫ = 0
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      have h1 :
          ∑ j : Fin n, d j * ∑ i : Fin n, c i * ⟪v i, X j⟫ =
            ∑ i : Fin n, ∑ j : Fin n, c i * d j * ⟪v i, X j⟫ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have h2 :
          ∑ j : Fin n, d j * ∑ i : Fin n, c i * ⟪X i, v j⟫ =
            ∑ i : Fin n, ∑ j : Fin n, c i * d j * ⟪X i, v j⟫ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => by
          have := hedge_all i j
          calc
            c i * d j * ⟪v i, X j⟫ + c i * d j * ⟪X i, v j⟫ =
                c i * d j * (⟪v i, X j⟫ + ⟪X i, v j⟫) := by ring
            _ = 0 := by rw [this, mul_zero]
    have hker : ∀ c : Fin n → ℝ, T c = 0 → S c = 0 := by
      intro c hc
      have hinner : ⟪S c, S c⟫ = 0 := by
        obtain ⟨d, hd⟩ := hT_surj (S c)
        have hp := hpair c d
        rw [hc, hd, inner_zero_left, add_zero] at hp
        exact hp
      rw [real_inner_self_eq_norm_sq] at hinner
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
    let xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
    let xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
    let xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl
    let e : Fin 3 → E := ![xyz 1 0 0, xyz 0 1 0, xyz 0 0 1]
    have hexpand (y : E) : y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 := by
      ext a
      rcases (fun k : Fin 3 => by fin_cases k <;> simp : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) a
        with rfl | rfl | rfl <;>
        simp [e, xyz0, xyz1, xyz2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    let c : Fin 3 → (Fin n → ℝ) := fun a => Classical.choose (hT_surj (e a))
    have hc_spec (a : Fin 3) : T (c a) = e a := Classical.choose_spec (hT_surj (e a))
    let A : E →ₗ[ℝ] E :=
      { toFun := fun y => y 0 • S (c 0) + y 1 • S (c 1) + y 2 • S (c 2)
        map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r x => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
    have hAT (d : Fin n → ℝ) : A (T d) = S d := by
      let d' : Fin n → ℝ := fun k => (T d) 0 * c 0 k + (T d) 1 * c 1 k + (T d) 2 * c 2 k
      have hd'_eq : d' = (T d) 0 • c 0 + (T d) 1 • c 1 + (T d) 2 • c 2 := rfl
      have hTd : T d' = T d := by
        rw [hd'_eq, map_add, map_add, map_smul, map_smul, map_smul, hc_spec 0, hc_spec 1, hc_spec 2]
        exact (hexpand (T d)).symm
      have hsub : T (d' - d) = 0 := by rw [map_sub, hTd, sub_self]
      have hSsub := hker (d' - d) hsub
      rw [map_sub, sub_eq_zero] at hSsub
      change (T d) 0 • S (c 0) + (T d) 1 • S (c 1) + (T d) 2 • S (c 2) = S d
      rw [← hSsub, hd'_eq, map_add, map_add, map_smul, map_smul, map_smul]
    refine ⟨A, ?_, ?_⟩
    · intro x y
      obtain ⟨dx, rfl⟩ := hT_surj x
      obtain ⟨dy, rfl⟩ := hT_surj y
      rw [hAT dx, hAT dy]
      exact hpair dx dy
    · intro i
      rw [← hT_ind i, hAT (ind i), hS_ind i]
  · rintro ⟨A, hA, hv⟩ i j _
    unfold edgeD
    rw [hv i, hv j]
    exact hA (X i) (X j)

end Sphere.Work.M567
