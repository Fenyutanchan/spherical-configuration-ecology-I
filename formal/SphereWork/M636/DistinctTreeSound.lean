import SphereWork.M636.DistinctLeafSound

namespace Sphere.Work.M636

def BoxValid (b : QBox) : Prop := AxisValid b.x ∧ AxisValid b.y ∧ AxisValid b.z

theorem qHalf_valid (r : Bool) (b : QInterval) (h : AxisValid b) : AxisValid (qHalf r b) := by
  rcases h with ⟨h₀,h₁,h₂⟩
  cases r <;> simp only [AxisValid, qHalf, Bool.false_eq_true, ↓reduceIte, qMid] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem physical_qHalf (r : Bool) (b : QInterval) (t : ℝ) :
    physical (qHalf r b) t = physical b (subparam r t) := by
  cases r <;> simp [physical,qHalf,qMid,subparam] <;> push_cast <;> ring

theorem subparam_cover (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    ∃ (r : Bool) (t' : ℝ), 0 ≤ t' ∧ t' ≤ 1 ∧ subparam r t' = t := by
  by_cases h : t ≤ 1/2
  · exact ⟨false,2*t,by linarith,by linarith,by simp [subparam] <;> ring⟩
  · exact ⟨true,2*t-1,by linarith,by linarith,by simp [subparam] <;> ring⟩

theorem dcTensor_congr_le (x y z : ℝ) (a d : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ i ≤ 7, ∀ j ≤ 7, ∀ k ≤ 7, a i j k = d i j k) :
    dcTensor x y z 7 7 7 a = dcTensor x y z 7 7 7 d := by
  unfold dcTensor
  apply dc_congr
  intro i hi
  apply dc_congr
  intro j hj
  apply dc_congr
  intro k hk
  exact h _ (by omega) _ (by omega) _ (by omega)

@[irreducible] noncomputable def evalT8 (A : T8) (x y z : ℝ) : ℝ :=
   dcTensor x y z 7 7 7 (castTensor A.tensor)

def BoxConclusion (b : QBox) (A D : T8) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    physical b.x x ≤ physical b.y y → physical b.y y ≤ physical b.z z →
    0 ≤ evalT8 D x y z →
    evalT8 A x y z ≤ (alphaRat : ℝ)*(fixedScale : ℝ)*
      (coulombDot (physical b.x x) + coulombDot (physical b.y y) + coulombDot (physical b.z z))

set_option maxHeartbeats 1200000 in
theorem determinant_cut_impossible (D : T8) (h : determinantCut D = true)
    (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : evalT8 D x y z < 0 := by
  unfold determinantCut at h
  have hc := of_decide_eq_true h
  have hC : ∀ i ≤ 7, ∀ j ≤ 7, ∀ k ≤ 7, castTensor D.tensor i j k ≤ (-1 : ℝ) := by
    intro i hi j hj k hk
    simp only [castTensor, T8.tensor, show i < 8 by omega, show j < 8 by omega,
      show k < 8 by omega, ↓reduceDIte]
    have hh := hc ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
    exact_mod_cast (show D.coeff ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ≤ -1 by omega)
  have hh : evalT8 D x y z ≤ (-1 : ℝ) := by
    unfold evalT8
    simpa only [zero_mul,add_zero] using
      tensorLeaf_upper x y z (-1) 0 0 0 0 0 (castTensor D.tensor)
        hx0 hx1 hy0 hy1 hz0 hz1 (by simpa only [zero_mul,add_zero] using hC)
  exact lt_of_le_of_lt hh (by norm_num)

set_option maxHeartbeats 1200000 in
theorem direct_cut_sound (b : QBox) (A D : T8) (hb : BoxValid b)
    (h : (sortedCut b || determinantCut D || tangentCut b A) = true) :
    BoxConclusion b A D := by
  intro x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hxy hyz hd
  simp only [Bool.or_eq_true] at h
  rcases h with (hs | hd' ) | ht
  · exfalso
    unfold sortedCut at hs
    have hh := of_decide_eq_true hs
    rcases hh with hh | hh
    · have hh' : (b.y.2 : ℝ) < (b.x.1 : ℝ) := by exact_mod_cast hh
      linarith [(physical_bounds b.x hb.1 x hx₀ hx₁).1, (physical_bounds b.y hb.2.1 y hy₀ hy₁).2]
    · have hh' : (b.z.2 : ℝ) < (b.y.1 : ℝ) := by exact_mod_cast hh
      linarith [(physical_bounds b.y hb.2.1 y hy₀ hy₁).1, (physical_bounds b.z hb.2.2 z hz₀ hz₁).2]
  · exfalso
    have H : evalT8 D x y z < 0 := determinant_cut_impossible D hd' x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁
    exact (not_lt_of_ge hd) H
  · unfold evalT8
    exact leaf_check_sound b A ht hb.1 hb.2.1 hb.2.2 x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁

theorem evalT8_xsplit (A : T8) (r : Bool) (x y z : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    evalT8 A (subparam r x) y z ≤ evalT8 (A.xsplit r) x y z := by
  unfold evalT8
  apply (dcTensor_splitX r x y z 7 7 7 A.tensor hx₀ hx₁ hy₀ hy₁ hz₀ hz₁).trans_eq
  apply dcTensor_congr_le
  intro i hi j hj k hk
  exact congrArg (fun t : ℤ => (t : ℝ)) (T8.xsplit_spec A r i j k (by omega) (by omega) (by omega)).symm

theorem glue_x (b : QBox) (A D : T8)
    (h : ∀ r, BoxConclusion {b with x := qHalf r b.x} (A.xsplit r) (D.xsplit r)) :
    BoxConclusion b A D := by
  intro x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hxy hyz hd
  obtain ⟨r,t,ht₀,ht₁,e⟩ := subparam_cover x hx₀ hx₁
  have hA := evalT8_xsplit A r t y z ht₀ ht₁ hy₀ hy₁ hz₀ hz₁
  have hD := evalT8_xsplit D r t y z ht₀ ht₁ hy₀ hy₁ hz₀ hz₁
  rw [e] at hA hD
  apply hA.trans
  have equ : physical (qHalf r b.x) t = physical b.x x := by rw [physical_qHalf,e]
  simpa only [equ] using h r t y z ht₀ ht₁ hy₀ hy₁ hz₀ hz₁
    (by simpa only [equ] using hxy) (by simpa only [equ] using hyz) (hd.trans hD)

theorem evalT8_ysplit (A : T8) (r : Bool) (x y z : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    evalT8 A x (subparam r y) z ≤ evalT8 (A.ysplit r) x y z := by
  unfold evalT8
  apply (dcTensor_splitY r x y z 7 7 7 A.tensor hx₀ hx₁ hy₀ hy₁ hz₀ hz₁).trans_eq
  apply dcTensor_congr_le
  intro i hi j hj k hk
  exact congrArg (fun t : ℤ => (t : ℝ)) (T8.ysplit_spec A r i j k (by omega) (by omega) (by omega)).symm

theorem glue_y (b : QBox) (A D : T8)
    (h : ∀ r, BoxConclusion {b with y := qHalf r b.y} (A.ysplit r) (D.ysplit r)) :
    BoxConclusion b A D := by
  intro x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hxy hyz hd
  obtain ⟨r,t,ht₀,ht₁,e⟩ := subparam_cover y hy₀ hy₁
  have hA := evalT8_ysplit A r x t z hx₀ hx₁ ht₀ ht₁ hz₀ hz₁
  have hD := evalT8_ysplit D r x t z hx₀ hx₁ ht₀ ht₁ hz₀ hz₁
  rw [e] at hA hD
  apply hA.trans
  have equ : physical (qHalf r b.y) t = physical b.y y := by rw [physical_qHalf,e]
  simpa only [equ] using h r x t z hx₀ hx₁ ht₀ ht₁ hz₀ hz₁
    (by simpa only [equ] using hxy) (by simpa only [equ] using hyz) (hd.trans hD)

theorem evalT8_zsplit (A : T8) (r : Bool) (x y z : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    evalT8 A x y (subparam r z) ≤ evalT8 (A.zsplit r) x y z := by
  unfold evalT8
  apply (dcTensor_splitZ r x y z 7 7 7 A.tensor hx₀ hx₁ hy₀ hy₁ hz₀ hz₁).trans_eq
  apply dcTensor_congr_le
  intro i hi j hj k hk
  exact congrArg (fun t : ℤ => (t : ℝ)) (T8.zsplit_spec A r i j k (by omega) (by omega) (by omega)).symm

theorem glue_z (b : QBox) (A D : T8)
    (h : ∀ r, BoxConclusion {b with z := qHalf r b.z} (A.zsplit r) (D.zsplit r)) :
    BoxConclusion b A D := by
  intro x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hxy hyz hd
  obtain ⟨r,t,ht₀,ht₁,e⟩ := subparam_cover z hz₀ hz₁
  have hA := evalT8_zsplit A r x y t hx₀ hx₁ hy₀ hy₁ ht₀ ht₁
  have hD := evalT8_zsplit D r x y t hx₀ hx₁ hy₀ hy₁ ht₀ ht₁
  rw [e] at hA hD
  apply hA.trans
  have equ : physical (qHalf r b.z) t = physical b.z z := by rw [physical_qHalf,e]
  simpa only [equ] using h r x y t hx₀ hx₁ hy₀ hy₁ ht₀ ht₁
    (by simpa only [equ] using hxy) (by simpa only [equ] using hyz) (hd.trans hD)

theorem checkDistinctCert_sound (n depth : ℕ) (b : QBox) (A D : T8)
    (hb : BoxValid b) (h : checkDistinctCert n depth b A D = true) :
    BoxConclusion b A D := by
  induction n generalizing depth b A D with
  | zero => exact direct_cut_sound b A D hb h
  | succ n ih =>
    rw [checkDistinctCert] at h
    split at h
    · rename_i ht
      exact direct_cut_sound b A D hb ht
    · simp only [Bool.and_eq_true] at h
      have hc := h
      have step (r : Bool) : checkDistinctCert n (depth+1) (halfBox (depth%3) r b)
          (halfTensor (depth%3) r A) (halfTensor (depth%3) r D) = true := by
        cases r
        · exact hc.1
        · exact hc.2
      have ax : depth%3 = 0 ∨ depth%3 = 1 ∨ depth%3 = 2 := by omega
      rcases ax with ax | ax | ax
      · apply glue_x b A D
        intro r
        have hh := step r
        rw [ax] at hh
        exact ih _ _ _ _ ⟨qHalf_valid r b.x hb.1,hb.2⟩ hh
      · apply glue_y b A D
        intro r
        have hh := step r
        rw [ax] at hh
        exact ih _ _ _ _ ⟨hb.1,qHalf_valid r b.y hb.2.1,hb.2.2⟩ hh
      · apply glue_z b A D
        intro r
        have hh := step r
        rw [ax] at hh
        exact ih _ _ _ _ ⟨hb.1,hb.2.1,qHalf_valid r b.z hb.2.2⟩ hh

end Sphere.Work.M636
