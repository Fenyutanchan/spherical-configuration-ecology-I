import SphereWork.M732.Remainder
import SphereWork.M732.Pairing
import SphereWork.M732.Realize

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma spectrum_positive (hM401 : M401) {f : ℝ → ℝ} (hf : Spectrum f) (t : Trial)
    (hc : Configuration t.cloud) (hm : MaxLe t.cloud 0.280)
    (hn : ∀ n, 0 ≤ t.moment n) (hp : 0 < t.moment 1) :
    0 < firstVar f t.cloud t.velocity := by
  obtain ⟨c,hc₀,hs⟩ := hM401 f hf
  let w := fun n : ℕ => ((n : ℝ)+1)*c (n+1)
  have hw (n : ℕ) : 0 < w n := mul_pos (by positivity) (hc₀ _ (by omega))
  have hedge (i j : Fin 8) (hij : i < j) :
      HasSum (fun n => w n*(1+⟪t.cloud i,t.cloud j⟫)^n*edgeD t.cloud t.velocity i j)
        (deriv f ⟪t.cloud i,t.cloud j⟫ * edgeD t.cloud t.velocity i j) := by
    have h := dot_domain hc hm hij
    have hh : ⟪t.cloud i,t.cloud j⟫ ∈ Set.Ico (-1 : ℝ) 1 :=
      ⟨h.1,h.2.trans_lt (by norm_num)⟩
    exact (hs _ hh).2.mul_right _
  have hall : HasSum (fun n => w n*t.moment n) (firstVar f t.cloud t.velocity) := by
    simp_rw [← t.powerD,edgePowerD,dGram,Finset.mul_sum,← mul_assoc]
    unfold firstVar
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j hj
    exact hedge i j (Finset.mem_filter.mp hj).2
  rw [← hall.tsum_eq]
  exact hall.summable.tsum_pos (fun n => mul_nonneg (hw n).le (hn n)) 1 (mul_pos (hw 1) hp)

lemma checked_moments {p : Pose} {b : Box} {v : Rates} (hd : p.dir.Active) (hb : b.Contains p)
    (hv : check b v = true) (h : (v.trial p).Admissible) :
    (∀ n, 0 ≤ (v.trial p).moment n) ∧ 0 < (v.trial p).moment 1 := by
  obtain ⟨q,hq⟩ := Geo.matches_box hb
  simp only [check,Bool.and_eq_true] at hv
  obtain ⟨hi,hj⟩ := Geo.finite_pos hq h hd hv.2
  have h₁ : 0 < (v.trial p).moment 1 := by
    rw [Trial.moment_one]
    exact mul_pos (by norm_num) hi
  refine ⟨?_,h₁⟩
  intro n
  by_cases h₀ : n = 0
  · rw [h₀,Trial.moment_zero]
    positivity
  by_cases ha : n = 1
  · rw [ha];exact h₁.le
  rcases lt_or_ge n 32 with hn|hn
  · exact (hj n (by omega) hn).le
  · exact high_nonneg hq h hd hv.1.1 hv.1.2 hn

lemma rigid (hM401 : M401) (cert : Cover Box.start) {f : ℝ → ℝ} {p : Pose}
    (hf : Spectrum f) (hc : Configuration p.cloud) (hm : MaxLe p.cloud 0.280)
    (hs : mirrorCritical8 f p.cloud) :
    p.h = 0 ∧ p.k = 0 ∧ p.d = 0 := by
  by_contra hn
  have hd : p.dir.Active := hn
  obtain ⟨b,v,hb,hv⟩ := cert.witness (Box.initial p)
  let t := v.trial p
  have ht : t.Admissible := Trial.admissible hc hm
  obtain ⟨hall,hpos⟩ := checked_moments hd hb hv ht
  have hp := spectrum_positive hM401 hf t hc hm hall hpos
  exact hp.ne' (hs t.velocity t.tangent (t.paired hc))

end Sphere.Proofs.M732Work
