import SphereWork.M732.Links
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs.M732Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma dot_domain {X : Points 8} (hc : Configuration X) (hm : MaxLe X 0.280)
    {i j : Fin 8} (hij : i < j) : ⟪X i,X j⟫ ∈ Set.Icc (-1 : ℝ) (7/25) := by
  have hl := abs_real_inner_le_norm (X i) (X j)
  rw [hc.2,hc.2,mul_one] at hl
  have hu := hm i j hij
  norm_num at hu
  exact ⟨(abs_le.mp hl).1,hu⟩

namespace Trial

variable {t : Trial}

private lemma pairOk {p : Pulse} {a b c d : Fin 8}
    (hc : Configuration t.cloud) (hm : MaxLe t.cloud 0.280)
    (ha : t.Link a b p true) (hb : t.Link c d p false)
    (h : a < b) (k : c < d) : p.Ok := by
  have hx : 1+⟪t.cloud a,t.cloud b⟫ = p.v+p.w := ha.arg
  have hy : 1+⟪t.cloud c,t.cloud d⟫ = p.v-p.w := hb.arg
  obtain ⟨hl,hu⟩ := dot_domain hc hm h
  obtain ⟨kl,ku⟩ := dot_domain hc hm k
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [hx,hy,hl,kl]
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [hx,hy,hu,ku]

private lemma unitOk {p : Pulse} {a b : Fin 8}
    (hc : Configuration t.cloud) (hm : MaxLe t.cloud 0.280)
    (ha : t.Link a b p true) (h : a < b) (hw : p.w = 0) : p.Ok := by
  have hx : 1+⟪t.cloud a,t.cloud b⟫ = p.v+p.w := ha.arg
  obtain ⟨hl,hu⟩ := dot_domain hc hm h
  unfold Pulse.Ok Pulse.Sound
  rw [hw,abs_zero]
  constructor <;> linarith only [hx,hw,hl,hu]

lemma admissible (hc : Configuration t.cloud) (hm : MaxLe t.cloud 0.280) :
    t.Admissible := by
  constructor
  · exact pairOk hc hm t.edge02 t.edge12 (by decide) (by decide)
  · exact pairOk hc hm t.edge67 t.edge45 (by decide) (by decide)
  · exact unitOk hc hm t.edge46 (by decide) rfl
  · exact pairOk hc hm t.edge04 t.edge16 (by decide) (by decide)
  · exact pairOk hc hm t.edge24 t.edge26 (by decide) (by decide)
  · exact unitOk hc hm t.edge01 (by decide) rfl
  · exact unitOk hc hm t.edge23 (by decide) rfl
  · exact unitOk hc hm t.edge47 (by decide) rfl
  · exact pairOk hc hm t.edge14 t.edge06 (by decide) (by decide)
  · exact pairOk hc hm t.edge25 t.edge27 (by decide) (by decide)

def term (t : Trial) (n : ℕ) (i j : Fin 8) :=
  (1+⟪t.cloud i,t.cloud j⟫)^n * edgeD t.cloud t.velocity i j

lemma Link.term_eq {i j : Fin 8} {p : Pulse} {s : Bool} (h : t.Link i j p s) (n : ℕ) :
    t.term n i j = (if s then p.v+p.w else p.v-p.w)^n *
      (if s then p.L+(p.w+p.D) else p.L-(p.w+p.D)) := by rw [term,h.arg,h.val]

private lemma enumerate (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 + f 2 3 +
      f 2 4 + f 2 5 + f 2 6 + f 2 7 + f 3 4 + f 3 5 + f 3 6 +
      f 3 7 + f 4 5 + f 4 6 + f 4 7 + f 5 6 + f 5 7 + f 6 7 := by
  simp only [Finset.sum_filter,Fin.sum_univ_eight]
  norm_num
  ring

set_option maxHeartbeats 2000000 in
lemma powerD (t : Trial) (n : ℕ) : edgePowerD t.cloud t.velocity n = t.moment n := by
  change (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), t.term n i j) = _
  rw [enumerate]
  rw [t.edge01.term_eq,t.edge02.term_eq,t.edge03.term_eq,t.edge04.term_eq,
    t.edge05.term_eq,t.edge06.term_eq,t.edge07.term_eq,t.edge12.term_eq,
    t.edge13.term_eq,t.edge14.term_eq,t.edge15.term_eq,t.edge16.term_eq,
    t.edge17.term_eq,t.edge23.term_eq,t.edge24.term_eq,t.edge25.term_eq,
    t.edge26.term_eq,t.edge27.term_eq,t.edge34.term_eq,t.edge35.term_eq,
    t.edge36.term_eq,t.edge37.term_eq,t.edge45.term_eq,t.edge46.term_eq,
    t.edge47.term_eq,t.edge56.term_eq,t.edge57.term_eq,t.edge67.term_eq]
  simp only [moment,Pulse.total_eq,ite_true,Bool.false_eq_true,ite_false,
    show t.p2.w = 0 from rfl,show t.p2.D = 0 from rfl,
    show t.p5.w = 0 from rfl,show t.p5.D = 0 from rfl,
    show t.p6.w = 0 from rfl,show t.p6.D = 0 from rfl,
    show t.p7.w = 0 from rfl,show t.p7.D = 0 from rfl]
  ring

end Trial

end Sphere.Proofs.M732Work
