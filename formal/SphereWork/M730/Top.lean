import SphereWork.M730.Powers

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
At the bottom endpoint the first two rows have a selected large edge.
Keep all sixteen edges with their multiplicities, so that in passing to
higher powers we can set apart just one occurrence of that edge.
-/

def sumOn (xs : List ℝ) (f : ℝ → ℝ) := (xs.map f).sum

theorem all_sum {f : ℝ → ℝ} {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    rw [sumOn,List.map_cons,List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem one_sum {f : ℝ → ℝ} {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ xs) : f x ≤ sumOn xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [sumOn,List.map_cons,List.sum_cons]
    have ht : ∀ y ∈ xs, 0 ≤ f y := fun y hy => h y (by simp [hy])
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_add_of_nonneg_right (all_sum ht)
    · exact (ih ht hx).trans (le_add_of_nonneg_left (h a (by simp)))

namespace ChartData
variable (g : Chart)

def rowA := [g.A1+g.wA1,g.A1+g.wA1,g.A1-g.wA1,g.A1-g.wA1,
  g.A2+g.wA2,g.A2-g.wA2,g.A3,g.A3]
def rowB := [g.B1+g.wB1,g.B1+g.wB1,g.B1-g.wB1,g.B1-g.wB1,
  g.B2+g.wB2,g.B2+g.wB2,g.B2-g.wB2,g.B2-g.wB2]
def topRows := rowA g ++ rowB g
def total (g : Chart) (n : ℕ) := sumOn (topRows g) (moment n)

theorem sumA (f : ℝ → ℝ) : sumOn (rowA g) f = 8*g.blockA f := by
  simp [sumOn,rowA,Chart.blockA,Chart.avg]
  ring

theorem sumB (f : ℝ → ℝ) : sumOn (rowB g) f = 8*g.blockB f := by
  simp [sumOn,rowB,Chart.blockB,Chart.avg]
  ring

theorem sumBoth (f : ℝ → ℝ) : sumOn (topRows g) f = 8*g.blockA f + 8*g.blockB f := by
  rw [← sumA,← sumB]
  simp [sumOn,topRows]

variable {g}

theorem posRows (h : g.Pos) : ∀ x ∈ topRows g, 0 ≤ x := by
  simp [topRows,rowA,rowB,h.a1p,h.a1n,h.a2p,h.a2n,h.a3,h.b1p,h.b1n,h.b2p,h.b2n]

theorem total_le (hg : g.Valid) (hp : g.Pos) (n : ℕ) : total g n ≤ shiftSum g.pts n := by
  have hc : 0 ≤ g.blockC (moment n) := by
    have h₁ := hp.c1
    have h₂ := hp.c2
    have h₃ := hp.c3
    unfold Chart.blockC moment
    positivity
  have hd : 0 ≤ g.blockD (moment n) := by
    have h₁ := hp.d1p
    have h₂ := hp.d1n
    have h₃ := hp.d2p
    have h₄ := hp.d2n
    unfold Chart.blockD Chart.avg moment
    positivity
  rw [total,sumBoth,grouped_shift hg]
  linarith

private theorem short_rows (hg : g.Valid) :
    g.C1 ≤ 1.28 ∧ g.C2 ≤ 1.28 ∧ g.C3 ≤ 1.28 ∧
    g.D1+g.wD1 ≤ 1.28 ∧ g.D1-g.wD1 ≤ 1.28 ∧
    g.D2+g.wD2 ≤ 1.28 ∧ g.D2-g.wD2 ≤ 1.28 := by
  have hc : |g.c| ≤ 0.694 := by rw [abs_le]; constructor <;> linarith [hg.ca_range.1.1,hg.ca_range.1.2]
  have ha : |g.a| ≤ 0.694 := by rw [abs_le]; constructor <;> linarith [hg.ca_range.2.1,hg.ca_range.2.2]
  have hb : |g.b| ≤ 0.614 := by rw [abs_le]; constructor <;> linarith [hg.blo,hg.bhi]
  have hs : |g.s| ≤ 0.924 := by rw [abs_of_nonneg hg.s0]; exact hg.s_range.2
  have hr : |g.r| ≤ 0.924 := by rw [abs_of_nonneg hg.r0]; exact hg.r_range.2
  have hm : |g.m| ≤ 0.661 := by rw [abs_le]; constructor <;> linarith [hg.mrange.1,hg.mrange.2]
  refine ⟨?_,?_,?_,?_⟩
  · unfold Chart.C1
    linarith only [sq_bound hc]
  · unfold Chart.C2
    linarith only [sq_bound ha,sq_bound hg.ha]
  · unfold Chart.C3
    linarith only [sq_bound hb,sq_bound hg.k0.le,sq_bound hg.l0]
  have h₁ : 0 ≤ g.b*g.c := mul_nonneg (by linarith [hg.blo]) (by linarith [hg.ca_range.1.1])
  have h₂ : 0 ≤ g.a*g.b := mul_nonneg (by linarith [hg.ca_range.2.1]) (by linarith [hg.blo])
  have h₃ := mul_nonneg (show 0 ≤ g.m by linarith [hg.mrange.1]) hg.s0
  have h₄ := mul_nonneg hg.r0 (show 0 ≤ g.u by linarith [hg.urange.1])
  have hc' := abs_le.mp (mul_bound hc hg.d0.le)
  have ha' := abs_le.mp (mul_bound ha hg.d0.le)
  have hm' := abs_le.mp (mul_bound hm hg.ha)
  have hs' := abs_le.mp (mul_bound hs hg.k0.le)
  have hr' := abs_le.mp (mul_bound hr hg.l0)
  have hh' := abs_le.mp (mul_bound hg.ha hg.k0.le)
  unfold Chart.D1 Chart.wD1 Chart.D2 Chart.wD2
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 600000 in
private theorem every_edge (hg : g.Valid) (h : ∀ x ∈ topRows g, x ≤ 1.28)
    (i j : Fin 8) (hij : i < j) : 1+⟪g.pts i,g.pts j⟫ ≤ 1.28 := by
  obtain ⟨hc₁,hc₂,hc₃,hd₁,hd₂,hd₃,hd₄⟩ := short_rows hg
  have ha : ∀ x ∈ rowA g, x ≤ 1.28 := fun x hx => h x (List.mem_append_left _ hx)
  have hb : ∀ x ∈ rowB g, x ≤ 1.28 := fun x hx => h x (List.mem_append_right _ hx)
  simp only [rowA,List.forall_mem_cons] at ha
  simp only [rowB,List.forall_mem_cons] at hb
  obtain ⟨a₁,_,a₂,_,a₃,a₄,a₅,_⟩ := ha
  obtain ⟨b₁,_,b₂,_,b₃,_,b₄,_⟩ := hb
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  · exact (Chart.edge01 hg).trans_le hc₁
  · exact (Chart.edge02 (g := g)).trans_le a₁
  · exact (Chart.edge03 (g := g)).trans_le a₁
  · exact (Chart.edge04 (g := g)).trans_le b₁
  · exact (Chart.edge05 (g := g)).trans_le b₁
  · exact (Chart.edge06 (g := g)).trans_le hd₂
  · exact (Chart.edge07 (g := g)).trans_le hd₂
  · exact (Chart.edge12 (g := g)).trans_le a₂
  · exact (Chart.edge13 (g := g)).trans_le a₂
  · exact (Chart.edge14 (g := g)).trans_le hd₁
  · exact (Chart.edge15 (g := g)).trans_le hd₁
  · exact (Chart.edge16 (g := g)).trans_le b₂
  · exact (Chart.edge17 (g := g)).trans_le b₂
  · exact (Chart.edge23 hg).trans_le hc₂
  · exact (Chart.edge24 (g := g)).trans_le b₃
  · exact (Chart.edge25 (g := g)).trans_le hd₃
  · exact (Chart.edge26 (g := g)).trans_le b₄
  · exact (Chart.edge27 (g := g)).trans_le hd₄
  · exact (Chart.edge34 (g := g)).trans_le hd₃
  · exact (Chart.edge35 (g := g)).trans_le b₃
  · exact (Chart.edge36 (g := g)).trans_le hd₄
  · exact (Chart.edge37 (g := g)).trans_le b₄
  · exact (Chart.edge45 hg).trans_le a₄
  · exact (Chart.edge46 hg).trans_le a₅
  · exact (Chart.edge47 hg).trans_le hc₃
  · exact (Chart.edge56 hg).trans_le hc₃
  · exact (Chart.edge57 hg).trans_le a₅
  · exact (Chart.edge67 hg).trans_le a₃

theorem exists_big (hg : g.Valid) (hm : 0.280 < maxDot g.pts) :
    ∃ x ∈ topRows g, 1.28 ≤ x := by
  by_contra! hx
  apply hm.not_ge
  apply csSup_le
  · exact ⟨_,0,1,by decide,rfl⟩
  · rintro _ ⟨i,j,hij,rfl⟩
    linarith only [every_edge hg (fun x h => (hx x h).le) i j hij]

end ChartData

end MatrixBound

end Sphere.Proofs.M730Work
