import SphereWork.M730.Tail
import SphereWork.M730.Tables

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


variable {g : Chart} {v : ℝ} {n : ℕ}

private theorem bottom_case (hg : g.Valid) (hp : g.Pos) (hv : g.Chosen 0.265)
    (hm : 0.280 < maxDot g.pts) (ho : NotMid g) (hn : 5 ≤ n) :
    shiftSum (antiprism 0.265) n ≤ shiftSum g.pts n := by
  have hl : g.H ≤ 0.265 ∨ g.InZone 0.265 .core := by
    rcases le_total g.H 0.265 with h|h
    · exact Or.inl h
    · have hu := hv.upper.resolve_left (by norm_num)
      exact Or.inr ⟨sub_nonneg.mpr h,hu.trans (min_le_left _ _)⟩
  have h₀ : val5 26500 = 0.265 := by norm_num [val5,dec]
  have hb := hv.band
  rcases le_total n 50 with ha|ha
  · have hc : Panel.Contains ⟨26500,26500,5,50⟩ 0.265 n :=
      ⟨h₀.le,h₀.ge,hn,.inr ha⟩
    rcases hl with hh|hz
    · rcases le_total g.t 0.5 with ht|ht
      · have h : Region .cold g 0.265 n :=
          ⟨hg,hp,hv,ho,⟨rfl,hh⟩,by simp,fun _ => ht,by simp [Mode.short]⟩
        exact full_score (m := .cold) hg hb (by omega) rfl (coldCovered h hc)
      · have h : Region .near g 0.265 n :=
          ⟨hg,hp,hv,ho,⟨rfl,hh,by linarith⟩,by simp,by simp,by simp [Mode.short]⟩
        exact full_score (m := .near) hg hb (by omega) rfl (nearCovered h hc)
    · have h : Region .floor g 0.265 n :=
        ⟨hg,hp,hv,ho,hz,by simp,by simp,by simp [Mode.short]⟩
      exact full_score (m := .floor) hg hb (by omega) rfl (floorCovered h hc)
  · have hc : Panel.Contains ⟨26500,26500,50,50⟩ 0.265 50 :=
      ⟨h₀.le,h₀.ge,le_rfl,.inr le_rfl⟩
    rcases hl with hh|hz
    · have h : Region .lower g 0.265 50 :=
        ⟨hg,hp,hv,ho,⟨rfl,hh⟩,by simp,by simp,fun _ => rfl⟩
      exact Bottom.all (m := .lower) hg hp hm rfl (lowerCovered h hc) ha
    · have h : Region .start g 0.265 50 :=
        ⟨hg,hp,hv,ho,hz,by simp,by simp,fun _ => rfl⟩
      exact Bottom.all (m := .start) hg hp hm rfl (startCovered h hc) ha

private theorem upper_case (hg : g.Valid) (hp : g.Pos) (hv : g.Chosen (1/3))
    (ho : NotMid g) (hn : 5 ≤ n) (hh : g.cut₀ ≤ g.H-1/3) :
    shiftSum (antiprism (1/3)) n ≤ shiftSum g.pts n := by
  have hc : Panel.Contains ⟨33333,33334,5,0⟩ (1/3) n :=
    ⟨by norm_num [val5,dec],by norm_num [val5,dec],hn,.inl rfl⟩
  rcases le_total (g.H-1/3) 0.015 with hl|hl
  · have h : Region .high g (1/3) n :=
      ⟨hg,hp,hv,ho,⟨rfl,hh,hl⟩,by simp,by simp,by simp [Mode.short]⟩
    exact full_score (m := .high) hg hv.band (by omega) rfl (highCovered h hc)
  · have h₁ : 2*g.cut₀ ≤ g.H-1/3 := by linarith [hg.cut_hi]
    have h : Region .far g (1/3) n :=
      ⟨hg,hp,hv,ho,⟨rfl,h₁⟩,by simp,by simp,by simp [Mode.short]⟩
    exact full_score (m := .far) hg hv.band (by omega) rfl (farCovered h hc)

theorem compare_at (hg : g.Valid) (hp : g.Pos) (hv : g.Chosen v)
    (hm : 0.280 < maxDot g.pts) (ho : NotMid g) (hn : 5 ≤ n) :
    shiftSum (antiprism v) n ≤ shiftSum g.pts n := by
  rcases eq_or_lt_of_le hv.band.lo with he|he
  · subst v
    exact bottom_case hg hp hv hm ho hn
  rcases le_or_gt (g.H-v) g.cut₀ with hh|hh
  · have hz : g.InZone v .core := ⟨hv.nonneg_or_floor.resolve_right he.ne',hh⟩
    have h : Region .run g v n := ⟨hg,hp,hv,ho,hz,fun _ => he,by simp,by simp [Mode.short]⟩
    have hc : Panel.Contains ⟨26500,33334,5,0⟩ v n := by
      refine ⟨?_,?_,hn,.inl rfl⟩
      · exact le_trans (by norm_num [val5,dec]) hv.band.lo
      · exact hv.band.hi.trans (by norm_num [val5,dec])
    exact full_score (m := .run) hg hv.band (by omega) rfl (runCovered h hc)
  · have hu := hv.upper.resolve_right (fun t => hh.not_ge (t.trans (min_le_left _ _)))
    subst v
    exact upper_case hg hp hv ho hn hh.le

theorem comparison (hM428 : M428) (hg : g.Valid) (hc : Configuration g.pts)
    (hm : 0.280 < maxDot g.pts) (ho : NotMid g) : compareFromFive g.pts := by
  obtain ⟨v,hv⟩ := Chart.choose_height hg
  have ht := hM428 g.pts 0.265 v le_rfl (by norm_num) hv.star
  dsimp only at ht
  rw [min_eq_right hv.band.hi,max_eq_right hv.band.lo] at ht
  refine ⟨min 0.325 v,le_min (by norm_num) hv.band.lo,min_le_left _ _,?_⟩
  intro n hn
  exact (ht.2 n hn).trans (compare_at hg (Chart.edge_pos hg hc) hv hm ho hn)

end MatrixBound

end Sphere.Proofs.M730Work
