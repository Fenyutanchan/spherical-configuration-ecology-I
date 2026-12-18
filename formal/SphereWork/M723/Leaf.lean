import SphereWork.M723.Tree

/-!
# M723：叶的公共层

`Hyp ω` 汇集角域（`fourAngles` 的七角形式）、构型与前三条边界；`Concl ω` 是 M723 的三种结论。
二十八条边按 `(i,j)`, `i<j` 字典序编号，`epair e` 给出第 `e` 条边。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks
open scoped RealInnerProductSpace

/-- 角域 `θ = 1036/1024`。 -/
def θd : ℝ := 1036 / 1024

/-- 点的假设：角域、构型与前三条边界。 -/
def Hyp (ω : Fin 7 → ℝ) : Prop :=
  θd / 2 ≤ ω 0 ∧ ω 0 ≤ ω 1 ∧ ω 1 ≤ π / 2 ∧
  θd / 2 ≤ ω 2 ∧ ω 2 ≤ π - 3 * θd / 2 ∧ θd / 2 ≤ ω 3 ∧ ω 3 ≤ π - 3 * θd / 2 ∧
  ω 2 + ω 3 + |ω 5| ≤ π - θd ∧ 0 ≤ ω 4 ∧ ω 4 ≤ ω 2 ∧ |ω 6| ≤ π ∧
  Configuration (angOf ω).pts ∧ topEdgeLimits (angOf ω).pts

/-- M723 的三种结论。 -/
def Concl (ω : Fin 7 → ℝ) : Prop :=
  fourCriticalRegion (cos (ω 0)) (cos (ω 1)) (cos (ω 2)) (cos (ω 3)) (ω 4) (angOf ω).y (angOf ω).z ∨
  compareFromFive (angOf ω).pts ∨
  (cubeNeighborhood (cos (ω 0)) (cos (ω 1)) (cos (ω 2)) (cos (ω 3)) (ω 4) (angOf ω).y (angOf ω).z ∧
   ∀ n : ℕ, 5 ≤ n → n < 64 →
     shiftSum (antiprism (max 0.282 (innerHeight (angOf ω).pts))) n ≤ shiftSum (angOf ω).pts n)

lemma θd_pos : (0 : ℝ) < θd := by norm_num [θd]

lemma hyp_range {ω : Fin 7 → ℝ} (h : Hyp ω) : (angOf ω).Range := by
  obtain ⟨h0, h01, h1, h2, h2', h3, h3', -⟩ := h
  have := θd_pos; have := pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [angOf] <;> linarith

/-- 第 `i < j` 条边的内积等于所在组的值。 -/
lemma ip_at {ω : Fin 7 → ℝ} (h : Hyp ω) (i j : Fin 8) (hij : i < j) :
    ⟪(angOf ω).pts i, (angOf ω).pts j⟫ = (angOf ω).tg (grp i j) :=
  ip_grp _ (hyp_range h) i j hij

/-- 第 `e` 条边。 -/
def epair (e : ℕ) : Fin 8 × Fin 8 :=
  match e with
    | 0 => (0, 1)
    | 1 => (0, 2)
    | 2 => (0, 3)
    | 3 => (0, 4)
    | 4 => (0, 5)
    | 5 => (0, 6)
    | 6 => (0, 7)
    | 7 => (1, 2)
    | 8 => (1, 3)
    | 9 => (1, 4)
    | 10 => (1, 5)
    | 11 => (1, 6)
    | 12 => (1, 7)
    | 13 => (2, 3)
    | 14 => (2, 4)
    | 15 => (2, 5)
    | 16 => (2, 6)
    | 17 => (2, 7)
    | 18 => (3, 4)
    | 19 => (3, 5)
    | 20 => (3, 6)
    | 21 => (3, 7)
    | 22 => (4, 5)
    | 23 => (4, 6)
    | 24 => (4, 7)
    | 25 => (5, 6)
    | 26 => (5, 7)
    | 27 => (6, 7)
    | _ => (0, 1)

lemma epair_spec (e : ℕ) (he : e < 28) :
    (epair e).1 < (epair e).2 ∧ EG.getD e 0 = ((grp (epair e).1 (epair e).2 : Fin 18) : ℕ) := by
  interval_cases e <;> decide

lemma epair_inj (e f : ℕ) (he : e < 28) (hf : f < 28) (hef : e ≠ f) : epair e ≠ epair f := by
  interval_cases e <;> interval_cases f <;> first | (exfalso; exact hef rfl) | decide

/-- 单条边的上界。 -/
lemma one_edge {X : Points 8} (hT : topEdgeLimits X) {i j : Fin 8} (hij : i < j) : ⟪X i, X j⟫ < 0.53 :=
  hT.1 i j hij

/-- 两条不同边之和的上界。 -/
lemma two_edges {X : Points 8} (hT : topEdgeLimits X) {e f : ℕ} (he : e < 28) (hf : f < 28) (hef : e ≠ f) :
    ⟪X (epair e).1, X (epair e).2⟫ + ⟪X (epair f).1, X (epair f).2⟫ < 2 * 0.485 := by
  have hne := epair_inj e f he hf hef
  have h := (hT.2 {epair e, epair f} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (epair_spec e he).1
    · exact (epair_spec f hf).1)).1 (Finset.card_pair hne)
  rwa [Finset.sum_pair hne] at h

/-- 三条不同边之和的上界。 -/
lemma three_edges {X : Points 8} (hT : topEdgeLimits X) {e f g : ℕ} (he : e < 28) (hf : f < 28)
    (hg : g < 28) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ⟪X (epair e).1, X (epair e).2⟫ + ⟪X (epair f).1, X (epair f).2⟫ + ⟪X (epair g).1, X (epair g).2⟫ <
      3 * 0.465 := by
  have h1 := epair_inj e f he hf hef; have h2 := epair_inj e g he hg heg; have h3 := epair_inj f g hf hg hfg
  have hcard : ({epair e, epair f, epair g} : Finset (Fin 8 × Fin 8)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have h := (hT.2 {epair e, epair f, epair g} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (epair_spec e he).1
    · exact (epair_spec f hf).1
    · exact (epair_spec g hg).1)).2 hcard
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3] at h
  linarith

end Sphere.Work.M723
