import SphereWork.M723.CubeSp
import SphereWork.M723.Path

/-!
# M723：证书树的可靠性与根盒

`Sound s`：盒 `s` 中满足 `Hyp` 的点都满足 `Concl`。`check_sound` 对证书树归纳；分片之上的骨架用
`node_sound` 与反序路径 `stR`（`stR ((j, b) :: P) = (stR P).split j b`）拼接。根盒包含整个角域。
-/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723
open Real Sphere.Tasks G

/-- 盒上的结论。 -/
def Sound (s : St) : Prop := ∀ ω : Fin 7 → ℝ, InBox (ctrOf s) ω → Hyp ω → Concl ω

lemma not_beq {e f : ℕ} (h : (!(Nat.beq e f)) = true) : e ≠ f := by
  intro he; subst he
  rw [Nat.beq_refl] at h; exact absurd h (by decide)

section
variable (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) (hM432 : M432)
include hM428 hM429 hM430 hM431 hM432

/-- 叶判据的可靠性。 -/
theorem leaf_sound {x : Lf} {s : St} (hv : Valid s) (h : leafOK x s = true) : Sound s := by
  intro ω hb hh
  cases x with
  | ex => exact (ex1_sound h hb hh).elim
  | top g =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact (top_sound hM432 hv h.1 h.2 hb hh).elim
  | two e f =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hρ, hef⟩, he⟩, hf⟩, pe⟩, pf⟩, hs⟩ := h
    exact (two_sound hM432 hv hρ (not_beq hef) (blt_true.mp he) (blt_true.mp hf) (ble_true.mp pe)
      (ble_true.mp pf) (ble_true.mp hs) hb hh).elim
  | three e f g =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hρ, hef⟩, heg⟩, hfg⟩, he⟩, hf⟩, hg⟩, pe⟩, pf⟩, pg⟩, hs⟩ := h
    exact (three_sound hM432 hv hρ (not_beq hef) (not_beq heg) (not_beq hfg) (blt_true.mp he)
      (blt_true.mp hf) (blt_true.mp hg) (ble_true.mp pe) (ble_true.mp pf) (ble_true.mp pg)
      (ble_true.mp hs) hb hh).elim
  | spA =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact (spA_sound hv h.1 h.2 hb hh).elim
  | spB =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact (spB_sound hv h.1 h.2 hb hh).elim
  | sm =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact Or.inl (k3_sound hv h.1 h.2 hb hh)
  | lg =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact Or.inl (k3_sound hv h.1 h.2 hb hh)
  | cmp t d =>
    simp only [leafOK, Bool.and_eq_true] at h
    exact Or.inr (Or.inl (cmp_sound hM428 hM429 hM430 hM431 hM432 hv h.1 h.2 hb hh))
  | cube t d =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨hc, hn⟩ := cube_cmp_sound hM430 hM431 hM432 hv h.1 h.2 hb hh
    exact Or.inr (Or.inr ⟨cube_sound hv h.1 hc hb hh, hn⟩)

/-- 证书树的可靠性。 -/
theorem check_sound : ∀ (t : Tr) (s : St), Valid s → check t s = true → Sound s
  | .lf x, s, hv, h => leaf_sound hM428 hM429 hM430 hM431 hM432 hv h
  | .n j l r, s, hv, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hj, hk⟩, hcr⟩, hsr⟩, hc⟩, hl⟩, hr⟩ := h
    have hj' := blt_true.mp hj
    have hk' := blt_true.mp hk
    have hcr' := ble_true.mp hcr
    have hsr' := ble_true.mp hsr
    have hc' := ble_true.mp hc
    intro ω hb hh
    rcases box_split hj' hk' hc' hb with hb' | hb'
    · exact check_sound l _ (valid_split hv hj' hk' hcr' hsr' hc' false) hl ω hb' hh
    · exact check_sound r _ (valid_split hv hj' hk' hcr' hsr' hc' true) hr ω hb' hh

end

/-! ## 骨架 -/

/-- 节点的二分条件。 -/
def nodeOK (s : St) (j : ℕ) : Bool :=
  Nat.blt j 7 && Nat.blt (s.get j).k 15 && Nat.ble (s.get j).cr 1048576 &&
    Nat.ble (s.get j).sr 1048576 && Nat.ble (rad j (Nat.add (s.get j).k 1)) (s.get j).c

theorem node_sound {s : St} {j : ℕ} (hn : nodeOK s j = true)
    (hl : Valid (s.split j false) → Sound (s.split j false))
    (hr : Valid (s.split j true) → Sound (s.split j true)) (hv : Valid s) : Sound s := by
  simp only [nodeOK, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨hj, hk⟩, hcr⟩, hsr⟩, hc⟩ := hn
  have hj' := blt_true.mp hj
  have hk' := blt_true.mp hk
  have hcr' := ble_true.mp hcr
  have hsr' := ble_true.mp hsr
  have hc' := ble_true.mp hc
  intro ω hb hh
  rcases box_split hj' hk' hc' hb with hb' | hb'
  · exact hl (valid_split hv hj' hk' hcr' hsr' hc' false) ω hb' hh
  · exact hr (valid_split hv hj' hk' hcr' hsr' hc' true) ω hb' hh

/-- 骨架节点：子盒用反序路径表示。 -/
theorem node_path {P : List (ℕ × Bool)} {j : ℕ} (hn : nodeOK (stR P) j = true)
    (hl : Valid (stR ((j, false) :: P)) → Sound (stR ((j, false) :: P)))
    (hr : Valid (stR ((j, true) :: P)) → Sound (stR ((j, true) :: P))) :
    Valid (stR P) → Sound (stR P) :=
  node_sound hn hl hr

/-! ## 根盒包含角域 -/

lemma root_r (j : Fin 7) : (ctrOf root).r j = (Rr j : ℝ) / 4096 := by
  simp only [ctrOf]; rw [root_get_k, rad_real j 0 (by norm_num)]; norm_num

theorem root_box {ω : Fin 7 → ℝ} (hh : Hyp ω) : InBox (ctrOf root) ω := by
  obtain ⟨h0, h01, h1, h2, h2', h3, h3', hsum, h4, h42, h6, -⟩ := hh
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_gt_three
  simp only [θd] at h0 h2 h2' h3 h3' hsum
  have a5 := abs_nonneg (ω 5)
  intro j
  have hc : (ctrOf root).a j = (C0r j : ℝ) / 4096 := root_get_c j
  rw [hc, root_r]
  fin_cases j <;> simp only [C0r, Rr, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getD_cons_zero, List.getD_cons_succ] <;> rw [abs_le] <;> norm_num at hp ⊢ <;>
    constructor <;> linarith [abs_le.mp h6, neg_abs_le (ω 5), le_abs_self (ω 5)]

/-- 根盒上的可靠性推出整个角域上的结论。 -/
theorem cover (hroot : Valid root → Sound root) {ω : Fin 7 → ℝ} (hh : Hyp ω) : Concl ω :=
  hroot root_valid ω (root_box hh) hh

end Sphere.Work.M723
