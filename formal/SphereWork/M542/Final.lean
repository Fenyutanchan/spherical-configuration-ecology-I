import SphereWork.M542.AntiAt

/-!
# M542：总装

单指数势 `softExp s`（`s ≠ T₁, T₂`）：由 M539，小放宽量时受限最低者与右端点
（`s < T₁`）、左端点（`T₁ < s < T₂`）或正方反棱柱（`s > T₂`）全等；三处的正接触分别是
`right_contact`、`left_contact` 与 `anti_contact`，再由正接触的全等不变性传给受限最低者。
两原子混合势的曲线中点由 `mid_contact` 给出。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M542
open Sphere Sphere.Tasks

theorem m542 (hM535 : M535) (hM536 : M536) (hM538 : M538) (hM539 : M539) (hM540 : M540)
    (hM541 : M541) : M542 := by
  refine ⟨fun s hs h1 h2 => ?_, ?_⟩
  · have hmin := hM539.2 s hs h1 h2
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · filter_upwards [hmin, right_contact hM535 hM536 hM538 hM539 hs hlt] with δ hδ hc X hX
      have hsh := (hδ X hX.1).mp hX
      rw [ite_eq_left hlt] at hsh
      exact positiveContact_of_shape hsh hc
    · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · filter_upwards [hmin, left_contact hM535 hM536 hM539 hs hgt hlt2] with δ hδ hc X hX
        have hsh := (hδ X hX.1).mp hX
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hlt2] at hsh
        exact positiveContact_of_shape hsh hc
      · filter_upwards [hmin, anti_contact hM535 hM536 hs hgt2] with δ hδ hc X hX
        have hsh := (hδ X hX.1).mp hX
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_lt.mpr hgt2.le)] at hsh
        exact positiveContact_of_shape hsh hc
  · exact mid_contact hM535 hM538 hM540 hM541

end Sphere.Work.M542
