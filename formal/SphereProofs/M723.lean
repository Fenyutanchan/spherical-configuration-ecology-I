import SphereWork.M723.Skel

/-!
# M723：四固定点根域的完整覆盖

由 `fourAngles` 的七个角得到 `Hyp`，根盒覆盖整个角域；证书树（`SphereWork/M723`）给出三种结论之一。
-/

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M723 Real

theorem verifiedM723 (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) (hM432 : M432) :
    M723 := by
  intro a b u v x y z hfa
  obtain ⟨l, m, p, q, h0, h01, h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, hsum, hx0, hxp, hzy, ha, hb, hu, hv⟩ := hfa
  intro X hconf htop
  let ω : Fin 7 → ℝ := ![l, m, p, q, x, y - x, z - y]
  have hy : (angOf ω).y = y := by simp only [angOf, Ang.y, ω]; simp
  have hz : (angOf ω).z = z := by simp only [angOf, Ang.z, ω]; simp
  have hpts : (angOf ω).pts = fourFixed a b u v x y z := by
    rw [Ang.pts, hy, hz, ha, hb, hu, hv]; rfl
  have hh : Hyp ω := by
    refine ⟨h0, h01, h1, h2, h2', h3, h3', hsum, hx0, hxp, hzy, ?_, ?_⟩
    · rw [hpts]; exact hconf
    · rw [hpts]; exact htop
  have key := cover (root_sound hM428 hM429 hM430 hM431 hM432) hh
  have e0 : cos (ω 0) = a := ha.symm
  have e1 : cos (ω 1) = b := hb.symm
  have e2 : cos (ω 2) = u := hu.symm
  have e3 : cos (ω 3) = v := hv.symm
  have e4 : ω 4 = x := rfl
  unfold Concl at key
  rw [e0, e1, e2, e3, e4, hy, hz, hpts] at key
  exact key

end Sphere.Proofs
