import SphereWork.M529.ContactV.Variation

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Work.M529
open Sphere Sphere.Tasks
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

def gapDirPlus : Vec 3 := ![-2, 1, 1]
def gapDirMinus : Vec 3 := ![0, 1, -1]

lemma facetPoint_eq_gapDir (x y : ℝ) : facetPoint x y = ![-(x + y), x, y] := by
  funext i; fin_cases i <;> simp [facetPoint] <;> ring

lemma facetPoint_plus_line (w t : ℝ) :
    facetPoint (w + t) (w + t) = facetPoint w w + t • gapDirPlus := by
  ext i; fin_cases i <;> simp [facetPoint, gapDirPlus] <;> ring

lemma facetPoint_minus_line (w t : ℝ) :
    facetPoint (w + t) (w - t) = facetPoint w w + t • gapDirMinus := by
  ext i; fin_cases i <;> simp [facetPoint, gapDirMinus] <;> ring

lemma vertexGaps_tendsto_zero : Tendsto vertexGaps (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hw : Tendsto (fun δ : ℝ => vertexWidth δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Sphere.Proofs.M529Work.M2Types.tendsto_w_zero
      Sphere.Proofs.M529Work.Geo.vertexWidth_lim
  have hpair : Tendsto (fun δ : ℝ => (vertexWidth δ, vertexWidth δ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    simpa [nhds_prod_eq] using hw.prodMk hw
  have hc : Continuous (fun p : ℝ × ℝ => facetPoint p.1 p.2) := by
    unfold facetPoint; fun_prop
  have hcomp := (hc.tendsto (0, 0)).comp hpair
  have h0 : facetPoint (0 : ℝ) 0 = 0 := by
    funext i; fin_cases i <;> simp [facetPoint]
  have hcomp' : Tendsto (fun δ : ℝ => facetPoint (vertexWidth δ) (vertexWidth δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (facetPoint 0 0)) := hcomp
  rw [show vertexGaps = fun δ : ℝ => facetPoint (vertexWidth δ) (vertexWidth δ) from rfl]
  simpa [h0] using hcomp'

lemma rootParam_scaled_tendsto :
    Tendsto (fun δ : ℝ => δ⁻¹ • rootParam δ) (𝓝[>] (0 : ℝ)) (𝓝 mirrorUnit) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp rootParam_deriv
  have h' : Tendsto (fun δ : ℝ => δ⁻¹ • (rootParam (0 + δ) - rootParam 0))
      (𝓝[>] (0 : ℝ)) (𝓝 mirrorUnit) := by
    refine h.mono_left (nhdsWithin_mono _ ?_)
    intro t ht; exact ne_of_gt ht
  simpa [rootParam_zero] using h'

lemma xyz_basis (x y z : ℝ) :
    xyz x y z = x • xyz 1 0 0 + y • xyz 0 1 0 + z • xyz 0 0 1 := by
  ext k; fin_cases k <;> simp [xyz]

lemma differentiableAt_xyz {x y z : ℝ → ℝ}
    (hx : DifferentiableAt ℝ x 0) (hy : DifferentiableAt ℝ y 0)
    (hz : DifferentiableAt ℝ z 0) :
    DifferentiableAt ℝ (fun t : ℝ => xyz (x t) (y t) (z t)) 0 := by
  have hfun : (fun t : ℝ => xyz (x t) (y t) (z t)) =
      fun t : ℝ => x t • xyz 1 0 0 + y t • xyz 0 1 0 + z t • xyz 0 0 1 := by
    funext t; exact xyz_basis _ _ _
  rw [hfun]
  have h1 : DifferentiableAt ℝ (fun t : ℝ => x t • xyz 1 0 0) 0 :=
    (DifferentiableAt.smul_const hx (xyz 1 0 0))
  have h2 : DifferentiableAt ℝ (fun t : ℝ => y t • xyz 0 1 0) 0 :=
    (DifferentiableAt.smul_const hy (xyz 0 1 0))
  have h3 : DifferentiableAt ℝ (fun t : ℝ => z t • xyz 0 0 1) 0 :=
    (DifferentiableAt.smul_const hz (xyz 0 0 1))
  exact (h1.add h2).add h3

set_option maxHeartbeats 1000000 in
lemma gapDepth_affine_differentiableAt (M a b : ℝ) (hM : 0 < M) (hM1 : M < 1 / 4) :
    DifferentiableAt ℝ (fun t : ℝ => gapDepth M (a + t * b)) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => a + t * b) 0 := by fun_prop
  have hgd : DifferentiableAt ℝ (fun θ : ℝ => gapDepth M θ) (a + 0 * b) := by
    unfold gapDepth
    have hnum : DifferentiableAt ℝ
        (fun θ : ℝ => (1 - M ^ 2) * Real.cos (θ / 2) ^ 2 - M ^ 2) (a + 0 * b) := by
      fun_prop
    have hden : DifferentiableAt ℝ
        (fun θ : ℝ => (1 - M ^ 2) * Real.cos (θ / 2) ^ 2 + M ^ 2) (a + 0 * b) := by
      fun_prop
    have hne : (1 - M ^ 2) * Real.cos ((a + 0 * b) / 2) ^ 2 + M ^ 2 ≠ 0 := by
      have h1m : 0 < 1 - M ^ 2 := by nlinarith
      have hc := sq_nonneg (Real.cos ((a + 0 * b) / 2))
      have hM2 := sq_pos_of_pos hM
      nlinarith
    exact hnum.div hden hne
  simpa [Function.comp_def] using hgd.comp 0 hlin

set_option maxHeartbeats 1000000 in
lemma polar_comp_differentiableAt {z θ : ℝ → ℝ} {z0 : ℝ}
    (hz : DifferentiableAt ℝ z 0) (hθ : DifferentiableAt ℝ θ 0)
    (hz0 : z 0 = z0) (hpos : 0 < 1 - z0 ^ 2) :
    DifferentiableAt ℝ (fun t : ℝ => polar (z t) (θ t)) 0 := by
  have hrad : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - z t ^ 2)) 0 := by
    apply DifferentiableAt.sqrt
    · exact (differentiableAt_const (1 : ℝ)).sub (hz.pow 2)
    · rw [hz0]; linarith
  have hc : DifferentiableAt ℝ (fun t : ℝ => Real.cos (θ t)) 0 :=
    Real.differentiableAt_cos.comp 0 hθ
  have hs : DifferentiableAt ℝ (fun t : ℝ => Real.sin (θ t)) 0 :=
    Real.differentiableAt_sin.comp 0 hθ
  have hx : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - z t ^ 2) * Real.cos (θ t)) 0 :=
    hrad.mul hc
  have hy : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - z t ^ 2) * Real.sin (θ t)) 0 :=
    hrad.mul hs
  have hxyz := differentiableAt_xyz hx hy hz
  simpa [polar] using hxyz

/-- Curves through the vertex in the two gap directions. -/
def vCurvePlus (δ : ℝ) : ℝ → Points 7 :=
  fun t => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)

def vCurveMinus (δ : ℝ) : ℝ → Points 7 :=
  fun t => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)

lemma ringDepth_eq_sectorDepth (M : ℝ) (z : Vec 3) (i : Fin 3) :
    ringDepth M z i = sectorDepth M (z i) := rfl

set_option maxHeartbeats 1600000 in
lemma vCurve_components_differentiableAt (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : codeM + δ < 1 / 4)
    (hdep : ∀ i : Fin 3, 0.68 < sectorDepth (codeM + δ) (vertexGaps δ i) ∧
      sectorDepth (codeM + δ) (vertexGaps δ i) < 0.689)
    (dir : Vec 3) :
    DifferentiableAt ℝ (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • dir)) 0 := by
  set M := codeM + δ with hMdef
  have hM0 : 0 < M := add_pos codeM_pos hδ
  have hM1 : M < 1 / 4 := hδsmall
  have hz : DifferentiableAt ℝ (fun t : ℝ => vertexGaps δ + t • dir) 0 := by fun_prop
  have hcomp (i : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => (vertexGaps δ + t • dir) i) 0 :=
    (differentiableAt_pi.mp hz) i
  have hring (i : Fin 3) :
      DifferentiableAt ℝ (fun t : ℝ => ringDepth M (vertexGaps δ + t • dir) i) 0 := by
    unfold ringDepth gapAngle
    have h := gapDepth_affine_differentiableAt M (2 * Real.pi / 3 + vertexGaps δ i) (dir i) hM0 hM1
    convert h using 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hangle (i : Fin 3) :
      DifferentiableAt ℝ (fun t : ℝ => gapAngle (vertexGaps δ + t • dir) i) 0 := by
    unfold gapAngle
    exact (differentiableAt_const (2 * Real.pi / 3)).add (hcomp i)
  have hMpos2 : 0 < 1 - M ^ 2 := by nlinarith
  have hpolM (a c : ℝ) :
      DifferentiableAt ℝ (fun t : ℝ => polar M (a + t * c)) 0 := by
    apply polar_comp_differentiableAt (z := fun _ : ℝ => M) (θ := fun t => a + t * c) (z0 := M)
    · exact differentiableAt_const M
    · fun_prop
    · rfl
    · simpa using hMpos2
  have hpolD (i : Fin 3) {θ : ℝ → ℝ}
      (hθ : DifferentiableAt ℝ θ 0) :
      DifferentiableAt ℝ
        (fun t : ℝ => polar (-ringDepth M (vertexGaps δ + t • dir) i) (θ t)) 0 := by
    apply polar_comp_differentiableAt (z := fun t : ℝ => -ringDepth M (vertexGaps δ + t • dir) i)
      (θ := θ) (z0 := -sectorDepth M (vertexGaps δ i))
    · exact (hring i).neg
    · exact hθ
    · simp [ringDepth_eq_sectorDepth]
    · have hd := hdep i
      nlinarith
  rw [differentiableAt_pi]
  intro k
  fin_cases k
  · -- 0
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 0) 0
    simpa [gapP0] using differentiableAt_const (xyz 0 0 1)
  · -- 1
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 1) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 1) =
        fun _ : ℝ => polar M 0 := by funext t; exact gapU0 M _
    rw [hfun]
    simpa using hpolM 0 0
  · -- 2
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 2) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 2) =
        fun t : ℝ => polar (-ringDepth M (vertexGaps δ + t • dir) 0)
          (gapAngle (vertexGaps δ + t • dir) 0 / 2) := by
      funext t; exact gapL0 M _
    rw [hfun]
    exact hpolD 0 ((hangle 0).div_const 2)
  · -- 3
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 3) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 3) =
        fun t : ℝ => polar M (gapAngle (vertexGaps δ + t • dir) 0) := by
      funext t; exact gapU1 M _
    rw [hfun]
    convert hpolM (gapAngle (vertexGaps δ) 0) (dir 0) using 1
    funext t; congr 1
    unfold gapAngle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · -- 4
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 4) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 4) =
        fun t : ℝ => polar (-ringDepth M (vertexGaps δ + t • dir) 1)
          (gapAngle (vertexGaps δ + t • dir) 0 +
            gapAngle (vertexGaps δ + t • dir) 1 / 2) := by
      funext t; exact gapL1 M _
    rw [hfun]
    exact hpolD 1 ((hangle 0).add ((hangle 1).div_const 2))
  · -- 5
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 5) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 5) =
        fun t : ℝ => polar M (gapAngle (vertexGaps δ + t • dir) 0 +
          gapAngle (vertexGaps δ + t • dir) 1) := by
      funext t; exact gapU2 M _
    rw [hfun]
    convert hpolM (gapAngle (vertexGaps δ) 0 + gapAngle (vertexGaps δ) 1)
      (dir 0 + dir 1) using 1
    funext t; congr 1
    unfold gapAngle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · -- 6
    change DifferentiableAt ℝ (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 6) 0
    have hfun : (fun t : ℝ => gapPoints M (vertexGaps δ + t • dir) 6) =
        fun t : ℝ => polar (-ringDepth M (vertexGaps δ + t • dir) 2)
          (gapAngle (vertexGaps δ + t • dir) 0 +
            gapAngle (vertexGaps δ + t • dir) 1 +
            gapAngle (vertexGaps δ + t • dir) 2 / 2) := by
      funext t; exact gapL2 M _
    rw [hfun]
    exact hpolD 2 (((hangle 0).add (hangle 1)).add ((hangle 2).div_const 2))

end Sphere.Work.M529
