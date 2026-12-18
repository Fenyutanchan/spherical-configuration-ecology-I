import SphereWork.M612.Symmetry
import SphereWork.M612.Final

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Real

namespace Sphere.Work.M612.M1
open Sphere Sphere.Tasks
open Sphere.Work.M612

/-- Vertical reflection of the bipyramid: `(x,y,z) ↦ (x,-y,z)`. -/
def mirrorIso : O := turnIsometry 0 (-1) 1 (Or.inr rfl) (Or.inl rfl)

@[simp] theorem mirrorIso_apply (x : E) : mirrorIso x = turn 0 (-1) 1 x := rfl

/-- Permutation of the seven vertices induced by the vertical reflection. -/
def mirrorIndex : Equiv.Perm (Fin 7) where
  toFun i := if i.val < 2 then i else
    if i.val = 2 then 2
    else if i.val = 3 then 6
    else if i.val = 4 then 5
    else if i.val = 5 then 4
    else 3
  invFun i := if i.val < 2 then i else
    if i.val = 2 then 2
    else if i.val = 3 then 6
    else if i.val = 4 then 5
    else if i.val = 5 then 4
    else 3
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Reflection of the critical parameter plane: `(z₁,z₂) ↦ (z₁,-z₂)`. -/
def phaseMirror : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

@[simp] theorem phaseMirror_apply (z : ℝ × ℝ) : phaseMirror z = (z.1, -z.2) := rfl

lemma continuous_phaseMirror : Continuous (phaseMirror : (ℝ × ℝ) → (ℝ × ℝ)) := by
  rw [show (phaseMirror : (ℝ × ℝ) → (ℝ × ℝ)) = fun z => (z.1, -z.2) by rfl]
  fun_prop

lemma continuous_phaseTurn (a : ℝ) : Continuous (phaseTurn a : (ℝ × ℝ) → (ℝ × ℝ)) := by
  rw [show (phaseTurn a : (ℝ × ℝ) → (ℝ × ℝ)) =
    fun z => (cos a * z.1 - sin a * z.2, sin a * z.1 + cos a * z.2) by rfl]
  fun_prop

lemma continuous_phaseNeg : Continuous (phaseNeg : (ℝ × ℝ) → (ℝ × ℝ)) := by
  rw [show (phaseNeg : (ℝ × ℝ) → (ℝ × ℝ)) = fun z => (-z.1, -z.2) by rfl]
  fun_prop

theorem mirrorFix : diagonalAction mirrorIso mirrorIndex bipyramid = bipyramid := by
  rw [bip_eq]
  funext i
  rw [diagonalAction_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [mirrorIndex, mirrorIso_apply, turn, xyz, B]

theorem mirrorCritical (z : ℝ × ℝ) :
    diagonalAction mirrorIso mirrorIndex (criticalMode z) = criticalMode (phaseMirror z) := by
  rw [cm_eq z, cm_eq (phaseMirror z)]
  funext i
  rw [diagonalAction_apply, mirrorIso_apply]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [mirrorIndex, phaseMirror_apply, turn, xyz]


/-- Composition law for diagonal actions. -/
theorem diagonalAction_comp (Q1 Q2 : O) (σ1 σ2 : Equiv.Perm (Fin 7)) (X : Points 7) :
    diagonalAction Q1 σ1 (diagonalAction Q2 σ2 X) =
      diagonalAction (Q2.trans Q1) (σ1.trans σ2) X := by
  funext i
  simp [diagonalAction_apply]

/-- The symmetry obtained by a pentagon rotation followed by equatorial reflection. -/
def splitIso : O := spinIso.trans reflectIso

/-- The induced permutation of vertices for `splitIso`. -/
def splitIndex : Equiv.Perm (Fin 7) := reflectIndex.trans spinIndex

/-- Its action on the critical parameter plane: rotation by `9π/5`. -/
def phaseSplit : (ℝ × ℝ) ≃ (ℝ × ℝ) := (phaseTurn (2 * step)).trans phaseNeg

theorem splitFix : diagonalAction splitIso splitIndex bipyramid = bipyramid := by
  rw [splitIso, splitIndex, ← diagonalAction_comp reflectIso spinIso reflectIndex spinIndex]
  simp [spinFix, reflectFix]

theorem splitCritical (z : ℝ × ℝ) :
    diagonalAction splitIso splitIndex (criticalMode z) = criticalMode (phaseSplit z) := by
  rw [splitIso, splitIndex, ← diagonalAction_comp reflectIso spinIso reflectIndex spinIndex]
  change diagonalAction reflectIso reflectIndex
    (diagonalAction spinIso spinIndex (criticalMode z)) = _
  rw [spinCritical, reflectCritical]
  rfl

lemma diagonalAction_apply_symm_apply (Q : O) (σ : Equiv.Perm (Fin 7)) (X : Points 7) :
    diagonalAction Q.symm σ.symm (diagonalAction Q σ X) = X := by
  funext i
  simp [diagonalAction_apply]

theorem splitInvFix :
    diagonalAction splitIso.symm splitIndex.symm bipyramid = bipyramid := by
  symm
  calc bipyramid = diagonalAction splitIso.symm splitIndex.symm
        (diagonalAction splitIso splitIndex bipyramid) :=
        (diagonalAction_apply_symm_apply splitIso splitIndex bipyramid).symm
    _ = diagonalAction splitIso.symm splitIndex.symm bipyramid := by rw [splitFix]

theorem splitInvCritical (z : ℝ × ℝ) :
    diagonalAction splitIso.symm splitIndex.symm (criticalMode z) =
      criticalMode (phaseSplit.symm z) := by
  have h := splitCritical (phaseSplit.symm z)
  have h2 := congrArg (diagonalAction splitIso.symm splitIndex.symm) h
  rw [diagonalAction_apply_symm_apply] at h2
  simpa using h2.symm


/-- Equivariance of the reduced energy under a symmetry of the bipyramid. -/
theorem reducedEnergy_equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7}
    {P : ℝ × ℝ → ℝ} (h : reducedPent f W P)
    {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (T0 : T 0 = 0) (Tc : ContinuousAt (T : (ℝ × ℝ) → (ℝ × ℝ)) 0)
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Energy (dot f) (pentChart (T z) (W (T z))) =
        Energy (dot f) (pentChart z (W z)) := by
  have heq := localGeometricEqv h T T0 Tc fp cm
  filter_upwards [heq] with z hz
  rw [hz, ← actionChart T fp cm, diagonalAction_energy]

/-- Invariance of `P` on the image of the invariant map. -/
theorem reducedP_equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7}
    {P : ℝ × ℝ → ℝ} (h : reducedPent f W P)
    {Q : O} {σ : Equiv.Perm (Fin 7)} (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (T0 : T 0 = 0) (Tc : ContinuousAt (T : (ℝ × ℝ) → (ℝ × ℝ)) 0)
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), P (pentInvariant (T z)) = P (pentInvariant z) := by
  have hEnergy := reducedEnergy_equivariance h T T0 Tc fp cm
  obtain ⟨_, _, _, d, hd, hmin⟩ := h
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖z‖ < d :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  have hTnear : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖T z‖ < d := by
    have ht : Tendsto (T : (ℝ × ℝ) → (ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [T0] using Tc.tendsto
    exact ht.eventually hnear
  filter_upwards [hnear, hTnear, hEnergy] with z hz htz he
  have e1 := (hmin z hz).2.2.1
  have e2 := (hmin (T z) htz).2.2.1
  rw [e2, e1, he]

/-- Composition of eventual equivariances. -/
theorem equivariance_comp {W : ℝ × ℝ → Points 7}
    {S1 S2 : Points 7 → Points 7}
    {T1 T2 : (ℝ × ℝ) → (ℝ × ℝ)}
    (h1 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), W (T1 z) = S1 (W z))
    (h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), W (T2 z) = S2 (W z))
    (T10 : T1 0 = 0) (T1c : ContinuousAt T1 0) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), W (T2 (T1 z)) = S2 (S1 (W z)) := by
  have h2comp : ∀ᶠ z : ℝ × ℝ in 𝓝 0, W (T2 (T1 z)) = S2 (W (T1 z)) := by
    have ht : Tendsto T1 (𝓝 0) (𝓝 0) := by simpa [T10] using T1c.tendsto
    exact ht.eventually h2
  filter_upwards [h1, h2comp] with z hz1 hz2
  rw [hz2, hz1]

/-- Spin rotation equivariance. -/
theorem spinEquivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (phaseTurn (2 * step) z) = diagonalAction spinIso spinIndex (W z) := by
  exact localGeometricEqv h (phaseTurn (2 * step)) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) spinFix spinCritical

/-- Equatorial reflection equivariance (`z ↦ -z`). -/
theorem reflectEquivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (phaseNeg z) = diagonalAction reflectIso reflectIndex (W z) := by
  exact localGeometricEqv h phaseNeg (by simp [phaseNeg])
    continuous_phaseNeg.continuousAt reflectFix reflectCritical

/-- Vertical reflection equivariance (`(z₁,z₂) ↦ (z₁,-z₂)`). -/
theorem mirrorEquivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (phaseMirror z) = diagonalAction mirrorIso mirrorIndex (W z) := by
  exact localGeometricEqv h phaseMirror (by simp [phaseMirror])
    continuous_phaseMirror.continuousAt mirrorFix mirrorCritical

/-- Equivariance under the `9π/5` rotation `splitIso ∘ spin`. -/
theorem splitEquivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (phaseSplit z) = diagonalAction splitIso splitIndex (W z) := by
  have h1 := spinEquivariance h
  have h2 := reflectEquivariance h
  have hc := equivariance_comp (W := W)
    (S1 := diagonalAction spinIso spinIndex)
    (S2 := diagonalAction reflectIso reflectIndex)
    (T1 := phaseTurn (2 * step)) (T2 := phaseNeg) h1 h2
    (by simp [phaseTurn]) ((continuous_phaseTurn _).continuousAt)
  filter_upwards [hc] with z hz
  rw [show phaseSplit z = phaseNeg (phaseTurn (2 * step) z) from rfl, hz]
  rw [diagonalAction_comp reflectIso spinIso reflectIndex spinIndex]
  rfl

lemma phaseTurn_apply (a : ℝ) (z : ℝ × ℝ) :
    phaseTurn a z = (cos a * z.1 - sin a * z.2, sin a * z.1 + cos a * z.2) := rfl

lemma phaseTurn_add (a b : ℝ) (z : ℝ × ℝ) :
    phaseTurn a (phaseTurn b z) = phaseTurn (a + b) z := by
  rw [phaseTurn_apply, phaseTurn_apply, phaseTurn_apply]
  apply Prod.ext
  · dsimp only
    rw [Real.cos_add, Real.sin_add]
    ring
  · dsimp only
    rw [Real.cos_add, Real.sin_add]
    ring

/-- The inverse of the `9π/5` rotation is the `π/5` rotation. -/
lemma phaseSplit_symm_eq (z : ℝ × ℝ) : phaseSplit.symm z = phaseTurn (π / 5) z := by
  have hcomp : phaseSplit (phaseTurn (π / 5) z) = z := by
    change phaseNeg (phaseTurn (2 * step) (phaseTurn (π / 5) z)) = z
    rw [phaseTurn_add]
    have hangle : 2 * step + π / 5 = π := by unfold step; ring
    rw [hangle]
    ext <;> simp [phaseTurn, phaseNeg]
  calc phaseSplit.symm z = phaseSplit.symm (phaseSplit (phaseTurn (π / 5) z)) := by rw [hcomp]
    _ = phaseTurn (π / 5) z := phaseSplit.symm_apply_apply _

/-- Equivariance under the rotation by `π/5`. -/
theorem rot10Equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (phaseTurn (π / 5) z) = diagonalAction splitIso.symm splitIndex.symm (W z) := by
  have hcrit : ∀ z, diagonalAction splitIso.symm splitIndex.symm (criticalMode z) =
      criticalMode (phaseTurn (π / 5) z) := by
    intro z
    rw [← phaseSplit_symm_eq z]
    exact splitInvCritical z
  exact localGeometricEqv h (phaseTurn (π / 5)) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) splitInvFix hcrit


/-! ### The dihedral generators and invariance of the reduced energy and `P` -/

theorem rot10Fix :
    diagonalAction splitIso.symm splitIndex.symm bipyramid = bipyramid := splitInvFix

theorem rot10Critical (z : ℝ × ℝ) :
    diagonalAction splitIso.symm splitIndex.symm (criticalMode z) =
      criticalMode (phaseTurn (π / 5) z) := by
  rw [← phaseSplit_symm_eq z]
  exact splitInvCritical z

theorem reducedEnergy_spin {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Energy (dot f) (pentChart (phaseTurn (2 * step) z) (W (phaseTurn (2 * step) z))) =
        Energy (dot f) (pentChart z (W z)) :=
  reducedEnergy_equivariance h (phaseTurn (2 * step)) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) spinFix spinCritical

theorem reducedEnergy_reflect {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Energy (dot f) (pentChart (phaseNeg z) (W (phaseNeg z))) =
        Energy (dot f) (pentChart z (W z)) :=
  reducedEnergy_equivariance h phaseNeg (by simp [phaseNeg])
    continuous_phaseNeg.continuousAt reflectFix reflectCritical

theorem reducedEnergy_mirror {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Energy (dot f) (pentChart (phaseMirror z) (W (phaseMirror z))) =
        Energy (dot f) (pentChart z (W z)) :=
  reducedEnergy_equivariance h phaseMirror (by simp [phaseMirror])
    continuous_phaseMirror.continuousAt mirrorFix mirrorCritical

theorem reducedEnergy_rot10 {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      Energy (dot f) (pentChart (phaseTurn (π / 5) z) (W (phaseTurn (π / 5) z))) =
        Energy (dot f) (pentChart z (W z)) :=
  reducedEnergy_equivariance h (phaseTurn (π / 5)) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) rot10Fix rot10Critical

theorem reducedP_rot10 {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      P (pentInvariant (phaseTurn (π / 5) z)) = P (pentInvariant z) :=
  reducedP_equivariance h (phaseTurn (π / 5)) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) rot10Fix rot10Critical

theorem reducedP_mirror {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      P (pentInvariant (phaseMirror z)) = P (pentInvariant z) :=
  reducedP_equivariance h phaseMirror (by simp [phaseMirror])
    continuous_phaseMirror.continuousAt mirrorFix mirrorCritical


/-! ### Iterating the dihedral generators -/

lemma iterate_zero {T : (ℝ × ℝ) → (ℝ × ℝ)} (T0 : T 0 = 0) (k : ℕ) :
    T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, T0]

lemma continuousAt_iterate_zero {T : (ℝ × ℝ) → (ℝ × ℝ)}
    (T0 : T 0 = 0) (Tc : ContinuousAt T 0) (k : ℕ) :
    ContinuousAt (T^[k]) 0 := by
  induction k with
  | zero => simpa using continuousAt_id
  | succ k ih =>
      have hzero : T^[k] 0 = 0 := iterate_zero T0 k
      have hTc' : ContinuousAt T (T^[k] 0) := by simpa [hzero] using Tc
      have hcomp : ContinuousAt (fun z => T (T^[k] z)) 0 := hTc'.comp ih
      convert hcomp using 1
      funext z
      simp [Function.iterate_succ_apply']

/-- Iterating an eventual equivariance along a continuous symmetry fixing the origin. -/
theorem iterate_equivariance {W : ℝ × ℝ → Points 7}
    {T : (ℝ × ℝ) → (ℝ × ℝ)} {S : Points 7 → Points 7}
    (h : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), W (T z) = S (W z))
    (T0 : T 0 = 0) (Tc : ContinuousAt T 0) :
    ∀ k : ℕ, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), W (T^[k] z) = S^[k] (W z) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hTk : ContinuousAt (T^[k]) 0 := continuousAt_iterate_zero T0 Tc k
      have hTk0 : T^[k] 0 = 0 := iterate_zero T0 k
      have h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
          W (T (T^[k] z)) = S (W (T^[k] z)) := by
        have ht : Tendsto (T^[k]) (𝓝 0) (𝓝 0) := by
          simpa [hTk0] using hTk.tendsto
        exact ht.eventually h
      filter_upwards [ih, h2] with z hz1 hz2
      rw [Function.iterate_succ_apply', hz2, hz1]
      exact (Function.iterate_succ_apply' S k (W z)).symm

theorem rot10_pow_equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (k : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W ((phaseTurn (π / 5))^[k] z) =
        (diagonalAction splitIso.symm splitIndex.symm)^[k] (W z) :=
  iterate_equivariance (rot10Equivariance h) (by simp [phaseTurn])
    ((continuous_phaseTurn _).continuousAt) k

theorem mirror_pow_equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (k : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W ((phaseMirror)^[k] z) =
        (diagonalAction mirrorIso mirrorIndex)^[k] (W z) :=
  iterate_equivariance (mirrorEquivariance h) (by simp [phaseMirror])
    continuous_phaseMirror.continuousAt k

/-- Equivariance under all elements of the order-20 dihedral group, in the form
`mirror^ε ∘ rot10^k`. -/
theorem dihedral_equivariance {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (k : ℕ) (ε : Bool) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      W (((if ε then (phaseMirror : (ℝ × ℝ) → (ℝ × ℝ)) else id) ∘
          (phaseTurn (π / 5))^[k]) z) =
        ((if ε then (diagonalAction mirrorIso mirrorIndex : Points 7 → Points 7) else id) ∘
          (diagonalAction splitIso.symm splitIndex.symm)^[k]) (W z) := by
  cases ε with
  | false => simpa using rot10_pow_equivariance h k
  | true =>
      have hrot := rot10_pow_equivariance h k
      have hmir := mirrorEquivariance h
      have hc := equivariance_comp (W := W)
        (S1 := (diagonalAction splitIso.symm splitIndex.symm)^[k])
        (S2 := diagonalAction mirrorIso mirrorIndex)
        (T1 := (phaseTurn (π / 5))^[k]) (T2 := phaseMirror) hrot hmir
        (iterate_zero (by simp [phaseTurn]) k)
        (continuousAt_iterate_zero (by simp [phaseTurn])
          ((continuous_phaseTurn _).continuousAt) k)
      simpa [Function.comp_def] using hc

end Sphere.Work.M612.M1
