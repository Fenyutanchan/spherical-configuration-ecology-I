import SphereWork.M636.BernsteinTensor

namespace Sphere.Work.M636

/-- Materialized exact computation to avoid reducing an exponentially
duplicated nest of pointwise functions. -/
def vecIStep {d : ℕ} (v : Vector ℤ (d+1)) : Vector ℤ (d+1) :=
  Vector.ofFn (fun i =>
    if h : i.val+1 < d+1 then avgUp (v.get i) (v.get ⟨i.val+1,h⟩) else v.get i)

def vecIDC {d : ℕ} : ℕ → Vector ℤ (d+1) → Vector ℤ (d+1)
  | 0, v => v
  | n+1, v => vecIDC n (vecIStep v)

def vecGet {d : ℕ} (v : Vector ℤ (d+1)) (i : ℕ) : ℤ :=
  if h : i < d+1 then v.get ⟨i,h⟩ else 0

theorem iDC_congr (n i : ℕ) (c e : ℕ → ℤ) :
    (∀ j ≤ n, c (i+j) = e (i+j)) → iDC n c i = iDC n e i := by
  intro h
  induction n generalizing c e with
  | zero => simpa [iDC] using h 0 (by omega)
  | succ n ih =>
    simp only [iDC]
    apply ih
    intro j hj
    unfold iStep
    rw [h j (by omega), show i+j+1=i+(j+1) by omega, h (j+1) (by omega)]

theorem vecIStep_spec {d : ℕ} (v : Vector ℤ (d+1)) (i : ℕ) (h : i+1 < d+1) :
    vecGet (vecIStep v) i = iStep (vecGet v) i := by
  have hi : i < d+1 := by omega
  simp [vecGet, vecIStep, iStep, h, hi, Vector.get, Fin.cast, show i < d by omega]

theorem vecIDC_spec {d : ℕ} (n i : ℕ) (v : Vector ℤ (d+1)) (h : i+n < d+1) :
    vecGet (vecIDC n v) i = iDC n (vecGet v) i := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [vecIDC, iDC, ih (vecIStep v) (by omega)]
    apply iDC_congr
    intro j hj
    apply vecIStep_spec
    omega

/-- Materialized left/right split at parameter 1/2. The coefficient
functions agree on every index that the encoder ever reads. -/
def vecSplit {d : ℕ} (right : Bool) (v : Vector ℤ (d+1)) : Vector ℤ (d+1) :=
  Vector.ofFn (fun i =>
    if right then (vecIDC (d-i.val) v).get i else (vecIDC i.val v).get ⟨0,by omega⟩)

theorem vecSplit_spec {d : ℕ} (right : Bool) (v : Vector ℤ (d+1))
    (i : ℕ) (hi : i < d+1) :
    vecGet (vecSplit right v) i = splitLine right d (vecGet v) i := by
  cases right
  · simpa [vecSplit, vecGet, splitLine, hi, Vector.get, Fin.cast] using
      vecIDC_spec i 0 v (by omega)
  · simpa [vecSplit, vecGet, splitLine, hi, Vector.get, Fin.cast] using
      vecIDC_spec (d-i) i v (by omega)

end Sphere.Work.M636