import SphereWork.M636.Bernstein

namespace Sphere.Work.M636

/-- Ceiling of the average of two signed fixed-point numerators. -/
def avgUp (a b : ℤ) : ℤ := (a+b+1)/2

theorem avgUp_upper (a b : ℤ) :
    ((a : ℝ)+(b : ℝ))/2 ≤ (avgUp a b : ℝ) := by
  have h : a+b ≤ 2*avgUp a b := by
    unfold avgUp
    omega
  have h' : (a : ℝ)+(b : ℝ) ≤ 2*(avgUp a b : ℝ) := by exact_mod_cast h
  linarith

def iStep (c : ℕ → ℤ) (i : ℕ) : ℤ := avgUp (c i) (c (i+1))

def iDC : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, c => c
  | n+1, c => iDC n (iStep c)

theorem iStep_upper (c : ℕ → ℤ) (i : ℕ) :
    dcStep (1/2 : ℝ) (fun j => (c j : ℝ)) i ≤ (iStep c i : ℝ) := by
  unfold dcStep iStep
  linarith [avgUp_upper (c i) (c (i+1))]

theorem iDC_upper (n i : ℕ) (c : ℕ → ℤ) :
    dc (1/2 : ℝ) n (fun j => (c j : ℝ)) i ≤ (iDC n c i : ℝ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [dc, iDC]
    exact (dc_mono _ (by norm_num) (by norm_num) n i _ _
        (fun j _ => iStep_upper c (i+j))).trans (ih (iStep c))

/-- Rounded left-subdivision coefficients from the fixed-point checker
are an upper enclosure for the exact polynomial on the left half. -/
theorem dc_split_left_rounded (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (n : ℕ) (c : ℕ → ℤ) :
    dc (t/2) n (fun i => (c i : ℝ)) 0 ≤
      dc t n (fun i => (iDC i c 0 : ℝ)) 0 := by
  rw [show t/2 = (1/2)*t by ring, ← dc_left]
  exact dc_mono t ht₀ ht₁ n 0 _ _
    (fun j _ => iDC_upper (0+j) 0 c)

/-- Rounded right-subdivision coefficients enclose the right half. -/
theorem dc_split_right_rounded (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (n : ℕ) (c : ℕ → ℤ) :
    dc ((1+t)/2) n (fun i => (c i : ℝ)) 0 ≤
      dc t n (fun i => (iDC (n-i) c i : ℝ)) 0 := by
  rw [show (1+t)/2 = 1/2+(1-1/2)*t by ring, ← dc_right]
  exact dc_mono t ht₀ ht₁ n 0 _ _
    (fun j _ => iDC_upper (n-(0+j)) (0+j) c)


end Sphere.Work.M636