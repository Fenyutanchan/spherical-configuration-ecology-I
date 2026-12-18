import SphereWork.M636.HarmonicGram

namespace Sphere.Work.M636

/-- One de Casteljau step; coefficients outside the degree are irrelevant. -/
def dcStep (t : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1-t)*c i + t*c (i+1)

def dc (t : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, c => c
  | n+1, c => dc t n (dcStep t c)

theorem dc_congr (t : ℝ) (n i : ℕ) (c d : ℕ → ℝ)
    (h : ∀ j, j ≤ n → c (i+j) = d (i+j)) :
    dc t n c i = dc t n d i := by
  induction n generalizing c d with
  | zero => simpa [dc] using h 0 (by omega)
  | succ n ih =>
    simp only [dc]
    apply ih
    intro j hj
    dsimp [dcStep]
    rw [h j (by omega), show i+j+1 = i+(j+1) by omega, h (j+1) (by omega)]

theorem dc_mono (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (n i : ℕ) (c d : ℕ → ℝ)
    (h : ∀ j, j ≤ n → c (i+j) ≤ d (i+j)) :
    dc t n c i ≤ dc t n d i := by
  induction n generalizing c d with
  | zero => simpa [dc] using h 0 (by omega)
  | succ n ih =>
    simp only [dc]
    apply ih
    intro j hj
    dsimp [dcStep]
    rw [show i+j+1 = i+(j+1) by omega]
    exact add_le_add (mul_le_mul_of_nonneg_left (h j (by omega)) (by linarith))
      (mul_le_mul_of_nonneg_left (h (j+1) (by omega)) h₀)

theorem dc_const (t a : ℝ) (n i : ℕ) :
    dc t n (fun _ => a) i = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have E : dcStep t (fun _ => a) = fun _ => a := by
      funext j
      dsimp [dcStep]
      ring
    rw [dc, E, ih]

theorem dc_upper (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (n : ℕ) (c : ℕ → ℝ) (C : ℝ)
    (h : ∀ j ≤ n, c j ≤ C) : dc t n c 0 ≤ C := by
  rw [← dc_const t C n 0]
  exact dc_mono t h₀ h₁ n 0 c (fun _ => C) (by simpa)

theorem dc_linear (t : ℝ) (n i : ℕ) (a b : ℝ) (c d : ℕ → ℝ) :
    dc t n (fun j => a*c j + b*d j) i = a*dc t n c i + b*dc t n d i := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    simp only [dc]
    have E : dcStep t (fun j => a*c j + b*d j) =
        fun j => a*dcStep t c j + b*dcStep t d j := by
      funext j
      dsimp [dcStep]
      ring
    rw [E, ih]

theorem dc_shift (t : ℝ) (n i : ℕ) (c : ℕ → ℝ) :
    dc t n (fun j => c (j+1)) i = dc t n c (i+1) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [dc]
    exact ih (dcStep t c)

def dcLeft (m : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ := dc m i c 0
def dcRight (n : ℕ) (m : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ := dc m (n-i) c i

theorem dc_left (m t : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    dc t n (dcLeft m c) 0 = dc (m*t) n c 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [dc]
    have E : dcStep t (dcLeft m c) = dcLeft m (dcStep (m*t) c) := by
      funext j
      change (1-t)*dc m j c 0+t*dc m (j+1) c 0 = dc m j (dcStep (m*t) c) 0
      rw [dc]
      have aux : dcStep (m*t) c = fun i => (1-t)*c i + t*dcStep m c i := by
        funext i
        dsimp [dcStep]
        ring
      rw [aux, dc_linear]
    rw [E, ih]

theorem dc_right (m t : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    dc t n (dcRight n m c) 0 = dc (m+(1-m)*t) n c 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [dc]
    calc
      dc t n (dcStep t (dcRight (n+1) m c)) 0 =
          dc t n (dcRight n m (dcStep (m+(1-m)*t) c)) 0 := by
        apply dc_congr
        intro j hj
        simp only [Nat.zero_add, dcStep, dcRight]
        rw [show n+1-j = (n-j)+1 by omega, show n+1-(j+1) = n-j by omega, dc]
        rw [← dc_shift m (n-j) j c]
        have E : dcStep (m+(1-m)*t) c =
            fun i => (1-t)*dcStep m c i + t*c (i+1) := by
          funext i
          dsimp [dcStep]
          ring
        rw [E, dc_linear]
      _ = dc (m+(1-m)*t) n (dcStep (m+(1-m)*t) c) 0 := ih _



/-- Tensor-product evaluation is independent of the choice of axis order. -/
theorem dc_commute (s t : ℝ) (n m i₀ j₀ : ℕ) (c : ℕ → ℕ → ℝ) :
    dc s n (fun i => dc t m (c i) j₀) i₀ =
    dc t m (fun j => dc s n (fun i => c i j) i₀) j₀ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [dc]
    have E : dcStep s (fun i => dc t m (c i) j₀) =
        fun i => dc t m (fun j => dcStep s (fun i => c i j) i) j₀ := by
      funext i
      symm
      exact dc_linear t m j₀ (1-s) s (c i) (c (i+1))
    rw [E, ih]

/-- Rectangular Bernstein evaluation, with all axes normalized to [0,1]. -/
def dcTensor (x y z : ℝ) (nx ny nz : ℕ) (c : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  dc x nx (fun i => dc y ny (fun j => dc z nz (c i j) 0) 0) 0

theorem dcTensor_upper (x y z : ℝ) (nx ny nz : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (C : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (h : ∀ i ≤ nx, ∀ j ≤ ny, ∀ k ≤ nz, c i j k ≤ C) :
    dcTensor x y z nx ny nz c ≤ C := by
  unfold dcTensor
  apply dc_upper _ hx₀ hx₁
  intro i hi
  apply dc_upper _ hy₀ hy₁
  intro j hj
  exact dc_upper z hz₀ hz₁ nz (c i j) C (h i hi j hj)


end Sphere.Work.M636