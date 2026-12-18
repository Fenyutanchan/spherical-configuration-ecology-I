import SphereWork.M636.BernsteinRounded

namespace Sphere.Work.M636

abbrev IntTensor := ℕ → ℕ → ℕ → ℤ

/-- Bounds transport through one tensor axis at a time. -/
theorem dcTensor_mono (x y z : ℝ) (nx ny nz : ℕ) (c d : ℕ → ℕ → ℕ → ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (h : ∀ i ≤ nx, ∀ j ≤ ny, ∀ k ≤ nz, c i j k ≤ d i j k) :
    dcTensor x y z nx ny nz c ≤ dcTensor x y z nx ny nz d := by
  unfold dcTensor
  apply dc_mono x hx₀ hx₁
  simp only [Nat.zero_add]
  intro i hi
  apply dc_mono y hy₀ hy₁
  simp only [Nat.zero_add]
  intro j hj
  apply dc_mono z hz₀ hz₁
  simpa only [Nat.zero_add] using h i hi j hj

noncomputable def castTensor (c : IntTensor) : ℕ → ℕ → ℕ → ℝ :=
  fun i j k => (c i j k : ℝ)

def splitLine (right : Bool) (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  if right then iDC (n-i) c i else iDC i c 0

def splitX (right : Bool) (nx : ℕ) (c : IntTensor) : IntTensor :=
  fun i j k => splitLine right nx (fun i => c i j k) i
def splitY (right : Bool) (ny : ℕ) (c : IntTensor) : IntTensor :=
  fun i j k => splitLine right ny (fun j => c i j k) j
def splitZ (right : Bool) (nz : ℕ) (c : IntTensor) : IntTensor :=
  fun i j k => splitLine right nz (c i j) k

noncomputable def subparam (right : Bool) (t : ℝ) : ℝ :=
  if right then (1+t)/2 else t/2

theorem splitLine_upper (right : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (n : ℕ) (c : ℕ → ℤ) :
    dc (subparam right t) n (fun i => (c i : ℝ)) 0 ≤
      dc t n (fun i => (splitLine right n c i : ℝ)) 0 := by
  cases right
  · exact dc_split_left_rounded t h0 h1 n c
  · exact dc_split_right_rounded t h0 h1 n c

theorem dcTensor_splitZ (right : Bool) (x y z : ℝ) (nx ny nz : ℕ)
    (c : IntTensor) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    dcTensor x y (subparam right z) nx ny nz (castTensor c) ≤
      dcTensor x y z nx ny nz (castTensor (splitZ right nz c)) := by
  unfold dcTensor
  apply dc_mono x hx₀ hx₁
  intro i hi
  apply dc_mono y hy₀ hy₁
  intro j hj
  exact splitLine_upper right z hz₀ hz₁ nz (c (0+i) (0+j))

theorem dcTensor_swapYZ (x y z : ℝ) (nx ny nz : ℕ)
    (c : ℕ → ℕ → ℕ → ℝ) :
    dcTensor x y z nx ny nz c = dcTensor x z y nx nz ny (fun i k j => c i j k) := by
  unfold dcTensor
  congr 2
  funext i
  exact dc_commute y z ny nz 0 0 (c i)

theorem dcTensor_swapXY (x y z : ℝ) (nx ny nz : ℕ)
    (c : ℕ → ℕ → ℕ → ℝ) :
    dcTensor x y z nx ny nz c = dcTensor y x z ny nx nz (fun j i k => c i j k) := by
  exact dc_commute x y nx ny 0 0 (fun i j => dc z nz (c i j) 0)

theorem dcTensor_splitY (right : Bool) (x y z : ℝ) (nx ny nz : ℕ)
    (c : IntTensor) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    dcTensor x (subparam right y) z nx ny nz (castTensor c) ≤
      dcTensor x y z nx ny nz (castTensor (splitY right ny c)) := by
  rw [dcTensor_swapYZ x (subparam right y) z, dcTensor_swapYZ x y z]
  exact dcTensor_splitZ right x z y nx nz ny (fun i k j => c i j k)
    hx₀ hx₁ hz₀ hz₁ hy₀ hy₁

theorem dcTensor_splitX (right : Bool) (x y z : ℝ) (nx ny nz : ℕ)
    (c : IntTensor) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    dcTensor (subparam right x) y z nx ny nz (castTensor c) ≤
      dcTensor x y z nx ny nz (castTensor (splitX right nx c)) := by
  rw [dcTensor_swapXY (subparam right x) y z, dcTensor_swapXY x y z]
  exact dcTensor_splitY right y x z ny nx nz (fun j i k => c i j k)
    hy₀ hy₁ hx₀ hx₁ hz₀ hz₁


end Sphere.Work.M636