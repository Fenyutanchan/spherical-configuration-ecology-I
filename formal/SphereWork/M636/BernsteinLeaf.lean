import SphereWork.M636.BernsteinPoly
import SphereWork.M636.CoulombTangent

namespace Sphere.Work.M636

theorem dc_affine (t a b : ℝ) (n : ℕ) (hn : 0 < n) :
    dc t n (fun i => a+b*((i : ℝ)/n)) 0 = a+b*t := by
  have h (i : ℕ) : (i : ℝ)/n = (i.choose 1 : ℝ)/(n.choose 1 : ℝ) := by simp
  simp_rw [h]
  rw [show (fun i : ℕ => a+b*((i.choose 1 : ℝ)/(n.choose 1 : ℝ))) =
      (fun i : ℕ => a*1+b*((i.choose 1 : ℝ)/(n.choose 1 : ℝ))) by
      funext i; ring]
  rw [dc_linear, dc_const, dc_monomial _ _ _ (by omega)]
  ring

theorem dcTensor_add (x y z : ℝ) (nx ny nz : ℕ)
    (a b : ℕ → ℕ → ℕ → ℝ) :
    dcTensor x y z nx ny nz (fun i j k => a i j k + b i j k) =
      dcTensor x y z nx ny nz a + dcTensor x y z nx ny nz b := by
  unfold dcTensor
  simp_rw [dc_add]

theorem dcTensor_x (x y z : ℝ) (nx ny nz : ℕ) (f : ℕ → ℝ) :
    dcTensor x y z nx ny nz (fun i _ _ => f i) = dc x nx f 0 := by
  unfold dcTensor
  simp only [dc_const]

theorem dcTensor_y (x y z : ℝ) (nx ny nz : ℕ) (f : ℕ → ℝ) :
    dcTensor x y z nx ny nz (fun _ j _ => f j) = dc y ny f 0 := by
  unfold dcTensor
  simp only [dc_const]

theorem dcTensor_z (x y z : ℝ) (nx ny nz : ℕ) (f : ℕ → ℝ) :
    dcTensor x y z nx ny nz (fun _ _ k => f k) = dc z nz f 0 := by
  unfold dcTensor
  simp only [dc_const]

/-- The tensor majorizing interpolation polynomial is the sum of the
three affine, separable axis tangents. -/
theorem tensorSum_affine (x y z Ax Bx Ay By Az Bz : ℝ) :
    dcTensor x y z 7 7 7
      (fun i j k => (Ax+Bx*((i:ℝ)/7))+(Ay+By*((j:ℝ)/7))+(Az+Bz*((k:ℝ)/7))) =
      (Ax+Bx*x)+(Ay+By*y)+(Az+Bz*z) := by
  rw [dcTensor_add, dcTensor_add, dcTensor_x, dcTensor_y, dcTensor_z]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (dc_affine x Ax Bx 7 (by decide)) (dc_affine y Ay By 7 (by decide)))
    (dc_affine z Az Bz 7 (by decide))

/-- Exact coefficient comparison at one certificate leaf. The three
affine expressions may, in particular, be rational Coulomb tangents. -/
theorem tensorLeaf_upper (x y z Ax Bx Ay By Az Bz : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (h : ∀ i ≤ 7, ∀ j ≤ 7, ∀ k ≤ 7,
      A i j k ≤ (Ax+Bx*((i:ℝ)/7))+(Ay+By*((j:ℝ)/7))+(Az+Bz*((k:ℝ)/7))) :
    dcTensor x y z 7 7 7 A ≤ (Ax+Bx*x)+(Ay+By*y)+(Az+Bz*z) := by
  rw [← tensorSum_affine]
  exact dcTensor_mono x y z 7 7 7 A _ hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ h

end Sphere.Work.M636