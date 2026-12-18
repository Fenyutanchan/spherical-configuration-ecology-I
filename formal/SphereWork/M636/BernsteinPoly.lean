import SphereWork.M636.BernsteinMonomial
import SphereWork.M636.BernsteinTensor

namespace Sphere.Work.M636
open scoped BigOperators

theorem dc_scale (t : ℝ) (n i : ℕ) (a : ℝ) (c : ℕ → ℝ) :
    dc t n (fun j => a*c j) i = a*dc t n c i := by
  simpa only [zero_mul, add_zero] using dc_linear t n i a 0 c c

theorem dc_add (t : ℝ) (n i : ℕ) (c d : ℕ → ℝ) :
    dc t n (fun j => c j+d j) i = dc t n c i+dc t n d i := by
  simpa only [one_mul] using dc_linear t n i 1 1 c d

theorem dc_sum {ι : Type*} (s : Finset ι) (t : ℝ) (n i : ℕ) (c : ι → ℕ → ℝ) :
    dc t n (fun j => ∑ k ∈ s, c k j) i = ∑ k ∈ s, dc t n (c k) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dc_const]
  | @insert k s h hs =>
    simp only [Finset.sum_insert h]
    rw [dc_add, hs]

theorem dcTensor_sum {ι : Type*} (s : Finset ι) (x y z : ℝ) (nx ny nz : ℕ)
    (c : ι → ℕ → ℕ → ℕ → ℝ) :
    dcTensor x y z nx ny nz (fun i j k => ∑ m ∈ s, c m i j k) =
      ∑ m ∈ s, dcTensor x y z nx ny nz (c m) := by
  unfold dcTensor
  simp_rw [dc_sum]

noncomputable def monoBern (n k i : ℕ) : ℝ := (Nat.choose i k : ℝ)/(Nat.choose n k : ℝ)

theorem tensor_monoBern (x y z a : ℝ) (nx ny nz kx ky kz : ℕ)
    (hx : kx ≤ nx) (hy : ky ≤ ny) (hz : kz ≤ nz) :
    dcTensor x y z nx ny nz
      (fun i j k => a*(monoBern nx kx i*monoBern ny ky j*monoBern nz kz k)) =
      a*(x^kx*y^ky*z^kz) := by
  unfold dcTensor
  have Ez (i j : ℕ) :
      dc z nz (fun k => a*(monoBern nx kx i * monoBern ny ky j * monoBern nz kz k)) 0 =
      a*monoBern nx kx i * monoBern ny ky j * z^kz := by
    have E : (fun k => a*(monoBern nx kx i * monoBern ny ky j * monoBern nz kz k)) =
        fun k => (a*monoBern nx kx i*monoBern ny ky j)*monoBern nz kz k := by
      funext k
      ring
    rw [E, dc_scale]
    unfold monoBern
    rw [dc_monomial z nz kz hz]
  simp_rw [Ez]
  simp only [monoBern]
  have E₀ (i : ℕ) :
      dc y ny (fun j => a*((i.choose kx : ℝ)/(nx.choose kx : ℝ)) *
        ((j.choose ky : ℝ)/(ny.choose ky : ℝ)) * z^kz) 0 =
      a*((i.choose kx : ℝ)/(nx.choose kx : ℝ)) * y^ky * z^kz := by
    have E : (fun j => a*((i.choose kx : ℝ)/(nx.choose kx : ℝ)) *
        ((Nat.choose j ky : ℝ)/(ny.choose ky : ℝ)) * z^kz) =
      fun j => (a*((i.choose kx : ℝ)/(nx.choose kx : ℝ)) * z^kz) *
        ((Nat.choose j ky : ℝ)/(ny.choose ky : ℝ)) := by
      funext j
      ring
    rw [E, dc_scale, dc_monomial y ny ky hy]
    ring
  simp_rw [E₀]
  have E : (fun i => a*((Nat.choose i kx : ℝ)/(nx.choose kx : ℝ)) * y^ky * z^kz) =
    fun i => (a*y^ky*z^kz)*((Nat.choose i kx : ℝ)/(nx.choose kx : ℝ)) := by
    funext i
    ring
  rw [E, dc_scale, dc_monomial x nx kx hx]
  ring

/-- The initial coefficient table assembled from sparse normalized
monomials denotes their polynomial under the tensor evaluator. -/
theorem tensor_polynomial {ι : Type*} (s : Finset ι) (x y z : ℝ)
    (nx ny nz : ℕ) (kx ky kz : ι → ℕ) (coef : ι → ℝ)
    (hx : ∀ m ∈ s, kx m ≤ nx) (hy : ∀ m ∈ s, ky m ≤ ny) (hz : ∀ m ∈ s, kz m ≤ nz) :
    dcTensor x y z nx ny nz (fun i j k => ∑ m ∈ s,
      coef m*(monoBern nx (kx m) i*monoBern ny (ky m) j*monoBern nz (kz m) k)) =
      ∑ m ∈ s, coef m*(x^(kx m)*y^(ky m)*z^(kz m)) := by
  rw [dcTensor_sum s]
  exact Finset.sum_congr rfl (fun m hm => tensor_monoBern x y z (coef m)
    nx ny nz (kx m) (ky m) (kz m) (hx m hm) (hy m hm) (hz m hm))

end Sphere.Work.M636