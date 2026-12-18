import SphereWork.M730.Weights

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
The lower exponents used for the row estimates are capped separately.
This is legal by monotonicity of the normalized gain.
-/

def rcurve (x : Fr) : ℕ → Fr
  | 0 => 0
  | n+1 => natFr n + x * rcurve x n

theorem rcurve_val (x : Fr) (n : ℕ) : (rcurve x n).val = curve x.val n := by
  induction n with
  | zero => simp [rcurve,curve]
  | succ n ih => simp [rcurve,curve,ih]

def rk (a i : ℕ) (b : Fr) :=
  (natFr a - 1)/(2*b) * (Fr.fixed 3 i)^(a-2)
def single (a i : ℕ) (b : Fr) :=
  rcurve (Fr.fixed 3 i) a / (natFr a*b)
def blend (w x y : Fr) := (1-w)*x + w*y

@[simp] theorem rk_val (a i : ℕ) (b : Fr) : (rk a i b).val = kappa a i b.val := by
  norm_num [rk,kappa,mill,dec]

@[simp] theorem single_val (a i : ℕ) (b : Fr) :
    (single a i b).val = singleK a i b.val := by
  norm_num [single,singleK,rcurve_val,mill,dec]

@[simp] theorem blend_val (w x y : Fr) : (blend w x y).val = mix w.val x.val y.val := by
  norm_num [blend,mix]

private theorem rk_le {a : ℕ} (ha : 2 ≤ a) (i : ℕ)
    {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : kappa a i y ≤ kappa a i x := by
  have h₁ : 0 ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ a by omega)
  unfold kappa mill
  gcongr

private theorem single_le {a : ℕ} (ha : 2 ≤ a) (i : ℕ)
    {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : singleK a i y ≤ singleK a i x := by
  have h₁ : 0 < (a:ℝ) := by exact_mod_cast show 0 < a by omega
  have h₂ := curve_nonneg (show 0 ≤ mill i by unfold mill; positivity) a
  unfold singleK
  gcongr

namespace Panel
variable (p : Panel)

def aA := min p.a 14
def aB := min p.a 48
def aC := min p.a 12

def topA := 1 + fix5 p.hi
def topB := Fr.fixed 5 170711 * (1-fix5 p.lo)
def topC := 2 * fix5 p.hi

def ak (i : ℕ) := rk p.aA i p.topA
def bk (w : Fr) (i j : ℕ) :=
  blend w (rk p.aB i p.topB) (single p.aB j p.topB)
def ck (i : ℕ) := rk p.aC i p.topC

variable {p} {m : Mode} {g : Chart} {v : ℝ} {n : ℕ}

theorem topA_ge (hp : p.Good v n) : baseA v ≤ p.topA.val := by
  norm_num [baseA,topA]
  exact hp.vhi

theorem topB_ge (hp : p.Good v n) (hv : Band v) : baseB v ≤ p.topB.val := by
  norm_num [baseB,topB,dec]
  apply mul_le_mul _ _ (by linarith [hv.hi]) (by norm_num)
  · linarith [qhi]
  · linarith [hp.vlo]

theorem topC_ge (hp : p.Good v n) : baseC v ≤ p.topC.val := by
  norm_num [baseC,topC]
  linarith [hp.vhi]

theorem ha (hp : p.Good v n) : 2 ≤ p.aA := le_min (by have := hp.a; omega) (by decide)
theorem hb (hp : p.Good v n) : 2 ≤ p.aB := le_min (by have := hp.a; omega) (by decide)
theorem hc (hp : p.Good v n) : 2 ≤ p.aC := le_min (by have := hp.a; omega) (by decide)

theorem le_degree (m : Mode) (hp : p.Good v n) :
    p.aA ≤ m.degree n ∧ p.aB ≤ m.degree n ∧ p.aC ≤ m.degree n := by
  unfold Mode.degree aA aB aC
  have := hp.nlo
  split <;> omega

theorem ak_ge (hp : p.Good v n) (hv : Band v) (i : ℕ) : 0 ≤ (p.ak i).val := by
  rw [ak,rk_val]
  exact kappa_nonneg (ha hp) _ (hv.a.trans_le (topA_ge hp))

theorem bk_ge (hp : p.Good v n) (hv : Band v) {w : Fr} (hw : w.val ∈ Icc (0:ℝ) 1)
    (i j : ℕ) : 0 ≤ (p.bk w i j).val := by
  rw [bk,blend_val,rk_val,single_val,mix]
  have h := hv.b.trans_le (topB_ge hp hv)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (kappa_nonneg (hb hp) _ h))
    (mul_nonneg hw.1 (Chart.single_nonneg _ h))

theorem ck_ge (hp : p.Good v n) (hv : Band v) (i : ℕ) : 0 ≤ (p.ck i).val := by
  rw [ck,rk_val]
  exact kappa_nonneg (hc hp) _ (hv.c.trans_le (topC_ge hp))

theorem ak_le (hp : p.Good v n) (hv : Band v) (i : ℕ) :
    (p.ak i).val ≤ kappa p.aA i (baseA v) := by
  rw [ak,rk_val]
  exact rk_le (ha hp) i hv.a (topA_ge hp)

theorem bk_le (hp : p.Good v n) (hv : Band v) {w : Fr} (hw : w.val ∈ Icc (0:ℝ) 1)
    (i j : ℕ) :
    (p.bk w i j).val ≤ mix w.val (kappa p.aB i (baseB v)) (singleK p.aB j (baseB v)) := by
  rw [bk,blend_val,rk_val,single_val]
  unfold mix
  have h := topB_ge hp hv
  exact add_le_add (mul_le_mul_of_nonneg_left (rk_le (hb hp) _ hv.b h) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (single_le (hb hp) _ hv.b h) hw.1)

theorem ck_le (hp : p.Good v n) (hv : Band v) (i : ℕ) :
    (p.ck i).val ≤ kappa p.aC i (baseC v) := by
  rw [ck,rk_val]
  exact rk_le (hc hp) i hv.c (topC_ge hp)

end Panel

end MatrixBound

end Sphere.Proofs.M730Work
