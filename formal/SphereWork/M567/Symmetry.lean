import SphereWork.M567.Family

/-!
# M567：固定截面中的构型与分组秩

参照 `B = fam 1 (-a) r b m z` 在 `z ↦ -z` 与 `y ↦ -y` 两个反射下不变。固定截面的参数与
这两个对称交换，故对应构型仍为 `fam` 的形式，其参数是第 0、1、3 个点的坐标。
在参照处四个坐标非零（点互异），八个组值互异（M320 的内积值恰有八个），
由连续性在参照附近保持，于是 `fam_rank` 给出分组秩 3。
-/

noncomputable section
namespace Sphere.Work.M567
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

/-- 参照的坐标。 -/
def ra : ℝ := (1 + √14) / 6
def rb : ℝ := (2*ra - 1) / 4
def rm : ℝ := √(7/12)
def rr : ℝ := √(1 - ra^2)
def rz : ℝ := √(1 - rb^2 - rm^2)

lemma B_fam : B = fam 1 (-ra) rr rb rm rz := rfl

lemma xyz_eta (e : E) : e = xyz (e 0) (e 1) (e 2) := by
  ext i; fin_cases i <;> rfl

lemma xyz_apply (a b c : ℝ) : (xyz a b c) 0 = a ∧ (xyz a b c) 1 = b ∧ (xyz a b c) 2 = c :=
  ⟨rfl,rfl,rfl⟩

/-- 坐标符号变换给出正交变换。 -/
lemma diagO {sx sy sz : ℝ} (hx : sx^2 = 1) (hy : sy^2 = 1) (hz : sz^2 = 1) :
    ∃ U : O, ∀ p : E, U p = xyz (sx * p 0) (sy * p 1) (sz * p 2) := by
  let L : E →ₗ[ℝ] E :=
    { toFun := fun p => xyz (sx * p 0) (sy * p 1) (sz * p 2)
      map_add' := by
        intro p q
        ext i; fin_cases i <;> simp [xyz] <;> ring
      map_smul' := by
        intro c p
        ext i; fin_cases i <;> simp [xyz] <;> ring }
  have l (p : E) : ‖L p‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    change ⟪xyz (sx * p 0) (sy * p 1) (sz * p 2),xyz (sx * p 0) (sy * p 1) (sz * p 2)⟫ = _
    rw [xyz_inner,inner_coord,Fin.sum_univ_three]
    linear_combination (p 0)^2 * hx + (p 1)^2 * hy + (p 2)^2 * hz
  let I : E →ₗᵢ[ℝ] E := ⟨L,l⟩
  exact ⟨I.toLinearIsometryEquiv rfl,fun p => rfl⟩

def σz : Equiv.Perm (Fin 7) :=
  ⟨![0,2,1,4,3,6,5],![0,2,1,4,3,6,5],by decide,by decide⟩
def σy : Equiv.Perm (Fin 7) :=
  ⟨![0,1,2,5,6,3,4],![0,1,2,5,6,3,4],by decide,by decide⟩

lemma B_sym {Q : O} {σ : Equiv.Perm (Fin 7)} {sy sz : ℝ}
    (hQ : ∀ p : E, Q p = xyz (1 * p 0) (sy * p 1) (sz * p 2))
    (h : ∀ i, B (σ i) = xyz ((B i) 0) (sy * (B i) 1) (sz * (B i) 2)) :
    ∀ i, B (σ i) = Q (B i) := fun i => by rw [h,hQ,one_mul]

/-- 固定截面的参数与对称交换，构型亦然。 -/
lemma transport {v : V} (fix : fixedSlice B v.val) {Q : O} {σ : Equiv.Perm (Fin 7)}
    (m : ∀ i, B (σ i) = Q (B i)) (i : Fin 7) :
    sliceMap B v (σ i) = Q (sliceMap B v i) := by
  have a := fix.2 Q σ m i
  change onSlice B v.val (σ i) = Q (onSlice B v.val i)
  simp only [onSlice,sphericalPath,a,m,Q.norm_map,map_add,map_smul]

section sym
variable {v : V} (fix : fixedSlice B v.val)
include fix

/-- 固定截面中的构型属于 `fam`。 -/
lemma fixed_fam :
    sliceMap B v = fam ((sliceMap B v 0) 0) ((sliceMap B v 1) 0) ((sliceMap B v 1) 2)
      ((sliceMap B v 3) 0) ((sliceMap B v 3) 1) ((sliceMap B v 3) 2) := by
  obtain ⟨Rz,hRz⟩ := diagO (sx := 1) (sy := 1) (sz := -1) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨Ry,hRy⟩ := diagO (sx := 1) (sy := -1) (sz := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have mz : ∀ i, B (σz i) = Rz (B i) := by
    intro i
    rw [hRz]
    fin_cases i <;> simp [B_fam,fam,σz,xyz]
  have my : ∀ i, B (σy i) = Ry (B i) := by
    intro i
    rw [hRy]
    fin_cases i <;> simp [B_fam,fam,σy,xyz]
  set X := sliceMap B v with hX
  have tz := transport fix mz
  have ty := transport fix my
  rw [← hX] at tz ty
  have z0 := tz 0
  have y0 := ty 0
  have y1 := ty 1
  have z1 := tz 1
  have z3 := tz 3
  have y3 := ty 3
  have y4 := ty 4
  simp only [σz,σy,Equiv.coe_fn_mk,Matrix.cons_val] at z0 y0 y1 z1 z3 y3 y4
  rw [hRz] at z0 z1 z3
  rw [hRy] at y0 y1 y3 y4
  have p2 : (X 0) 2 = 0 := by
    have := congrArg (fun e : E => e 2) z0
    simp only [xyz] at this
    change (X 0) 2 = -1 * (X 0) 2 at this
    linarith
  have p1 : (X 0) 1 = 0 := by
    have := congrArg (fun e : E => e 1) y0
    change (X 0) 1 = -1 * (X 0) 1 at this
    linarith
  have q1 : (X 1) 1 = 0 := by
    have := congrArg (fun e : E => e 1) y1
    change (X 1) 1 = -1 * (X 1) 1 at this
    linarith
  funext i
  fin_cases i
  · change X 0 = xyz ((X 0) 0) 0 0
    calc X 0 = xyz ((X 0) 0) ((X 0) 1) ((X 0) 2) := xyz_eta _
      _ = xyz ((X 0) 0) 0 0 := by rw [p1,p2]
  · change X 1 = xyz ((X 1) 0) 0 ((X 1) 2)
    calc X 1 = xyz ((X 1) 0) ((X 1) 1) ((X 1) 2) := xyz_eta _
      _ = xyz ((X 1) 0) 0 ((X 1) 2) := by rw [q1]
  · change X 2 = xyz ((X 1) 0) 0 (-(X 1) 2)
    rw [z1]; simp only [one_mul,q1,neg_one_mul]
  · exact xyz_eta _
  · change X 4 = xyz ((X 3) 0) ((X 3) 1) (-(X 3) 2)
    rw [z3]; simp only [one_mul,neg_one_mul]
  · change X 5 = xyz ((X 3) 0) (-(X 3) 1) ((X 3) 2)
    rw [y3]; simp only [one_mul,neg_one_mul]
  · change X 6 = xyz ((X 3) 0) (-(X 3) 1) (-(X 3) 2)
    rw [y4,z3]; simp only [one_mul,neg_one_mul,xyz]
    rfl

end sym

/-- 参照的八个组值互异（M320）。 -/
lemma G_ref_inj (h320 : M320) : Function.Injective (G 1 (-ra) rr rb rm rz) := by
  set g := G 1 (-ra) rr rb rm rz
  have sub : InnerValues B ⊆ Set.range g := by
    rintro t ⟨i,j,hij,rfl⟩
    obtain ⟨k,hk⟩ := ip_mem 1 (-ra) rr rb rm rz i j hij
    exact ⟨k,hk.symm⟩
  have fin : (Set.range g).Finite := Set.finite_range g
  have le := Set.ncard_le_ncard sub fin
  rw [show InnerValues B = InnerValues reference7 from rfl,h320.2.2.2.2.2.2.1] at le
  have card : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 8)).card := by
    apply le_antisymm Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin]
    have e : (Set.range g).ncard = (Finset.univ.image g).card := by
      rw [← Set.ncard_coe_finset,Finset.coe_image,Finset.coe_univ,Set.image_univ]
    omega
  have inj := Finset.card_image_iff.mp card
  exact fun a b e => inj (by simp) (by simp) e

/-- 固定截面中、参照附近的构型分组秩为 3。 -/
theorem fixed_rank (h320 : M320) :
    ∀ᶠ v in 𝓝 (0:V), fixedSlice B v.val → EdgeRank (sliceMap B v) 3 := by
  have conf := configured h320
  have cs : Continuous (sliceMap B) := (slice_smooth conf).continuous
  have co (i : Fin 7) (a : Fin 3) : Continuous (fun v : V => (sliceMap B v i) a) :=
    (component_smooth i a).continuous.comp cs
  let par (v : V) : Fin 6 → ℝ := ![(sliceMap B v 0) 0,(sliceMap B v 1) 0,(sliceMap B v 1) 2,
    (sliceMap B v 3) 0,(sliceMap B v 3) 1,(sliceMap B v 3) 2]
  have b0 : (sliceMap B 0 0) 0 = 1 := by rw [slice_zero]; rfl
  have b1 : (sliceMap B 0 1) 0 = -ra := by rw [slice_zero]; rfl
  have b2 : (sliceMap B 0 1) 2 = rr := by rw [slice_zero]; rfl
  have b3 : (sliceMap B 0 3) 0 = rb := by rw [slice_zero]; rfl
  have b4 : (sliceMap B 0 3) 1 = rm := by rw [slice_zero]; rfl
  have b5 : (sliceMap B 0 3) 2 = rz := by rw [slice_zero]; rfl
  have nr : rr ≠ 0 := by
    intro h
    have : B 1 = B 2 := by rw [B_fam]; simp [fam,h]
    exact absurd (conf.1 this) (by decide)
  have nz : rz ≠ 0 := by
    intro h
    have : B 3 = B 4 := by rw [B_fam]; simp [fam,h]
    exact absurd (conf.1 this) (by decide)
  have nm : rm ≠ 0 := by
    intro h
    have : B 3 = B 5 := by rw [B_fam]; simp [fam,h]
    exact absurd (conf.1 this) (by decide)
  have ev0 : ∀ᶠ v in 𝓝 (0:V), (sliceMap B v 0) 0 ≠ 0 :=
    (co 0 0).continuousAt.eventually_ne (by rw [b0]; norm_num)
  have ev1 : ∀ᶠ v in 𝓝 (0:V), (sliceMap B v 1) 2 ≠ 0 :=
    (co 1 2).continuousAt.eventually_ne (by rw [b2]; exact nr)
  have ev2 : ∀ᶠ v in 𝓝 (0:V), (sliceMap B v 3) 2 ≠ 0 :=
    (co 3 2).continuousAt.eventually_ne (by rw [b5]; exact nz)
  have ev3 : ∀ᶠ v in 𝓝 (0:V), (sliceMap B v 3) 1 ≠ 0 :=
    (co 3 1).continuousAt.eventually_ne (by rw [b4]; exact nm)
  have gc (k : Fin 8) : Continuous (fun v : V => G ((sliceMap B v 0) 0) ((sliceMap B v 1) 0)
      ((sliceMap B v 1) 2) ((sliceMap B v 3) 0) ((sliceMap B v 3) 1) ((sliceMap B v 3) 2) k) := by
    fin_cases k <;> simp only [G,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      fun_prop
  have inj0 := G_ref_inj h320
  have evG : ∀ᶠ v in 𝓝 (0:V), ∀ k l : Fin 8, k ≠ l →
      G ((sliceMap B v 0) 0) ((sliceMap B v 1) 0) ((sliceMap B v 1) 2) ((sliceMap B v 3) 0)
        ((sliceMap B v 3) 1) ((sliceMap B v 3) 2) k ≠
      G ((sliceMap B v 0) 0) ((sliceMap B v 1) 0) ((sliceMap B v 1) 2) ((sliceMap B v 3) 0)
        ((sliceMap B v 3) 1) ((sliceMap B v 3) 2) l := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    by_cases hkl : k = l
    · exact Eventually.of_forall fun _ h => absurd hkl h
    · have ne0 : G 1 (-ra) rr rb rm rz k ≠ G 1 (-ra) rr rb rm rz l :=
        fun e => hkl (inj0 e)
      have c := ((gc k).sub (gc l)).continuousAt (x := (0:V))
      have hne : (fun v : V => G ((sliceMap B v 0) 0) ((sliceMap B v 1) 0)
          ((sliceMap B v 1) 2) ((sliceMap B v 3) 0) ((sliceMap B v 3) 1)
          ((sliceMap B v 3) 2) k - G ((sliceMap B v 0) 0) ((sliceMap B v 1) 0)
          ((sliceMap B v 1) 2) ((sliceMap B v 3) 0) ((sliceMap B v 3) 1)
          ((sliceMap B v 3) 2) l) 0 ≠ 0 := by
        simp only [b0,b1,b2,b3,b4,b5]
        exact sub_ne_zero.mpr ne0
      filter_upwards [c.eventually_ne hne] with v hv _
      exact sub_ne_zero.mp hv
  filter_upwards [ev0,ev1,ev2,ev3,evG] with v h0 h1 h2 h3 hG
  intro fix
  rw [fixed_fam fix]
  exact fam_rank (fun k l e => by_contra fun h => hG k l h e) h0 h1 h2 h3

end Sphere.Work.M567
