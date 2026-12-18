-- Adapted from formal/SphereWork/M523/ExpIV.lean at 96426d0 by qq290637843 (repository CC BY-NC 4.0).
-- Changed module/namespace to meet task isolation; Series retains only the coefficient portion.
import SphereTasks.Part5

namespace Sphere.Work.M524.Reused

open scoped BigOperators

def S_nat : ℕ := 4398046511104
def S_val : ℤ := 4398046511104

lemma S_posZ : (0 : ℤ) < S_val := by unfold S_val; decide
lemma S_posR : (0 : ℝ) < (S_nat : ℝ) := by unfold S_nat; norm_num
lemma S_val_eq : (S_val : ℝ) = (S_nat : ℝ) := by unfold S_val S_nat; norm_num

abbrev IV := ℤ × ℤ

def InIV (I : IV) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ (S_nat : ℝ) * x ∧ (S_nat : ℝ) * x ≤ (I.2 : ℝ)

def idivDn (a b : ℤ) : ℤ := a / b
def idivUp (a b : ℤ) : ℤ := -((-a) / b)

lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : idivDn a b * b ≤ a := by
  unfold idivDn; exact Int.ediv_mul_le a hb.ne'

lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  unfold idivUp
  have h := Int.ediv_mul_le (-a) hb.ne'
  have h2 := Int.neg_le_neg h
  simpa [neg_mul] using h2

def oneIV : IV := (S_val, S_val)
lemma inIV_one : InIV oneIV 1 := by
  unfold InIV oneIV; rw [S_val_eq]; constructor <;> linarith

def ivRat (p : ℤ) (q : ℕ) : IV := (idivDn (p * S_val) (q : ℤ), idivUp (p * S_val) (q : ℤ))
def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : IV) : IV := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : IV) : IV := (-a.2, -a.1)
def ivScale (a : IV) (k : ℤ) : IV := if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)
def ivDivNat (a : IV) (k : ℕ) : IV := (idivDn a.1 (k : ℤ), idivUp a.2 (k : ℤ))
def ivMul (a b : IV) : IV :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (idivDn (min (min p1 p2) (min p3 p4)) S_val, idivUp (max (max p1 p2) (max p3 p4)) S_val)
def ivSq (a : IV) : IV :=
  if 0 ≤ a.1 then (idivDn (a.1 * a.1) S_val, idivUp (a.2 * a.2) S_val)
  else if a.2 ≤ 0 then (idivDn (a.2 * a.2) S_val, idivUp (a.1 * a.1) S_val)
  else
    let m := max (-a.1) a.2
    (0, idivUp (m * m) S_val)
def ivSqNonneg (a : IV) : IV :=
  let r := ivSq a
  (max 0 r.1, r.2)

def ivSqrtNat (n : ℕ) : IV :=
  let t := n * S_nat * S_nat
  let lo := Nat.sqrt t
  ((lo : ℤ), ((if lo * lo = t then lo else lo + 1 : ℕ) : ℤ))

lemma inIV_ivRat {p : ℤ} {q : ℕ} (hq : 0 < q) : InIV (ivRat p q) ((p : ℝ) / q) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (idivDn (p * S_val) q : ℝ) * q ≤ (p : ℝ) * S_nat := by
    rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (p * S_val) q hqZ
  have h2 : (p : ℝ) * S_nat ≤ (idivUp (p * S_val) q : ℝ) * q := by
    rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (p * S_val) q hqZ
  unfold InIV ivRat
  constructor
  · exact le_of_mul_le_mul_right (by calc (idivDn (p * S_val) q : ℝ) * q ≤ p * S_nat := h1
      _ = S_nat * (p / q) * q := by field_simp [hqR.ne']) hqR
  · exact le_of_mul_le_mul_right (by calc S_nat * ((p : ℝ) / q) * q = p * S_nat := by field_simp [hqR.ne']
      _ ≤ idivUp (p * S_val) q * q := h2) hqR

lemma inIV_bounds {p1 p2 : ℤ} {q : ℕ} (hq : 0 < q) {x : ℝ}
    (h1 : (p1 : ℝ) / q ≤ x) (h2 : x ≤ (p2 : ℝ) / q) :
    InIV (idivDn (p1 * S_val) q, idivUp (p2 * S_val) q) x := by
  have hl := (inIV_ivRat (p := p1) hq).1
  have hu := (inIV_ivRat (p := p2) hq).2
  have hs1 : (S_nat : ℝ) * ((p1 : ℝ) / q) ≤ S_nat * x := mul_le_mul_of_nonneg_left h1 S_posR.le
  have hs2 : (S_nat : ℝ) * x ≤ S_nat * ((p2 : ℝ) / q) := mul_le_mul_of_nonneg_left h2 S_posR.le
  exact ⟨hl.trans hs1, hs2.trans hu⟩

lemma inIV_ivAdd {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivAdd a b) (x + y) := by
  unfold InIV ivAdd; push_cast; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

lemma inIV_ivSub {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivSub a b) (x - y) := by
  unfold InIV ivSub; push_cast; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

lemma inIV_ivNeg {a : IV} {x : ℝ} (ha : InIV a x) : InIV (ivNeg a) (-x) := by
  unfold InIV ivNeg; push_cast; constructor <;> linarith only [ha.1, ha.2]

lemma inIV_ivScale {a : IV} {x : ℝ} (k : ℤ) (ha : InIV a x) :
    InIV (ivScale a k) ((k : ℝ) * x) := by
  unfold InIV ivScale
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; constructor <;> nlinarith only [ha.1, ha.2, hkR]
  · have hkR : (k : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hk
    push_cast; constructor <;> nlinarith only [ha.1, ha.2, hkR]

lemma inIV_ivDivNat {a : IV} {x : ℝ} {k : ℕ} (hk : 0 < k) (ha : InIV a x) :
    InIV (ivDivNat a k) (x / (k : ℝ)) := by
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (idivDn a.1 k : ℝ) * k ≤ a.1 := by exact_mod_cast idivDn_mul_le a.1 k hkZ
  have h2 : (a.2 : ℝ) ≤ idivUp a.2 k * k := by exact_mod_cast le_idivUp_mul a.2 k hkZ
  unfold InIV ivDivNat
  constructor
  · exact le_of_mul_le_mul_right (by
      calc (idivDn a.1 k : ℝ) * k ≤ a.1 := h1
      _ ≤ S_nat * x := ha.1
      _ = S_nat * (x / k) * k := by field_simp [hkR.ne']) hkR
  · exact le_of_mul_le_mul_right (by
      calc S_nat * (x / k) * k = S_nat * x := by field_simp [hkR.ne']
      _ ≤ a.2 := ha.2
      _ ≤ idivUp a.2 k * k := h2) hkR

private lemma mul_between {c y y1 y2 : ℝ} (hy : y1 ≤ y ∧ y ≤ y2) :
    min (c * y1) (c * y2) ≤ c * y ∧ c * y ≤ max (c * y1) (c * y2) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hc),
           (mul_le_mul_of_nonneg_left hy.2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hc),
           (mul_le_mul_of_nonpos_left hy.1 hc).trans (le_max_left _ _)⟩

lemma inIV_ivMul {a b : IV} {x y : ℝ} (ha : InIV a x) (hb : InIV b y) :
    InIV (ivMul a b) (x * y) := by
  set u := (S_nat : ℝ) * x; set v := (S_nat : ℝ) * y
  have hu : (a.1 : ℝ) ≤ u ∧ u ≤ a.2 := ha
  have hv : (b.1 : ℝ) ≤ v ∧ v ≤ b.2 := hb
  have h1 := mul_between (c := u) hv
  have h2 := mul_between (c := b.1) hu
  have h3 := mul_between (c := b.2) hu
  have hmin : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) ≤ u * v := by
    push_cast
    have hb1 : min (a.1 * b.1 : ℝ) (a.2 * b.1) ≤ u * b.1 := by simpa [mul_comm] using h2.1
    have hb2 : min (a.1 * b.2 : ℝ) (a.2 * b.2) ≤ u * b.2 := by simpa [mul_comm] using h3.1
    have hL : min (min (a.1 * b.1 : ℝ) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) ≤ min (u * b.1) (u * b.2) := by
      rw [le_min_iff]; constructor
      · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans hb1
      · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans hb2
    exact hL.trans h1.1
  have hmax : u * v ≤ ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) := by
    push_cast
    have hb1 : u * b.1 ≤ max (a.1 * b.1 : ℝ) (a.2 * b.1) := by simpa [mul_comm] using h2.2
    have hb2 : u * b.2 ≤ max (a.1 * b.2 : ℝ) (a.2 * b.2) := by simpa [mul_comm] using h3.2
    have hR : max (u * b.1) (u * b.2) ≤ max (max (a.1 * b.1 : ℝ) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) := by
      rw [max_le_iff]; constructor
      · exact hb1.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
      · exact hb2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))
    exact h1.2.trans hR
  have hdn : (idivDn (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat ≤ u * v := by
    have h : (idivDn (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat ≤
        ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) := by
      rw [← S_val_eq]; exact_mod_cast idivDn_mul_le _ S_val S_posZ
    exact h.trans hmin
  have hup : u * v ≤ (idivUp (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat := by
    have h : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) ≤
        (idivUp (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) S_val : ℝ) * S_nat := by
      rw [← S_val_eq]; exact_mod_cast le_idivUp_mul _ S_val S_posZ
    exact hmax.trans h
  unfold InIV ivMul
  constructor
  · exact le_of_mul_le_mul_right (by nlinarith only [hdn]) S_posR
  · exact le_of_mul_le_mul_right (by nlinarith only [hup]) S_posR

lemma inIV_ivSq {a : IV} {x : ℝ} (ha : InIV a x) : InIV (ivSq a) (x ^ 2) := by
  set u := (S_nat : ℝ) * x
  have hu : (a.1 : ℝ) ≤ u ∧ u ≤ a.2 := ha
  unfold InIV ivSq
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ a.1 := by exact_mod_cast h1
    have hdn : (idivDn (a.1 * a.1) S_val : ℝ) * S_nat ≤ u * u := by
      have h : (idivDn (a.1 * a.1) S_val : ℝ) * S_nat ≤ (a.1 : ℝ) * a.1 := by
        rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (a.1 * a.1) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h1R]
    have hup : u * u ≤ (idivUp (a.2 * a.2) S_val : ℝ) * S_nat := by
      have h : (a.2 : ℝ) * a.2 ≤ (idivUp (a.2 * a.2) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (a.2 * a.2) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h1R]
    constructor
    · exact le_of_mul_le_mul_right (by calc _ ≤ u * u := hdn
        _ = (S_nat * x ^ 2) * S_nat := by simp only [u]; ring) S_posR
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR
  · have h2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    have hdn : (idivDn (a.2 * a.2) S_val : ℝ) * S_nat ≤ u * u := by
      have h : (idivDn (a.2 * a.2) S_val : ℝ) * S_nat ≤ (a.2 : ℝ) * a.2 := by
        rw [← S_val_eq]; exact_mod_cast idivDn_mul_le (a.2 * a.2) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h2R]
    have hup : u * u ≤ (idivUp (a.1 * a.1) S_val : ℝ) * S_nat := by
      have h : (a.1 : ℝ) * a.1 ≤ (idivUp (a.1 * a.1) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (a.1 * a.1) S_val S_posZ
      nlinarith only [h, hu.1, hu.2, h2R]
    constructor
    · exact le_of_mul_le_mul_right (by calc _ ≤ u * u := hdn
        _ = (S_nat * x ^ 2) * S_nat := by simp only [u]; ring) S_posR
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR
  · set m := max (-a.1) a.2
    have hm1 : -(m : ℝ) ≤ u := by
      have : -(m : ℤ) ≤ a.1 := by omega
      have : -(m : ℝ) ≤ a.1 := by exact_mod_cast this
      linarith only [this, hu.1]
    have hm2 : u ≤ (m : ℝ) := by
      have : a.2 ≤ m := le_max_right _ _
      exact hu.2.trans (by exact_mod_cast this)
    have hup : u * u ≤ (idivUp (m * m) S_val : ℝ) * S_nat := by
      have h : (m : ℝ) * m ≤ (idivUp (m * m) S_val : ℝ) * S_nat := by
        rw [← S_val_eq]; exact_mod_cast le_idivUp_mul (m * m) S_val S_posZ
      nlinarith only [h, hm1, hm2]
    constructor
    · simp; exact mul_nonneg S_posR.le (sq_nonneg x)
    · exact le_of_mul_le_mul_right (by calc (S_nat * x ^ 2) * S_nat = u * u := by simp only [u]; ring
        _ ≤ _ := hup) S_posR

lemma inIV_ivSqNonneg {a : IV} {x : ℝ} (ha : InIV a x) : InIV (ivSqNonneg a) (x ^ 2) := by
  have hs := inIV_ivSq ha
  unfold InIV ivSqNonneg
  dsimp only
  constructor
  · have hnn : (0 : ℝ) ≤ (S_nat : ℝ) * x ^ 2 := mul_nonneg S_posR.le (sq_nonneg x)
    rcases le_max_iff.mp (le_refl (max (0 : ℤ) (ivSq a).1)) with _ | _ <;> push_cast <;> exact max_le_iff.mpr ⟨hnn, hs.1⟩
  · exact hs.2

lemma inIV_ivSqrtNat (n : ℕ) : InIV (ivSqrtNat n) (Real.sqrt (n : ℝ)) := by
  unfold InIV ivSqrtNat
  dsimp only
  set t := n * S_nat * S_nat
  set lo := Nat.sqrt t
  have hS0 : (0 : ℝ) ≤ S_nat := S_posR.le
  have hloN : lo * lo ≤ t := Nat.sqrt_le t
  have hlo : ((lo : ℤ) : ℝ) ^ 2 ≤ ((S_nat : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (lo : ℝ) * lo ≤ (n : ℝ) * S_nat * S_nat := by exact_mod_cast hloN
    push_cast; nlinarith only [this]
  set hi := if lo * lo = t then lo else lo + 1
  have hhiN : t ≤ hi * hi := by
    dsimp only [hi]
    split_ifs with heq
    · exact heq.ge
    · exact Nat.le_of_lt (Nat.lt_succ_sqrt t)
  have hhi : ((S_nat : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ ((hi : ℤ) : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hR : (n : ℝ) * S_nat * S_nat ≤ ((hi : ℤ) : ℝ) * ((hi : ℤ) : ℝ) := by exact_mod_cast hhiN
    nlinarith only [hR]
  constructor
  · exact le_of_sq_le_sq hlo (mul_nonneg hS0 (Real.sqrt_nonneg _))
  · exact le_of_sq_le_sq hhi (by positivity)

def hornerStepIV (U acc : IV) (k : ℕ) : IV :=
  ivAdd oneIV (ivDivNat (ivMul U acc) k)

noncomputable def hornerStepR (u acc : ℝ) (k : ℕ) : ℝ :=
  1 + u * acc / (k : ℝ)

def taylorKs : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

def ivExp (I : IV) : IV :=
  let u := ivDivNat I 64
  let p := taylorKs.foldr (fun k acc => hornerStepIV u acc k) oneIV
  let p' := (max 0 (p.1 - 1), p.2 + 1)
  let e1 := ivSqNonneg p'
  let e2 := ivSqNonneg e1
  let e3 := ivSqNonneg e2
  let e4 := ivSqNonneg e3
  let e5 := ivSqNonneg e4
  ivSqNonneg e5

private lemma foldr_horner_inIV (ks : List ℕ) (hks : ∀ k ∈ ks, 0 < k) {U : IV} {u : ℝ}
    (hu : InIV U u) {acc : IV} {r : ℝ} (hacc : InIV acc r) :
    InIV (ks.foldr (fun k a => hornerStepIV U a k) acc)
         (ks.foldr (fun k a => hornerStepR u a k) r) := by
  induction ks with
  | nil => exact hacc
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hk : 0 < k := hks k (by simp)
    have hks' : ∀ m ∈ ks, 0 < m := fun m hm => hks m (by simp [hm])
    exact inIV_ivAdd inIV_one (inIV_ivDivNat hk (inIV_ivMul hu (ih hks')))

private lemma horner_eq_sum (y : ℝ) :
    taylorKs.foldr (fun k a => hornerStepR y a k) 1 =
      ∑ m ∈ Finset.range 15, y ^ m / (m.factorial : ℝ) := by
  unfold taylorKs hornerStepR
  simp only [List.foldr_cons, List.foldr_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
  ring

private lemma exp_64_pow (y : ℝ) : Real.exp (64 * y) = (((((Real.exp y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
  calc Real.exp (64 * y)
      = Real.exp (((64 : ℕ) : ℝ) * y) := by norm_num
    _ = (Real.exp y) ^ 64 := by rw [Real.exp_nat_mul]
    _ = (((((Real.exp y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring

lemma inIV_ivExp {I : IV} {x : ℝ} (hx : InIV I x)
    (hb : -32 * S_val ≤ I.1 ∧ I.2 ≤ 32 * S_val) :
    InIV (ivExp I) (Real.exp x) := by
  have hxlo : (-32 : ℝ) ≤ x := by
    have h1 : (-32 * S_val : ℤ) ≤ I.1 := hb.1
    have h1R : (-32 : ℝ) * S_nat ≤ (I.1 : ℝ) := by rw [← S_val_eq]; exact_mod_cast h1
    nlinarith only [h1R, hx.1, S_posR]
  have hxhi : x ≤ 32 := by
    have h2 : I.2 ≤ 32 * S_val := hb.2
    have h2R : (I.2 : ℝ) ≤ 32 * S_nat := by rw [← S_val_eq]; exact_mod_cast h2
    nlinarith only [h2R, hx.2, S_posR]
  set y := x / 64
  have hy_abs : |y| ≤ 1 / 2 := by
    rw [abs_le]; dsimp only [y]; constructor <;> linarith only [hxlo, hxhi]
  have hy_le1 : |y| ≤ 1 := le_trans hy_abs (by norm_num)
  have hbound := Real.exp_bound hy_le1 (n := 15) (by decide : 0 < 15)
  have hpow15 : |y| ^ 15 ≤ (1 / 2 : ℝ) ^ 15 :=
    pow_le_pow_left₀ (abs_nonneg y) hy_abs 15
  have herr_num : (1 / 2 : ℝ) ^ 15 * ((15 : ℕ).succ / ((15 : ℕ).factorial * (15 : ℕ))) ≤ 1 / (S_nat : ℝ) := by
    unfold S_nat; norm_num [Nat.factorial]
  have herr : |Real.exp y - ∑ m ∈ Finset.range 15, y ^ m / (m.factorial : ℝ)| ≤ 1 / (S_nat : ℝ) :=
    le_trans hbound (le_trans (mul_le_mul_of_nonneg_right hpow15 (by positivity)) herr_num)
  have hu : InIV (ivDivNat I 64) y := inIV_ivDivNat (by decide) hx
  have hks : ∀ k ∈ taylorKs, 0 < k := fun k hk => by
    unfold taylorKs at hk; fin_cases hk <;> decide
  have hp := foldr_horner_inIV taylorKs hks hu inIV_one
  rw [horner_eq_sum y] at hp
  set p := taylorKs.foldr (fun k acc => hornerStepIV (ivDivNat I 64) acc k) oneIV
  set S_sum := ∑ m ∈ Finset.range 15, y ^ m / (m.factorial : ℝ)
  have he_lo : ((max 0 (p.1 - 1) : ℤ) : ℝ) ≤ S_nat * Real.exp y := by
    have habs := (abs_le.mp herr).1
    have hexp_pos : (0 : ℝ) ≤ S_nat * Real.exp y := mul_nonneg S_posR.le (Real.exp_pos y).le
    have hdiff : ((p.1 - 1 : ℤ) : ℝ) ≤ S_nat * Real.exp y := by
      have h1 : (S_nat : ℝ) * (S_sum - 1 / S_nat) = S_nat * S_sum - 1 := by
        field_simp [S_posR.ne']
      have h2 : (S_nat : ℝ) * S_sum - 1 ≤ S_nat * Real.exp y := by
        have := mul_le_mul_of_nonneg_left (show S_sum - 1 / (S_nat : ℝ) ≤ Real.exp y by linarith only [habs]) S_posR.le
        linarith only [this, h1]
      push_cast; linarith only [hp.1, h2]
    rw [Int.cast_max]; exact max_le_iff.mpr ⟨by simpa using hexp_pos, hdiff⟩
  have he_hi : S_nat * Real.exp y ≤ ((p.2 + 1 : ℤ) : ℝ) := by
    have habs := (abs_le.mp herr).2
    have h1 : (S_nat : ℝ) * (S_sum + 1 / S_nat) = S_nat * S_sum + 1 := by
      field_simp [S_posR.ne']
    have h2 : S_nat * Real.exp y ≤ S_nat * S_sum + 1 := by
      have := mul_le_mul_of_nonneg_left (show Real.exp y ≤ S_sum + 1 / (S_nat : ℝ) by linarith only [habs]) S_posR.le
      linarith only [this, h1]
    push_cast; linarith only [hp.2, h2]
  have hp' : InIV (max 0 (p.1 - 1), p.2 + 1) (Real.exp y) := ⟨he_lo, he_hi⟩
  have h1 := inIV_ivSqNonneg hp'
  have h2 := inIV_ivSqNonneg h1
  have h3 := inIV_ivSqNonneg h2
  have h4 := inIV_ivSqNonneg h3
  have h5 := inIV_ivSqNonneg h4
  have h6 := inIV_ivSqNonneg h5
  have h64 : Real.exp x = (((((Real.exp y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have hx64 : x = 64 * y := by simp only [y]; ring
    rw [hx64, exp_64_pow y]
  unfold ivExp
  simpa only [← h64] using h6

end Sphere.Work.M524.Reused
