import SphereWork.M636.DistinctFastHalves

namespace Sphere.Work.M636

/-- Evaluates the rational tangent exactly once per axis and index.
Separately rounding each entry downward is conservative. -/
def intTangentTable (b : QInterval) : Vector ℤ 8 :=
  Vector.ofFn (fun i => (tangentCoeff b i.val).floor)

def intTangentCompare (tx ty tz : V8) (A : T8) : Bool :=
  decide (∀ i j k : Fin 8, A.coeff i j k ≤ tx.get i + ty.get j + tz.get k)

def intTangentCut (b : QBox) (A : T8) : Bool :=
  optSound b.x && optSound b.y && optSound b.z &&
    intTangentCompare (intTangentTable b.x) (intTangentTable b.y) (intTangentTable b.z) A

theorem intTangentCut_sound (b : QBox) (A : T8)
    (h : intTangentCut b A = true) : tangentCut b A = true := by
  unfold intTangentCut intTangentCompare at h
  unfold tangentCut
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨h.1,?_⟩
  intro i j k
  have h' : (A.coeff i j k : ℚ) ≤
      ((intTangentTable b.x).get i : ℚ)+((intTangentTable b.y).get j : ℚ)+
        ((intTangentTable b.z).get k : ℚ) := by exact_mod_cast h.2 i j k
  apply h'.trans
  simp [intTangentTable,tangentTable,Vector.get,Fin.cast]
  have x : ((tangentCoeff b.x i.val).floor : ℚ) ≤ tangentCoeff b.x i.val := Rat.floor_le _
  have y : ((tangentCoeff b.y j.val).floor : ℚ) ≤ tangentCoeff b.y j.val := Rat.floor_le _
  have z : ((tangentCoeff b.z k.val).floor : ℚ) ≤ tangentCoeff b.z k.val := Rat.floor_le _
  exact add_le_add (add_le_add x y) z

def fastDirect (b : QBox) (A D : T8) : Bool :=
  sortedCut b || determinantCut D || intTangentCut b A

theorem fastDirect_tables (b : QBox) (A D : T8) (tx ty tz : V8)
    (hx : optSound b.x = true) (hy : optSound b.y = true) (hz : optSound b.z = true)
    (ex : intTangentTable b.x = tx) (ey : intTangentTable b.y = ty)
    (ez : intTangentTable b.z = tz) (hc : intTangentCompare tx ty tz A = true) :
    fastDirect b A D = true := by
  simp only [fastDirect, intTangentCut, hx, hy, hz, ex, ey, ez, hc, Bool.and_self, Bool.or_true]

theorem fastDirect_sorted (b : QBox) (A D : T8) (h : sortedCut b = true) :
    fastDirect b A D = true := by
  simp [fastDirect,h]

theorem fastDirect_det (b : QBox) (A D : T8) (h : determinantCut D = true) :
    fastDirect b A D = true := by
  simp [fastDirect,h]

theorem fastDirect_sound (b : QBox) (A D : T8)
    (h : fastDirect b A D = true) : (sortedCut b || determinantCut D || tangentCut b A) = true := by
  unfold fastDirect at h
  simp only [Bool.or_eq_true] at h ⊢
  exact h.elim Or.inl (fun hh => Or.inr (intTangentCut_sound b A hh))

def checkFast : ℕ → ℕ → QBox → T8 → T8 → Bool
  | 0, _, b,A,D => fastDirect b A D
  | f+1, depth, b,A,D =>
    if fastDirect b A D then true else
    let a := depth % 3
    checkFast f (depth+1) (halfBox a false b)
      (halfTensor7 a false A) (halfTensor7 a false D) &&
    checkFast f (depth+1) (halfBox a true b)
      (halfTensor7 a true A) (halfTensor7 a true D)

theorem checkFast_sound (f depth : ℕ) (b : QBox) (A D : T8)
    (h : checkFast f depth b A D = true) : checkDistinctCert f depth b A D = true := by
  induction f generalizing depth b A D with
  | zero => exact fastDirect_sound b A D h
  | succ f ih =>
    rw [checkDistinctCert]
    split
    · rfl
    · rename_i hf
      have hF : fastDirect b A D ≠ true := fun ht => hf (fastDirect_sound b A D ht)
      rw [checkFast, if_neg hF] at h
      simp only [Bool.and_eq_true,halfTensor7_eq] at h ⊢
      exact ⟨ih _ _ _ _ h.1,ih _ _ _ _ h.2⟩

theorem checkFast_leaf (f d : ℕ) (b : QBox) (A D : T8) (h : fastDirect b A D = true) :
    checkFast f d b A D = true := by
  cases f <;> simp [checkFast,h]

theorem checkFast_join (f d : ℕ) (b : QBox) (A D : T8)
    (h₀ : checkFast f (d+1) (halfBox (d%3) false b)
      (halfTensor7 (d%3) false A) (halfTensor7 (d%3) false D) = true)
    (h₁ : checkFast f (d+1) (halfBox (d%3) true b)
      (halfTensor7 (d%3) true A) (halfTensor7 (d%3) true D) = true) :
    checkFast (f+1) d b A D = true := by
  rw [checkFast]
  split
  · rfl
  · simpa only [Bool.and_eq_true] using And.intro h₀ h₁

end Sphere.Work.M636