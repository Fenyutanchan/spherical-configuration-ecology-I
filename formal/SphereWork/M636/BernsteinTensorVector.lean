import SphereWork.M636.BernsteinVector

namespace Sphere.Work.M636

abbrev V8 := Vector ℤ 8
abbrev T8 := Vector (Vector V8 8) 8

def T8.coeff (a : T8) (i j k : Fin 8) : ℤ := ((a.get i).get j).get k

def T8.tensor (a : T8) (i j k : ℕ) : ℤ :=
  if h₁ : i < 8 then
    if h₂ : j < 8 then
      if h₃ : k < 8 then a.coeff ⟨i,h₁⟩ ⟨j,h₂⟩ ⟨k,h₃⟩ else 0
    else 0
  else 0

def T8.zsplit (a : T8) (r : Bool) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => vecSplit r ((a.get i).get j)))

def T8.ysplit (a : T8) (r : Bool) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => Vector.ofFn (fun k =>
    let l : V8 := Vector.ofFn (fun j' => a.coeff i j' k)
    (vecSplit r l).get j)))

def T8.xsplit (a : T8) (r : Bool) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => Vector.ofFn (fun k =>
    let l : V8 := Vector.ofFn (fun i' => a.coeff i' j k)
    (vecSplit r l).get i)))

/-- A split only looks at the first d+1 parent coefficients. -/
theorem splitLine_congr (r : Bool) (d i : ℕ) (hi : i ≤ d) (c e : ℕ → ℤ)
    (h : ∀ j ≤ d, c j = e j) : splitLine r d c i = splitLine r d e i := by
  cases r
  · simp only [splitLine, Bool.false_eq_true, ↓reduceIte]
    apply iDC_congr
    intro j hj
    apply h
    omega
  · simp only [splitLine, ↓reduceIte]
    apply iDC_congr
    intro j hj
    apply h
    omega

theorem T8.zsplit_spec (a : T8) (r : Bool) (i j k : ℕ)
    (hi : i < 8) (hj : j < 8) (hk : k < 8) :
    (a.zsplit r).tensor i j k = splitZ r 7 a.tensor i j k := by
  let l : V8 := (a.get ⟨i,hi⟩).get ⟨j,hj⟩
  have e : (a.zsplit r).tensor i j k = vecGet (vecSplit r l) k := by
    simp [T8.zsplit,T8.tensor,hi,hj,hk,T8.coeff,vecGet,l,Vector.get, Fin.cast]
  rw [e,vecSplit_spec r _ k hk]
  apply splitLine_congr r 7 k (by omega)
  intro k' hk'
  simp [vecGet,T8.tensor,T8.coeff,l,hi,hj,show k' < 8 by omega]

theorem T8.ysplit_spec (a : T8) (r : Bool) (i j k : ℕ)
    (hi : i < 8) (hj : j < 8) (hk : k < 8) :
    (a.ysplit r).tensor i j k = splitY r 7 a.tensor i j k := by
  let l : V8 := Vector.ofFn (fun j' => a.coeff ⟨i,hi⟩ j' ⟨k,hk⟩)
  have e : (a.ysplit r).tensor i j k = vecGet (vecSplit r l) j := by
    simp [T8.ysplit,T8.tensor,hi,hj,hk,T8.coeff,vecGet,l,Vector.get, Fin.cast]
  rw [e,vecSplit_spec r _ j hj]
  apply splitLine_congr r 7 j (by omega)
  intro j' hj'
  simp [vecGet,T8.tensor,T8.coeff,l,hi,hk,show j' < 8 by omega,Vector.get, Fin.cast]

theorem T8.xsplit_spec (a : T8) (r : Bool) (i j k : ℕ)
    (hi : i < 8) (hj : j < 8) (hk : k < 8) :
    (a.xsplit r).tensor i j k = splitX r 7 a.tensor i j k := by
  let l : V8 := Vector.ofFn (fun i' => a.coeff i' ⟨j,hj⟩ ⟨k,hk⟩)
  have e : (a.xsplit r).tensor i j k = vecGet (vecSplit r l) i := by
    simp [T8.xsplit,T8.tensor,hi,hj,hk,T8.coeff,vecGet,l,Vector.get, Fin.cast]
  rw [e,vecSplit_spec r _ i hi]
  apply splitLine_congr r 7 i (by omega)
  intro i' hi'
  simp [vecGet,T8.tensor,T8.coeff,l,hj,hk,show i' < 8 by omega,Vector.get, Fin.cast]

end Sphere.Work.M636