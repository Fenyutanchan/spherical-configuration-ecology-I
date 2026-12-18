import SphereWork.M636.DistinctReplay

namespace Sphere.Work.M636

/-- Every row of the de Casteljau triangle is shared between coefficients. -/
def vecSplit7 (r : Bool) (v₀ : V8) : V8 :=
  let v₁ := vecIStep v₀
  let v₂ := vecIStep v₁
  let v₃ := vecIStep v₂
  let v₄ := vecIStep v₃
  let v₅ := vecIStep v₄
  let v₆ := vecIStep v₅
  let v₇ := vecIStep v₆
  if r then #v[v₇.get 0,v₆.get 1,v₅.get 2,v₄.get 3,v₃.get 4,v₂.get 5,v₁.get 6,v₀.get 7]
  else #v[v₀.get 0,v₁.get 0,v₂.get 0,v₃.get 0,v₄.get 0,v₅.get 0,v₆.get 0,v₇.get 0]

theorem vecSplit7_eq (r : Bool) (v : V8) : vecSplit7 r v = vecSplit r v := by
  apply Vector.ext
  intro i h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi <;> subst i <;> cases r <;> rfl

def swapXZ (a : T8) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => Vector.ofFn (fun k => a.coeff k j i)))
def swapYZ (a : T8) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => Vector.ofFn (fun k => a.coeff i k j)))
def splitZ7 (a : T8) (r : Bool) : T8 :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => vecSplit7 r ((a.get i).get j)))
def halfTensor7 (axis : ℕ) (r : Bool) (a : T8) : T8 :=
  match axis with
  | 0 => swapXZ (splitZ7 (swapXZ a) r)
  | 1 => swapYZ (splitZ7 (swapYZ a) r)
  | _ => splitZ7 a r

theorem halfTensor7_eq (axis : ℕ) (r : Bool) (a : T8) :
    halfTensor7 axis r a = halfTensor axis r a := by
  cases axis with
  | zero =>
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    apply Vector.ext
    intro k hk
    simp [halfTensor7,halfTensor,T8.xsplit,swapXZ,splitZ7,vecSplit7_eq,T8.coeff,Vector.get,Fin.cast]
  | succ n =>
    cases n
    · apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      apply Vector.ext
      intro k hk
      simp [halfTensor7,halfTensor,T8.ysplit,swapYZ,splitZ7,vecSplit7_eq,T8.coeff,Vector.get,Fin.cast]
    · simp only [halfTensor7,halfTensor,T8.zsplit,splitZ7,vecSplit7_eq]

end Sphere.Work.M636
