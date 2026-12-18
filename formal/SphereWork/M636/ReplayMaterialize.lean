import SphereWork.M636.DistinctFastReplay

namespace Sphere.Work.M636
open Lean Elab Command
open Lean.Meta (mkArrayLit)

theorem qBox_extensional (b c : QBox)
    (x : b.x = c.x) (y : b.y = c.y) (z : b.z = c.z) : b = c := by
  cases b
  cases c
  congr

/- Materialization supplies witness numerals only, not proofs. Each rounded
transition and every leaf comparison is checked by a separate kernel proof. -/
namespace ReplayMaterialize

private def numeral (i : Int) : CommandElabM (TSyntax `term) := do
  let n : TSyntax `term := ⟨Syntax.mkNumLit (toString i.natAbs)⟩
  if i < 0 then `(- $n) else pure n

private def point (r : ℚ) : CommandElabM (TSyntax `term) := do
  let n ← numeral r.num
  let d : TSyntax `term := ⟨Syntax.mkNumLit (toString r.den)⟩
  `(($n : ℚ) / $d)

private def interval (p : QInterval) : CommandElabM (TSyntax `term) := do
  let l ← point p.1
  let u ← point p.2
  `(($l,$u))

private def box (b : QBox) : CommandElabM (TSyntax `term) := do
  let x ← interval b.x
  let y ← interval b.y
  let z ← interval b.z
  `(QBox.mk $x $y $z)

private def vector8Type (ty : Expr) : Expr :=
  mkApp2 (mkConst ``Vector [Level.zero]) ty (mkNatLit 8)

private def vector8Expr (ty : Expr) (entries : Array Expr) : MetaM Expr := do
  let data ← mkArrayLit ty entries.toList
  let h := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit 8)
  return mkAppN (mkConst ``Vector.mk [Level.zero]) #[ty, mkNatLit 8, data, h]

private def tensorExpr (a : T8) : MetaM Expr := do
  let intTy := mkConst ``Int
  let rowTy := vector8Type intTy
  let planeTy := vector8Type rowTy
  let row := fun r : V8 => vector8Expr intTy (r.toArray.map mkIntLit)
  let plane := fun v : Vector V8 8 => do
    let rows ← v.toArray.mapM row
    vector8Expr rowTy rows
  let planes ← a.toArray.mapM plane
  vector8Expr planeTy planes

private def emitTensor (id : Ident) (a : T8) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  liftTermElabM do
    let val ← tensorExpr a
    let ty := vector8Type (vector8Type (vector8Type (mkConst ``Int)))
    addDecl <| Declaration.defnDecl {
      name := ns ++ id.getId
      levelParams := []
      type := ty
      value := val
      hints := ReducibilityHints.regular 1
      safety := DefinitionSafety.safe }

private def sym (tag path : String) : Ident :=
  mkIdent (Name.mkSimple (tag ++ path))

private def replayProp (fuel depth : Nat) (b a d : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
    (mkAppN (mkConst ``checkFast) #[mkNatLit fuel,mkNatLit depth,b,a,d])
    (mkConst ``Bool.true)

private def boolTrue (x : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) x (mkConst ``Bool.true)

private def staticConst (ns : Name) (tag path : String) : Expr :=
  mkConst (ns ++ (sym tag path).getId)

private def checkedDecl (name : Name) (type value : Expr) : TermElabM Unit := do
  withOptions (fun options => Lean.Elab.async.set options false) do
    addDecl <| Declaration.thmDecl {
      name := name
      levelParams := []
      type := type
      value := value }

private def emitTable (name : Name) (tab : V8) : TermElabM Expr := do
  let intTy := mkConst ``Int
  let value ← vector8Expr intTy (tab.toArray.map mkIntLit)
  addDecl <| Declaration.defnDecl {
    name := name
    levelParams := []
    type := vector8Type intTy
    value := value
    hints := ReducibilityHints.regular 1
    safety := DefinitionSafety.safe }
  return mkConst name

private def leafProof (ns : Name) (path : String) (bv : QBox) (dv : T8) (b a d : Expr) :
    TermElabM Expr := do
  if sortedCut bv then
    let h ← Meta.mkDecideProof (boolTrue (mkApp (mkConst ``sortedCut) b))
    return mkAppN (mkConst ``fastDirect_sorted) #[b,a,d,h]
  if determinantCut dv then
    let h ← Meta.mkDecideProof (boolTrue (mkApp (mkConst ``determinantCut) d))
    return mkAppN (mkConst ``fastDirect_det) #[b,a,d,h]
  let tx ← emitTable (ns ++ (sym "tx" path).getId) (intTangentTable bv.x)
  let ty ← emitTable (ns ++ (sym "ty" path).getId) (intTangentTable bv.y)
  let tz ← emitTable (ns ++ (sym "tz" path).getId) (intTangentTable bv.z)
  let bx := mkApp (mkConst ``QBox.x) b
  let byy := mkApp (mkConst ``QBox.y) b
  let bz := mkApp (mkConst ``QBox.z) b
  let optPf := fun x => Meta.mkDecideProof (boolTrue (mkApp (mkConst ``optSound) x))
  let tablePf := fun x t => Meta.mkEq (mkApp (mkConst ``intTangentTable) x) t >>= Meta.mkDecideProof
  let hx ← optPf bx
  let hy ← optPf byy
  let hz ← optPf bz
  let ex ← tablePf bx tx
  let ey ← tablePf byy ty
  let ez ← tablePf bz tz
  let comp ← Meta.mkDecideProof (boolTrue (mkAppN (mkConst ``intTangentCompare) #[tx,ty,tz,a]))
  return mkAppN (mkConst ``fastDirect_tables) #[b,a,d,tx,ty,tz,hx,hy,hz,ex,ey,ez,comp]

private def emitLeaf (fuel depth : ℕ) (path : String) (bv : QBox) (dv : T8) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let b := staticConst ns "b" path
  let a := staticConst ns "a" path
  let d := staticConst ns "d" path
  liftTermElabM do
    let cut ← leafProof ns path bv dv b a d
    let proof := mkAppN (mkConst ``checkFast_leaf) #[mkNatLit fuel,mkNatLit depth,b,a,d,cut]
    checkedDecl (ns ++ (sym "p" path).getId) (replayProp fuel depth b a d) proof

theorem replay_child_cast (f depth : Nat) (b b' : QBox) (a a' d d' : T8)
    (hb : b = b') (ha : a = a') (hd : d = d')
    (h : checkFast f depth b' a' d' = true) :
    checkFast f depth b a d = true := by
  rw [hb,ha,hd]
  exact h

private def proveQBoxEq (b c : Expr) : MetaM Expr := do
  let agree := fun proj : Name =>
    Meta.mkEq (mkApp (mkConst proj) b) (mkApp (mkConst proj) c) >>= Meta.mkDecideProof
  let hx ← agree ``QBox.x
  let hy ← agree ``QBox.y
  let hz ← agree ``QBox.z
  return mkAppN (mkConst ``qBox_extensional) #[b,c,hx,hy,hz]

private def emitJoin (fuel depth : ℕ) (path : String) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let b := staticConst ns "b" path
  let a := staticConst ns "a" path
  let d := staticConst ns "d" path
  let c := fun r : Bool => do
    let childPath := path ++ (if r then "1" else "0")
    let cb := staticConst ns "b" childPath
    let ca := staticConst ns "a" childPath
    let cd := staticConst ns "d" childPath
    let cp := staticConst ns "p" childPath
    let direction := mkConst (if r then ``Bool.true else ``Bool.false)
    let k := mkNatLit (depth%3)
    let b' := mkApp3 (mkConst ``halfBox) k direction b
    let a' := mkApp3 (mkConst ``halfTensor7) k direction a
    let d' := mkApp3 (mkConst ``halfTensor7) k direction d
    let hb ← proveQBoxEq b' cb
    let haT ← Meta.mkEq a' ca
    let hdT ← Meta.mkEq d' cd
    let ha ← Meta.mkDecideProof haT
    let hd ← Meta.mkDecideProof hdT
    return mkAppN (mkConst ``replay_child_cast)
      #[mkNatLit fuel,mkNatLit (depth+1),b',cb,a',ca,d',cd,hb,ha,hd,cp]
  liftTermElabM do
    let p0 ← c false
    let p1 ← c true
    let proof := mkAppN (mkConst ``checkFast_join) #[mkNatLit fuel,mkNatLit depth,b,a,d,p0,p1]
    checkedDecl (ns ++ (sym "p" path).getId) (replayProp (fuel+1) depth b a d) proof

private def emitData (path : String) (b : QBox) (a d : T8) : CommandElabM Unit := do
  let bb := sym "b" path
  let aa := sym "a" path
  let dd := sym "d" path
  let vb ← box b
  elabCommand (← `(def $bb : QBox := $vb))
  emitTensor aa a
  emitTensor dd d

private def emit : (fuel depth : ℕ) → String → QBox → T8 → T8 → CommandElabM Unit
  | 0, depth, path, b, a, d => do
    emitData path b a d
    emitLeaf 0 depth path b d
  | fuel+1, depth, path, b, a, d => do
    emitData path b a d
    if fastDirect b a d then
      emitLeaf (fuel+1) depth path b d
    else
      let k := depth%3
      emit fuel (depth+1) (path ++ "0") (halfBox k false b) (halfTensor7 k false a) (halfTensor7 k false d)
      emit fuel (depth+1) (path ++ "1") (halfBox k true b) (halfTensor7 k true a) (halfTensor7 k true d)
      emitJoin fuel depth path

private def fromPath (path : String) : Nat × QBox × T8 × T8 :=
  path.toList.foldl (fun (n,b,a,d) c =>
    let r := c == '1'
    let k := n%3
    (n+1, halfBox k r b, halfTensor7 k r a, halfTensor7 k r d)) (0,initialBox,initialA,initialD)

/-- The supplied path selects a depth in the finite certificate tree. -/
elab "m636_materialize " path:str : command => do
  let s := path.getString
  unless s.toList.all (fun c => c == '0' || c == '1') do
    throwError "Subdivision path must be binary"
  let (n,b,a,d) := fromPath s
  emit (48-n) n ("r" ++ s) b a d


/-- Join two already checked child declarations; never replay child trees. -/
elab "m636_join " path:str : command => do
  let s := path.getString
  unless s.length < 48 && s.toList.all (fun c => c == '0' || c == '1') do
    throwError "Invalid internal subdivision path"
  let (n,b,a,d) := fromPath s
  emitData ("r" ++ s) b a d
  emitJoin (47-n) n ("r" ++ s)

end ReplayMaterialize
end Sphere.Work.M636
