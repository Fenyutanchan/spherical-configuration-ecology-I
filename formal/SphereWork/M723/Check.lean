import SphereWork.M723.BandCode

/-!
# M723：核内核验器

按 `global.tree` 的先序二分重建角盒；叶的证书类型由数据给出：

* `ex`：角域排除（原程序第 1 类）；
* `top`、`two`、`three`、`spA`、`spB`：前三条边界的矛盾（第 2 类）；
* `sm`、`lg`：盒落在驻点区域（第 3 类）；
* `cmp`、`cube`：高度与次数段比较（第 5、6 类），数据为 `C723.bin` 中该叶的原始字节（小端自然数）。

所有判据只用自然数与整数运算，供 `decide +kernel` 归约。
-/

namespace Sphere.Work.M723
open G

/-- 二十八条边（按 `(i,j)`, `i<j` 字典序）所在的组。 -/
def EG : List Nat := [0, 4, 5, 7, 6, 10, 11, 5, 4, 7, 6, 10, 11, 1, 12, 13, 9, 8, 12, 13, 9, 8, 2, 14, 16, 17, 15, 3]
/-- 组的重数。 -/
def WL : List Nat := [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]
/-- `⌈0.53·2^64⌉` 等门槛。 -/
def T53 : Nat := 9776774359066062357
def T97 : Nat := 17893341751498265068
def T1395 : Nat := 25733207982824824505
def T485 : Nat := 8946670875749132534

/-- 行 `[c, v₀, …, v₆]` 的仿射式在 `[0,1]^7` 上的最小值（偏移表示，下溢截成零）。 -/
def rowMin (r : List Nat) : Nat :=
  match r with
  | [] => 0
  | c :: vs => vs.foldl (fun acc v => Nat.sub acc (Nat.sub B v)) c

/-- 十八组内积的盒上下界。 -/
def lows (s : St) : List Nat := (eaffL s).map rowMin
/-- 第 `e` 条边的下界。 -/
def lowE (s : St) (e : Nat) : Nat := (lows s).getD (EG.getD e 0) 0

/-- 盒中心三角值的区间半径都不超过 `2^-52`。 -/
def rhoOK (s : St) : Bool :=
  Nat.ble s.l.cr 4096 && Nat.ble s.l.sr 4096 && Nat.ble s.m.cr 4096 && Nat.ble s.m.sr 4096 &&
  Nat.ble s.p.cr 4096 && Nat.ble s.p.sr 4096 && Nat.ble s.q.cr 4096 && Nat.ble s.q.sr 4096 &&
  Nat.ble s.x.cr 4096 && Nat.ble s.x.sr 4096 && Nat.ble s.d.cr 4096 && Nat.ble s.d.sr 4096 &&
  Nat.ble s.f.cr 4096 && Nat.ble s.f.sr 4096

/-- 第 1 类：`ℓ+m > 2.078`、`ℓ > m`、`|d|+p+q > π-θ` 或 `x > p` 在全盒成立。 -/
def ex1 (s : St) : Bool :=
  let L := rad 0 s.l.k
  let M := rad 1 s.m.k
  let P := rad 2 s.p.k
  let Q := rad 3 s.q.k
  let X := rad 4 s.x.k
  let D := rad 5 s.d.k
  Nat.blt (Nat.add (Nat.mul 1000 (Nat.add (Nat.add L M) B2)) (Nat.mul 2078 U64))
      (Nat.mul 1000 (Nat.add s.l.c s.m.c)) ||
    Nat.blt (Nat.add (Nat.add s.m.c L) M) s.l.c ||
    Nat.blt (Nat.add (Nat.mul 1024 (Nat.add (Nat.add (Nat.add D P) Q) B2)) (Nat.mul 2181 U64))
      (Nat.mul 1024 (Nat.add (Nat.add (mag s.d.c) s.p.c) s.q.c)) ||
    Nat.blt (Nat.add (Nat.add s.p.c X) P) s.x.c

/-- 特殊判据 A：`cos ℓ · cos (p-x) ≥ 0.485`。 -/
def spAok (s : St) : Bool :=
  let ca := spA1 s
  let bp := Nat.add s.p.c (rad 2 s.p.k)
  let bx := Nat.sub s.x.c (rad 4 s.x.k)
  let cb := bif Nat.ble bp bx then Nat.add B U64 else spA2 s
  Nat.ble bp (Nat.add bx (Nat.mul 3 U64)) && Nat.blt B ca && Nat.blt B cb &&
    Nat.ble (Nat.add B T485) (omul ca cb)

/-- 特殊判据 B：`cos m · cos (|f|-q) ≥ 0.485`。 -/
def spBok (s : St) : Bool :=
  let cm := spB1 s
  let af := mag s.f.c
  let qc := Nat.sub s.q.c B
  let bnd := Nat.add (Nat.add (Nat.add (Nat.sub af qc) (Nat.sub qc af)) (rad 6 s.f.k)) (rad 3 s.q.k)
  let cbb := bif Nat.ble B s.f.c then spB2P s else spB2N s
  Nat.blt bnd (Nat.mul 3 U64) && Nat.blt B cm && Nat.blt B cbb && Nat.ble (Nat.add B T485) (omul cm cbb)

/-- `|x| + X`、`|d| + D`、`|y| + X + D`、`|z| + X + D + F`、`|f| + F`（单位 `2^-64`）。 -/
def x1 (s : St) : Nat := Nat.add (Nat.sub s.x.c B) (rad 4 s.x.k)
def d1 (s : St) : Nat := Nat.add (mag s.d.c) (rad 5 s.d.k)
def y1 (s : St) : Nat := Nat.add (Nat.add (mag (Nat.sub (Nat.add s.x.c s.d.c) B)) (rad 4 s.x.k)) (rad 5 s.d.k)
def z1 (s : St) : Nat :=
  Nat.add (Nat.add (Nat.add (mag (Nat.sub (Nat.add (Nat.sub (Nat.add s.x.c s.d.c) B) s.f.c) B))
    (rad 4 s.x.k)) (rad 5 s.d.k)) (rad 6 s.f.k)
def f1 (s : St) : Nat := Nat.add (mag s.f.c) (rad 6 s.f.k)

/-- 自然数差的绝对值。 -/
def ndist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- 第 3 类：小、中区域（`sm`）或大区域（`lg`）。 -/
def k3ok (s : St) (large : Bool) : Bool :=
  let a0 := Nat.sub (lol s) B
  let b0 := Nat.sub (lom s) B
  let u0 := Nat.sub (lop s) B
  let v0 := Nat.sub (loq s) B
  let a1 := Nat.sub (hil s) B
  let b1 := Nat.sub (him s) B
  let u1 := Nat.sub (hip s) B
  let v1 := Nat.sub (hiq s) B
  let ra := Nat.max (Nat.max (ndist a1 v0) (ndist a0 v1)) (Nat.max (ndist b1 u0) (ndist b0 u1))
  let l0 := Nat.min (Nat.add (Nat.mul a0 a0) (Nat.mul b0 b0)) (Nat.add (Nat.mul u0 u0) (Nat.mul v0 v0))
  let l1 := Nat.max (Nat.add (Nat.mul a1 a1) (Nat.mul b1 b1)) (Nat.add (Nat.mul u1 u1) (Nat.mul v1 v1))
  let hl := Nat.max (ndist (Nat.add a1 u1) (Nat.add b0 v0)) (ndist (Nat.add v1 b1) (Nat.add u0 a0))
  let X1 := x1 s
  let D1 := d1 s
  let Y1 := y1 s
  let Z1 := z1 s
  let F1 := f1 s
  let U2 := Nat.mul U64 U64
  Nat.blt B (lol s) && Nat.blt B (lom s) && Nat.blt B (lop s) && Nat.blt B (loq s) &&
  bif large then
    Nat.ble (Nat.mul 746 U64) (Nat.mul 1000 (Nat.min a0 v0)) &&
    Nat.ble (Nat.mul 1000 (Nat.max a1 v1)) (Nat.mul 817 U64) &&
    Nat.ble (Nat.mul 312 U64) (Nat.mul 1000 (Nat.min b0 u0)) &&
    Nat.ble (Nat.mul 1000 (Nat.max b1 u1)) (Nat.mul 425 U64) &&
    Nat.ble (Nat.mul 70 U2) (Nat.mul 100 l0) && Nat.ble (Nat.mul 100 l1) (Nat.mul 79 U2) &&
    Nat.ble (Nat.mul 1000 ra) (Nat.mul 35 U64) && Nat.ble (Nat.mul 1000 hl) (Nat.mul 45 U64) &&
    Nat.ble (Nat.mul 1000 X1) (Nat.mul 35 U64) && Nat.ble (Nat.mul 1000 D1) (Nat.mul 25 U64) &&
    Nat.ble (Nat.mul 1000 Y1) (Nat.mul 55 U64) && Nat.ble (Nat.mul 1000 F1) (Nat.mul 110 U64) &&
    Nat.ble (Nat.mul 1000 Z1) (Nat.mul 130 U64)
  else
    let rr := Nat.sub a0 b1
    let rh := Nat.sub a1 b0
    let r2 := Nat.mul rr rr
    Nat.blt b1 a0 && Nat.ble (Nat.mul 10 rh) (Nat.mul 4 U64) &&
    Nat.ble (Nat.add (Nat.mul 8 U2) (Nat.mul 3 (Nat.mul rh rh))) (Nat.mul 12 l0) &&
    Nat.ble (Nat.mul 12 l1) (Nat.add (Nat.mul 8 U2) (Nat.mul 9 r2)) &&
    Nat.ble (Nat.mul (Nat.mul 5 (Nat.max (Nat.max ra X1) D1)) U64) r2 &&
    Nat.ble (Nat.add (Nat.mul (Nat.mul 4 hl) U64)
      (Nat.mul 2 (Nat.add (Nat.add (Nat.mul X1 X1) (Nat.mul Y1 Y1)) (Nat.mul Z1 Z1)))) r2 &&
    Nat.ble (Nat.mul (Nat.mul 4 Y1) U64) r2 &&
    Nat.ble (Nat.mul (Nat.mul 100 (Nat.max Z1 F1)) U64) (Nat.mul 44 r2)

/-- 第 6 类的立方体邻域：四个余弦距 `0.57735027` 不超过 `0.02799`，三个角也如此。 -/
def cubeOK (s : St) : Bool :=
  let c0 := Nat.mul 57735027 U64
  let lim := Nat.mul 2799000 U64
  Nat.ble (Nat.add (ndist (Nat.mul 100000000 (Nat.sub s.l.cm B)) c0) (Nat.mul 100000000 (rad 0 s.l.k))) lim &&
  Nat.ble (Nat.add (ndist (Nat.mul 100000000 (Nat.sub s.m.cm B)) c0) (Nat.mul 100000000 (rad 1 s.m.k))) lim &&
  Nat.ble (Nat.add (ndist (Nat.mul 100000000 (Nat.sub s.p.cm B)) c0) (Nat.mul 100000000 (rad 2 s.p.k))) lim &&
  Nat.ble (Nat.add (ndist (Nat.mul 100000000 (Nat.sub s.q.cm B)) c0) (Nat.mul 100000000 (rad 3 s.q.k))) lim &&
  Nat.blt B s.l.cm && Nat.blt B s.m.cm && Nat.blt B s.p.cm && Nat.blt B s.q.cm &&
  Nat.ble (Nat.mul 100000 (Nat.max (Nat.max (x1 s) (y1 s)) (z1 s))) (Nat.mul 2799 U64)

/-! ## 比较叶 -/

/-- 比较叶（第 5 类 `cube = false`，第 6 类 `cube = true`）。 -/
def cmpOK (s : St) (hint cube : Bool) (P : Nat) : Bool :=
  let h := readHd P
  let cx := mkCx s hint h
  let il := h.il
  let ih := h.ih
  let nrm := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (absV h.v0) (absV h.v0)) (Nat.mul (absV h.v1) (absV h.v1)))
    (Nat.mul (absV h.v2) (absV h.v2))) (Nat.mul (absV h.v3) (absV h.v3))) (Nat.mul (absV h.v4) (absV h.v4))
  Nat.ble nrm 4951760157141521099596496896 && Nat.ble il ih &&
  (bif cube then Nat.beq il 17 && Nat.beq ih 69 && cubeOK s
   else Nat.ble 17 il && Nat.ble il 60 && Nat.ble ih 69 &&
     (Nat.beq ih 69 || Nat.ble (Nat.mul cx.maxP (hd ih)) (Nat.add (Nat.mul cx.maxN (hd ih)) (Nat.shiftLeft (hn ih) 110)))) &&
  bandsOK s cx il ih cube (bif cube then 63 else 0) (Nat.land (Nat.shiftRight P 256) 255)
    (Nat.shiftRight P 264) 5

/-- 叶的证书。 -/
inductive Lf where
  | ex
  | top (g : Nat)
  | two (e f : Nat)
  | three (e f g : Nat)
  | spA
  | spB
  | sm
  | lg
  | cmp (hint : Bool) (d : Nat)
  | cube (hint : Bool) (d : Nat)

/-- 证书树：`n j l r` 按坐标 `j` 二分，先下半盒后上半盒。 -/
inductive Tr where
  | n (j : Nat) (l r : Tr)
  | lf (x : Lf)

/-- 叶判据。 -/
def leafOK (x : Lf) (s : St) : Bool :=
  match x with
  | .ex => ex1 s
  | .top g => rhoOK s && Nat.ble (Nat.add B T53) ((lows s).getD g 0)
  | .two e f => rhoOK s && !(Nat.beq e f) && Nat.blt e 28 && Nat.blt f 28 &&
      Nat.ble B (lowE s e) && Nat.ble B (lowE s f) &&
      Nat.ble (Nat.add B2 T97) (Nat.add (lowE s e) (lowE s f))
  | .three e f g => rhoOK s && !(Nat.beq e f) && !(Nat.beq e g) && !(Nat.beq f g) &&
      Nat.blt e 28 && Nat.blt f 28 && Nat.blt g 28 &&
      Nat.ble B (lowE s e) && Nat.ble B (lowE s f) && Nat.ble B (lowE s g) &&
      Nat.ble (Nat.add (Nat.add B2 B) T1395) (Nat.add (Nat.add (lowE s e) (lowE s f)) (lowE s g))
  | .spA => rhoOK s && spAok s
  | .spB => rhoOK s && spBok s
  | .sm => rhoOK s && k3ok s false
  | .lg => rhoOK s && k3ok s true
  | .cmp t d => rhoOK s && cmpOK s t false d
  | .cube t d => rhoOK s && cmpOK s t true d

/-- 树判据。 -/
def check : Tr → St → Bool
  | .n j l r, s => Nat.blt j 7 && Nat.blt (s.get j).k 15 && Nat.ble (s.get j).cr 1048576 &&
      Nat.ble (s.get j).sr 1048576 && Nat.ble (rad j (Nat.add (s.get j).k 1)) (s.get j).c &&
      check l (s.split j false) && check r (s.split j true)
  | .lf x, s => leafOK x s

/-- 从根盒沿路径到达的盒。 -/
def stateAt (path : List (Nat × Bool)) : St := path.foldl (fun s pr => s.split pr.1 pr.2) root

end Sphere.Work.M723
