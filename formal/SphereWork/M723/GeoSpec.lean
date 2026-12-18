import SphereWork.M723.Fix
import SphereWork.M723.GeoCode

/-! # M723：叶内几何的实数规格与误差界（由运算图生成）

`R.n c` 是结点 `n` 以盒中心精确三角值计算的实数值，`A.n` 证明定点值 `G.n s` 以给定误差近似它。 -/

set_option maxRecDepth 20000

noncomputable section
namespace Sphere.Work.M723

/-- 盒中心的七个角与七个半径。 -/
structure Ctr where
  a : Fin 7 → ℝ
  r : Fin 7 → ℝ

/-- 叶盒数据与实数盒的对应：中心三角值误差至多 `2^-52`，半径精确，半径三角常数误差至多 `2^-64`。 -/
structure InAp (s : St) (c : Ctr) : Prop where
  cos : ∀ j : Fin 7, Ap (1 / 2 ^ 52) 1 (s.get j).cm (Real.cos (c.a j))
  sin : ∀ j : Fin 7, Ap (1 / 2 ^ 52) 1 (s.get j).sm (Real.sin (c.a j))
  rad : ∀ j : Fin 7, Ap 0 4 (radO j (s.get j).k) (c.r j)
  chr : ∀ j : Fin 7, Ap (1 / 2 ^ 64) 1 (CHo j (s.get j).k) (Real.cos (c.r j))
  shr : ∀ j : Fin 7, Ap (1 / 2 ^ 64) 1 (SHo j (s.get j).k) (Real.sin (c.r j))

end Sphere.Work.M723

namespace Sphere.Work.M723.R
open Sphere.Work.M723

def cl (c : Ctr) : ℝ := Real.cos (c.a 0)
def sl (c : Ctr) : ℝ := Real.sin (c.a 0)
def rl (c : Ctr) : ℝ := c.r 0
def chl (c : Ctr) : ℝ := Real.cos (c.r 0)
def shl (c : Ctr) : ℝ := Real.sin (c.r 0)
def cm (c : Ctr) : ℝ := Real.cos (c.a 1)
def sm (c : Ctr) : ℝ := Real.sin (c.a 1)
def rm (c : Ctr) : ℝ := c.r 1
def chm (c : Ctr) : ℝ := Real.cos (c.r 1)
def shm (c : Ctr) : ℝ := Real.sin (c.r 1)
def cp (c : Ctr) : ℝ := Real.cos (c.a 2)
def sp (c : Ctr) : ℝ := Real.sin (c.a 2)
def rp (c : Ctr) : ℝ := c.r 2
def chp (c : Ctr) : ℝ := Real.cos (c.r 2)
def shp (c : Ctr) : ℝ := Real.sin (c.r 2)
def cq (c : Ctr) : ℝ := Real.cos (c.a 3)
def sq (c : Ctr) : ℝ := Real.sin (c.a 3)
def rq (c : Ctr) : ℝ := c.r 3
def chq (c : Ctr) : ℝ := Real.cos (c.r 3)
def shq (c : Ctr) : ℝ := Real.sin (c.r 3)
def cx (c : Ctr) : ℝ := Real.cos (c.a 4)
def sx (c : Ctr) : ℝ := Real.sin (c.a 4)
def rx (c : Ctr) : ℝ := c.r 4
def chx (c : Ctr) : ℝ := Real.cos (c.r 4)
def shx (c : Ctr) : ℝ := Real.sin (c.r 4)
def cd (c : Ctr) : ℝ := Real.cos (c.a 5)
def sd (c : Ctr) : ℝ := Real.sin (c.a 5)
def rd (c : Ctr) : ℝ := c.r 5
def chd (c : Ctr) : ℝ := Real.cos (c.r 5)
def shd (c : Ctr) : ℝ := Real.sin (c.r 5)
def cf (c : Ctr) : ℝ := Real.cos (c.a 6)
def sf (c : Ctr) : ℝ := Real.sin (c.a 6)
def rf (c : Ctr) : ℝ := c.r 6
def chf (c : Ctr) : ℝ := Real.cos (c.r 6)
def shf (c : Ctr) : ℝ := Real.sin (c.r 6)
def one (_c : Ctr) : ℝ := (((18446744073709551616 : ℕ) : ℝ) / 2 ^ 64)
def eps (_c : Ctr) : ℝ := (((36893488147 : ℕ) : ℝ) / 2 ^ 64)
def de (_c : Ctr) : ℝ := (((67108864 : ℕ) : ℝ) / 2 ^ 64)
def dm (_c : Ctr) : ℝ := (((67108864 : ℕ) : ℝ) / 2 ^ 64)
def dc (_c : Ctr) : ℝ := (((67108864 : ℕ) : ℝ) / 2 ^ 64)
def k1 (c : Ctr) : ℝ := (cx c) * (cd c)
def k2 (c : Ctr) : ℝ := (sx c) * (sd c)
def cy (c : Ctr) : ℝ := (k1 c) - (k2 c)
def k3 (c : Ctr) : ℝ := (sx c) * (cd c)
def k4 (c : Ctr) : ℝ := (cx c) * (sd c)
def sy (c : Ctr) : ℝ := (k3 c) + (k4 c)
def k5 (c : Ctr) : ℝ := (cy c) * (cf c)
def k6 (c : Ctr) : ℝ := (sy c) * (sf c)
def cz (c : Ctr) : ℝ := (k5 c) - (k6 c)
def k7 (c : Ctr) : ℝ := (sy c) * (cf c)
def k8 (c : Ctr) : ℝ := (cy c) * (sf c)
def sz (c : Ctr) : ℝ := (k7 c) + (k8 c)
def rXP (c : Ctr) : ℝ := (rx c) + (rp c)
def rFQ (c : Ctr) : ℝ := (rf c) + (rq c)
def k9 (c : Ctr) : ℝ := (rx c) + (rd c)
def rXDQ (c : Ctr) : ℝ := (k9 c) + (rq c)
def k10 (c : Ctr) : ℝ := (rd c) + (rf c)
def rDFP (c : Ctr) : ℝ := (k10 c) + (rp c)
def k11 (c : Ctr) : ℝ := (rd c) + (rp c)
def rDPQ (c : Ctr) : ℝ := (k11 c) + (rq c)
def k12 (c : Ctr) : ℝ := (rx c) + (rd c)
def rZ (c : Ctr) : ℝ := (k12 c) + (rf c)
def k13 (c : Ctr) : ℝ := (cl c) * (cl c)
def k14 (c : Ctr) : ℝ := (sl c) * (sl c)
def c2l (c : Ctr) : ℝ := (k13 c) - (k14 c)
def k15 (c : Ctr) : ℝ := (cl c) * (sl c)
def s2l (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k15 c)
def k16 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (s2l c)
def g0_0 (c : Ctr) : ℝ := -(k16 c)
def k17 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (rl c)
def k18 (c : Ctr) : ℝ := (k17 c) * (k17 c)
def k19 (c : Ctr) : ℝ := (k18 c) / 2
def k20 (c : Ctr) : ℝ := (k17 c) / ((3 : ℕ) : ℝ)
def k21 (c : Ctr) : ℝ := (c2l c) + (k20 c)
def k22 (c : Ctr) : ℝ := max 0 (min (k21 c) 1)
def loss0 (c : Ctr) : ℝ := (k19 c) * (k22 c)
def k23 (c : Ctr) : ℝ := (cm c) * (cm c)
def k24 (c : Ctr) : ℝ := (sm c) * (sm c)
def c2m (c : Ctr) : ℝ := (k23 c) - (k24 c)
def k25 (c : Ctr) : ℝ := (cm c) * (sm c)
def s2m (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k25 c)
def k26 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (s2m c)
def g1_1 (c : Ctr) : ℝ := -(k26 c)
def k27 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (rm c)
def k28 (c : Ctr) : ℝ := (k27 c) * (k27 c)
def k29 (c : Ctr) : ℝ := (k28 c) / 2
def k30 (c : Ctr) : ℝ := (k27 c) / ((3 : ℕ) : ℝ)
def k31 (c : Ctr) : ℝ := (c2m c) + (k30 c)
def k32 (c : Ctr) : ℝ := max 0 (min (k31 c) 1)
def loss1 (c : Ctr) : ℝ := (k29 c) * (k32 c)
def k33 (c : Ctr) : ℝ := (cp c) * (cp c)
def k34 (c : Ctr) : ℝ := (sp c) * (sp c)
def c2p (c : Ctr) : ℝ := (k33 c) - (k34 c)
def k35 (c : Ctr) : ℝ := (cp c) * (sp c)
def s2p (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k35 c)
def k36 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (s2p c)
def g2_2 (c : Ctr) : ℝ := -(k36 c)
def k37 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (rp c)
def k38 (c : Ctr) : ℝ := (k37 c) * (k37 c)
def k39 (c : Ctr) : ℝ := (k38 c) / 2
def k40 (c : Ctr) : ℝ := (k37 c) / ((3 : ℕ) : ℝ)
def k41 (c : Ctr) : ℝ := (c2p c) + (k40 c)
def k42 (c : Ctr) : ℝ := max 0 (min (k41 c) 1)
def loss2 (c : Ctr) : ℝ := (k39 c) * (k42 c)
def k43 (c : Ctr) : ℝ := (cq c) * (cq c)
def k44 (c : Ctr) : ℝ := (sq c) * (sq c)
def c2q (c : Ctr) : ℝ := (k43 c) - (k44 c)
def k45 (c : Ctr) : ℝ := (cq c) * (sq c)
def s2q (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k45 c)
def k46 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (s2q c)
def g3_3 (c : Ctr) : ℝ := -(k46 c)
def k47 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (rq c)
def k48 (c : Ctr) : ℝ := (k47 c) * (k47 c)
def k49 (c : Ctr) : ℝ := (k48 c) / 2
def k50 (c : Ctr) : ℝ := (k47 c) / ((3 : ℕ) : ℝ)
def k51 (c : Ctr) : ℝ := (c2q c) + (k50 c)
def k52 (c : Ctr) : ℝ := max 0 (min (k51 c) 1)
def loss3 (c : Ctr) : ℝ := (k49 c) * (k52 c)
def ab (c : Ctr) : ℝ := (cl c) * (cm c)
def AB (c : Ctr) : ℝ := (sl c) * (sm c)
def Ab (c : Ctr) : ℝ := (sl c) * (cm c)
def aB (c : Ctr) : ℝ := (cl c) * (sm c)
def bA (c : Ctr) : ℝ := (cm c) * (sl c)
def abcz (c : Ctr) : ℝ := (ab c) * (cz c)
def Gz (c : Ctr) : ℝ := (ab c) * (sz c)
def k53 (c : Ctr) : ℝ := -(abcz c)
def t5 (c : Ctr) : ℝ := (k53 c) - (AB c)
def k54 (c : Ctr) : ℝ := (AB c) * (cz c)
def k55 (c : Ctr) : ℝ := (k54 c) + (ab c)
def k56 (c : Ctr) : ℝ := (k55 c) * (rl c)
def xy5 (c : Ctr) : ℝ := (k56 c) * (rm c)
def k57 (c : Ctr) : ℝ := (Ab c) * (sz c)
def k58 (c : Ctr) : ℝ := (k57 c) * (rl c)
def xz5 (c : Ctr) : ℝ := (k58 c) * (rZ c)
def k59 (c : Ctr) : ℝ := (aB c) * (sz c)
def k60 (c : Ctr) : ℝ := (k59 c) * (rm c)
def yz5 (c : Ctr) : ℝ := (k60 c) * (rZ c)
def k61 (c : Ctr) : ℝ := (Ab c) * (cz c)
def g5_0 (c : Ctr) : ℝ := (k61 c) - (aB c)
def k62 (c : Ctr) : ℝ := (aB c) * (cz c)
def g5_1 (c : Ctr) : ℝ := (k62 c) - (bA c)
def k63 (c : Ctr) : ℝ := -(abcz c)
def k64 (c : Ctr) : ℝ := (rl c) + (rm c)
def k65 (c : Ctr) : ℝ := (k64 c) + (rZ c)
def k66 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k67 (c : Ctr) : ℝ := (rl c) * (rl c)
def k68 (c : Ctr) : ℝ := (rm c) * (rm c)
def k69 (c : Ctr) : ℝ := (k67 c) + (k68 c)
def k70 (c : Ctr) : ℝ := max (k66 c) (t5 c)
def k71 (c : Ctr) : ℝ := (k69 c) * (k70 c)
def k72 (c : Ctr) : ℝ := (k71 c) / 2
def k73 (c : Ctr) : ℝ := (rZ c) * (rZ c)
def k74 (c : Ctr) : ℝ := max (k66 c) (k63 c)
def k75 (c : Ctr) : ℝ := (k73 c) * (k74 c)
def k76 (c : Ctr) : ℝ := (k75 c) / 2
def k77 (c : Ctr) : ℝ := (k72 c) + (k76 c)
def k78 (c : Ctr) : ℝ := (xz5 c) + (yz5 c)
def k79 (c : Ctr) : ℝ := |(k78 c)|
def k80 (c : Ctr) : ℝ := (xy5 c) + (k79 c)
def k81 (c : Ctr) : ℝ := -(xy5 c)
def k82 (c : Ctr) : ℝ := (xz5 c) - (yz5 c)
def k83 (c : Ctr) : ℝ := |(k82 c)|
def k84 (c : Ctr) : ℝ := (k81 c) + (k83 c)
def k85 (c : Ctr) : ℝ := max (k80 c) (k84 c)
def k86 (c : Ctr) : ℝ := (k65 c) * (k65 c)
def k87 (c : Ctr) : ℝ := (k86 c) / 2
def k88 (c : Ctr) : ℝ := (k77 c) + (k85 c)
def k89 (c : Ctr) : ℝ := (k65 c) * (k65 c)
def k90 (c : Ctr) : ℝ := (k89 c) * (k65 c)
def k91 (c : Ctr) : ℝ := (k90 c) / ((6 : ℕ) : ℝ)
def k92 (c : Ctr) : ℝ := (k88 c) + (k91 c)
def loss5 (c : Ctr) : ℝ := min (k87 c) (k92 c)
def k93 (c : Ctr) : ℝ := -(abcz c)
def t4 (c : Ctr) : ℝ := (k93 c) + (AB c)
def k94 (c : Ctr) : ℝ := (AB c) * (cz c)
def k95 (c : Ctr) : ℝ := (k94 c) - (ab c)
def k96 (c : Ctr) : ℝ := (k95 c) * (rl c)
def xy4 (c : Ctr) : ℝ := (k96 c) * (rm c)
def k97 (c : Ctr) : ℝ := (Ab c) * (sz c)
def k98 (c : Ctr) : ℝ := (k97 c) * (rl c)
def xz4 (c : Ctr) : ℝ := (k98 c) * (rZ c)
def k99 (c : Ctr) : ℝ := (aB c) * (sz c)
def k100 (c : Ctr) : ℝ := (k99 c) * (rm c)
def yz4 (c : Ctr) : ℝ := (k100 c) * (rZ c)
def k101 (c : Ctr) : ℝ := (Ab c) * (cz c)
def g4_0 (c : Ctr) : ℝ := (k101 c) + (aB c)
def k102 (c : Ctr) : ℝ := (aB c) * (cz c)
def g4_1 (c : Ctr) : ℝ := (k102 c) + (bA c)
def k103 (c : Ctr) : ℝ := -(abcz c)
def k104 (c : Ctr) : ℝ := (rl c) + (rm c)
def k105 (c : Ctr) : ℝ := (k104 c) + (rZ c)
def k106 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k107 (c : Ctr) : ℝ := (rl c) * (rl c)
def k108 (c : Ctr) : ℝ := (rm c) * (rm c)
def k109 (c : Ctr) : ℝ := (k107 c) + (k108 c)
def k110 (c : Ctr) : ℝ := max (k106 c) (t4 c)
def k111 (c : Ctr) : ℝ := (k109 c) * (k110 c)
def k112 (c : Ctr) : ℝ := (k111 c) / 2
def k113 (c : Ctr) : ℝ := (rZ c) * (rZ c)
def k114 (c : Ctr) : ℝ := max (k106 c) (k103 c)
def k115 (c : Ctr) : ℝ := (k113 c) * (k114 c)
def k116 (c : Ctr) : ℝ := (k115 c) / 2
def k117 (c : Ctr) : ℝ := (k112 c) + (k116 c)
def k118 (c : Ctr) : ℝ := (xz4 c) + (yz4 c)
def k119 (c : Ctr) : ℝ := |(k118 c)|
def k120 (c : Ctr) : ℝ := (xy4 c) + (k119 c)
def k121 (c : Ctr) : ℝ := -(xy4 c)
def k122 (c : Ctr) : ℝ := (xz4 c) - (yz4 c)
def k123 (c : Ctr) : ℝ := |(k122 c)|
def k124 (c : Ctr) : ℝ := (k121 c) + (k123 c)
def k125 (c : Ctr) : ℝ := max (k120 c) (k124 c)
def k126 (c : Ctr) : ℝ := (k105 c) * (k105 c)
def k127 (c : Ctr) : ℝ := (k126 c) / 2
def k128 (c : Ctr) : ℝ := (k117 c) + (k125 c)
def k129 (c : Ctr) : ℝ := (k105 c) * (k105 c)
def k130 (c : Ctr) : ℝ := (k129 c) * (k105 c)
def k131 (c : Ctr) : ℝ := (k130 c) / ((6 : ℕ) : ℝ)
def k132 (c : Ctr) : ℝ := (k128 c) + (k131 c)
def loss4 (c : Ctr) : ℝ := min (k127 c) (k132 c)
def k133 (c : Ctr) : ℝ := (cx c) * (cp c)
def k134 (c : Ctr) : ℝ := (sx c) * (sp c)
def cxmp (c : Ctr) : ℝ := (k133 c) + (k134 c)
def k135 (c : Ctr) : ℝ := (sx c) * (cp c)
def k136 (c : Ctr) : ℝ := (cx c) * (sp c)
def sxmp (c : Ctr) : ℝ := (k135 c) - (k136 c)
def k137 (c : Ctr) : ℝ := (cf c) * (cq c)
def k138 (c : Ctr) : ℝ := (sf c) * (sq c)
def cfmq (c : Ctr) : ℝ := (k137 c) + (k138 c)
def k139 (c : Ctr) : ℝ := (sf c) * (cq c)
def k140 (c : Ctr) : ℝ := (cf c) * (sq c)
def sfmq (c : Ctr) : ℝ := (k139 c) - (k140 c)
def k141 (c : Ctr) : ℝ := (cy c) * (cq c)
def k142 (c : Ctr) : ℝ := (sy c) * (sq c)
def cymq (c : Ctr) : ℝ := (k141 c) + (k142 c)
def k143 (c : Ctr) : ℝ := (sy c) * (cq c)
def k144 (c : Ctr) : ℝ := (cy c) * (sq c)
def symq (c : Ctr) : ℝ := (k143 c) - (k144 c)
def k145 (c : Ctr) : ℝ := (cd c) * (cf c)
def k146 (c : Ctr) : ℝ := (sd c) * (sf c)
def cdf (c : Ctr) : ℝ := (k145 c) - (k146 c)
def k147 (c : Ctr) : ℝ := (sd c) * (cf c)
def k148 (c : Ctr) : ℝ := (cd c) * (sf c)
def sdf (c : Ctr) : ℝ := (k147 c) + (k148 c)
def k149 (c : Ctr) : ℝ := (cdf c) * (cp c)
def k150 (c : Ctr) : ℝ := (sdf c) * (sp c)
def cdfmp (c : Ctr) : ℝ := (k149 c) + (k150 c)
def k151 (c : Ctr) : ℝ := (sdf c) * (cp c)
def k152 (c : Ctr) : ℝ := (cdf c) * (sp c)
def sdfmp (c : Ctr) : ℝ := (k151 c) - (k152 c)
def h6 (c : Ctr) : ℝ := (cl c) * (cxmp c)
def u6 (c : Ctr) : ℝ := (cl c) * (sxmp c)
def v6 (c : Ctr) : ℝ := (sl c) * (cxmp c)
def n6 (c : Ctr) : ℝ := -(u6 c)
def gk6 (c : Ctr) : ℝ := -(v6 c)
def gt6 (c : Ctr) : ℝ := -(n6 c)
def w6 (c : Ctr) : ℝ := (sl c) * (sxmp c)
def k153 (c : Ctr) : ℝ := (rl c) + (rXP c)
def k154 (c : Ctr) : ℝ := (k153 c) * (k153 c)
def k155 (c : Ctr) : ℝ := (k154 c) / 2
def k156 (c : Ctr) : ℝ := (rl c) * (rl c)
def k157 (c : Ctr) : ℝ := (rXP c) * (rXP c)
def k158 (c : Ctr) : ℝ := (k156 c) + (k157 c)
def k159 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k160 (c : Ctr) : ℝ := max (k159 c) (h6 c)
def k161 (c : Ctr) : ℝ := (k158 c) * (k160 c)
def k162 (c : Ctr) : ℝ := (k161 c) / 2
def k163 (c : Ctr) : ℝ := (rl c) * (rXP c)
def k164 (c : Ctr) : ℝ := |(w6 c)|
def k165 (c : Ctr) : ℝ := (k163 c) * (k164 c)
def k166 (c : Ctr) : ℝ := (k162 c) + (k165 c)
def k167 (c : Ctr) : ℝ := (k153 c) * (k153 c)
def k168 (c : Ctr) : ℝ := (k167 c) * (k153 c)
def k169 (c : Ctr) : ℝ := (k168 c) / ((6 : ℕ) : ℝ)
def k170 (c : Ctr) : ℝ := (k166 c) + (k169 c)
def loss6 (c : Ctr) : ℝ := min (k155 c) (k170 c)
def h8 (c : Ctr) : ℝ := (cm c) * (cfmq c)
def u8 (c : Ctr) : ℝ := (cm c) * (sfmq c)
def v8 (c : Ctr) : ℝ := (sm c) * (cfmq c)
def n8 (c : Ctr) : ℝ := -(u8 c)
def gk8 (c : Ctr) : ℝ := -(v8 c)
def gt8 (c : Ctr) : ℝ := -(n8 c)
def w8 (c : Ctr) : ℝ := (sm c) * (sfmq c)
def k171 (c : Ctr) : ℝ := (rm c) + (rFQ c)
def k172 (c : Ctr) : ℝ := (k171 c) * (k171 c)
def k173 (c : Ctr) : ℝ := (k172 c) / 2
def k174 (c : Ctr) : ℝ := (rm c) * (rm c)
def k175 (c : Ctr) : ℝ := (rFQ c) * (rFQ c)
def k176 (c : Ctr) : ℝ := (k174 c) + (k175 c)
def k177 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k178 (c : Ctr) : ℝ := max (k177 c) (h8 c)
def k179 (c : Ctr) : ℝ := (k176 c) * (k178 c)
def k180 (c : Ctr) : ℝ := (k179 c) / 2
def k181 (c : Ctr) : ℝ := (rm c) * (rFQ c)
def k182 (c : Ctr) : ℝ := |(w8 c)|
def k183 (c : Ctr) : ℝ := (k181 c) * (k182 c)
def k184 (c : Ctr) : ℝ := (k180 c) + (k183 c)
def k185 (c : Ctr) : ℝ := (k171 c) * (k171 c)
def k186 (c : Ctr) : ℝ := (k185 c) * (k171 c)
def k187 (c : Ctr) : ℝ := (k186 c) / ((6 : ℕ) : ℝ)
def k188 (c : Ctr) : ℝ := (k184 c) + (k187 c)
def loss8 (c : Ctr) : ℝ := min (k173 c) (k188 c)
def h10 (c : Ctr) : ℝ := (cl c) * (cymq c)
def u10 (c : Ctr) : ℝ := (cl c) * (symq c)
def v10 (c : Ctr) : ℝ := (sl c) * (cymq c)
def t10 (c : Ctr) : ℝ := -(h10 c)
def gt10 (c : Ctr) : ℝ := -(u10 c)
def w10 (c : Ctr) : ℝ := (sl c) * (symq c)
def k189 (c : Ctr) : ℝ := (rl c) + (rXDQ c)
def k190 (c : Ctr) : ℝ := (k189 c) * (k189 c)
def k191 (c : Ctr) : ℝ := (k190 c) / 2
def k192 (c : Ctr) : ℝ := (rl c) * (rl c)
def k193 (c : Ctr) : ℝ := (rXDQ c) * (rXDQ c)
def k194 (c : Ctr) : ℝ := (k192 c) + (k193 c)
def k195 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k196 (c : Ctr) : ℝ := max (k195 c) (t10 c)
def k197 (c : Ctr) : ℝ := (k194 c) * (k196 c)
def k198 (c : Ctr) : ℝ := (k197 c) / 2
def k199 (c : Ctr) : ℝ := (rl c) * (rXDQ c)
def k200 (c : Ctr) : ℝ := |(w10 c)|
def k201 (c : Ctr) : ℝ := (k199 c) * (k200 c)
def k202 (c : Ctr) : ℝ := (k198 c) + (k201 c)
def k203 (c : Ctr) : ℝ := (k189 c) * (k189 c)
def k204 (c : Ctr) : ℝ := (k203 c) * (k189 c)
def k205 (c : Ctr) : ℝ := (k204 c) / ((6 : ℕ) : ℝ)
def k206 (c : Ctr) : ℝ := (k202 c) + (k205 c)
def loss10 (c : Ctr) : ℝ := min (k191 c) (k206 c)
def h12 (c : Ctr) : ℝ := (cm c) * (cdfmp c)
def u12 (c : Ctr) : ℝ := (cm c) * (sdfmp c)
def v12 (c : Ctr) : ℝ := (sm c) * (cdfmp c)
def t12 (c : Ctr) : ℝ := -(h12 c)
def gt12 (c : Ctr) : ℝ := -(u12 c)
def w12 (c : Ctr) : ℝ := (sm c) * (sdfmp c)
def k207 (c : Ctr) : ℝ := (rm c) + (rDFP c)
def k208 (c : Ctr) : ℝ := (k207 c) * (k207 c)
def k209 (c : Ctr) : ℝ := (k208 c) / 2
def k210 (c : Ctr) : ℝ := (rm c) * (rm c)
def k211 (c : Ctr) : ℝ := (rDFP c) * (rDFP c)
def k212 (c : Ctr) : ℝ := (k210 c) + (k211 c)
def k213 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k214 (c : Ctr) : ℝ := max (k213 c) (t12 c)
def k215 (c : Ctr) : ℝ := (k212 c) * (k214 c)
def k216 (c : Ctr) : ℝ := (k215 c) / 2
def k217 (c : Ctr) : ℝ := (rm c) * (rDFP c)
def k218 (c : Ctr) : ℝ := |(w12 c)|
def k219 (c : Ctr) : ℝ := (k217 c) * (k218 c)
def k220 (c : Ctr) : ℝ := (k216 c) + (k219 c)
def k221 (c : Ctr) : ℝ := (k207 c) * (k207 c)
def k222 (c : Ctr) : ℝ := (k221 c) * (k207 c)
def k223 (c : Ctr) : ℝ := (k222 c) / ((6 : ℕ) : ℝ)
def k224 (c : Ctr) : ℝ := (k220 c) + (k223 c)
def loss12 (c : Ctr) : ℝ := min (k209 c) (k224 c)
def k225 (c : Ctr) : ℝ := (cx c) * (cp c)
def k226 (c : Ctr) : ℝ := (sx c) * (sp c)
def cxpp (c : Ctr) : ℝ := (k225 c) - (k226 c)
def k227 (c : Ctr) : ℝ := (sx c) * (cp c)
def k228 (c : Ctr) : ℝ := (cx c) * (sp c)
def sxpp (c : Ctr) : ℝ := (k227 c) + (k228 c)
def k229 (c : Ctr) : ℝ := (cf c) * (cq c)
def k230 (c : Ctr) : ℝ := (sf c) * (sq c)
def cfpq (c : Ctr) : ℝ := (k229 c) - (k230 c)
def k231 (c : Ctr) : ℝ := (sf c) * (cq c)
def k232 (c : Ctr) : ℝ := (cf c) * (sq c)
def sfpq (c : Ctr) : ℝ := (k231 c) + (k232 c)
def k233 (c : Ctr) : ℝ := (cy c) * (cq c)
def k234 (c : Ctr) : ℝ := (sy c) * (sq c)
def cypq (c : Ctr) : ℝ := (k233 c) - (k234 c)
def k235 (c : Ctr) : ℝ := (sy c) * (cq c)
def k236 (c : Ctr) : ℝ := (cy c) * (sq c)
def sypq (c : Ctr) : ℝ := (k235 c) + (k236 c)
def k237 (c : Ctr) : ℝ := (cdf c) * (cp c)
def k238 (c : Ctr) : ℝ := (sdf c) * (sp c)
def cdfpp (c : Ctr) : ℝ := (k237 c) - (k238 c)
def k239 (c : Ctr) : ℝ := (sdf c) * (cp c)
def k240 (c : Ctr) : ℝ := (cdf c) * (sp c)
def sdfpp (c : Ctr) : ℝ := (k239 c) + (k240 c)
def h7 (c : Ctr) : ℝ := (cl c) * (cxpp c)
def u7 (c : Ctr) : ℝ := (cl c) * (sxpp c)
def v7 (c : Ctr) : ℝ := (sl c) * (cxpp c)
def n7 (c : Ctr) : ℝ := -(u7 c)
def gk7 (c : Ctr) : ℝ := -(v7 c)
def w7 (c : Ctr) : ℝ := (sl c) * (sxpp c)
def k241 (c : Ctr) : ℝ := (rl c) + (rXP c)
def k242 (c : Ctr) : ℝ := (k241 c) * (k241 c)
def k243 (c : Ctr) : ℝ := (k242 c) / 2
def k244 (c : Ctr) : ℝ := (rl c) * (rl c)
def k245 (c : Ctr) : ℝ := (rXP c) * (rXP c)
def k246 (c : Ctr) : ℝ := (k244 c) + (k245 c)
def k247 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k248 (c : Ctr) : ℝ := max (k247 c) (h7 c)
def k249 (c : Ctr) : ℝ := (k246 c) * (k248 c)
def k250 (c : Ctr) : ℝ := (k249 c) / 2
def k251 (c : Ctr) : ℝ := (rl c) * (rXP c)
def k252 (c : Ctr) : ℝ := |(w7 c)|
def k253 (c : Ctr) : ℝ := (k251 c) * (k252 c)
def k254 (c : Ctr) : ℝ := (k250 c) + (k253 c)
def k255 (c : Ctr) : ℝ := (k241 c) * (k241 c)
def k256 (c : Ctr) : ℝ := (k255 c) * (k241 c)
def k257 (c : Ctr) : ℝ := (k256 c) / ((6 : ℕ) : ℝ)
def k258 (c : Ctr) : ℝ := (k254 c) + (k257 c)
def loss7 (c : Ctr) : ℝ := min (k243 c) (k258 c)
def h9 (c : Ctr) : ℝ := (cm c) * (cfpq c)
def u9 (c : Ctr) : ℝ := (cm c) * (sfpq c)
def v9 (c : Ctr) : ℝ := (sm c) * (cfpq c)
def n9 (c : Ctr) : ℝ := -(u9 c)
def gk9 (c : Ctr) : ℝ := -(v9 c)
def w9 (c : Ctr) : ℝ := (sm c) * (sfpq c)
def k259 (c : Ctr) : ℝ := (rm c) + (rFQ c)
def k260 (c : Ctr) : ℝ := (k259 c) * (k259 c)
def k261 (c : Ctr) : ℝ := (k260 c) / 2
def k262 (c : Ctr) : ℝ := (rm c) * (rm c)
def k263 (c : Ctr) : ℝ := (rFQ c) * (rFQ c)
def k264 (c : Ctr) : ℝ := (k262 c) + (k263 c)
def k265 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k266 (c : Ctr) : ℝ := max (k265 c) (h9 c)
def k267 (c : Ctr) : ℝ := (k264 c) * (k266 c)
def k268 (c : Ctr) : ℝ := (k267 c) / 2
def k269 (c : Ctr) : ℝ := (rm c) * (rFQ c)
def k270 (c : Ctr) : ℝ := |(w9 c)|
def k271 (c : Ctr) : ℝ := (k269 c) * (k270 c)
def k272 (c : Ctr) : ℝ := (k268 c) + (k271 c)
def k273 (c : Ctr) : ℝ := (k259 c) * (k259 c)
def k274 (c : Ctr) : ℝ := (k273 c) * (k259 c)
def k275 (c : Ctr) : ℝ := (k274 c) / ((6 : ℕ) : ℝ)
def k276 (c : Ctr) : ℝ := (k272 c) + (k275 c)
def loss9 (c : Ctr) : ℝ := min (k261 c) (k276 c)
def h11 (c : Ctr) : ℝ := (cl c) * (cypq c)
def u11 (c : Ctr) : ℝ := (cl c) * (sypq c)
def v11 (c : Ctr) : ℝ := (sl c) * (cypq c)
def t11 (c : Ctr) : ℝ := -(h11 c)
def w11 (c : Ctr) : ℝ := (sl c) * (sypq c)
def k277 (c : Ctr) : ℝ := (rl c) + (rXDQ c)
def k278 (c : Ctr) : ℝ := (k277 c) * (k277 c)
def k279 (c : Ctr) : ℝ := (k278 c) / 2
def k280 (c : Ctr) : ℝ := (rl c) * (rl c)
def k281 (c : Ctr) : ℝ := (rXDQ c) * (rXDQ c)
def k282 (c : Ctr) : ℝ := (k280 c) + (k281 c)
def k283 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k284 (c : Ctr) : ℝ := max (k283 c) (t11 c)
def k285 (c : Ctr) : ℝ := (k282 c) * (k284 c)
def k286 (c : Ctr) : ℝ := (k285 c) / 2
def k287 (c : Ctr) : ℝ := (rl c) * (rXDQ c)
def k288 (c : Ctr) : ℝ := |(w11 c)|
def k289 (c : Ctr) : ℝ := (k287 c) * (k288 c)
def k290 (c : Ctr) : ℝ := (k286 c) + (k289 c)
def k291 (c : Ctr) : ℝ := (k277 c) * (k277 c)
def k292 (c : Ctr) : ℝ := (k291 c) * (k277 c)
def k293 (c : Ctr) : ℝ := (k292 c) / ((6 : ℕ) : ℝ)
def k294 (c : Ctr) : ℝ := (k290 c) + (k293 c)
def loss11 (c : Ctr) : ℝ := min (k279 c) (k294 c)
def h13 (c : Ctr) : ℝ := (cm c) * (cdfpp c)
def u13 (c : Ctr) : ℝ := (cm c) * (sdfpp c)
def v13 (c : Ctr) : ℝ := (sm c) * (cdfpp c)
def t13 (c : Ctr) : ℝ := -(h13 c)
def w13 (c : Ctr) : ℝ := (sm c) * (sdfpp c)
def k295 (c : Ctr) : ℝ := (rm c) + (rDFP c)
def k296 (c : Ctr) : ℝ := (k295 c) * (k295 c)
def k297 (c : Ctr) : ℝ := (k296 c) / 2
def k298 (c : Ctr) : ℝ := (rm c) * (rm c)
def k299 (c : Ctr) : ℝ := (rDFP c) * (rDFP c)
def k300 (c : Ctr) : ℝ := (k298 c) + (k299 c)
def k301 (_c : Ctr) : ℝ := (((0 : ℕ) : ℝ) / 2 ^ 64)
def k302 (c : Ctr) : ℝ := max (k301 c) (t13 c)
def k303 (c : Ctr) : ℝ := (k300 c) * (k302 c)
def k304 (c : Ctr) : ℝ := (k303 c) / 2
def k305 (c : Ctr) : ℝ := (rm c) * (rDFP c)
def k306 (c : Ctr) : ℝ := |(w13 c)|
def k307 (c : Ctr) : ℝ := (k305 c) * (k306 c)
def k308 (c : Ctr) : ℝ := (k304 c) + (k307 c)
def k309 (c : Ctr) : ℝ := (k295 c) * (k295 c)
def k310 (c : Ctr) : ℝ := (k309 c) * (k295 c)
def k311 (c : Ctr) : ℝ := (k310 c) / ((6 : ℕ) : ℝ)
def k312 (c : Ctr) : ℝ := (k308 c) + (k311 c)
def loss13 (c : Ctr) : ℝ := min (k297 c) (k312 c)
def k313 (c : Ctr) : ℝ := (cp c) * (cq c)
def k314 (c : Ctr) : ℝ := (sp c) * (sq c)
def cppq (c : Ctr) : ℝ := (k313 c) - (k314 c)
def k315 (c : Ctr) : ℝ := (sp c) * (cq c)
def k316 (c : Ctr) : ℝ := (cp c) * (sq c)
def sppq (c : Ctr) : ℝ := (k315 c) + (k316 c)
def k317 (c : Ctr) : ℝ := (cp c) * (cq c)
def k318 (c : Ctr) : ℝ := (sp c) * (sq c)
def cpmq (c : Ctr) : ℝ := (k317 c) + (k318 c)
def k319 (c : Ctr) : ℝ := (sp c) * (cq c)
def k320 (c : Ctr) : ℝ := (cp c) * (sq c)
def spmq (c : Ctr) : ℝ := (k319 c) - (k320 c)
def k321 (c : Ctr) : ℝ := (cd c) * (cpmq c)
def k322 (c : Ctr) : ℝ := (sd c) * (spmq c)
def ca16 (c : Ctr) : ℝ := (k321 c) + (k322 c)
def k323 (c : Ctr) : ℝ := (sd c) * (cpmq c)
def k324 (c : Ctr) : ℝ := (cd c) * (spmq c)
def sa16 (c : Ctr) : ℝ := (k323 c) - (k324 c)
def t16 (c : Ctr) : ℝ := -(ca16 c)
def ns16 (c : Ctr) : ℝ := -(sa16 c)
def k325 (c : Ctr) : ℝ := (rDPQ c) * (rDPQ c)
def k326 (c : Ctr) : ℝ := (k325 c) / 2
def k327 (c : Ctr) : ℝ := (rDPQ c) / ((3 : ℕ) : ℝ)
def k328 (c : Ctr) : ℝ := (t16 c) + (k327 c)
def k329 (c : Ctr) : ℝ := max 0 (min (k328 c) 1)
def loss16 (c : Ctr) : ℝ := (k326 c) * (k329 c)
def k330 (c : Ctr) : ℝ := (cd c) * (cppq c)
def k331 (c : Ctr) : ℝ := (sd c) * (sppq c)
def ca14 (c : Ctr) : ℝ := (k330 c) + (k331 c)
def k332 (c : Ctr) : ℝ := (sd c) * (cppq c)
def k333 (c : Ctr) : ℝ := (cd c) * (sppq c)
def sa14 (c : Ctr) : ℝ := (k332 c) - (k333 c)
def t14 (c : Ctr) : ℝ := -(ca14 c)
def ns14 (c : Ctr) : ℝ := -(sa14 c)
def k334 (c : Ctr) : ℝ := (rDPQ c) * (rDPQ c)
def k335 (c : Ctr) : ℝ := (k334 c) / 2
def k336 (c : Ctr) : ℝ := (rDPQ c) / ((3 : ℕ) : ℝ)
def k337 (c : Ctr) : ℝ := (t14 c) + (k336 c)
def k338 (c : Ctr) : ℝ := max 0 (min (k337 c) 1)
def loss14 (c : Ctr) : ℝ := (k335 c) * (k338 c)
def k339 (c : Ctr) : ℝ := (cd c) * (cpmq c)
def k340 (c : Ctr) : ℝ := (sd c) * (spmq c)
def ca17 (c : Ctr) : ℝ := (k339 c) - (k340 c)
def k341 (c : Ctr) : ℝ := (sd c) * (cpmq c)
def k342 (c : Ctr) : ℝ := (cd c) * (spmq c)
def sa17 (c : Ctr) : ℝ := (k341 c) + (k342 c)
def t17 (c : Ctr) : ℝ := -(ca17 c)
def ns17 (c : Ctr) : ℝ := -(sa17 c)
def k343 (c : Ctr) : ℝ := (rDPQ c) * (rDPQ c)
def k344 (c : Ctr) : ℝ := (k343 c) / 2
def k345 (c : Ctr) : ℝ := (rDPQ c) / ((3 : ℕ) : ℝ)
def k346 (c : Ctr) : ℝ := (t17 c) + (k345 c)
def k347 (c : Ctr) : ℝ := max 0 (min (k346 c) 1)
def loss17 (c : Ctr) : ℝ := (k344 c) * (k347 c)
def k348 (c : Ctr) : ℝ := (cd c) * (cppq c)
def k349 (c : Ctr) : ℝ := (sd c) * (sppq c)
def ca15 (c : Ctr) : ℝ := (k348 c) - (k349 c)
def k350 (c : Ctr) : ℝ := (sd c) * (cppq c)
def k351 (c : Ctr) : ℝ := (cd c) * (sppq c)
def sa15 (c : Ctr) : ℝ := (k350 c) + (k351 c)
def t15 (c : Ctr) : ℝ := -(ca15 c)
def k352 (c : Ctr) : ℝ := (rDPQ c) * (rDPQ c)
def k353 (c : Ctr) : ℝ := (k352 c) / 2
def k354 (c : Ctr) : ℝ := (rDPQ c) / ((3 : ℕ) : ℝ)
def k355 (c : Ctr) : ℝ := (t15 c) + (k354 c)
def k356 (c : Ctr) : ℝ := max 0 (min (k355 c) 1)
def loss15 (c : Ctr) : ℝ := (k353 c) * (k356 c)
def gr0_0 (c : Ctr) : ℝ := (g0_0 c) * (rl c)
def k357 (c : Ctr) : ℝ := (c2l c) - (loss0 c)
def k358 (c : Ctr) : ℝ := (k357 c) - (eps c)
def k359 (c : Ctr) : ℝ := (k358 c) - (de c)
def E0_c (c : Ctr) : ℝ := (k359 c) - (gr0_0 c)
def E0_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr0_0 c)
def gr1_1 (c : Ctr) : ℝ := (g1_1 c) * (rm c)
def k360 (c : Ctr) : ℝ := (c2m c) - (loss1 c)
def k361 (c : Ctr) : ℝ := (k360 c) - (eps c)
def k362 (c : Ctr) : ℝ := (k361 c) - (de c)
def E1_c (c : Ctr) : ℝ := (k362 c) - (gr1_1 c)
def E1_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr1_1 c)
def gr2_2 (c : Ctr) : ℝ := (g2_2 c) * (rp c)
def k363 (c : Ctr) : ℝ := (c2p c) - (loss2 c)
def k364 (c : Ctr) : ℝ := (k363 c) - (eps c)
def k365 (c : Ctr) : ℝ := (k364 c) - (de c)
def E2_c (c : Ctr) : ℝ := (k365 c) - (gr2_2 c)
def E2_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr2_2 c)
def gr3_3 (c : Ctr) : ℝ := (g3_3 c) * (rq c)
def k366 (c : Ctr) : ℝ := (c2q c) - (loss3 c)
def k367 (c : Ctr) : ℝ := (k366 c) - (eps c)
def k368 (c : Ctr) : ℝ := (k367 c) - (de c)
def E3_c (c : Ctr) : ℝ := (k368 c) - (gr3_3 c)
def E3_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr3_3 c)
def gr4_0 (c : Ctr) : ℝ := (g4_0 c) * (rl c)
def gr4_1 (c : Ctr) : ℝ := (g4_1 c) * (rm c)
def gr4_4 (c : Ctr) : ℝ := (Gz c) * (rx c)
def gr4_5 (c : Ctr) : ℝ := (Gz c) * (rd c)
def gr4_6 (c : Ctr) : ℝ := (Gz c) * (rf c)
def k369 (c : Ctr) : ℝ := (t4 c) - (loss4 c)
def k370 (c : Ctr) : ℝ := (k369 c) - (eps c)
def k371 (c : Ctr) : ℝ := (k370 c) - (de c)
def k372 (c : Ctr) : ℝ := (gr4_0 c) + (gr4_1 c)
def k373 (c : Ctr) : ℝ := (k372 c) + (gr4_4 c)
def k374 (c : Ctr) : ℝ := (k373 c) + (gr4_5 c)
def k375 (c : Ctr) : ℝ := (k374 c) + (gr4_6 c)
def E4_c (c : Ctr) : ℝ := (k371 c) - (k375 c)
def E4_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr4_0 c)
def E4_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr4_1 c)
def E4_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr4_4 c)
def E4_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr4_5 c)
def E4_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr4_6 c)
def gr5_0 (c : Ctr) : ℝ := (g5_0 c) * (rl c)
def gr5_1 (c : Ctr) : ℝ := (g5_1 c) * (rm c)
def gr5_4 (c : Ctr) : ℝ := (Gz c) * (rx c)
def gr5_5 (c : Ctr) : ℝ := (Gz c) * (rd c)
def gr5_6 (c : Ctr) : ℝ := (Gz c) * (rf c)
def k376 (c : Ctr) : ℝ := (t5 c) - (loss5 c)
def k377 (c : Ctr) : ℝ := (k376 c) - (eps c)
def k378 (c : Ctr) : ℝ := (k377 c) - (de c)
def k379 (c : Ctr) : ℝ := (gr5_0 c) + (gr5_1 c)
def k380 (c : Ctr) : ℝ := (k379 c) + (gr5_4 c)
def k381 (c : Ctr) : ℝ := (k380 c) + (gr5_5 c)
def k382 (c : Ctr) : ℝ := (k381 c) + (gr5_6 c)
def E5_c (c : Ctr) : ℝ := (k378 c) - (k382 c)
def E5_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr5_0 c)
def E5_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr5_1 c)
def E5_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr5_4 c)
def E5_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr5_5 c)
def E5_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr5_6 c)
def gr6_0 (c : Ctr) : ℝ := (gk6 c) * (rl c)
def gr6_2 (c : Ctr) : ℝ := (gt6 c) * (rp c)
def gr6_4 (c : Ctr) : ℝ := (n6 c) * (rx c)
def k383 (c : Ctr) : ℝ := (h6 c) - (loss6 c)
def k384 (c : Ctr) : ℝ := (k383 c) - (eps c)
def k385 (c : Ctr) : ℝ := (k384 c) - (de c)
def k386 (c : Ctr) : ℝ := (gr6_0 c) + (gr6_2 c)
def k387 (c : Ctr) : ℝ := (k386 c) + (gr6_4 c)
def E6_c (c : Ctr) : ℝ := (k385 c) - (k387 c)
def E6_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr6_0 c)
def E6_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr6_2 c)
def E6_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr6_4 c)
def gr7_0 (c : Ctr) : ℝ := (gk7 c) * (rl c)
def gr7_2 (c : Ctr) : ℝ := (n7 c) * (rp c)
def gr7_4 (c : Ctr) : ℝ := (n7 c) * (rx c)
def k388 (c : Ctr) : ℝ := (h7 c) - (loss7 c)
def k389 (c : Ctr) : ℝ := (k388 c) - (eps c)
def k390 (c : Ctr) : ℝ := (k389 c) - (de c)
def k391 (c : Ctr) : ℝ := (gr7_0 c) + (gr7_2 c)
def k392 (c : Ctr) : ℝ := (k391 c) + (gr7_4 c)
def E7_c (c : Ctr) : ℝ := (k390 c) - (k392 c)
def E7_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr7_0 c)
def E7_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr7_2 c)
def E7_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr7_4 c)
def gr8_1 (c : Ctr) : ℝ := (gk8 c) * (rm c)
def gr8_3 (c : Ctr) : ℝ := (gt8 c) * (rq c)
def gr8_6 (c : Ctr) : ℝ := (n8 c) * (rf c)
def k393 (c : Ctr) : ℝ := (h8 c) - (loss8 c)
def k394 (c : Ctr) : ℝ := (k393 c) - (eps c)
def k395 (c : Ctr) : ℝ := (k394 c) - (de c)
def k396 (c : Ctr) : ℝ := (gr8_1 c) + (gr8_3 c)
def k397 (c : Ctr) : ℝ := (k396 c) + (gr8_6 c)
def E8_c (c : Ctr) : ℝ := (k395 c) - (k397 c)
def E8_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr8_1 c)
def E8_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr8_3 c)
def E8_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr8_6 c)
def gr9_1 (c : Ctr) : ℝ := (gk9 c) * (rm c)
def gr9_3 (c : Ctr) : ℝ := (n9 c) * (rq c)
def gr9_6 (c : Ctr) : ℝ := (n9 c) * (rf c)
def k398 (c : Ctr) : ℝ := (h9 c) - (loss9 c)
def k399 (c : Ctr) : ℝ := (k398 c) - (eps c)
def k400 (c : Ctr) : ℝ := (k399 c) - (de c)
def k401 (c : Ctr) : ℝ := (gr9_1 c) + (gr9_3 c)
def k402 (c : Ctr) : ℝ := (k401 c) + (gr9_6 c)
def E9_c (c : Ctr) : ℝ := (k400 c) - (k402 c)
def E9_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr9_1 c)
def E9_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr9_3 c)
def E9_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr9_6 c)
def gr10_0 (c : Ctr) : ℝ := (v10 c) * (rl c)
def gr10_3 (c : Ctr) : ℝ := (gt10 c) * (rq c)
def gr10_4 (c : Ctr) : ℝ := (u10 c) * (rx c)
def gr10_5 (c : Ctr) : ℝ := (u10 c) * (rd c)
def k403 (c : Ctr) : ℝ := (t10 c) - (loss10 c)
def k404 (c : Ctr) : ℝ := (k403 c) - (eps c)
def k405 (c : Ctr) : ℝ := (k404 c) - (de c)
def k406 (c : Ctr) : ℝ := (gr10_0 c) + (gr10_3 c)
def k407 (c : Ctr) : ℝ := (k406 c) + (gr10_4 c)
def k408 (c : Ctr) : ℝ := (k407 c) + (gr10_5 c)
def E10_c (c : Ctr) : ℝ := (k405 c) - (k408 c)
def E10_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr10_0 c)
def E10_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr10_3 c)
def E10_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr10_4 c)
def E10_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr10_5 c)
def gr11_0 (c : Ctr) : ℝ := (v11 c) * (rl c)
def gr11_3 (c : Ctr) : ℝ := (u11 c) * (rq c)
def gr11_4 (c : Ctr) : ℝ := (u11 c) * (rx c)
def gr11_5 (c : Ctr) : ℝ := (u11 c) * (rd c)
def k409 (c : Ctr) : ℝ := (t11 c) - (loss11 c)
def k410 (c : Ctr) : ℝ := (k409 c) - (eps c)
def k411 (c : Ctr) : ℝ := (k410 c) - (de c)
def k412 (c : Ctr) : ℝ := (gr11_0 c) + (gr11_3 c)
def k413 (c : Ctr) : ℝ := (k412 c) + (gr11_4 c)
def k414 (c : Ctr) : ℝ := (k413 c) + (gr11_5 c)
def E11_c (c : Ctr) : ℝ := (k411 c) - (k414 c)
def E11_0 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr11_0 c)
def E11_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr11_3 c)
def E11_4 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr11_4 c)
def E11_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr11_5 c)
def gr12_1 (c : Ctr) : ℝ := (v12 c) * (rm c)
def gr12_2 (c : Ctr) : ℝ := (gt12 c) * (rp c)
def gr12_5 (c : Ctr) : ℝ := (u12 c) * (rd c)
def gr12_6 (c : Ctr) : ℝ := (u12 c) * (rf c)
def k415 (c : Ctr) : ℝ := (t12 c) - (loss12 c)
def k416 (c : Ctr) : ℝ := (k415 c) - (eps c)
def k417 (c : Ctr) : ℝ := (k416 c) - (de c)
def k418 (c : Ctr) : ℝ := (gr12_1 c) + (gr12_2 c)
def k419 (c : Ctr) : ℝ := (k418 c) + (gr12_5 c)
def k420 (c : Ctr) : ℝ := (k419 c) + (gr12_6 c)
def E12_c (c : Ctr) : ℝ := (k417 c) - (k420 c)
def E12_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr12_1 c)
def E12_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr12_2 c)
def E12_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr12_5 c)
def E12_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr12_6 c)
def gr13_1 (c : Ctr) : ℝ := (v13 c) * (rm c)
def gr13_2 (c : Ctr) : ℝ := (u13 c) * (rp c)
def gr13_5 (c : Ctr) : ℝ := (u13 c) * (rd c)
def gr13_6 (c : Ctr) : ℝ := (u13 c) * (rf c)
def k421 (c : Ctr) : ℝ := (t13 c) - (loss13 c)
def k422 (c : Ctr) : ℝ := (k421 c) - (eps c)
def k423 (c : Ctr) : ℝ := (k422 c) - (de c)
def k424 (c : Ctr) : ℝ := (gr13_1 c) + (gr13_2 c)
def k425 (c : Ctr) : ℝ := (k424 c) + (gr13_5 c)
def k426 (c : Ctr) : ℝ := (k425 c) + (gr13_6 c)
def E13_c (c : Ctr) : ℝ := (k423 c) - (k426 c)
def E13_1 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr13_1 c)
def E13_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr13_2 c)
def E13_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr13_5 c)
def E13_6 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr13_6 c)
def gr14_2 (c : Ctr) : ℝ := (ns14 c) * (rp c)
def gr14_3 (c : Ctr) : ℝ := (ns14 c) * (rq c)
def gr14_5 (c : Ctr) : ℝ := (sa14 c) * (rd c)
def k427 (c : Ctr) : ℝ := (t14 c) - (loss14 c)
def k428 (c : Ctr) : ℝ := (k427 c) - (eps c)
def k429 (c : Ctr) : ℝ := (k428 c) - (de c)
def k430 (c : Ctr) : ℝ := (gr14_2 c) + (gr14_3 c)
def k431 (c : Ctr) : ℝ := (k430 c) + (gr14_5 c)
def E14_c (c : Ctr) : ℝ := (k429 c) - (k431 c)
def E14_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr14_2 c)
def E14_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr14_3 c)
def E14_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr14_5 c)
def gr15_2 (c : Ctr) : ℝ := (sa15 c) * (rp c)
def gr15_3 (c : Ctr) : ℝ := (sa15 c) * (rq c)
def gr15_5 (c : Ctr) : ℝ := (sa15 c) * (rd c)
def k432 (c : Ctr) : ℝ := (t15 c) - (loss15 c)
def k433 (c : Ctr) : ℝ := (k432 c) - (eps c)
def k434 (c : Ctr) : ℝ := (k433 c) - (de c)
def k435 (c : Ctr) : ℝ := (gr15_2 c) + (gr15_3 c)
def k436 (c : Ctr) : ℝ := (k435 c) + (gr15_5 c)
def E15_c (c : Ctr) : ℝ := (k434 c) - (k436 c)
def E15_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr15_2 c)
def E15_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr15_3 c)
def E15_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr15_5 c)
def gr16_2 (c : Ctr) : ℝ := (ns16 c) * (rp c)
def gr16_3 (c : Ctr) : ℝ := (sa16 c) * (rq c)
def gr16_5 (c : Ctr) : ℝ := (sa16 c) * (rd c)
def k437 (c : Ctr) : ℝ := (t16 c) - (loss16 c)
def k438 (c : Ctr) : ℝ := (k437 c) - (eps c)
def k439 (c : Ctr) : ℝ := (k438 c) - (de c)
def k440 (c : Ctr) : ℝ := (gr16_2 c) + (gr16_3 c)
def k441 (c : Ctr) : ℝ := (k440 c) + (gr16_5 c)
def E16_c (c : Ctr) : ℝ := (k439 c) - (k441 c)
def E16_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr16_2 c)
def E16_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr16_3 c)
def E16_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr16_5 c)
def gr17_2 (c : Ctr) : ℝ := (sa17 c) * (rp c)
def gr17_3 (c : Ctr) : ℝ := (ns17 c) * (rq c)
def gr17_5 (c : Ctr) : ℝ := (sa17 c) * (rd c)
def k442 (c : Ctr) : ℝ := (t17 c) - (loss17 c)
def k443 (c : Ctr) : ℝ := (k442 c) - (eps c)
def k444 (c : Ctr) : ℝ := (k443 c) - (de c)
def k445 (c : Ctr) : ℝ := (gr17_2 c) + (gr17_3 c)
def k446 (c : Ctr) : ℝ := (k445 c) + (gr17_5 c)
def E17_c (c : Ctr) : ℝ := (k444 c) - (k446 c)
def E17_2 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr17_2 c)
def E17_3 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr17_3 c)
def E17_5 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (gr17_5 c)
def aa (c : Ctr) : ℝ := (cl c) * (cl c)
def bb (c : Ctr) : ℝ := (cm c) * (cm c)
def twothirds (_c : Ctr) : ℝ := (((12297829382473034410 : ℕ) : ℝ) / 2 ^ 64)
def k447 (c : Ctr) : ℝ := (aa c) + (bb c)
def Rm (c : Ctr) : ℝ := (k447 c) - (twothirds c)
def k448 (c : Ctr) : ℝ := (cm c) * (cz c)
def k449 (c : Ctr) : ℝ := (cl c) - (k448 c)
def k450 (c : Ctr) : ℝ := (cp c) * (cx c)
def k451 (c : Ctr) : ℝ := (k449 c) + (k450 c)
def k452 (c : Ctr) : ℝ := (cq c) * (cy c)
def Hm (c : Ctr) : ℝ := (k451 c) - (k452 c)
def k453 (c : Ctr) : ℝ := (cm c) * (sz c)
def k454 (c : Ctr) : ℝ := -(k453 c)
def k455 (c : Ctr) : ℝ := (cp c) * (sx c)
def k456 (c : Ctr) : ℝ := (k454 c) + (k455 c)
def k457 (c : Ctr) : ℝ := (cq c) * (sy c)
def Km (c : Ctr) : ℝ := (k456 c) - (k457 c)
def k458 (c : Ctr) : ℝ := (cz c) * (cz c)
def k459 (c : Ctr) : ℝ := (sz c) * (sz c)
def ccz (c : Ctr) : ℝ := (k458 c) - (k459 c)
def k460 (c : Ctr) : ℝ := (cz c) * (sz c)
def ssz (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k460 c)
def k461 (c : Ctr) : ℝ := (cx c) * (cx c)
def k462 (c : Ctr) : ℝ := (sx c) * (sx c)
def ccx (c : Ctr) : ℝ := (k461 c) - (k462 c)
def k463 (c : Ctr) : ℝ := (cx c) * (sx c)
def ssx (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k463 c)
def k464 (c : Ctr) : ℝ := (cy c) * (cy c)
def k465 (c : Ctr) : ℝ := (sy c) * (sy c)
def ccy (c : Ctr) : ℝ := (k464 c) - (k465 c)
def k466 (c : Ctr) : ℝ := (cy c) * (sy c)
def ssy (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k466 c)
def k467 (c : Ctr) : ℝ := (bb c) * (ccz c)
def k468 (c : Ctr) : ℝ := (aa c) + (k467 c)
def k469 (c : Ctr) : ℝ := (c2p c) * (ccx c)
def k470 (c : Ctr) : ℝ := (k468 c) + (k469 c)
def k471 (c : Ctr) : ℝ := (c2q c) * (ccy c)
def Sm (c : Ctr) : ℝ := (k470 c) + (k471 c)
def k472 (c : Ctr) : ℝ := (bb c) * (ssz c)
def k473 (c : Ctr) : ℝ := (c2p c) * (ssx c)
def k474 (c : Ctr) : ℝ := (k472 c) + (k473 c)
def k475 (c : Ctr) : ℝ := (c2q c) * (ssy c)
def Cm (c : Ctr) : ℝ := (k474 c) + (k475 c)
def bsz (c : Ctr) : ℝ := (cm c) * (sz c)
def bcz (c : Ctr) : ℝ := (cm c) * (cz c)
def k476 (c : Ctr) : ℝ := -(sl c)
def k477 (c : Ctr) : ℝ := (sm c) * (cz c)
def k478 (c : Ctr) : ℝ := (sp c) * (cx c)
def k479 (c : Ctr) : ℝ := -(k478 c)
def k480 (c : Ctr) : ℝ := (sq c) * (cy c)
def k481 (c : Ctr) : ℝ := -(Km c)
def k482 (c : Ctr) : ℝ := (cq c) * (sy c)
def k483 (c : Ctr) : ℝ := (k482 c) + (bsz c)
def k484 (c : Ctr) : ℝ := (sm c) * (sz c)
def k485 (c : Ctr) : ℝ := (sp c) * (sx c)
def k486 (c : Ctr) : ℝ := -(k485 c)
def k487 (c : Ctr) : ℝ := (sq c) * (sy c)
def k488 (c : Ctr) : ℝ := (Hm c) - (cl c)
def k489 (c : Ctr) : ℝ := (cq c) * (cy c)
def k490 (c : Ctr) : ℝ := -(k489 c)
def k491 (c : Ctr) : ℝ := (k490 c) - (bcz c)
def k492 (c : Ctr) : ℝ := -(bcz c)
def k493 (c : Ctr) : ℝ := -(s2l c)
def k494 (c : Ctr) : ℝ := -(s2m c)
def k495 (c : Ctr) : ℝ := -(s2l c)
def k496 (c : Ctr) : ℝ := (s2m c) * (ccz c)
def k497 (c : Ctr) : ℝ := -(k496 c)
def k498 (c : Ctr) : ℝ := (s2p c) * (ccx c)
def k499 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k498 c)
def k500 (c : Ctr) : ℝ := -(k499 c)
def k501 (c : Ctr) : ℝ := (s2q c) * (ccy c)
def k502 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k501 c)
def k503 (c : Ctr) : ℝ := -(k502 c)
def k504 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (Cm c)
def k505 (c : Ctr) : ℝ := -(k504 c)
def k506 (c : Ctr) : ℝ := (c2p c) * (ssx c)
def k507 (c : Ctr) : ℝ := (Cm c) - (k506 c)
def k508 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k507 c)
def k509 (c : Ctr) : ℝ := -(k508 c)
def k510 (c : Ctr) : ℝ := (bb c) * (ssz c)
def k511 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k510 c)
def k512 (c : Ctr) : ℝ := -(k511 c)
def k513 (c : Ctr) : ℝ := (Sm c) - (aa c)
def k514 (c : Ctr) : ℝ := (s2m c) * (ssz c)
def k515 (c : Ctr) : ℝ := -(k514 c)
def k516 (c : Ctr) : ℝ := (s2p c) * (ssx c)
def k517 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k516 c)
def k518 (c : Ctr) : ℝ := -(k517 c)
def k519 (c : Ctr) : ℝ := (s2q c) * (ssy c)
def k520 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k519 c)
def k521 (c : Ctr) : ℝ := -(k520 c)
def k522 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k513 c)
def k523 (c : Ctr) : ℝ := (c2p c) * (ccx c)
def k524 (c : Ctr) : ℝ := (k513 c) - (k523 c)
def k525 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k524 c)
def k526 (c : Ctr) : ℝ := (bb c) * (ccz c)
def k527 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k526 c)
def k528 (c : Ctr) : ℝ := (rm c) + (rZ c)
def k529 (c : Ctr) : ℝ := (rp c) + (rx c)
def k530 (c : Ctr) : ℝ := (rq c) + (rx c)
def k531 (c : Ctr) : ℝ := (k530 c) + (rd c)
def k532 (c : Ctr) : ℝ := (rl c) * (rl c)
def k533 (c : Ctr) : ℝ := (k528 c) * (k528 c)
def k534 (c : Ctr) : ℝ := (k532 c) + (k533 c)
def k535 (c : Ctr) : ℝ := (k529 c) * (k529 c)
def k536 (c : Ctr) : ℝ := (k534 c) + (k535 c)
def k537 (c : Ctr) : ℝ := (k531 c) * (k531 c)
def k538 (c : Ctr) : ℝ := (k536 c) + (k537 c)
def er01 (c : Ctr) : ℝ := (k538 c) / 2
def k539 (c : Ctr) : ℝ := (rl c) * (rl c)
def k540 (c : Ctr) : ℝ := (rm c) * (rm c)
def er2 (c : Ctr) : ℝ := (k539 c) + (k540 c)
def k541 (c : Ctr) : ℝ := (rl c) * (rl c)
def k542 (c : Ctr) : ℝ := (rm c) * (rm c)
def k543 (c : Ctr) : ℝ := (k541 c) + (k542 c)
def k544 (c : Ctr) : ℝ := (rm c) * (rZ c)
def k545 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k544 c)
def k546 (c : Ctr) : ℝ := (k543 c) + (k545 c)
def k547 (c : Ctr) : ℝ := (rZ c) * (rZ c)
def k548 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k547 c)
def k549 (c : Ctr) : ℝ := (k546 c) + (k548 c)
def k550 (c : Ctr) : ℝ := (k529 c) * (k529 c)
def k551 (c : Ctr) : ℝ := (k531 c) * (k531 c)
def k552 (c : Ctr) : ℝ := (k550 c) + (k551 c)
def k553 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (k552 c)
def er34 (c : Ctr) : ℝ := (k549 c) + (k553 c)
def n24 (_c : Ctr) : ℝ := (((3765425866358160376 : ℕ) : ℝ) / 2 ^ 64)
def n16 (_c : Ctr) : ℝ := (((4611686018427387904 : ℕ) : ℝ) / 2 ^ 64)
def n48 (_c : Ctr) : ℝ := (((2662558164157085850 : ℕ) : ℝ) / 2 ^ 64)
def mg0_0 (c : Ctr) : ℝ := (k476 c) * (rl c)
def mg0_1 (c : Ctr) : ℝ := (k477 c) * (rm c)
def mg0_2 (c : Ctr) : ℝ := (k479 c) * (rp c)
def mg0_3 (c : Ctr) : ℝ := (k480 c) * (rq c)
def mg0_4 (c : Ctr) : ℝ := (k481 c) * (rx c)
def mg0_5 (c : Ctr) : ℝ := (k483 c) * (rd c)
def mg0_6 (c : Ctr) : ℝ := (bsz c) * (rf c)
def k554 (c : Ctr) : ℝ := (mg0_0 c) + (mg0_1 c)
def k555 (c : Ctr) : ℝ := (k554 c) + (mg0_2 c)
def k556 (c : Ctr) : ℝ := (k555 c) + (mg0_3 c)
def k557 (c : Ctr) : ℝ := (k556 c) + (mg0_4 c)
def k558 (c : Ctr) : ℝ := (k557 c) + (mg0_5 c)
def k559 (c : Ctr) : ℝ := (k558 c) + (mg0_6 c)
def k560 (c : Ctr) : ℝ := (Hm c) - (k559 c)
def M0_c (c : Ctr) : ℝ := (k560 c) * (n24 c)
def k561 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_0 c)
def M0_0 (c : Ctr) : ℝ := (k561 c) * (n24 c)
def k562 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_1 c)
def M0_1 (c : Ctr) : ℝ := (k562 c) * (n24 c)
def k563 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_2 c)
def M0_2 (c : Ctr) : ℝ := (k563 c) * (n24 c)
def k564 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_3 c)
def M0_3 (c : Ctr) : ℝ := (k564 c) * (n24 c)
def k565 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_4 c)
def M0_4 (c : Ctr) : ℝ := (k565 c) * (n24 c)
def k566 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_5 c)
def M0_5 (c : Ctr) : ℝ := (k566 c) * (n24 c)
def k567 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg0_6 c)
def M0_6 (c : Ctr) : ℝ := (k567 c) * (n24 c)
def k568 (c : Ctr) : ℝ := (er01 c) * (n24 c)
def k569 (c : Ctr) : ℝ := (k568 c) + (eps c)
def Er0 (c : Ctr) : ℝ := (k569 c) + (dm c)
def mg1_1 (c : Ctr) : ℝ := (k484 c) * (rm c)
def mg1_2 (c : Ctr) : ℝ := (k486 c) * (rp c)
def mg1_3 (c : Ctr) : ℝ := (k487 c) * (rq c)
def mg1_4 (c : Ctr) : ℝ := (k488 c) * (rx c)
def mg1_5 (c : Ctr) : ℝ := (k491 c) * (rd c)
def mg1_6 (c : Ctr) : ℝ := (k492 c) * (rf c)
def k570 (c : Ctr) : ℝ := (mg1_1 c) + (mg1_2 c)
def k571 (c : Ctr) : ℝ := (k570 c) + (mg1_3 c)
def k572 (c : Ctr) : ℝ := (k571 c) + (mg1_4 c)
def k573 (c : Ctr) : ℝ := (k572 c) + (mg1_5 c)
def k574 (c : Ctr) : ℝ := (k573 c) + (mg1_6 c)
def k575 (c : Ctr) : ℝ := (Km c) - (k574 c)
def M1_c (c : Ctr) : ℝ := (k575 c) * (n24 c)
def k576 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_1 c)
def M1_1 (c : Ctr) : ℝ := (k576 c) * (n24 c)
def k577 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_2 c)
def M1_2 (c : Ctr) : ℝ := (k577 c) * (n24 c)
def k578 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_3 c)
def M1_3 (c : Ctr) : ℝ := (k578 c) * (n24 c)
def k579 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_4 c)
def M1_4 (c : Ctr) : ℝ := (k579 c) * (n24 c)
def k580 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_5 c)
def M1_5 (c : Ctr) : ℝ := (k580 c) * (n24 c)
def k581 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg1_6 c)
def M1_6 (c : Ctr) : ℝ := (k581 c) * (n24 c)
def k582 (c : Ctr) : ℝ := (er01 c) * (n24 c)
def k583 (c : Ctr) : ℝ := (k582 c) + (eps c)
def Er1 (c : Ctr) : ℝ := (k583 c) + (dm c)
def mg2_0 (c : Ctr) : ℝ := (k493 c) * (rl c)
def mg2_1 (c : Ctr) : ℝ := (k494 c) * (rm c)
def k584 (c : Ctr) : ℝ := (mg2_0 c) + (mg2_1 c)
def k585 (c : Ctr) : ℝ := (Rm c) - (k584 c)
def M2_c (c : Ctr) : ℝ := (k585 c) * (n16 c)
def k586 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg2_0 c)
def M2_0 (c : Ctr) : ℝ := (k586 c) * (n16 c)
def k587 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg2_1 c)
def M2_1 (c : Ctr) : ℝ := (k587 c) * (n16 c)
def k588 (c : Ctr) : ℝ := (er2 c) * (n16 c)
def k589 (c : Ctr) : ℝ := (k588 c) + (eps c)
def Er2 (c : Ctr) : ℝ := (k589 c) + (dm c)
def mg3_0 (c : Ctr) : ℝ := (k495 c) * (rl c)
def mg3_1 (c : Ctr) : ℝ := (k497 c) * (rm c)
def mg3_2 (c : Ctr) : ℝ := (k500 c) * (rp c)
def mg3_3 (c : Ctr) : ℝ := (k503 c) * (rq c)
def mg3_4 (c : Ctr) : ℝ := (k505 c) * (rx c)
def mg3_5 (c : Ctr) : ℝ := (k509 c) * (rd c)
def mg3_6 (c : Ctr) : ℝ := (k512 c) * (rf c)
def k590 (c : Ctr) : ℝ := (mg3_0 c) + (mg3_1 c)
def k591 (c : Ctr) : ℝ := (k590 c) + (mg3_2 c)
def k592 (c : Ctr) : ℝ := (k591 c) + (mg3_3 c)
def k593 (c : Ctr) : ℝ := (k592 c) + (mg3_4 c)
def k594 (c : Ctr) : ℝ := (k593 c) + (mg3_5 c)
def k595 (c : Ctr) : ℝ := (k594 c) + (mg3_6 c)
def k596 (c : Ctr) : ℝ := (Sm c) - (k595 c)
def M3_c (c : Ctr) : ℝ := (k596 c) * (n48 c)
def k597 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_0 c)
def M3_0 (c : Ctr) : ℝ := (k597 c) * (n48 c)
def k598 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_1 c)
def M3_1 (c : Ctr) : ℝ := (k598 c) * (n48 c)
def k599 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_2 c)
def M3_2 (c : Ctr) : ℝ := (k599 c) * (n48 c)
def k600 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_3 c)
def M3_3 (c : Ctr) : ℝ := (k600 c) * (n48 c)
def k601 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_4 c)
def M3_4 (c : Ctr) : ℝ := (k601 c) * (n48 c)
def k602 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_5 c)
def M3_5 (c : Ctr) : ℝ := (k602 c) * (n48 c)
def k603 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg3_6 c)
def M3_6 (c : Ctr) : ℝ := (k603 c) * (n48 c)
def k604 (c : Ctr) : ℝ := (er34 c) * (n48 c)
def k605 (c : Ctr) : ℝ := (k604 c) + (eps c)
def Er3 (c : Ctr) : ℝ := (k605 c) + (dm c)
def mg4_1 (c : Ctr) : ℝ := (k515 c) * (rm c)
def mg4_2 (c : Ctr) : ℝ := (k518 c) * (rp c)
def mg4_3 (c : Ctr) : ℝ := (k521 c) * (rq c)
def mg4_4 (c : Ctr) : ℝ := (k522 c) * (rx c)
def mg4_5 (c : Ctr) : ℝ := (k525 c) * (rd c)
def mg4_6 (c : Ctr) : ℝ := (k527 c) * (rf c)
def k606 (c : Ctr) : ℝ := (mg4_1 c) + (mg4_2 c)
def k607 (c : Ctr) : ℝ := (k606 c) + (mg4_3 c)
def k608 (c : Ctr) : ℝ := (k607 c) + (mg4_4 c)
def k609 (c : Ctr) : ℝ := (k608 c) + (mg4_5 c)
def k610 (c : Ctr) : ℝ := (k609 c) + (mg4_6 c)
def k611 (c : Ctr) : ℝ := (Cm c) - (k610 c)
def M4_c (c : Ctr) : ℝ := (k611 c) * (n48 c)
def k612 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_1 c)
def M4_1 (c : Ctr) : ℝ := (k612 c) * (n48 c)
def k613 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_2 c)
def M4_2 (c : Ctr) : ℝ := (k613 c) * (n48 c)
def k614 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_3 c)
def M4_3 (c : Ctr) : ℝ := (k614 c) * (n48 c)
def k615 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_4 c)
def M4_4 (c : Ctr) : ℝ := (k615 c) * (n48 c)
def k616 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_5 c)
def M4_5 (c : Ctr) : ℝ := (k616 c) * (n48 c)
def k617 (c : Ctr) : ℝ := ((2 : ℕ) : ℝ) * (mg4_6 c)
def M4_6 (c : Ctr) : ℝ := (k617 c) * (n48 c)
def k618 (c : Ctr) : ℝ := (er34 c) * (n48 c)
def k619 (c : Ctr) : ℝ := (k618 c) + (eps c)
def Er4 (c : Ctr) : ℝ := (k619 c) + (dm c)
def k620 (c : Ctr) : ℝ := (cl c) * (chl c)
def k621 (c : Ctr) : ℝ := (sl c) * (shl c)
def k622 (c : Ctr) : ℝ := (k620 c) - (k621 c)
def k623 (c : Ctr) : ℝ := (k622 c) - (eps c)
def lol (c : Ctr) : ℝ := (k623 c) - (dc c)
def k624 (c : Ctr) : ℝ := (k620 c) + (k621 c)
def k625 (c : Ctr) : ℝ := (k624 c) + (eps c)
def hil (c : Ctr) : ℝ := (k625 c) + (dc c)
def k626 (c : Ctr) : ℝ := (cm c) * (chm c)
def k627 (c : Ctr) : ℝ := (sm c) * (shm c)
def k628 (c : Ctr) : ℝ := (k626 c) - (k627 c)
def k629 (c : Ctr) : ℝ := (k628 c) - (eps c)
def lom (c : Ctr) : ℝ := (k629 c) - (dc c)
def k630 (c : Ctr) : ℝ := (k626 c) + (k627 c)
def k631 (c : Ctr) : ℝ := (k630 c) + (eps c)
def him (c : Ctr) : ℝ := (k631 c) + (dc c)
def k632 (c : Ctr) : ℝ := (cp c) * (chp c)
def k633 (c : Ctr) : ℝ := (sp c) * (shp c)
def k634 (c : Ctr) : ℝ := (k632 c) - (k633 c)
def k635 (c : Ctr) : ℝ := (k634 c) - (eps c)
def lop (c : Ctr) : ℝ := (k635 c) - (dc c)
def k636 (c : Ctr) : ℝ := (k632 c) + (k633 c)
def k637 (c : Ctr) : ℝ := (k636 c) + (eps c)
def hip (c : Ctr) : ℝ := (k637 c) + (dc c)
def k638 (c : Ctr) : ℝ := (cq c) * (chq c)
def k639 (c : Ctr) : ℝ := (sq c) * (shq c)
def k640 (c : Ctr) : ℝ := (k638 c) - (k639 c)
def k641 (c : Ctr) : ℝ := (k640 c) - (eps c)
def loq (c : Ctr) : ℝ := (k641 c) - (dc c)
def k642 (c : Ctr) : ℝ := (k638 c) + (k639 c)
def k643 (c : Ctr) : ℝ := (k642 c) + (eps c)
def hiq (c : Ctr) : ℝ := (k643 c) + (dc c)
def k644 (c : Ctr) : ℝ := (cl c) * (chl c)
def k645 (c : Ctr) : ℝ := (sl c) * (shl c)
def k646 (c : Ctr) : ℝ := (k644 c) - (k645 c)
def spA1 (c : Ctr) : ℝ := (k646 c) - (dc c)
def k647 (c : Ctr) : ℝ := (cp c) * (cx c)
def k648 (c : Ctr) : ℝ := (sp c) * (sx c)
def cpx (c : Ctr) : ℝ := (k647 c) + (k648 c)
def k649 (c : Ctr) : ℝ := (sp c) * (cx c)
def k650 (c : Ctr) : ℝ := (cp c) * (sx c)
def spx (c : Ctr) : ℝ := (k649 c) - (k650 c)
def k651 (c : Ctr) : ℝ := (chp c) * (chx c)
def k652 (c : Ctr) : ℝ := (shp c) * (shx c)
def cPX (c : Ctr) : ℝ := (k651 c) - (k652 c)
def k653 (c : Ctr) : ℝ := (shp c) * (chx c)
def k654 (c : Ctr) : ℝ := (chp c) * (shx c)
def sPX (c : Ctr) : ℝ := (k653 c) + (k654 c)
def k655 (c : Ctr) : ℝ := (cpx c) * (cPX c)
def k656 (c : Ctr) : ℝ := (spx c) * (sPX c)
def k657 (c : Ctr) : ℝ := (k655 c) - (k656 c)
def spA2 (c : Ctr) : ℝ := (k657 c) - (dc c)
def k658 (c : Ctr) : ℝ := (cm c) * (chm c)
def k659 (c : Ctr) : ℝ := (sm c) * (shm c)
def k660 (c : Ctr) : ℝ := (k658 c) - (k659 c)
def spB1 (c : Ctr) : ℝ := (k660 c) - (dc c)
def k661 (c : Ctr) : ℝ := (chf c) * (chq c)
def k662 (c : Ctr) : ℝ := (shf c) * (shq c)
def cFQ (c : Ctr) : ℝ := (k661 c) - (k662 c)
def k663 (c : Ctr) : ℝ := (shf c) * (chq c)
def k664 (c : Ctr) : ℝ := (chf c) * (shq c)
def sFQ (c : Ctr) : ℝ := (k663 c) + (k664 c)
def k665 (c : Ctr) : ℝ := (cfmq c) * (cFQ c)
def k666 (c : Ctr) : ℝ := |(sfmq c)|
def k667 (c : Ctr) : ℝ := (k666 c) * (sFQ c)
def k668 (c : Ctr) : ℝ := (k665 c) - (k667 c)
def spB2P (c : Ctr) : ℝ := (k668 c) - (dc c)
def k669 (c : Ctr) : ℝ := -(sfpq c)
def k670 (c : Ctr) : ℝ := (cfpq c) * (cFQ c)
def k671 (c : Ctr) : ℝ := |(k669 c)|
def k672 (c : Ctr) : ℝ := (k671 c) * (sFQ c)
def k673 (c : Ctr) : ℝ := (k670 c) - (k672 c)
def spB2N (c : Ctr) : ℝ := (k673 c) - (dc c)

end Sphere.Work.M723.R

namespace Sphere.Work.M723.A
open Sphere.Work.M723

variable {s : St} {c : Ctr}

theorem cl (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cl s) (R.cl c) := h.cos 0
theorem sl (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sl s) (R.sl c) := h.sin 0
theorem rl (h : InAp s c) : Ap 0 4 (G.rl s) (R.rl c) := h.rad 0
theorem chl (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chl s) (R.chl c) := h.chr 0
theorem shl (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shl s) (R.shl c) := h.shr 0
theorem cm (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cm s) (R.cm c) := h.cos 1
theorem sm (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sm s) (R.sm c) := h.sin 1
theorem rm (h : InAp s c) : Ap 0 4 (G.rm s) (R.rm c) := h.rad 1
theorem chm (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chm s) (R.chm c) := h.chr 1
theorem shm (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shm s) (R.shm c) := h.shr 1
theorem cp (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cp s) (R.cp c) := h.cos 2
theorem sp (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sp s) (R.sp c) := h.sin 2
theorem rp (h : InAp s c) : Ap 0 4 (G.rp s) (R.rp c) := h.rad 2
theorem chp (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chp s) (R.chp c) := h.chr 2
theorem shp (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shp s) (R.shp c) := h.shr 2
theorem cq (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cq s) (R.cq c) := h.cos 3
theorem sq (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sq s) (R.sq c) := h.sin 3
theorem rq (h : InAp s c) : Ap 0 4 (G.rq s) (R.rq c) := h.rad 3
theorem chq (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chq s) (R.chq c) := h.chr 3
theorem shq (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shq s) (R.shq c) := h.shr 3
theorem cx (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cx s) (R.cx c) := h.cos 4
theorem sx (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sx s) (R.sx c) := h.sin 4
theorem rx (h : InAp s c) : Ap 0 4 (G.rx s) (R.rx c) := h.rad 4
theorem chx (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chx s) (R.chx c) := h.chr 4
theorem shx (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shx s) (R.shx c) := h.shr 4
theorem cd (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cd s) (R.cd c) := h.cos 5
theorem sd (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sd s) (R.sd c) := h.sin 5
theorem rd (h : InAp s c) : Ap 0 4 (G.rd s) (R.rd c) := h.rad 5
theorem chd (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chd s) (R.chd c) := h.chr 5
theorem shd (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shd s) (R.shd c) := h.shr 5
theorem cf (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.cf s) (R.cf c) := h.cos 6
theorem sf (h : InAp s c) : Ap (1 / 2 ^ 52 : ℝ) 1 (G.sf s) (R.sf c) := h.sin 6
theorem rf (h : InAp s c) : Ap 0 4 (G.rf s) (R.rf c) := h.rad 6
theorem chf (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.chf s) (R.chf c) := h.chr 6
theorem shf (h : InAp s c) : Ap (1 / 2 ^ 64 : ℝ) 1 (G.shf s) (R.shf c) := h.shr 6
theorem one : Ap 0 (((18446744073709551616 : ℕ) : ℝ) / 2 ^ 64) (G.one s) (R.one c) := ap_cst 18446744073709551616
theorem eps : Ap 0 (((36893488147 : ℕ) : ℝ) / 2 ^ 64) (G.eps s) (R.eps c) := ap_cst 36893488147
theorem de : Ap 0 (((67108864 : ℕ) : ℝ) / 2 ^ 64) (G.de s) (R.de c) := ap_cst 67108864
theorem dm : Ap 0 (((67108864 : ℕ) : ℝ) / 2 ^ 64) (G.dm s) (R.dm c) := ap_cst 67108864
theorem dc : Ap 0 (((67108864 : ℕ) : ℝ) / 2 ^ 64) (G.dc s) (R.dc c) := ap_cst 67108864
theorem k1 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k1 s) (R.k1 c) :=
  ap_mono (ap_mul (cx h) (cd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k2 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k2 s) (R.k2 c) :=
  ap_mono (ap_mul (sx h) (sd h) (by norm_num)) (by norm_num) (by norm_num)
theorem cy (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cy s) (R.cy c) :=
  ap_mono (ap_sub (k1 h) (k2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k3 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k3 s) (R.k3 c) :=
  ap_mono (ap_mul (sx h) (cd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k4 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k4 s) (R.k4 c) :=
  ap_mono (ap_mul (cx h) (sd h) (by norm_num)) (by norm_num) (by norm_num)
theorem sy (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sy s) (R.sy c) :=
  ap_mono (ap_add (k3 h) (k4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k5 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k5 s) (R.k5 c) :=
  ap_mono (ap_mul (cy h) (cf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k6 s) (R.k6 c) :=
  ap_mono (ap_mul (sy h) (sf h) (by norm_num)) (by norm_num) (by norm_num)
theorem cz (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.cz s) (R.cz c) :=
  ap_mono (ap_sub (k5 h) (k6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k7 s) (R.k7 c) :=
  ap_mono (ap_mul (sy h) (cf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k8 s) (R.k8 c) :=
  ap_mono (ap_mul (cy h) (sf h) (by norm_num)) (by norm_num) (by norm_num)
theorem sz (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sz s) (R.sz c) :=
  ap_mono (ap_add (k7 h) (k8 h) (by norm_num)) (by norm_num) (by norm_num)
theorem rXP (h : InAp s c) : Ap 0 (8 : ℝ) (G.rXP s) (R.rXP c) :=
  ap_mono (ap_add (rx h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem rFQ (h : InAp s c) : Ap 0 (8 : ℝ) (G.rFQ s) (R.rFQ c) :=
  ap_mono (ap_add (rf h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k9 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k9 s) (R.k9 c) :=
  ap_mono (ap_add (rx h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem rXDQ (h : InAp s c) : Ap 0 (12 : ℝ) (G.rXDQ s) (R.rXDQ c) :=
  ap_mono (ap_add (k9 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k10 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k10 s) (R.k10 c) :=
  ap_mono (ap_add (rd h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem rDFP (h : InAp s c) : Ap 0 (12 : ℝ) (G.rDFP s) (R.rDFP c) :=
  ap_mono (ap_add (k10 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k11 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k11 s) (R.k11 c) :=
  ap_mono (ap_add (rd h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem rDPQ (h : InAp s c) : Ap 0 (12 : ℝ) (G.rDPQ s) (R.rDPQ c) :=
  ap_mono (ap_add (k11 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k12 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k12 s) (R.k12 c) :=
  ap_mono (ap_add (rx h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem rZ (h : InAp s c) : Ap 0 (12 : ℝ) (G.rZ s) (R.rZ c) :=
  ap_mono (ap_add (k12 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k13 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k13 s) (R.k13 c) :=
  ap_mono (ap_mul (cl h) (cl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k14 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k14 s) (R.k14 c) :=
  ap_mono (ap_mul (sl h) (sl h) (by norm_num)) (by norm_num) (by norm_num)
theorem c2l (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.c2l s) (R.c2l c) :=
  ap_mono (ap_sub (k13 h) (k14 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k15 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k15 s) (R.k15 c) :=
  ap_mono (ap_mul (cl h) (sl h) (by norm_num)) (by norm_num) (by norm_num)
theorem s2l (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.s2l s) (R.s2l c) :=
  ap_mono (ap_smul 2 (by norm_num) (k15 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k16 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k16 s) (R.k16 c) :=
  ap_mono (ap_smul 2 (by norm_num) (s2l h) (by norm_num)) (by norm_num) (by norm_num)
theorem g0_0 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.g0_0 s) (R.g0_0 c) :=
  ap_mono (ap_neg (k16 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k17 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k17 s) (R.k17 c) :=
  ap_mono (ap_smul 2 (by norm_num) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k18 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k18 s) (R.k18 c) :=
  ap_mono (ap_mul (k17 h) (k17 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k19 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k19 s) (R.k19 c) :=
  ap_mono (ap_half (k18 h)) (by norm_num) (by norm_num)
theorem k20 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (3223802185639011132549803 / 2 ^ 80 : ℝ) (G.k20 s) (R.k20 c) :=
  ap_mono (ap_div 3 (by norm_num) (k17 h)) (by norm_num) (by norm_num)
theorem k21 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (5641653824868269481962155 / 2 ^ 80 : ℝ) (G.k21 s) (R.k21 c) :=
  ap_mono (ap_add (c2l h) (k20 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k22 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k22 s) (R.k22 c) :=
  ap_mono (ap_clamp (k21 h)) (by norm_num) (by norm_num)
theorem loss0 (h : InAp s c) : Ap (34366193729 / 2 ^ 80 : ℝ) (32 : ℝ) (G.loss0 s) (R.loss0 c) :=
  ap_mono (ap_mul (k19 h) (k22 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k23 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k23 s) (R.k23 c) :=
  ap_mono (ap_mul (cm h) (cm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k24 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k24 s) (R.k24 c) :=
  ap_mono (ap_mul (sm h) (sm h) (by norm_num)) (by norm_num) (by norm_num)
theorem c2m (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.c2m s) (R.c2m c) :=
  ap_mono (ap_sub (k23 h) (k24 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k25 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k25 s) (R.k25 c) :=
  ap_mono (ap_mul (cm h) (sm h) (by norm_num)) (by norm_num) (by norm_num)
theorem s2m (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.s2m s) (R.s2m c) :=
  ap_mono (ap_smul 2 (by norm_num) (k25 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k26 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k26 s) (R.k26 c) :=
  ap_mono (ap_smul 2 (by norm_num) (s2m h) (by norm_num)) (by norm_num) (by norm_num)
theorem g1_1 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.g1_1 s) (R.g1_1 c) :=
  ap_mono (ap_neg (k26 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k27 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k27 s) (R.k27 c) :=
  ap_mono (ap_smul 2 (by norm_num) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k28 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k28 s) (R.k28 c) :=
  ap_mono (ap_mul (k27 h) (k27 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k29 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k29 s) (R.k29 c) :=
  ap_mono (ap_half (k28 h)) (by norm_num) (by norm_num)
theorem k30 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (3223802185639011132549803 / 2 ^ 80 : ℝ) (G.k30 s) (R.k30 c) :=
  ap_mono (ap_div 3 (by norm_num) (k27 h)) (by norm_num) (by norm_num)
theorem k31 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (5641653824868269481962155 / 2 ^ 80 : ℝ) (G.k31 s) (R.k31 c) :=
  ap_mono (ap_add (c2m h) (k30 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k32 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k32 s) (R.k32 c) :=
  ap_mono (ap_clamp (k31 h)) (by norm_num) (by norm_num)
theorem loss1 (h : InAp s c) : Ap (34366193729 / 2 ^ 80 : ℝ) (32 : ℝ) (G.loss1 s) (R.loss1 c) :=
  ap_mono (ap_mul (k29 h) (k32 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k33 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k33 s) (R.k33 c) :=
  ap_mono (ap_mul (cp h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k34 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k34 s) (R.k34 c) :=
  ap_mono (ap_mul (sp h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem c2p (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.c2p s) (R.c2p c) :=
  ap_mono (ap_sub (k33 h) (k34 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k35 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k35 s) (R.k35 c) :=
  ap_mono (ap_mul (cp h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem s2p (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.s2p s) (R.s2p c) :=
  ap_mono (ap_smul 2 (by norm_num) (k35 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k36 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k36 s) (R.k36 c) :=
  ap_mono (ap_smul 2 (by norm_num) (s2p h) (by norm_num)) (by norm_num) (by norm_num)
theorem g2_2 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.g2_2 s) (R.g2_2 c) :=
  ap_mono (ap_neg (k36 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k37 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k37 s) (R.k37 c) :=
  ap_mono (ap_smul 2 (by norm_num) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k38 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k38 s) (R.k38 c) :=
  ap_mono (ap_mul (k37 h) (k37 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k39 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k39 s) (R.k39 c) :=
  ap_mono (ap_half (k38 h)) (by norm_num) (by norm_num)
theorem k40 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (3223802185639011132549803 / 2 ^ 80 : ℝ) (G.k40 s) (R.k40 c) :=
  ap_mono (ap_div 3 (by norm_num) (k37 h)) (by norm_num) (by norm_num)
theorem k41 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (5641653824868269481962155 / 2 ^ 80 : ℝ) (G.k41 s) (R.k41 c) :=
  ap_mono (ap_add (c2p h) (k40 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k42 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k42 s) (R.k42 c) :=
  ap_mono (ap_clamp (k41 h)) (by norm_num) (by norm_num)
theorem loss2 (h : InAp s c) : Ap (34366193729 / 2 ^ 80 : ℝ) (32 : ℝ) (G.loss2 s) (R.loss2 c) :=
  ap_mono (ap_mul (k39 h) (k42 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k43 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k43 s) (R.k43 c) :=
  ap_mono (ap_mul (cq h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k44 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k44 s) (R.k44 c) :=
  ap_mono (ap_mul (sq h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem c2q (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.c2q s) (R.c2q c) :=
  ap_mono (ap_sub (k43 h) (k44 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k45 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k45 s) (R.k45 c) :=
  ap_mono (ap_mul (cq h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem s2q (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.s2q s) (R.s2q c) :=
  ap_mono (ap_smul 2 (by norm_num) (k45 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k46 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k46 s) (R.k46 c) :=
  ap_mono (ap_smul 2 (by norm_num) (s2q h) (by norm_num)) (by norm_num) (by norm_num)
theorem g3_3 (h : InAp s c) : Ap (2147745796 / 2 ^ 80 : ℝ) (4 : ℝ) (G.g3_3 s) (R.g3_3 c) :=
  ap_mono (ap_neg (k46 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k47 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k47 s) (R.k47 c) :=
  ap_mono (ap_smul 2 (by norm_num) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k48 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k48 s) (R.k48 c) :=
  ap_mono (ap_mul (k47 h) (k47 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k49 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k49 s) (R.k49 c) :=
  ap_mono (ap_half (k48 h)) (by norm_num) (by norm_num)
theorem k50 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (3223802185639011132549803 / 2 ^ 80 : ℝ) (G.k50 s) (R.k50 c) :=
  ap_mono (ap_div 3 (by norm_num) (k47 h)) (by norm_num) (by norm_num)
theorem k51 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (5641653824868269481962155 / 2 ^ 80 : ℝ) (G.k51 s) (R.k51 c) :=
  ap_mono (ap_add (c2q h) (k50 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k52 (h : InAp s c) : Ap (1073938434 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k52 s) (R.k52 c) :=
  ap_mono (ap_clamp (k51 h)) (by norm_num) (by norm_num)
theorem loss3 (h : InAp s c) : Ap (34366193729 / 2 ^ 80 : ℝ) (32 : ℝ) (G.loss3 s) (R.loss3 c) :=
  ap_mono (ap_mul (k49 h) (k52 h) (by norm_num)) (by norm_num) (by norm_num)
theorem ab (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.ab s) (R.ab c) :=
  ap_mono (ap_mul (cl h) (cm h) (by norm_num)) (by norm_num) (by norm_num)
theorem AB (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.AB s) (R.AB c) :=
  ap_mono (ap_mul (sl h) (sm h) (by norm_num)) (by norm_num) (by norm_num)
theorem Ab (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.Ab s) (R.Ab c) :=
  ap_mono (ap_mul (sl h) (cm h) (by norm_num)) (by norm_num) (by norm_num)
theorem aB (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.aB s) (R.aB c) :=
  ap_mono (ap_mul (cl h) (sm h) (by norm_num)) (by norm_num) (by norm_num)
theorem bA (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.bA s) (R.bA c) :=
  ap_mono (ap_mul (cm h) (sl h) (by norm_num)) (by norm_num) (by norm_num)
theorem abcz (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.abcz s) (R.abcz c) :=
  ap_mono (ap_mul (ab h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem Gz (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.Gz s) (R.Gz c) :=
  ap_mono (ap_mul (ab h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k53 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k53 s) (R.k53 c) :=
  ap_mono (ap_neg (abcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem t5 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.t5 s) (R.t5 c) :=
  ap_mono (ap_sub (k53 h) (AB h) (by norm_num)) (by norm_num) (by norm_num)
theorem k54 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k54 s) (R.k54 c) :=
  ap_mono (ap_mul (AB h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k55 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k55 s) (R.k55 c) :=
  ap_mono (ap_add (k54 h) (ab h) (by norm_num)) (by norm_num) (by norm_num)
theorem k56 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.k56 s) (R.k56 c) :=
  ap_mono (ap_mul (k55 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem xy5 (h : InAp s c) : Ap (94502191296 / 2 ^ 80 : ℝ) (80 : ℝ) (G.xy5 s) (R.xy5 c) :=
  ap_mono (ap_mul (k56 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k57 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k57 s) (R.k57 c) :=
  ap_mono (ap_mul (Ab h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k58 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k58 s) (R.k58 c) :=
  ap_mono (ap_mul (k57 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem xz5 (h : InAp s c) : Ap (257733493264 / 2 ^ 80 : ℝ) (192 : ℝ) (G.xz5 s) (R.xz5 c) :=
  ap_mono (ap_mul (k58 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k59 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k59 s) (R.k59 c) :=
  ap_mono (ap_mul (aB h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k60 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k60 s) (R.k60 c) :=
  ap_mono (ap_mul (k59 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem yz5 (h : InAp s c) : Ap (257733493264 / 2 ^ 80 : ℝ) (192 : ℝ) (G.yz5 s) (R.yz5 c) :=
  ap_mono (ap_mul (k60 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k61 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k61 s) (R.k61 c) :=
  ap_mono (ap_mul (Ab h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem g5_0 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.g5_0 s) (R.g5_0 c) :=
  ap_mono (ap_sub (k61 h) (aB h) (by norm_num)) (by norm_num) (by norm_num)
theorem k62 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k62 s) (R.k62 c) :=
  ap_mono (ap_mul (aB h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem g5_1 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.g5_1 s) (R.g5_1 c) :=
  ap_mono (ap_sub (k62 h) (bA h) (by norm_num)) (by norm_num) (by norm_num)
theorem k63 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k63 s) (R.k63 c) :=
  ap_mono (ap_neg (abcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k64 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k64 s) (R.k64 c) :=
  ap_mono (ap_add (rl h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k65 (h : InAp s c) : Ap 0 (20 : ℝ) (G.k65 s) (R.k65 c) :=
  ap_mono (ap_add (k64 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k66 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k66 s) (R.k66 c) := ap_cst 0
theorem k67 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k67 s) (R.k67 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k68 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k68 s) (R.k68 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k69 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k69 s) (R.k69 c) :=
  ap_mono (ap_add (k67 h) (k68 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k70 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k70 s) (R.k70 c) :=
  ap_mono (ap_max (k66) (t5 h)) (by norm_num) (by norm_num)
theorem k71 (h : InAp s c) : Ap (189004448129 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k71 s) (R.k71 c) :=
  ap_mono (ap_mul (k69 h) (k70 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k72 (h : InAp s c) : Ap (94502289601 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k72 s) (R.k72 c) :=
  ap_mono (ap_half (k71 h)) (by norm_num) (by norm_num)
theorem k73 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k73 s) (R.k73 c) :=
  ap_mono (ap_mul (rZ h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k74 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k74 s) (R.k74 c) :=
  ap_mono (ap_max (k66) (k63 h)) (by norm_num) (by norm_num)
theorem k75 (h : InAp s c) : Ap (773198251569 / 2 ^ 80 : ℝ) (576 : ℝ) (G.k75 s) (R.k75 c) :=
  ap_mono (ap_mul (k73 h) (k74 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k76 (h : InAp s c) : Ap (386599191321 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k76 s) (R.k76 c) :=
  ap_mono (ap_half (k75 h)) (by norm_num) (by norm_num)
theorem k77 (h : InAp s c) : Ap (481101480922 / 2 ^ 80 : ℝ) (368 : ℝ) (G.k77 s) (R.k77 c) :=
  ap_mono (ap_add (k72 h) (k76 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k78 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k78 s) (R.k78 c) :=
  ap_mono (ap_add (xz5 h) (yz5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k79 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k79 s) (R.k79 c) :=
  ap_mono (ap_abs (k78 h)) (by norm_num) (by norm_num)
theorem k80 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k80 s) (R.k80 c) :=
  ap_mono (ap_add (xy5 h) (k79 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k81 (h : InAp s c) : Ap (94502191296 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k81 s) (R.k81 c) :=
  ap_mono (ap_neg (xy5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k82 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k82 s) (R.k82 c) :=
  ap_mono (ap_sub (xz5 h) (yz5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k83 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k83 s) (R.k83 c) :=
  ap_mono (ap_abs (k82 h)) (by norm_num) (by norm_num)
theorem k84 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k84 s) (R.k84 c) :=
  ap_mono (ap_add (k81 h) (k83 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k85 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k85 s) (R.k85 c) :=
  ap_mono (ap_max (k80 h) (k84 h)) (by norm_num) (by norm_num)
theorem k86 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (400 : ℝ) (G.k86 s) (R.k86 c) :=
  ap_mono (ap_mul (k65 h) (k65 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k87 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (200 : ℝ) (G.k87 s) (R.k87 c) :=
  ap_mono (ap_half (k86 h)) (by norm_num) (by norm_num)
theorem k88 (h : InAp s c) : Ap (1091070658746 / 2 ^ 80 : ℝ) (832 : ℝ) (G.k88 s) (R.k88 c) :=
  ap_mono (ap_add (k77 h) (k85 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k89 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (400 : ℝ) (G.k89 s) (R.k89 c) :=
  ap_mono (ap_mul (k65 h) (k65 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k90 (h : InAp s c) : Ap (1376256 / 2 ^ 80 : ℝ) (8000 : ℝ) (G.k90 s) (R.k90 c) :=
  ap_mono (ap_mul (k89 h) (k65 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k91 (h : InAp s c) : Ap (294912 / 2 ^ 80 : ℝ) (1611901092819505566274901334 / 2 ^ 80 : ℝ) (G.k91 s) (R.k91 c) :=
  ap_mono (ap_div 6 (by norm_num) (k90 h)) (by norm_num) (by norm_num)
theorem k92 (h : InAp s c) : Ap (1091070953658 / 2 ^ 80 : ℝ) (2617727374738877039630439766 / 2 ^ 80 : ℝ) (G.k92 s) (R.k92 c) :=
  ap_mono (ap_add (k88 h) (k91 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss5 (h : InAp s c) : Ap (1091070953658 / 2 ^ 80 : ℝ) (2617727374738877039630439766 / 2 ^ 80 : ℝ) (G.loss5 s) (R.loss5 c) :=
  ap_mono (ap_min (k87 h) (k92 h)) (by norm_num) (by norm_num)
theorem k93 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k93 s) (R.k93 c) :=
  ap_mono (ap_neg (abcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem t4 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.t4 s) (R.t4 c) :=
  ap_mono (ap_add (k93 h) (AB h) (by norm_num)) (by norm_num) (by norm_num)
theorem k94 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k94 s) (R.k94 c) :=
  ap_mono (ap_mul (AB h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k95 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k95 s) (R.k95 c) :=
  ap_mono (ap_sub (k94 h) (ab h) (by norm_num)) (by norm_num) (by norm_num)
theorem k96 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.k96 s) (R.k96 c) :=
  ap_mono (ap_mul (k95 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem xy4 (h : InAp s c) : Ap (94502191296 / 2 ^ 80 : ℝ) (80 : ℝ) (G.xy4 s) (R.xy4 c) :=
  ap_mono (ap_mul (k96 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k97 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k97 s) (R.k97 c) :=
  ap_mono (ap_mul (Ab h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k98 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k98 s) (R.k98 c) :=
  ap_mono (ap_mul (k97 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem xz4 (h : InAp s c) : Ap (257733493264 / 2 ^ 80 : ℝ) (192 : ℝ) (G.xz4 s) (R.xz4 c) :=
  ap_mono (ap_mul (k98 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k99 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k99 s) (R.k99 c) :=
  ap_mono (ap_mul (aB h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k100 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k100 s) (R.k100 c) :=
  ap_mono (ap_mul (k99 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem yz4 (h : InAp s c) : Ap (257733493264 / 2 ^ 80 : ℝ) (192 : ℝ) (G.yz4 s) (R.yz4 c) :=
  ap_mono (ap_mul (k100 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k101 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k101 s) (R.k101 c) :=
  ap_mono (ap_mul (Ab h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem g4_0 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.g4_0 s) (R.g4_0 c) :=
  ap_mono (ap_add (k101 h) (aB h) (by norm_num)) (by norm_num) (by norm_num)
theorem k102 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k102 s) (R.k102 c) :=
  ap_mono (ap_mul (aB h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem g4_1 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.g4_1 s) (R.g4_1 c) :=
  ap_mono (ap_add (k102 h) (bA h) (by norm_num)) (by norm_num) (by norm_num)
theorem k103 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k103 s) (R.k103 c) :=
  ap_mono (ap_neg (abcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k104 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k104 s) (R.k104 c) :=
  ap_mono (ap_add (rl h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k105 (h : InAp s c) : Ap 0 (20 : ℝ) (G.k105 s) (R.k105 c) :=
  ap_mono (ap_add (k104 h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k106 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k106 s) (R.k106 c) := ap_cst 0
theorem k107 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k107 s) (R.k107 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k108 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k108 s) (R.k108 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k109 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k109 s) (R.k109 c) :=
  ap_mono (ap_add (k107 h) (k108 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k110 (h : InAp s c) : Ap (5906366476 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k110 s) (R.k110 c) :=
  ap_mono (ap_max (k106) (t4 h)) (by norm_num) (by norm_num)
theorem k111 (h : InAp s c) : Ap (189004448129 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k111 s) (R.k111 c) :=
  ap_mono (ap_mul (k109 h) (k110 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k112 (h : InAp s c) : Ap (94502289601 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k112 s) (R.k112 c) :=
  ap_mono (ap_half (k111 h)) (by norm_num) (by norm_num)
theorem k113 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k113 s) (R.k113 c) :=
  ap_mono (ap_mul (rZ h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k114 (h : InAp s c) : Ap (5369430027 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k114 s) (R.k114 c) :=
  ap_mono (ap_max (k106) (k103 h)) (by norm_num) (by norm_num)
theorem k115 (h : InAp s c) : Ap (773198251569 / 2 ^ 80 : ℝ) (576 : ℝ) (G.k115 s) (R.k115 c) :=
  ap_mono (ap_mul (k113 h) (k114 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k116 (h : InAp s c) : Ap (386599191321 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k116 s) (R.k116 c) :=
  ap_mono (ap_half (k115 h)) (by norm_num) (by norm_num)
theorem k117 (h : InAp s c) : Ap (481101480922 / 2 ^ 80 : ℝ) (368 : ℝ) (G.k117 s) (R.k117 c) :=
  ap_mono (ap_add (k112 h) (k116 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k118 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k118 s) (R.k118 c) :=
  ap_mono (ap_add (xz4 h) (yz4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k119 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k119 s) (R.k119 c) :=
  ap_mono (ap_abs (k118 h)) (by norm_num) (by norm_num)
theorem k120 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k120 s) (R.k120 c) :=
  ap_mono (ap_add (xy4 h) (k119 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k121 (h : InAp s c) : Ap (94502191296 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k121 s) (R.k121 c) :=
  ap_mono (ap_neg (xy4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k122 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k122 s) (R.k122 c) :=
  ap_mono (ap_sub (xz4 h) (yz4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k123 (h : InAp s c) : Ap (515466986528 / 2 ^ 80 : ℝ) (384 : ℝ) (G.k123 s) (R.k123 c) :=
  ap_mono (ap_abs (k122 h)) (by norm_num) (by norm_num)
theorem k124 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k124 s) (R.k124 c) :=
  ap_mono (ap_add (k121 h) (k123 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k125 (h : InAp s c) : Ap (609969177824 / 2 ^ 80 : ℝ) (464 : ℝ) (G.k125 s) (R.k125 c) :=
  ap_mono (ap_max (k120 h) (k124 h)) (by norm_num) (by norm_num)
theorem k126 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (400 : ℝ) (G.k126 s) (R.k126 c) :=
  ap_mono (ap_mul (k105 h) (k105 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k127 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (200 : ℝ) (G.k127 s) (R.k127 c) :=
  ap_mono (ap_half (k126 h)) (by norm_num) (by norm_num)
theorem k128 (h : InAp s c) : Ap (1091070658746 / 2 ^ 80 : ℝ) (832 : ℝ) (G.k128 s) (R.k128 c) :=
  ap_mono (ap_add (k117 h) (k125 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k129 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (400 : ℝ) (G.k129 s) (R.k129 c) :=
  ap_mono (ap_mul (k105 h) (k105 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k130 (h : InAp s c) : Ap (1376256 / 2 ^ 80 : ℝ) (8000 : ℝ) (G.k130 s) (R.k130 c) :=
  ap_mono (ap_mul (k129 h) (k105 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k131 (h : InAp s c) : Ap (294912 / 2 ^ 80 : ℝ) (1611901092819505566274901334 / 2 ^ 80 : ℝ) (G.k131 s) (R.k131 c) :=
  ap_mono (ap_div 6 (by norm_num) (k130 h)) (by norm_num) (by norm_num)
theorem k132 (h : InAp s c) : Ap (1091070953658 / 2 ^ 80 : ℝ) (2617727374738877039630439766 / 2 ^ 80 : ℝ) (G.k132 s) (R.k132 c) :=
  ap_mono (ap_add (k128 h) (k131 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss4 (h : InAp s c) : Ap (1091070953658 / 2 ^ 80 : ℝ) (2617727374738877039630439766 / 2 ^ 80 : ℝ) (G.loss4 s) (R.loss4 c) :=
  ap_mono (ap_min (k127 h) (k132 h)) (by norm_num) (by norm_num)
theorem k133 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k133 s) (R.k133 c) :=
  ap_mono (ap_mul (cx h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k134 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k134 s) (R.k134 c) :=
  ap_mono (ap_mul (sx h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem cxmp (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cxmp s) (R.cxmp c) :=
  ap_mono (ap_add (k133 h) (k134 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k135 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k135 s) (R.k135 c) :=
  ap_mono (ap_mul (sx h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k136 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k136 s) (R.k136 c) :=
  ap_mono (ap_mul (cx h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem sxmp (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sxmp s) (R.sxmp c) :=
  ap_mono (ap_sub (k135 h) (k136 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k137 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k137 s) (R.k137 c) :=
  ap_mono (ap_mul (cf h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k138 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k138 s) (R.k138 c) :=
  ap_mono (ap_mul (sf h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cfmq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cfmq s) (R.cfmq c) :=
  ap_mono (ap_add (k137 h) (k138 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k139 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k139 s) (R.k139 c) :=
  ap_mono (ap_mul (sf h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k140 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k140 s) (R.k140 c) :=
  ap_mono (ap_mul (cf h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sfmq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sfmq s) (R.sfmq c) :=
  ap_mono (ap_sub (k139 h) (k140 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k141 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k141 s) (R.k141 c) :=
  ap_mono (ap_mul (cy h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k142 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k142 s) (R.k142 c) :=
  ap_mono (ap_mul (sy h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cymq (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.cymq s) (R.cymq c) :=
  ap_mono (ap_add (k141 h) (k142 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k143 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k143 s) (R.k143 c) :=
  ap_mono (ap_mul (sy h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k144 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k144 s) (R.k144 c) :=
  ap_mono (ap_mul (cy h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem symq (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.symq s) (R.symq c) :=
  ap_mono (ap_sub (k143 h) (k144 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k145 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k145 s) (R.k145 c) :=
  ap_mono (ap_mul (cd h) (cf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k146 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k146 s) (R.k146 c) :=
  ap_mono (ap_mul (sd h) (sf h) (by norm_num)) (by norm_num) (by norm_num)
theorem cdf (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cdf s) (R.cdf c) :=
  ap_mono (ap_sub (k145 h) (k146 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k147 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k147 s) (R.k147 c) :=
  ap_mono (ap_mul (sd h) (cf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k148 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k148 s) (R.k148 c) :=
  ap_mono (ap_mul (cd h) (sf h) (by norm_num)) (by norm_num) (by norm_num)
theorem sdf (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sdf s) (R.sdf c) :=
  ap_mono (ap_add (k147 h) (k148 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k149 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k149 s) (R.k149 c) :=
  ap_mono (ap_mul (cdf h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k150 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k150 s) (R.k150 c) :=
  ap_mono (ap_mul (sdf h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem cdfmp (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.cdfmp s) (R.cdfmp c) :=
  ap_mono (ap_add (k149 h) (k150 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k151 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k151 s) (R.k151 c) :=
  ap_mono (ap_mul (sdf h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k152 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k152 s) (R.k152 c) :=
  ap_mono (ap_mul (cdf h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem sdfmp (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sdfmp s) (R.sdfmp c) :=
  ap_mono (ap_sub (k151 h) (k152 h) (by norm_num)) (by norm_num) (by norm_num)
theorem h6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.h6 s) (R.h6 c) :=
  ap_mono (ap_mul (cl h) (cxmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem u6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.u6 s) (R.u6 c) :=
  ap_mono (ap_mul (cl h) (sxmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem v6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.v6 s) (R.v6 c) :=
  ap_mono (ap_mul (sl h) (cxmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem n6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.n6 s) (R.n6 c) :=
  ap_mono (ap_neg (u6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gk6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gk6 s) (R.gk6 c) :=
  ap_mono (ap_neg (v6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gt6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gt6 s) (R.gt6 c) :=
  ap_mono (ap_neg (n6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w6 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.w6 s) (R.w6 c) :=
  ap_mono (ap_mul (sl h) (sxmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k153 (h : InAp s c) : Ap 0 (12 : ℝ) (G.k153 s) (R.k153 c) :=
  ap_mono (ap_add (rl h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k154 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k154 s) (R.k154 c) :=
  ap_mono (ap_mul (k153 h) (k153 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k155 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k155 s) (R.k155 c) :=
  ap_mono (ap_half (k154 h)) (by norm_num) (by norm_num)
theorem k156 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k156 s) (R.k156 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k157 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k157 s) (R.k157 c) :=
  ap_mono (ap_mul (rXP h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k158 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k158 s) (R.k158 c) :=
  ap_mono (ap_add (k156 h) (k157 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k159 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k159 s) (R.k159 c) := ap_cst 0
theorem k160 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k160 s) (R.k160 c) :=
  ap_mono (ap_max (k159) (h6 h)) (by norm_num) (by norm_num)
theorem k161 (h : InAp s c) : Ap (128865075441 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k161 s) (R.k161 c) :=
  ap_mono (ap_mul (k158 h) (k160 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k162 (h : InAp s c) : Ap (64432603257 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k162 s) (R.k162 c) :=
  ap_mono (ap_half (k161 h)) (by norm_num) (by norm_num)
theorem k163 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k163 s) (R.k163 c) :=
  ap_mono (ap_mul (rl h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k164 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k164 s) (R.k164 c) :=
  ap_mono (ap_abs (w6 h)) (by norm_num) (by norm_num)
theorem k165 (h : InAp s c) : Ap (51546095713 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k165 s) (R.k165 c) :=
  ap_mono (ap_mul (k163 h) (k164 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k166 (h : InAp s c) : Ap (115978698970 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k166 s) (R.k166 c) :=
  ap_mono (ap_add (k162 h) (k165 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k167 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k167 s) (R.k167 c) :=
  ap_mono (ap_mul (k153 h) (k153 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k168 (h : InAp s c) : Ap (851968 / 2 ^ 80 : ℝ) (1728 : ℝ) (G.k168 s) (R.k168 c) :=
  ap_mono (ap_mul (k167 h) (k153 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k169 (h : InAp s c) : Ap (207531 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k169 s) (R.k169 c) :=
  ap_mono (ap_div 6 (by norm_num) (k168 h)) (by norm_num) (by norm_num)
theorem k170 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.k170 s) (R.k170 c) :=
  ap_mono (ap_add (k166 h) (k169 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss6 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.loss6 s) (R.loss6 c) :=
  ap_mono (ap_min (k155 h) (k170 h)) (by norm_num) (by norm_num)
theorem h8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.h8 s) (R.h8 c) :=
  ap_mono (ap_mul (cm h) (cfmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem u8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.u8 s) (R.u8 c) :=
  ap_mono (ap_mul (cm h) (sfmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem v8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.v8 s) (R.v8 c) :=
  ap_mono (ap_mul (sm h) (cfmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem n8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.n8 s) (R.n8 c) :=
  ap_mono (ap_neg (u8 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gk8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gk8 s) (R.gk8 c) :=
  ap_mono (ap_neg (v8 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gt8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gt8 s) (R.gt8 c) :=
  ap_mono (ap_neg (n8 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w8 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.w8 s) (R.w8 c) :=
  ap_mono (ap_mul (sm h) (sfmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k171 (h : InAp s c) : Ap 0 (12 : ℝ) (G.k171 s) (R.k171 c) :=
  ap_mono (ap_add (rm h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k172 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k172 s) (R.k172 c) :=
  ap_mono (ap_mul (k171 h) (k171 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k173 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k173 s) (R.k173 c) :=
  ap_mono (ap_half (k172 h)) (by norm_num) (by norm_num)
theorem k174 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k174 s) (R.k174 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k175 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k175 s) (R.k175 c) :=
  ap_mono (ap_mul (rFQ h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k176 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k176 s) (R.k176 c) :=
  ap_mono (ap_add (k174 h) (k175 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k177 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k177 s) (R.k177 c) := ap_cst 0
theorem k178 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k178 s) (R.k178 c) :=
  ap_mono (ap_max (k177) (h8 h)) (by norm_num) (by norm_num)
theorem k179 (h : InAp s c) : Ap (128865075441 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k179 s) (R.k179 c) :=
  ap_mono (ap_mul (k176 h) (k178 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k180 (h : InAp s c) : Ap (64432603257 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k180 s) (R.k180 c) :=
  ap_mono (ap_half (k179 h)) (by norm_num) (by norm_num)
theorem k181 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k181 s) (R.k181 c) :=
  ap_mono (ap_mul (rm h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k182 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k182 s) (R.k182 c) :=
  ap_mono (ap_abs (w8 h)) (by norm_num) (by norm_num)
theorem k183 (h : InAp s c) : Ap (51546095713 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k183 s) (R.k183 c) :=
  ap_mono (ap_mul (k181 h) (k182 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k184 (h : InAp s c) : Ap (115978698970 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k184 s) (R.k184 c) :=
  ap_mono (ap_add (k180 h) (k183 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k185 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k185 s) (R.k185 c) :=
  ap_mono (ap_mul (k171 h) (k171 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k186 (h : InAp s c) : Ap (851968 / 2 ^ 80 : ℝ) (1728 : ℝ) (G.k186 s) (R.k186 c) :=
  ap_mono (ap_mul (k185 h) (k171 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k187 (h : InAp s c) : Ap (207531 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k187 s) (R.k187 c) :=
  ap_mono (ap_div 6 (by norm_num) (k186 h)) (by norm_num) (by norm_num)
theorem k188 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.k188 s) (R.k188 c) :=
  ap_mono (ap_add (k184 h) (k187 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss8 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.loss8 s) (R.loss8 c) :=
  ap_mono (ap_min (k173 h) (k188 h)) (by norm_num) (by norm_num)
theorem h10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.h10 s) (R.h10 c) :=
  ap_mono (ap_mul (cl h) (cymq h) (by norm_num)) (by norm_num) (by norm_num)
theorem u10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.u10 s) (R.u10 c) :=
  ap_mono (ap_mul (cl h) (symq h) (by norm_num)) (by norm_num) (by norm_num)
theorem v10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.v10 s) (R.v10 c) :=
  ap_mono (ap_mul (sl h) (cymq h) (by norm_num)) (by norm_num) (by norm_num)
theorem t10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t10 s) (R.t10 c) :=
  ap_mono (ap_neg (h10 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gt10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.gt10 s) (R.gt10 c) :=
  ap_mono (ap_neg (u10 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w10 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.w10 s) (R.w10 c) :=
  ap_mono (ap_mul (sl h) (symq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k189 (h : InAp s c) : Ap 0 (16 : ℝ) (G.k189 s) (R.k189 c) :=
  ap_mono (ap_add (rl h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k190 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k190 s) (R.k190 c) :=
  ap_mono (ap_mul (k189 h) (k189 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k191 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (128 : ℝ) (G.k191 s) (R.k191 c) :=
  ap_mono (ap_half (k190 h)) (by norm_num) (by norm_num)
theorem k192 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k192 s) (R.k192 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k193 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k193 s) (R.k193 c) :=
  ap_mono (ap_mul (rXDQ h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k194 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k194 s) (R.k194 c) :=
  ap_mono (ap_add (k192 h) (k193 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k195 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k195 s) (R.k195 c) := ap_cst 0
theorem k196 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k196 s) (R.k196 c) :=
  ap_mono (ap_max (k195) (t10 h)) (by norm_num) (by norm_num)
theorem k197 (h : InAp s c) : Ap (687268758625 / 2 ^ 80 : ℝ) (640 : ℝ) (G.k197 s) (R.k197 c) :=
  ap_mono (ap_mul (k194 h) (k196 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k198 (h : InAp s c) : Ap (343634444849 / 2 ^ 80 : ℝ) (320 : ℝ) (G.k198 s) (R.k198 c) :=
  ap_mono (ap_half (k197 h)) (by norm_num) (by norm_num)
theorem k199 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k199 s) (R.k199 c) :=
  ap_mono (ap_mul (rl h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k200 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k200 s) (R.k200 c) :=
  ap_mono (ap_abs (w10 h)) (by norm_num) (by norm_num)
theorem k201 (h : InAp s c) : Ap (206180778321 / 2 ^ 80 : ℝ) (192 : ℝ) (G.k201 s) (R.k201 c) :=
  ap_mono (ap_mul (k199 h) (k200 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k202 (h : InAp s c) : Ap (549815223170 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k202 s) (R.k202 c) :=
  ap_mono (ap_add (k198 h) (k201 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k203 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k203 s) (R.k203 c) :=
  ap_mono (ap_mul (k189 h) (k189 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k204 (h : InAp s c) : Ap (1114112 / 2 ^ 80 : ℝ) (4096 : ℝ) (G.k204 s) (R.k204 c) :=
  ap_mono (ap_mul (k203 h) (k189 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k205 (h : InAp s c) : Ap (251222 / 2 ^ 80 : ℝ) (825293359523586849932749483 / 2 ^ 80 : ℝ) (G.k205 s) (R.k205 c) :=
  ap_mono (ap_div 6 (by norm_num) (k204 h)) (by norm_num) (by norm_num)
theorem k206 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.k206 s) (R.k206 c) :=
  ap_mono (ap_add (k202 h) (k205 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss10 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.loss10 s) (R.loss10 c) :=
  ap_mono (ap_min (k191 h) (k206 h)) (by norm_num) (by norm_num)
theorem h12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.h12 s) (R.h12 c) :=
  ap_mono (ap_mul (cm h) (cdfmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem u12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.u12 s) (R.u12 c) :=
  ap_mono (ap_mul (cm h) (sdfmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem v12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.v12 s) (R.v12 c) :=
  ap_mono (ap_mul (sm h) (cdfmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem t12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t12 s) (R.t12 c) :=
  ap_mono (ap_neg (h12 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gt12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.gt12 s) (R.gt12 c) :=
  ap_mono (ap_neg (u12 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w12 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.w12 s) (R.w12 c) :=
  ap_mono (ap_mul (sm h) (sdfmp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k207 (h : InAp s c) : Ap 0 (16 : ℝ) (G.k207 s) (R.k207 c) :=
  ap_mono (ap_add (rm h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k208 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k208 s) (R.k208 c) :=
  ap_mono (ap_mul (k207 h) (k207 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k209 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (128 : ℝ) (G.k209 s) (R.k209 c) :=
  ap_mono (ap_half (k208 h)) (by norm_num) (by norm_num)
theorem k210 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k210 s) (R.k210 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k211 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k211 s) (R.k211 c) :=
  ap_mono (ap_mul (rDFP h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k212 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k212 s) (R.k212 c) :=
  ap_mono (ap_add (k210 h) (k211 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k213 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k213 s) (R.k213 c) := ap_cst 0
theorem k214 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k214 s) (R.k214 c) :=
  ap_mono (ap_max (k213) (t12 h)) (by norm_num) (by norm_num)
theorem k215 (h : InAp s c) : Ap (687268758625 / 2 ^ 80 : ℝ) (640 : ℝ) (G.k215 s) (R.k215 c) :=
  ap_mono (ap_mul (k212 h) (k214 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k216 (h : InAp s c) : Ap (343634444849 / 2 ^ 80 : ℝ) (320 : ℝ) (G.k216 s) (R.k216 c) :=
  ap_mono (ap_half (k215 h)) (by norm_num) (by norm_num)
theorem k217 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k217 s) (R.k217 c) :=
  ap_mono (ap_mul (rm h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k218 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k218 s) (R.k218 c) :=
  ap_mono (ap_abs (w12 h)) (by norm_num) (by norm_num)
theorem k219 (h : InAp s c) : Ap (206180778321 / 2 ^ 80 : ℝ) (192 : ℝ) (G.k219 s) (R.k219 c) :=
  ap_mono (ap_mul (k217 h) (k218 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k220 (h : InAp s c) : Ap (549815223170 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k220 s) (R.k220 c) :=
  ap_mono (ap_add (k216 h) (k219 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k221 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k221 s) (R.k221 c) :=
  ap_mono (ap_mul (k207 h) (k207 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k222 (h : InAp s c) : Ap (1114112 / 2 ^ 80 : ℝ) (4096 : ℝ) (G.k222 s) (R.k222 c) :=
  ap_mono (ap_mul (k221 h) (k207 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k223 (h : InAp s c) : Ap (251222 / 2 ^ 80 : ℝ) (825293359523586849932749483 / 2 ^ 80 : ℝ) (G.k223 s) (R.k223 c) :=
  ap_mono (ap_div 6 (by norm_num) (k222 h)) (by norm_num) (by norm_num)
theorem k224 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.k224 s) (R.k224 c) :=
  ap_mono (ap_add (k220 h) (k223 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss12 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.loss12 s) (R.loss12 c) :=
  ap_mono (ap_min (k209 h) (k224 h)) (by norm_num) (by norm_num)
theorem k225 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k225 s) (R.k225 c) :=
  ap_mono (ap_mul (cx h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k226 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k226 s) (R.k226 c) :=
  ap_mono (ap_mul (sx h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem cxpp (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cxpp s) (R.cxpp c) :=
  ap_mono (ap_sub (k225 h) (k226 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k227 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k227 s) (R.k227 c) :=
  ap_mono (ap_mul (sx h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k228 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k228 s) (R.k228 c) :=
  ap_mono (ap_mul (cx h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem sxpp (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sxpp s) (R.sxpp c) :=
  ap_mono (ap_add (k227 h) (k228 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k229 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k229 s) (R.k229 c) :=
  ap_mono (ap_mul (cf h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k230 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k230 s) (R.k230 c) :=
  ap_mono (ap_mul (sf h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cfpq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cfpq s) (R.cfpq c) :=
  ap_mono (ap_sub (k229 h) (k230 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k231 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k231 s) (R.k231 c) :=
  ap_mono (ap_mul (sf h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k232 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k232 s) (R.k232 c) :=
  ap_mono (ap_mul (cf h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sfpq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sfpq s) (R.sfpq c) :=
  ap_mono (ap_add (k231 h) (k232 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k233 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k233 s) (R.k233 c) :=
  ap_mono (ap_mul (cy h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k234 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k234 s) (R.k234 c) :=
  ap_mono (ap_mul (sy h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cypq (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.cypq s) (R.cypq c) :=
  ap_mono (ap_sub (k233 h) (k234 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k235 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k235 s) (R.k235 c) :=
  ap_mono (ap_mul (sy h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k236 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k236 s) (R.k236 c) :=
  ap_mono (ap_mul (cy h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sypq (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sypq s) (R.sypq c) :=
  ap_mono (ap_add (k235 h) (k236 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k237 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k237 s) (R.k237 c) :=
  ap_mono (ap_mul (cdf h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k238 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k238 s) (R.k238 c) :=
  ap_mono (ap_mul (sdf h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem cdfpp (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.cdfpp s) (R.cdfpp c) :=
  ap_mono (ap_sub (k237 h) (k238 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k239 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k239 s) (R.k239 c) :=
  ap_mono (ap_mul (sdf h) (cp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k240 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k240 s) (R.k240 c) :=
  ap_mono (ap_mul (cdf h) (sp h) (by norm_num)) (by norm_num) (by norm_num)
theorem sdfpp (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sdfpp s) (R.sdfpp c) :=
  ap_mono (ap_add (k239 h) (k240 h) (by norm_num)) (by norm_num) (by norm_num)
theorem h7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.h7 s) (R.h7 c) :=
  ap_mono (ap_mul (cl h) (cxpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem u7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.u7 s) (R.u7 c) :=
  ap_mono (ap_mul (cl h) (sxpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem v7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.v7 s) (R.v7 c) :=
  ap_mono (ap_mul (sl h) (cxpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem n7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.n7 s) (R.n7 c) :=
  ap_mono (ap_neg (u7 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gk7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gk7 s) (R.gk7 c) :=
  ap_mono (ap_neg (v7 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w7 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.w7 s) (R.w7 c) :=
  ap_mono (ap_mul (sl h) (sxpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k241 (h : InAp s c) : Ap 0 (12 : ℝ) (G.k241 s) (R.k241 c) :=
  ap_mono (ap_add (rl h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k242 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k242 s) (R.k242 c) :=
  ap_mono (ap_mul (k241 h) (k241 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k243 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k243 s) (R.k243 c) :=
  ap_mono (ap_half (k242 h)) (by norm_num) (by norm_num)
theorem k244 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k244 s) (R.k244 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k245 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k245 s) (R.k245 c) :=
  ap_mono (ap_mul (rXP h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k246 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k246 s) (R.k246 c) :=
  ap_mono (ap_add (k244 h) (k245 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k247 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k247 s) (R.k247 c) := ap_cst 0
theorem k248 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k248 s) (R.k248 c) :=
  ap_mono (ap_max (k247) (h7 h)) (by norm_num) (by norm_num)
theorem k249 (h : InAp s c) : Ap (128865075441 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k249 s) (R.k249 c) :=
  ap_mono (ap_mul (k246 h) (k248 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k250 (h : InAp s c) : Ap (64432603257 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k250 s) (R.k250 c) :=
  ap_mono (ap_half (k249 h)) (by norm_num) (by norm_num)
theorem k251 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k251 s) (R.k251 c) :=
  ap_mono (ap_mul (rl h) (rXP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k252 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k252 s) (R.k252 c) :=
  ap_mono (ap_abs (w7 h)) (by norm_num) (by norm_num)
theorem k253 (h : InAp s c) : Ap (51546095713 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k253 s) (R.k253 c) :=
  ap_mono (ap_mul (k251 h) (k252 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k254 (h : InAp s c) : Ap (115978698970 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k254 s) (R.k254 c) :=
  ap_mono (ap_add (k250 h) (k253 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k255 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k255 s) (R.k255 c) :=
  ap_mono (ap_mul (k241 h) (k241 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k256 (h : InAp s c) : Ap (851968 / 2 ^ 80 : ℝ) (1728 : ℝ) (G.k256 s) (R.k256 c) :=
  ap_mono (ap_mul (k255 h) (k241 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k257 (h : InAp s c) : Ap (207531 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k257 s) (R.k257 c) :=
  ap_mono (ap_div 6 (by norm_num) (k256 h)) (by norm_num) (by norm_num)
theorem k258 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.k258 s) (R.k258 c) :=
  ap_mono (ap_add (k254 h) (k257 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss7 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.loss7 s) (R.loss7 c) :=
  ap_mono (ap_min (k243 h) (k258 h)) (by norm_num) (by norm_num)
theorem h9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.h9 s) (R.h9 c) :=
  ap_mono (ap_mul (cm h) (cfpq h) (by norm_num)) (by norm_num) (by norm_num)
theorem u9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.u9 s) (R.u9 c) :=
  ap_mono (ap_mul (cm h) (sfpq h) (by norm_num)) (by norm_num) (by norm_num)
theorem v9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.v9 s) (R.v9 c) :=
  ap_mono (ap_mul (sm h) (cfpq h) (by norm_num)) (by norm_num) (by norm_num)
theorem n9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.n9 s) (R.n9 c) :=
  ap_mono (ap_neg (u9 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gk9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.gk9 s) (R.gk9 c) :=
  ap_mono (ap_neg (v9 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w9 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.w9 s) (R.w9 c) :=
  ap_mono (ap_mul (sm h) (sfpq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k259 (h : InAp s c) : Ap 0 (12 : ℝ) (G.k259 s) (R.k259 c) :=
  ap_mono (ap_add (rm h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k260 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k260 s) (R.k260 c) :=
  ap_mono (ap_mul (k259 h) (k259 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k261 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k261 s) (R.k261 c) :=
  ap_mono (ap_half (k260 h)) (by norm_num) (by norm_num)
theorem k262 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k262 s) (R.k262 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k263 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k263 s) (R.k263 c) :=
  ap_mono (ap_mul (rFQ h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k264 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k264 s) (R.k264 c) :=
  ap_mono (ap_add (k262 h) (k263 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k265 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k265 s) (R.k265 c) := ap_cst 0
theorem k266 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k266 s) (R.k266 c) :=
  ap_mono (ap_max (k265) (h9 h)) (by norm_num) (by norm_num)
theorem k267 (h : InAp s c) : Ap (128865075441 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k267 s) (R.k267 c) :=
  ap_mono (ap_mul (k264 h) (k266 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k268 (h : InAp s c) : Ap (64432603257 / 2 ^ 80 : ℝ) (80 : ℝ) (G.k268 s) (R.k268 c) :=
  ap_mono (ap_half (k267 h)) (by norm_num) (by norm_num)
theorem k269 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k269 s) (R.k269 c) :=
  ap_mono (ap_mul (rm h) (rFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k270 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k270 s) (R.k270 c) :=
  ap_mono (ap_abs (w9 h)) (by norm_num) (by norm_num)
theorem k271 (h : InAp s c) : Ap (51546095713 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k271 s) (R.k271 c) :=
  ap_mono (ap_mul (k269 h) (k270 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k272 (h : InAp s c) : Ap (115978698970 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k272 s) (R.k272 c) :=
  ap_mono (ap_add (k268 h) (k271 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k273 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k273 s) (R.k273 c) :=
  ap_mono (ap_mul (k259 h) (k259 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k274 (h : InAp s c) : Ap (851968 / 2 ^ 80 : ℝ) (1728 : ℝ) (G.k274 s) (R.k274 c) :=
  ap_mono (ap_mul (k273 h) (k259 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k275 (h : InAp s c) : Ap (207531 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k275 s) (R.k275 c) :=
  ap_mono (ap_div 6 (by norm_num) (k274 h)) (by norm_num) (by norm_num)
theorem k276 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.k276 s) (R.k276 c) :=
  ap_mono (ap_add (k272 h) (k275 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss9 (h : InAp s c) : Ap (115978906501 / 2 ^ 80 : ℝ) (432 : ℝ) (G.loss9 s) (R.loss9 c) :=
  ap_mono (ap_min (k261 h) (k276 h)) (by norm_num) (by norm_num)
theorem h11 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.h11 s) (R.h11 c) :=
  ap_mono (ap_mul (cl h) (cypq h) (by norm_num)) (by norm_num) (by norm_num)
theorem u11 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.u11 s) (R.u11 c) :=
  ap_mono (ap_mul (cl h) (sypq h) (by norm_num)) (by norm_num) (by norm_num)
theorem v11 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.v11 s) (R.v11 c) :=
  ap_mono (ap_mul (sl h) (cypq h) (by norm_num)) (by norm_num) (by norm_num)
theorem t11 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t11 s) (R.t11 c) :=
  ap_mono (ap_neg (h11 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w11 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.w11 s) (R.w11 c) :=
  ap_mono (ap_mul (sl h) (sypq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k277 (h : InAp s c) : Ap 0 (16 : ℝ) (G.k277 s) (R.k277 c) :=
  ap_mono (ap_add (rl h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k278 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k278 s) (R.k278 c) :=
  ap_mono (ap_mul (k277 h) (k277 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k279 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (128 : ℝ) (G.k279 s) (R.k279 c) :=
  ap_mono (ap_half (k278 h)) (by norm_num) (by norm_num)
theorem k280 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k280 s) (R.k280 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k281 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k281 s) (R.k281 c) :=
  ap_mono (ap_mul (rXDQ h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k282 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k282 s) (R.k282 c) :=
  ap_mono (ap_add (k280 h) (k281 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k283 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k283 s) (R.k283 c) := ap_cst 0
theorem k284 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k284 s) (R.k284 c) :=
  ap_mono (ap_max (k283) (t11 h)) (by norm_num) (by norm_num)
theorem k285 (h : InAp s c) : Ap (687268758625 / 2 ^ 80 : ℝ) (640 : ℝ) (G.k285 s) (R.k285 c) :=
  ap_mono (ap_mul (k282 h) (k284 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k286 (h : InAp s c) : Ap (343634444849 / 2 ^ 80 : ℝ) (320 : ℝ) (G.k286 s) (R.k286 c) :=
  ap_mono (ap_half (k285 h)) (by norm_num) (by norm_num)
theorem k287 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k287 s) (R.k287 c) :=
  ap_mono (ap_mul (rl h) (rXDQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k288 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k288 s) (R.k288 c) :=
  ap_mono (ap_abs (w11 h)) (by norm_num) (by norm_num)
theorem k289 (h : InAp s c) : Ap (206180778321 / 2 ^ 80 : ℝ) (192 : ℝ) (G.k289 s) (R.k289 c) :=
  ap_mono (ap_mul (k287 h) (k288 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k290 (h : InAp s c) : Ap (549815223170 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k290 s) (R.k290 c) :=
  ap_mono (ap_add (k286 h) (k289 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k291 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k291 s) (R.k291 c) :=
  ap_mono (ap_mul (k277 h) (k277 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k292 (h : InAp s c) : Ap (1114112 / 2 ^ 80 : ℝ) (4096 : ℝ) (G.k292 s) (R.k292 c) :=
  ap_mono (ap_mul (k291 h) (k277 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k293 (h : InAp s c) : Ap (251222 / 2 ^ 80 : ℝ) (825293359523586849932749483 / 2 ^ 80 : ℝ) (G.k293 s) (R.k293 c) :=
  ap_mono (ap_div 6 (by norm_num) (k292 h)) (by norm_num) (by norm_num)
theorem k294 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.k294 s) (R.k294 c) :=
  ap_mono (ap_add (k290 h) (k293 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss11 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.loss11 s) (R.loss11 c) :=
  ap_mono (ap_min (k279 h) (k294 h)) (by norm_num) (by norm_num)
theorem h13 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.h13 s) (R.h13 c) :=
  ap_mono (ap_mul (cm h) (cdfpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem u13 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.u13 s) (R.u13 c) :=
  ap_mono (ap_mul (cm h) (sdfpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem v13 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.v13 s) (R.v13 c) :=
  ap_mono (ap_mul (sm h) (cdfpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem t13 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t13 s) (R.t13 c) :=
  ap_mono (ap_neg (h13 h) (by norm_num)) (by norm_num) (by norm_num)
theorem w13 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.w13 s) (R.w13 c) :=
  ap_mono (ap_mul (sm h) (sdfpp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k295 (h : InAp s c) : Ap 0 (16 : ℝ) (G.k295 s) (R.k295 c) :=
  ap_mono (ap_add (rm h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k296 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k296 s) (R.k296 c) :=
  ap_mono (ap_mul (k295 h) (k295 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k297 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (128 : ℝ) (G.k297 s) (R.k297 c) :=
  ap_mono (ap_half (k296 h)) (by norm_num) (by norm_num)
theorem k298 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k298 s) (R.k298 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k299 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k299 s) (R.k299 c) :=
  ap_mono (ap_mul (rDFP h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k300 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (160 : ℝ) (G.k300 s) (R.k300 c) :=
  ap_mono (ap_add (k298 h) (k299 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k301 : Ap 0 (((0 : ℕ) : ℝ) / 2 ^ 64) (G.k301 s) (R.k301 c) := ap_cst 0
theorem k302 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k302 s) (R.k302 c) :=
  ap_mono (ap_max (k301) (t13 h)) (by norm_num) (by norm_num)
theorem k303 (h : InAp s c) : Ap (687268758625 / 2 ^ 80 : ℝ) (640 : ℝ) (G.k303 s) (R.k303 c) :=
  ap_mono (ap_mul (k300 h) (k302 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k304 (h : InAp s c) : Ap (343634444849 / 2 ^ 80 : ℝ) (320 : ℝ) (G.k304 s) (R.k304 c) :=
  ap_mono (ap_half (k303 h)) (by norm_num) (by norm_num)
theorem k305 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k305 s) (R.k305 c) :=
  ap_mono (ap_mul (rm h) (rDFP h) (by norm_num)) (by norm_num) (by norm_num)
theorem k306 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k306 s) (R.k306 c) :=
  ap_mono (ap_abs (w13 h)) (by norm_num) (by norm_num)
theorem k307 (h : InAp s c) : Ap (206180778321 / 2 ^ 80 : ℝ) (192 : ℝ) (G.k307 s) (R.k307 c) :=
  ap_mono (ap_mul (k305 h) (k306 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k308 (h : InAp s c) : Ap (549815223170 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k308 s) (R.k308 c) :=
  ap_mono (ap_add (k304 h) (k307 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k309 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k309 s) (R.k309 c) :=
  ap_mono (ap_mul (k295 h) (k295 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k310 (h : InAp s c) : Ap (1114112 / 2 ^ 80 : ℝ) (4096 : ℝ) (G.k310 s) (R.k310 c) :=
  ap_mono (ap_mul (k309 h) (k295 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k311 (h : InAp s c) : Ap (251222 / 2 ^ 80 : ℝ) (825293359523586849932749483 / 2 ^ 80 : ℝ) (G.k311 s) (R.k311 c) :=
  ap_mono (ap_div 6 (by norm_num) (k310 h)) (by norm_num) (by norm_num)
theorem k312 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.k312 s) (R.k312 c) :=
  ap_mono (ap_add (k308 h) (k311 h) (by norm_num)) (by norm_num) (by norm_num)
theorem loss13 (h : InAp s c) : Ap (549815474392 / 2 ^ 80 : ℝ) (1444263379166276987382311595 / 2 ^ 80 : ℝ) (G.loss13 s) (R.loss13 c) :=
  ap_mono (ap_min (k297 h) (k312 h)) (by norm_num) (by norm_num)
theorem k313 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k313 s) (R.k313 c) :=
  ap_mono (ap_mul (cp h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k314 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k314 s) (R.k314 c) :=
  ap_mono (ap_mul (sp h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cppq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cppq s) (R.cppq c) :=
  ap_mono (ap_sub (k313 h) (k314 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k315 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k315 s) (R.k315 c) :=
  ap_mono (ap_mul (sp h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k316 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k316 s) (R.k316 c) :=
  ap_mono (ap_mul (cp h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sppq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sppq s) (R.sppq c) :=
  ap_mono (ap_add (k315 h) (k316 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k317 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k317 s) (R.k317 c) :=
  ap_mono (ap_mul (cp h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k318 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k318 s) (R.k318 c) :=
  ap_mono (ap_mul (sp h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cpmq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cpmq s) (R.cpmq c) :=
  ap_mono (ap_add (k317 h) (k318 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k319 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k319 s) (R.k319 c) :=
  ap_mono (ap_mul (sp h) (cq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k320 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k320 s) (R.k320 c) :=
  ap_mono (ap_mul (cp h) (sq h) (by norm_num)) (by norm_num) (by norm_num)
theorem spmq (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.spmq s) (R.spmq c) :=
  ap_mono (ap_sub (k319 h) (k320 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k321 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k321 s) (R.k321 c) :=
  ap_mono (ap_mul (cd h) (cpmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k322 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k322 s) (R.k322 c) :=
  ap_mono (ap_mul (sd h) (spmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem ca16 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ca16 s) (R.ca16 c) :=
  ap_mono (ap_add (k321 h) (k322 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k323 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k323 s) (R.k323 c) :=
  ap_mono (ap_mul (sd h) (cpmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k324 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k324 s) (R.k324 c) :=
  ap_mono (ap_mul (cd h) (spmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sa16 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sa16 s) (R.sa16 c) :=
  ap_mono (ap_sub (k323 h) (k324 h) (by norm_num)) (by norm_num) (by norm_num)
theorem t16 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t16 s) (R.t16 c) :=
  ap_mono (ap_neg (ca16 h) (by norm_num)) (by norm_num) (by norm_num)
theorem ns16 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ns16 s) (R.ns16 c) :=
  ap_mono (ap_neg (sa16 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k325 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k325 s) (R.k325 c) :=
  ap_mono (ap_mul (rDPQ h) (rDPQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k326 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k326 s) (R.k326 c) :=
  ap_mono (ap_half (k325 h)) (by norm_num) (by norm_num)
theorem k327 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k327 s) (R.k327 c) :=
  ap_mono (ap_div 3 (by norm_num) (rDPQ h)) (by norm_num) (by norm_num)
theorem k328 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k328 s) (R.k328 c) :=
  ap_mono (ap_add (t16 h) (k327 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k329 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k329 s) (R.k329 c) :=
  ap_mono (ap_clamp (k328 h)) (by norm_num) (by norm_num)
theorem loss16 (h : InAp s c) : Ap (231961428401 / 2 ^ 80 : ℝ) (72 : ℝ) (G.loss16 s) (R.loss16 c) :=
  ap_mono (ap_mul (k326 h) (k329 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k330 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k330 s) (R.k330 c) :=
  ap_mono (ap_mul (cd h) (cppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k331 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k331 s) (R.k331 c) :=
  ap_mono (ap_mul (sd h) (sppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem ca14 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ca14 s) (R.ca14 c) :=
  ap_mono (ap_add (k330 h) (k331 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k332 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k332 s) (R.k332 c) :=
  ap_mono (ap_mul (sd h) (cppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k333 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k333 s) (R.k333 c) :=
  ap_mono (ap_mul (cd h) (sppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sa14 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sa14 s) (R.sa14 c) :=
  ap_mono (ap_sub (k332 h) (k333 h) (by norm_num)) (by norm_num) (by norm_num)
theorem t14 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t14 s) (R.t14 c) :=
  ap_mono (ap_neg (ca14 h) (by norm_num)) (by norm_num) (by norm_num)
theorem ns14 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ns14 s) (R.ns14 c) :=
  ap_mono (ap_neg (sa14 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k334 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k334 s) (R.k334 c) :=
  ap_mono (ap_mul (rDPQ h) (rDPQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k335 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k335 s) (R.k335 c) :=
  ap_mono (ap_half (k334 h)) (by norm_num) (by norm_num)
theorem k336 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k336 s) (R.k336 c) :=
  ap_mono (ap_div 3 (by norm_num) (rDPQ h)) (by norm_num) (by norm_num)
theorem k337 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k337 s) (R.k337 c) :=
  ap_mono (ap_add (t14 h) (k336 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k338 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k338 s) (R.k338 c) :=
  ap_mono (ap_clamp (k337 h)) (by norm_num) (by norm_num)
theorem loss14 (h : InAp s c) : Ap (231961428401 / 2 ^ 80 : ℝ) (72 : ℝ) (G.loss14 s) (R.loss14 c) :=
  ap_mono (ap_mul (k335 h) (k338 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k339 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k339 s) (R.k339 c) :=
  ap_mono (ap_mul (cd h) (cpmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k340 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k340 s) (R.k340 c) :=
  ap_mono (ap_mul (sd h) (spmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem ca17 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ca17 s) (R.ca17 c) :=
  ap_mono (ap_sub (k339 h) (k340 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k341 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k341 s) (R.k341 c) :=
  ap_mono (ap_mul (sd h) (cpmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k342 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k342 s) (R.k342 c) :=
  ap_mono (ap_mul (cd h) (spmq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sa17 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sa17 s) (R.sa17 c) :=
  ap_mono (ap_add (k341 h) (k342 h) (by norm_num)) (by norm_num) (by norm_num)
theorem t17 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t17 s) (R.t17 c) :=
  ap_mono (ap_neg (ca17 h) (by norm_num)) (by norm_num) (by norm_num)
theorem ns17 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ns17 s) (R.ns17 c) :=
  ap_mono (ap_neg (sa17 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k343 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k343 s) (R.k343 c) :=
  ap_mono (ap_mul (rDPQ h) (rDPQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k344 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k344 s) (R.k344 c) :=
  ap_mono (ap_half (k343 h)) (by norm_num) (by norm_num)
theorem k345 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k345 s) (R.k345 c) :=
  ap_mono (ap_div 3 (by norm_num) (rDPQ h)) (by norm_num) (by norm_num)
theorem k346 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k346 s) (R.k346 c) :=
  ap_mono (ap_add (t17 h) (k345 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k347 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k347 s) (R.k347 c) :=
  ap_mono (ap_clamp (k346 h)) (by norm_num) (by norm_num)
theorem loss17 (h : InAp s c) : Ap (231961428401 / 2 ^ 80 : ℝ) (72 : ℝ) (G.loss17 s) (R.loss17 c) :=
  ap_mono (ap_mul (k344 h) (k347 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k348 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k348 s) (R.k348 c) :=
  ap_mono (ap_mul (cd h) (cppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k349 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k349 s) (R.k349 c) :=
  ap_mono (ap_mul (sd h) (sppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem ca15 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.ca15 s) (R.ca15 c) :=
  ap_mono (ap_sub (k348 h) (k349 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k350 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k350 s) (R.k350 c) :=
  ap_mono (ap_mul (sd h) (cppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k351 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k351 s) (R.k351 c) :=
  ap_mono (ap_mul (cd h) (sppq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sa15 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.sa15 s) (R.sa15 c) :=
  ap_mono (ap_add (k350 h) (k351 h) (by norm_num)) (by norm_num) (by norm_num)
theorem t15 (h : InAp s c) : Ap (3221618694 / 2 ^ 80 : ℝ) (4 : ℝ) (G.t15 s) (R.t15 c) :=
  ap_mono (ap_neg (ca15 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k352 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k352 s) (R.k352 c) :=
  ap_mono (ap_mul (rDPQ h) (rDPQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k353 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k353 s) (R.k353 c) :=
  ap_mono (ap_half (k352 h)) (by norm_num) (by norm_num)
theorem k354 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k354 s) (R.k354 c) :=
  ap_mono (ap_div 3 (by norm_num) (rDPQ h)) (by norm_num) (by norm_num)
theorem k355 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k355 s) (R.k355 c) :=
  ap_mono (ap_add (t15 h) (k354 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k356 (h : InAp s c) : Ap (3221684230 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k356 s) (R.k356 c) :=
  ap_mono (ap_clamp (k355 h)) (by norm_num) (by norm_num)
theorem loss15 (h : InAp s c) : Ap (231961428401 / 2 ^ 80 : ℝ) (72 : ℝ) (G.loss15 s) (R.loss15 c) :=
  ap_mono (ap_mul (k353 h) (k356 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr0_0 (h : InAp s c) : Ap (8591048720 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr0_0 s) (R.gr0_0 c) :=
  ap_mono (ap_mul (g0_0 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k357 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (34 : ℝ) (G.k357 s) (R.k357 c) :=
  ap_mono (ap_sub (c2l h) (loss0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k358 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869315243579211776 / 2 ^ 80 : ℝ) (G.k358 s) (R.k358 c) :=
  ap_mono (ap_sub (k357 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k359 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869319641625722880 / 2 ^ 80 : ℝ) (G.k359 s) (R.k359 c) :=
  ap_mono (ap_sub (k358 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem E0_c (h : InAp s c) : Ap (44031115347 / 2 ^ 80 : ℝ) (60446290983153708421021696 / 2 ^ 80 : ℝ) (G.E0_c s) (R.E0_c c) :=
  ap_mono (ap_sub (k359 h) (gr0_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E0_0 (h : InAp s c) : Ap (17182097440 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E0_0 s) (R.E0_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr0_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr1_1 (h : InAp s c) : Ap (8591048720 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr1_1 s) (R.gr1_1 c) :=
  ap_mono (ap_mul (g1_1 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k360 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (34 : ℝ) (G.k360 s) (R.k360 c) :=
  ap_mono (ap_sub (c2m h) (loss1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k361 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869315243579211776 / 2 ^ 80 : ℝ) (G.k361 s) (R.k361 c) :=
  ap_mono (ap_sub (k360 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k362 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869319641625722880 / 2 ^ 80 : ℝ) (G.k362 s) (R.k362 c) :=
  ap_mono (ap_sub (k361 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem E1_c (h : InAp s c) : Ap (44031115347 / 2 ^ 80 : ℝ) (60446290983153708421021696 / 2 ^ 80 : ℝ) (G.E1_c s) (R.E1_c c) :=
  ap_mono (ap_sub (k362 h) (gr1_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E1_1 (h : InAp s c) : Ap (17182097440 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E1_1 s) (R.E1_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr1_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr2_2 (h : InAp s c) : Ap (8591048720 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr2_2 s) (R.gr2_2 c) :=
  ap_mono (ap_mul (g2_2 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k363 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (34 : ℝ) (G.k363 s) (R.k363 c) :=
  ap_mono (ap_sub (c2p h) (loss2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k364 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869315243579211776 / 2 ^ 80 : ℝ) (G.k364 s) (R.k364 c) :=
  ap_mono (ap_sub (k363 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k365 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869319641625722880 / 2 ^ 80 : ℝ) (G.k365 s) (R.k365 c) :=
  ap_mono (ap_sub (k364 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem E2_c (h : InAp s c) : Ap (44031115347 / 2 ^ 80 : ℝ) (60446290983153708421021696 / 2 ^ 80 : ℝ) (G.E2_c s) (R.E2_c c) :=
  ap_mono (ap_sub (k365 h) (gr2_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E2_2 (h : InAp s c) : Ap (17182097440 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E2_2 s) (R.E2_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr2_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr3_3 (h : InAp s c) : Ap (8591048720 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr3_3 s) (R.gr3_3 c) :=
  ap_mono (ap_mul (g3_3 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k366 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (34 : ℝ) (G.k366 s) (R.k366 c) :=
  ap_mono (ap_sub (c2q h) (loss3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k367 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869315243579211776 / 2 ^ 80 : ℝ) (G.k367 s) (R.k367 c) :=
  ap_mono (ap_sub (k366 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k368 (h : InAp s c) : Ap (35440066627 / 2 ^ 80 : ℝ) (41103477869319641625722880 / 2 ^ 80 : ℝ) (G.k368 s) (R.k368 c) :=
  ap_mono (ap_sub (k367 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem E3_c (h : InAp s c) : Ap (44031115347 / 2 ^ 80 : ℝ) (60446290983153708421021696 / 2 ^ 80 : ℝ) (G.E3_c s) (R.E3_c c) :=
  ap_mono (ap_sub (k368 h) (gr3_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E3_3 (h : InAp s c) : Ap (17182097440 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E3_3 s) (R.E3_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr3_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr4_0 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.gr4_0 s) (R.gr4_0 c) :=
  ap_mono (ap_mul (g4_0 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr4_1 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.gr4_1 s) (R.gr4_1 c) :=
  ap_mono (ap_mul (g4_1 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr4_4 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr4_4 s) (R.gr4_4 c) :=
  ap_mono (ap_mul (Gz h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr4_5 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr4_5 s) (R.gr4_5 c) :=
  ap_mono (ap_mul (Gz h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr4_6 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr4_6 s) (R.gr4_6 c) :=
  ap_mono (ap_mul (Gz h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k369 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003836950185503970646 / 2 ^ 80 : ℝ) (G.k369 s) (R.k369 c) :=
  ap_mono (ap_sub (t4 h) (loss4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k370 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003839368037143172438 / 2 ^ 80 : ℝ) (G.k370 s) (R.k370 c) :=
  ap_mono (ap_sub (k369 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k371 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003839372435189683542 / 2 ^ 80 : ℝ) (G.k371 s) (R.k371 c) :=
  ap_mono (ap_sub (k370 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k372 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.k372 s) (R.k372 c) :=
  ap_mono (ap_add (gr4_0 h) (gr4_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k373 (h : InAp s c) : Ap (68728848524 / 2 ^ 80 : ℝ) (56 : ℝ) (G.k373 s) (R.k373 c) :=
  ap_mono (ap_add (k372 h) (gr4_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k374 (h : InAp s c) : Ap (90206634168 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k374 s) (R.k374 c) :=
  ap_mono (ap_add (k373 h) (gr4_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k375 (h : InAp s c) : Ap (111684419812 / 2 ^ 80 : ℝ) (88 : ℝ) (G.k375 s) (R.k375 c) :=
  ap_mono (ap_add (k374 h) (gr4_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_c (h : InAp s c) : Ap (1208661739946 / 2 ^ 80 : ℝ) (2730157475965459802563827030 / 2 ^ 80 : ℝ) (G.E4_c s) (R.E4_c c) :=
  ap_mono (ap_sub (k371 h) (k375 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_0 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.E4_0 s) (R.E4_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr4_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_1 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.E4_1 s) (R.E4_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr4_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_4 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E4_4 s) (R.E4_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr4_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_5 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E4_5 s) (R.E4_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr4_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E4_6 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E4_6 s) (R.E4_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr4_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr5_0 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.gr5_0 s) (R.gr5_0 c) :=
  ap_mono (ap_mul (g5_0 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr5_1 (h : InAp s c) : Ap (23625531440 / 2 ^ 80 : ℝ) (20 : ℝ) (G.gr5_1 s) (R.gr5_1 c) :=
  ap_mono (ap_mul (g5_1 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr5_4 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr5_4 s) (R.gr5_4 c) :=
  ap_mono (ap_mul (Gz h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr5_5 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr5_5 s) (R.gr5_5 c) :=
  ap_mono (ap_mul (Gz h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr5_6 (h : InAp s c) : Ap (21477785644 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr5_6 s) (R.gr5_6 c) :=
  ap_mono (ap_mul (Gz h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k376 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003836950185503970646 / 2 ^ 80 : ℝ) (G.k376 s) (R.k376 c) :=
  ap_mono (ap_sub (t5 h) (loss5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k377 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003839368037143172438 / 2 ^ 80 : ℝ) (G.k377 s) (R.k377 c) :=
  ap_mono (ap_sub (k376 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k378 (h : InAp s c) : Ap (1096977320134 / 2 ^ 80 : ℝ) (2623772003839372435189683542 / 2 ^ 80 : ℝ) (G.k378 s) (R.k378 c) :=
  ap_mono (ap_sub (k377 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k379 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.k379 s) (R.k379 c) :=
  ap_mono (ap_add (gr5_0 h) (gr5_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k380 (h : InAp s c) : Ap (68728848524 / 2 ^ 80 : ℝ) (56 : ℝ) (G.k380 s) (R.k380 c) :=
  ap_mono (ap_add (k379 h) (gr5_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k381 (h : InAp s c) : Ap (90206634168 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k381 s) (R.k381 c) :=
  ap_mono (ap_add (k380 h) (gr5_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k382 (h : InAp s c) : Ap (111684419812 / 2 ^ 80 : ℝ) (88 : ℝ) (G.k382 s) (R.k382 c) :=
  ap_mono (ap_add (k381 h) (gr5_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_c (h : InAp s c) : Ap (1208661739946 / 2 ^ 80 : ℝ) (2730157475965459802563827030 / 2 ^ 80 : ℝ) (G.E5_c s) (R.E5_c c) :=
  ap_mono (ap_sub (k378 h) (k382 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_0 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.E5_0 s) (R.E5_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr5_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_1 (h : InAp s c) : Ap (47251062880 / 2 ^ 80 : ℝ) (40 : ℝ) (G.E5_1 s) (R.E5_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr5_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_4 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E5_4 s) (R.E5_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr5_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_5 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E5_5 s) (R.E5_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr5_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E5_6 (h : InAp s c) : Ap (42955571288 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E5_6 s) (R.E5_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr5_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr6_0 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr6_0 s) (R.gr6_0 c) :=
  ap_mono (ap_mul (gk6 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr6_2 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr6_2 s) (R.gr6_2 c) :=
  ap_mono (ap_mul (gt6 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr6_4 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr6_4 s) (R.gr6_4 c) :=
  ap_mono (ap_mul (n6 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k383 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (434 : ℝ) (G.k383 s) (R.k383 c) :=
  ap_mono (ap_sub (h6 h) (loss6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k384 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715166913461682176 / 2 ^ 80 : ℝ) (G.k384 s) (R.k384 c) :=
  ap_mono (ap_sub (k383 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k385 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715171311508193280 / 2 ^ 80 : ℝ) (G.k385 s) (R.k385 c) :=
  ap_mono (ap_sub (k384 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k386 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k386 s) (R.k386 c) :=
  ap_mono (ap_add (gr6_0 h) (gr6_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k387 (h : InAp s c) : Ap (19329908772 / 2 ^ 80 : ℝ) (24 : ℝ) (G.k387 s) (R.k387 c) :=
  ap_mono (ap_add (k386 h) (gr6_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E6_c (h : InAp s c) : Ap (136919624620 / 2 ^ 80 : ℝ) (553688025385922411701141504 / 2 ^ 80 : ℝ) (G.E6_c s) (R.E6_c c) :=
  ap_mono (ap_sub (k385 h) (k387 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E6_0 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E6_0 s) (R.E6_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr6_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E6_2 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E6_2 s) (R.E6_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr6_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E6_4 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E6_4 s) (R.E6_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr6_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr7_0 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr7_0 s) (R.gr7_0 c) :=
  ap_mono (ap_mul (gk7 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr7_2 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr7_2 s) (R.gr7_2 c) :=
  ap_mono (ap_mul (n7 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr7_4 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr7_4 s) (R.gr7_4 c) :=
  ap_mono (ap_mul (n7 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k388 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (434 : ℝ) (G.k388 s) (R.k388 c) :=
  ap_mono (ap_sub (h7 h) (loss7 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k389 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715166913461682176 / 2 ^ 80 : ℝ) (G.k389 s) (R.k389 c) :=
  ap_mono (ap_sub (k388 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k390 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715171311508193280 / 2 ^ 80 : ℝ) (G.k390 s) (R.k390 c) :=
  ap_mono (ap_sub (k389 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k391 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k391 s) (R.k391 c) :=
  ap_mono (ap_add (gr7_0 h) (gr7_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k392 (h : InAp s c) : Ap (19329908772 / 2 ^ 80 : ℝ) (24 : ℝ) (G.k392 s) (R.k392 c) :=
  ap_mono (ap_add (k391 h) (gr7_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E7_c (h : InAp s c) : Ap (136919624620 / 2 ^ 80 : ℝ) (553688025385922411701141504 / 2 ^ 80 : ℝ) (G.E7_c s) (R.E7_c c) :=
  ap_mono (ap_sub (k390 h) (k392 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E7_0 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E7_0 s) (R.E7_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr7_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E7_2 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E7_2 s) (R.E7_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr7_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E7_4 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E7_4 s) (R.E7_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr7_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr8_1 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr8_1 s) (R.gr8_1 c) :=
  ap_mono (ap_mul (gk8 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr8_3 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr8_3 s) (R.gr8_3 c) :=
  ap_mono (ap_mul (gt8 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr8_6 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr8_6 s) (R.gr8_6 c) :=
  ap_mono (ap_mul (n8 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k393 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (434 : ℝ) (G.k393 s) (R.k393 c) :=
  ap_mono (ap_sub (h8 h) (loss8 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k394 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715166913461682176 / 2 ^ 80 : ℝ) (G.k394 s) (R.k394 c) :=
  ap_mono (ap_sub (k393 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k395 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715171311508193280 / 2 ^ 80 : ℝ) (G.k395 s) (R.k395 c) :=
  ap_mono (ap_sub (k394 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k396 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k396 s) (R.k396 c) :=
  ap_mono (ap_add (gr8_1 h) (gr8_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k397 (h : InAp s c) : Ap (19329908772 / 2 ^ 80 : ℝ) (24 : ℝ) (G.k397 s) (R.k397 c) :=
  ap_mono (ap_add (k396 h) (gr8_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E8_c (h : InAp s c) : Ap (136919624620 / 2 ^ 80 : ℝ) (553688025385922411701141504 / 2 ^ 80 : ℝ) (G.E8_c s) (R.E8_c c) :=
  ap_mono (ap_sub (k395 h) (k397 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E8_1 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E8_1 s) (R.E8_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr8_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E8_3 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E8_3 s) (R.E8_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr8_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E8_6 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E8_6 s) (R.E8_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr8_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr9_1 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr9_1 s) (R.gr9_1 c) :=
  ap_mono (ap_mul (gk9 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr9_3 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr9_3 s) (R.gr9_3 c) :=
  ap_mono (ap_mul (n9 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr9_6 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.gr9_6 s) (R.gr9_6 c) :=
  ap_mono (ap_mul (n9 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k398 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (434 : ℝ) (G.k398 s) (R.k398 c) :=
  ap_mono (ap_sub (h9 h) (loss9 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k399 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715166913461682176 / 2 ^ 80 : ℝ) (G.k399 s) (R.k399 c) :=
  ap_mono (ap_sub (k398 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k400 (h : InAp s c) : Ap (117589715848 / 2 ^ 80 : ℝ) (524673805715171311508193280 / 2 ^ 80 : ℝ) (G.k400 s) (R.k400 c) :=
  ap_mono (ap_sub (k399 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k401 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k401 s) (R.k401 c) :=
  ap_mono (ap_add (gr9_1 h) (gr9_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k402 (h : InAp s c) : Ap (19329908772 / 2 ^ 80 : ℝ) (24 : ℝ) (G.k402 s) (R.k402 c) :=
  ap_mono (ap_add (k401 h) (gr9_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E9_c (h : InAp s c) : Ap (136919624620 / 2 ^ 80 : ℝ) (553688025385922411701141504 / 2 ^ 80 : ℝ) (G.E9_c s) (R.E9_c c) :=
  ap_mono (ap_sub (k400 h) (k402 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E9_1 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E9_1 s) (R.E9_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr9_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E9_3 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E9_3 s) (R.E9_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr9_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E9_6 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.E9_6 s) (R.E9_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr9_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr10_0 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr10_0 s) (R.gr10_0 c) :=
  ap_mono (ap_mul (v10 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr10_3 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr10_3 s) (R.gr10_3 c) :=
  ap_mono (ap_mul (gt10 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr10_4 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr10_4 s) (R.gr10_4 c) :=
  ap_mono (ap_mul (u10 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr10_5 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr10_5 s) (R.gr10_5 c) :=
  ap_mono (ap_mul (u10 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k403 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082444735504081136299 / 2 ^ 80 : ℝ) (G.k403 s) (R.k403 c) :=
  ap_mono (ap_sub (t10 h) (loss10 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k404 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447153355720338091 / 2 ^ 80 : ℝ) (G.k404 s) (R.k404 c) :=
  ap_mono (ap_sub (k403 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k405 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447157753766849195 / 2 ^ 80 : ℝ) (G.k405 s) (R.k405 c) :=
  ap_mono (ap_sub (k404 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k406 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k406 s) (R.k406 c) :=
  ap_mono (ap_add (gr10_0 h) (gr10_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k407 (h : InAp s c) : Ap (51545309268 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k407 s) (R.k407 c) :=
  ap_mono (ap_add (k406 h) (gr10_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k408 (h : InAp s c) : Ap (68727079024 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k408 s) (R.k408 c) :=
  ap_mono (ap_add (k407 h) (gr10_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E10_c (h : InAp s c) : Ap (622837979471 / 2 ^ 80 : ℝ) (1526470334902494020948044459 / 2 ^ 80 : ℝ) (G.E10_c s) (R.E10_c c) :=
  ap_mono (ap_sub (k405 h) (k408 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E10_0 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E10_0 s) (R.E10_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr10_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E10_3 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E10_3 s) (R.E10_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr10_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E10_4 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E10_4 s) (R.E10_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr10_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E10_5 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E10_5 s) (R.E10_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr10_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr11_0 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr11_0 s) (R.gr11_0 c) :=
  ap_mono (ap_mul (v11 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr11_3 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr11_3 s) (R.gr11_3 c) :=
  ap_mono (ap_mul (u11 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr11_4 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr11_4 s) (R.gr11_4 c) :=
  ap_mono (ap_mul (u11 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr11_5 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr11_5 s) (R.gr11_5 c) :=
  ap_mono (ap_mul (u11 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k409 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082444735504081136299 / 2 ^ 80 : ℝ) (G.k409 s) (R.k409 c) :=
  ap_mono (ap_sub (t11 h) (loss11 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k410 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447153355720338091 / 2 ^ 80 : ℝ) (G.k410 s) (R.k410 c) :=
  ap_mono (ap_sub (k409 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k411 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447157753766849195 / 2 ^ 80 : ℝ) (G.k411 s) (R.k411 c) :=
  ap_mono (ap_sub (k410 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k412 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k412 s) (R.k412 c) :=
  ap_mono (ap_add (gr11_0 h) (gr11_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k413 (h : InAp s c) : Ap (51545309268 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k413 s) (R.k413 c) :=
  ap_mono (ap_add (k412 h) (gr11_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k414 (h : InAp s c) : Ap (68727079024 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k414 s) (R.k414 c) :=
  ap_mono (ap_add (k413 h) (gr11_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E11_c (h : InAp s c) : Ap (622837979471 / 2 ^ 80 : ℝ) (1526470334902494020948044459 / 2 ^ 80 : ℝ) (G.E11_c s) (R.E11_c c) :=
  ap_mono (ap_sub (k411 h) (k414 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E11_0 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E11_0 s) (R.E11_0 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr11_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E11_3 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E11_3 s) (R.E11_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr11_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E11_4 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E11_4 s) (R.E11_4 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr11_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E11_5 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E11_5 s) (R.E11_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr11_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr12_1 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr12_1 s) (R.gr12_1 c) :=
  ap_mono (ap_mul (v12 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr12_2 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr12_2 s) (R.gr12_2 c) :=
  ap_mono (ap_mul (gt12 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr12_5 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr12_5 s) (R.gr12_5 c) :=
  ap_mono (ap_mul (u12 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr12_6 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr12_6 s) (R.gr12_6 c) :=
  ap_mono (ap_mul (u12 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k415 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082444735504081136299 / 2 ^ 80 : ℝ) (G.k415 s) (R.k415 c) :=
  ap_mono (ap_sub (t12 h) (loss12 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k416 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447153355720338091 / 2 ^ 80 : ℝ) (G.k416 s) (R.k416 c) :=
  ap_mono (ap_sub (k415 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k417 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447157753766849195 / 2 ^ 80 : ℝ) (G.k417 s) (R.k417 c) :=
  ap_mono (ap_sub (k416 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k418 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k418 s) (R.k418 c) :=
  ap_mono (ap_add (gr12_1 h) (gr12_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k419 (h : InAp s c) : Ap (51545309268 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k419 s) (R.k419 c) :=
  ap_mono (ap_add (k418 h) (gr12_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k420 (h : InAp s c) : Ap (68727079024 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k420 s) (R.k420 c) :=
  ap_mono (ap_add (k419 h) (gr12_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E12_c (h : InAp s c) : Ap (622837979471 / 2 ^ 80 : ℝ) (1526470334902494020948044459 / 2 ^ 80 : ℝ) (G.E12_c s) (R.E12_c c) :=
  ap_mono (ap_sub (k417 h) (k420 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E12_1 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E12_1 s) (R.E12_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr12_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E12_2 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E12_2 s) (R.E12_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr12_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E12_5 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E12_5 s) (R.E12_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr12_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E12_6 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E12_6 s) (R.E12_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr12_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr13_1 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr13_1 s) (R.gr13_1 c) :=
  ap_mono (ap_mul (v13 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr13_2 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr13_2 s) (R.gr13_2 c) :=
  ap_mono (ap_mul (u13 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr13_5 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr13_5 s) (R.gr13_5 c) :=
  ap_mono (ap_mul (u13 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr13_6 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr13_6 s) (R.gr13_6 c) :=
  ap_mono (ap_mul (u13 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k421 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082444735504081136299 / 2 ^ 80 : ℝ) (G.k421 s) (R.k421 c) :=
  ap_mono (ap_sub (t13 h) (loss13 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k422 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447153355720338091 / 2 ^ 80 : ℝ) (G.k422 s) (R.k422 c) :=
  ap_mono (ap_sub (k421 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k423 (h : InAp s c) : Ap (554110900447 / 2 ^ 80 : ℝ) (1449099082447157753766849195 / 2 ^ 80 : ℝ) (G.k423 s) (R.k423 c) :=
  ap_mono (ap_sub (k422 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k424 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k424 s) (R.k424 c) :=
  ap_mono (ap_add (gr13_1 h) (gr13_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k425 (h : InAp s c) : Ap (51545309268 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k425 s) (R.k425 c) :=
  ap_mono (ap_add (k424 h) (gr13_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k426 (h : InAp s c) : Ap (68727079024 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k426 s) (R.k426 c) :=
  ap_mono (ap_add (k425 h) (gr13_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E13_c (h : InAp s c) : Ap (622837979471 / 2 ^ 80 : ℝ) (1526470334902494020948044459 / 2 ^ 80 : ℝ) (G.E13_c s) (R.E13_c c) :=
  ap_mono (ap_sub (k423 h) (k426 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E13_1 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E13_1 s) (R.E13_1 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr13_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E13_2 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E13_2 s) (R.E13_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr13_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E13_5 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E13_5 s) (R.E13_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr13_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E13_6 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E13_6 s) (R.E13_6 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr13_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr14_2 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr14_2 s) (R.gr14_2 c) :=
  ap_mono (ap_mul (ns14 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr14_3 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr14_3 s) (R.gr14_3 c) :=
  ap_mono (ap_mul (ns14 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr14_5 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr14_5 s) (R.gr14_5 c) :=
  ap_mono (ap_mul (sa14 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k427 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (76 : ℝ) (G.k427 s) (R.k427 c) :=
  ap_mono (ap_sub (t14 h) (loss14 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k428 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293129668916871168 / 2 ^ 80 : ℝ) (G.k428 s) (R.k428 c) :=
  ap_mono (ap_sub (k427 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k429 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293134066963382272 / 2 ^ 80 : ℝ) (G.k429 s) (R.k429 c) :=
  ap_mono (ap_sub (k428 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k430 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k430 s) (R.k430 c) :=
  ap_mono (ap_add (gr14_2 h) (gr14_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k431 (h : InAp s c) : Ap (38659620936 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k431 s) (R.k431 c) :=
  ap_mono (ap_add (k430 h) (gr14_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E14_c (h : InAp s c) : Ap (273842668031 / 2 ^ 80 : ℝ) (149906801634636267349278720 / 2 ^ 80 : ℝ) (G.E14_c s) (R.E14_c c) :=
  ap_mono (ap_sub (k429 h) (k431 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E14_2 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E14_2 s) (R.E14_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr14_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E14_3 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E14_3 s) (R.E14_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr14_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E14_5 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E14_5 s) (R.E14_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr14_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr15_2 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr15_2 s) (R.gr15_2 c) :=
  ap_mono (ap_mul (sa15 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr15_3 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr15_3 s) (R.gr15_3 c) :=
  ap_mono (ap_mul (sa15 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr15_5 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr15_5 s) (R.gr15_5 c) :=
  ap_mono (ap_mul (sa15 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k432 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (76 : ℝ) (G.k432 s) (R.k432 c) :=
  ap_mono (ap_sub (t15 h) (loss15 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k433 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293129668916871168 / 2 ^ 80 : ℝ) (G.k433 s) (R.k433 c) :=
  ap_mono (ap_sub (k432 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k434 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293134066963382272 / 2 ^ 80 : ℝ) (G.k434 s) (R.k434 c) :=
  ap_mono (ap_sub (k433 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k435 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k435 s) (R.k435 c) :=
  ap_mono (ap_add (gr15_2 h) (gr15_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k436 (h : InAp s c) : Ap (38659620936 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k436 s) (R.k436 c) :=
  ap_mono (ap_add (k435 h) (gr15_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E15_c (h : InAp s c) : Ap (273842668031 / 2 ^ 80 : ℝ) (149906801634636267349278720 / 2 ^ 80 : ℝ) (G.E15_c s) (R.E15_c c) :=
  ap_mono (ap_sub (k434 h) (k436 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E15_2 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E15_2 s) (R.E15_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr15_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E15_3 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E15_3 s) (R.E15_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr15_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E15_5 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E15_5 s) (R.E15_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr15_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr16_2 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr16_2 s) (R.gr16_2 c) :=
  ap_mono (ap_mul (ns16 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr16_3 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr16_3 s) (R.gr16_3 c) :=
  ap_mono (ap_mul (sa16 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr16_5 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr16_5 s) (R.gr16_5 c) :=
  ap_mono (ap_mul (sa16 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k437 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (76 : ℝ) (G.k437 s) (R.k437 c) :=
  ap_mono (ap_sub (t16 h) (loss16 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k438 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293129668916871168 / 2 ^ 80 : ℝ) (G.k438 s) (R.k438 c) :=
  ap_mono (ap_sub (k437 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k439 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293134066963382272 / 2 ^ 80 : ℝ) (G.k439 s) (R.k439 c) :=
  ap_mono (ap_sub (k438 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k440 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k440 s) (R.k440 c) :=
  ap_mono (ap_add (gr16_2 h) (gr16_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k441 (h : InAp s c) : Ap (38659620936 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k441 s) (R.k441 c) :=
  ap_mono (ap_add (k440 h) (gr16_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E16_c (h : InAp s c) : Ap (273842668031 / 2 ^ 80 : ℝ) (149906801634636267349278720 / 2 ^ 80 : ℝ) (G.E16_c s) (R.E16_c c) :=
  ap_mono (ap_sub (k439 h) (k441 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E16_2 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E16_2 s) (R.E16_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr16_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E16_3 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E16_3 s) (R.E16_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr16_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E16_5 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E16_5 s) (R.E16_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr16_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr17_2 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr17_2 s) (R.gr17_2 c) :=
  ap_mono (ap_mul (sa17 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr17_3 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr17_3 s) (R.gr17_3 c) :=
  ap_mono (ap_mul (ns17 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem gr17_5 (h : InAp s c) : Ap (12886540312 / 2 ^ 80 : ℝ) (16 : ℝ) (G.gr17_5 s) (R.gr17_5 c) :=
  ap_mono (ap_mul (sa17 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k442 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (76 : ℝ) (G.k442 s) (R.k442 c) :=
  ap_mono (ap_sub (t17 h) (loss17 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k443 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293129668916871168 / 2 ^ 80 : ℝ) (G.k443 s) (R.k443 c) :=
  ap_mono (ap_sub (k442 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem k444 (h : InAp s c) : Ap (235183047095 / 2 ^ 80 : ℝ) (91878362293134066963382272 / 2 ^ 80 : ℝ) (G.k444 s) (R.k444 c) :=
  ap_mono (ap_sub (k443 h) (de) (by norm_num)) (by norm_num) (by norm_num)
theorem k445 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k445 s) (R.k445 c) :=
  ap_mono (ap_add (gr17_2 h) (gr17_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k446 (h : InAp s c) : Ap (38659620936 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k446 s) (R.k446 c) :=
  ap_mono (ap_add (k445 h) (gr17_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E17_c (h : InAp s c) : Ap (273842668031 / 2 ^ 80 : ℝ) (149906801634636267349278720 / 2 ^ 80 : ℝ) (G.E17_c s) (R.E17_c c) :=
  ap_mono (ap_sub (k444 h) (k446 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E17_2 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E17_2 s) (R.E17_2 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr17_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E17_3 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E17_3 s) (R.E17_3 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr17_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem E17_5 (h : InAp s c) : Ap (25773080624 / 2 ^ 80 : ℝ) (32 : ℝ) (G.E17_5 s) (R.E17_5 c) :=
  ap_mono (ap_smul 2 (by norm_num) (gr17_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem aa (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.aa s) (R.aa c) :=
  ap_mono (ap_mul (cl h) (cl h) (by norm_num)) (by norm_num) (by norm_num)
theorem bb (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.bb s) (R.bb c) :=
  ap_mono (ap_mul (cm h) (cm h) (by norm_num)) (by norm_num) (by norm_num)
theorem twothirds : Ap 0 (((12297829382473034410 : ℕ) : ℝ) / 2 ^ 64) (G.twothirds s) (R.twothirds c) := ap_cst 12297829382473034410
theorem k447 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k447 s) (R.k447 c) :=
  ap_mono (ap_add (aa h) (bb h) (by norm_num)) (by norm_num) (by norm_num)
theorem Rm (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (3223802185639011132506112 / 2 ^ 80 : ℝ) (G.Rm s) (R.Rm c) :=
  ap_mono (ap_sub (k447 h) (twothirds) (by norm_num)) (by norm_num) (by norm_num)
theorem k448 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k448 s) (R.k448 c) :=
  ap_mono (ap_mul (cm h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k449 (h : InAp s c) : Ap (4563861511 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k449 s) (R.k449 c) :=
  ap_mono (ap_sub (cl h) (k448 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k450 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k450 s) (R.k450 c) :=
  ap_mono (ap_mul (cp h) (cx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k451 (h : InAp s c) : Ap (5100797960 / 2 ^ 80 : ℝ) (6 : ℝ) (G.k451 s) (R.k451 c) :=
  ap_mono (ap_add (k449 h) (k450 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k452 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k452 s) (R.k452 c) :=
  ap_mono (ap_mul (cq h) (cy h) (by norm_num)) (by norm_num) (by norm_num)
theorem Hm (h : InAp s c) : Ap (6711607307 / 2 ^ 80 : ℝ) (8 : ℝ) (G.Hm s) (R.Hm c) :=
  ap_mono (ap_sub (k451 h) (k452 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k453 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k453 s) (R.k453 c) :=
  ap_mono (ap_mul (cm h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k454 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k454 s) (R.k454 c) :=
  ap_mono (ap_neg (k453 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k455 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k455 s) (R.k455 c) :=
  ap_mono (ap_mul (cp h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k456 (h : InAp s c) : Ap (4832362504 / 2 ^ 80 : ℝ) (5 : ℝ) (G.k456 s) (R.k456 c) :=
  ap_mono (ap_add (k454 h) (k455 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k457 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k457 s) (R.k457 c) :=
  ap_mono (ap_mul (cq h) (sy h) (by norm_num)) (by norm_num) (by norm_num)
theorem Km (h : InAp s c) : Ap (6443171851 / 2 ^ 80 : ℝ) (7 : ℝ) (G.Km s) (R.Km c) :=
  ap_mono (ap_sub (k456 h) (k457 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k458 (h : InAp s c) : Ap (25773015089 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k458 s) (R.k458 c) :=
  ap_mono (ap_mul (cz h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k459 (h : InAp s c) : Ap (25773015089 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k459 s) (R.k459 c) :=
  ap_mono (ap_mul (sz h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem ccz (h : InAp s c) : Ap (51546030178 / 2 ^ 80 : ℝ) (32 : ℝ) (G.ccz s) (R.ccz c) :=
  ap_mono (ap_sub (k458 h) (k459 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k460 (h : InAp s c) : Ap (25773015089 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k460 s) (R.k460 c) :=
  ap_mono (ap_mul (cz h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem ssz (h : InAp s c) : Ap (51546030178 / 2 ^ 80 : ℝ) (32 : ℝ) (G.ssz s) (R.ssz c) :=
  ap_mono (ap_smul 2 (by norm_num) (k460 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k461 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k461 s) (R.k461 c) :=
  ap_mono (ap_mul (cx h) (cx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k462 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k462 s) (R.k462 c) :=
  ap_mono (ap_mul (sx h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem ccx (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.ccx s) (R.ccx c) :=
  ap_mono (ap_sub (k461 h) (k462 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k463 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k463 s) (R.k463 c) :=
  ap_mono (ap_mul (cx h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem ssx (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.ssx s) (R.ssx c) :=
  ap_mono (ap_smul 2 (by norm_num) (k463 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k464 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k464 s) (R.k464 c) :=
  ap_mono (ap_mul (cy h) (cy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k465 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k465 s) (R.k465 c) :=
  ap_mono (ap_mul (sy h) (sy h) (by norm_num)) (by norm_num) (by norm_num)
theorem ccy (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.ccy s) (R.ccy c) :=
  ap_mono (ap_sub (k464 h) (k465 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k466 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k466 s) (R.k466 c) :=
  ap_mono (ap_mul (cy h) (sy h) (by norm_num)) (by norm_num) (by norm_num)
theorem ssy (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.ssy s) (R.ssy c) :=
  ap_mono (ap_smul 2 (by norm_num) (k466 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k467 (h : InAp s c) : Ap (68728062083 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k467 s) (R.k467 c) :=
  ap_mono (ap_mul (bb h) (ccz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k468 (h : InAp s c) : Ap (69264998532 / 2 ^ 80 : ℝ) (33 : ℝ) (G.k468 s) (R.k468 c) :=
  ap_mono (ap_add (aa h) (k467 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k469 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k469 s) (R.k469 c) :=
  ap_mono (ap_mul (c2p h) (ccx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k470 (h : InAp s c) : Ap (73560555661 / 2 ^ 80 : ℝ) (37 : ℝ) (G.k470 s) (R.k470 c) :=
  ap_mono (ap_add (k468 h) (k469 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k471 (h : InAp s c) : Ap (25773277237 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k471 s) (R.k471 c) :=
  ap_mono (ap_mul (c2q h) (ccy h) (by norm_num)) (by norm_num) (by norm_num)
theorem Sm (h : InAp s c) : Ap (99333832898 / 2 ^ 80 : ℝ) (53 : ℝ) (G.Sm s) (R.Sm c) :=
  ap_mono (ap_add (k470 h) (k471 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k472 (h : InAp s c) : Ap (68728062083 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k472 s) (R.k472 c) :=
  ap_mono (ap_mul (bb h) (ssz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k473 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k473 s) (R.k473 c) :=
  ap_mono (ap_mul (c2p h) (ssx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k474 (h : InAp s c) : Ap (73023619212 / 2 ^ 80 : ℝ) (36 : ℝ) (G.k474 s) (R.k474 c) :=
  ap_mono (ap_add (k472 h) (k473 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k475 (h : InAp s c) : Ap (25773277237 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k475 s) (R.k475 c) :=
  ap_mono (ap_mul (c2q h) (ssy h) (by norm_num)) (by norm_num) (by norm_num)
theorem Cm (h : InAp s c) : Ap (98796896449 / 2 ^ 80 : ℝ) (52 : ℝ) (G.Cm s) (R.Cm c) :=
  ap_mono (ap_add (k474 h) (k475 h) (by norm_num)) (by norm_num) (by norm_num)
theorem bsz (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.bsz s) (R.bsz c) :=
  ap_mono (ap_mul (cm h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem bcz (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.bcz s) (R.bcz c) :=
  ap_mono (ap_mul (cm h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k476 (h : InAp s c) : Ap (268435456 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k476 s) (R.k476 c) :=
  ap_mono (ap_neg (sl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k477 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k477 s) (R.k477 c) :=
  ap_mono (ap_mul (sm h) (cz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k478 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k478 s) (R.k478 c) :=
  ap_mono (ap_mul (sp h) (cx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k479 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k479 s) (R.k479 c) :=
  ap_mono (ap_neg (k478 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k480 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k480 s) (R.k480 c) :=
  ap_mono (ap_mul (sq h) (cy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k481 (h : InAp s c) : Ap (6443171851 / 2 ^ 80 : ℝ) (7 : ℝ) (G.k481 s) (R.k481 c) :=
  ap_mono (ap_neg (Km h) (by norm_num)) (by norm_num) (by norm_num)
theorem k482 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k482 s) (R.k482 c) :=
  ap_mono (ap_mul (cq h) (sy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k483 (h : InAp s c) : Ap (5906235402 / 2 ^ 80 : ℝ) (6 : ℝ) (G.k483 s) (R.k483 c) :=
  ap_mono (ap_add (k482 h) (bsz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k484 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k484 s) (R.k484 c) :=
  ap_mono (ap_mul (sm h) (sz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k485 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k485 s) (R.k485 c) :=
  ap_mono (ap_mul (sp h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k486 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k486 s) (R.k486 c) :=
  ap_mono (ap_neg (k485 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k487 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k487 s) (R.k487 c) :=
  ap_mono (ap_mul (sq h) (sy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k488 (h : InAp s c) : Ap (6980042763 / 2 ^ 80 : ℝ) (9 : ℝ) (G.k488 s) (R.k488 c) :=
  ap_mono (ap_sub (Hm h) (cl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k489 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k489 s) (R.k489 c) :=
  ap_mono (ap_mul (cq h) (cy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k490 (h : InAp s c) : Ap (1610809347 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k490 s) (R.k490 c) :=
  ap_mono (ap_neg (k489 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k491 (h : InAp s c) : Ap (5906235402 / 2 ^ 80 : ℝ) (6 : ℝ) (G.k491 s) (R.k491 c) :=
  ap_mono (ap_sub (k490 h) (bcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k492 (h : InAp s c) : Ap (4295426055 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k492 s) (R.k492 c) :=
  ap_mono (ap_neg (bcz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k493 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k493 s) (R.k493 c) :=
  ap_mono (ap_neg (s2l h) (by norm_num)) (by norm_num) (by norm_num)
theorem k494 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k494 s) (R.k494 c) :=
  ap_mono (ap_neg (s2m h) (by norm_num)) (by norm_num) (by norm_num)
theorem k495 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k495 s) (R.k495 c) :=
  ap_mono (ap_neg (s2l h) (by norm_num)) (by norm_num) (by norm_num)
theorem k496 (h : InAp s c) : Ap (137456058629 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k496 s) (R.k496 c) :=
  ap_mono (ap_mul (s2m h) (ccz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k497 (h : InAp s c) : Ap (137456058629 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k497 s) (R.k497 c) :=
  ap_mono (ap_neg (k496 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k498 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k498 s) (R.k498 c) :=
  ap_mono (ap_mul (s2p h) (ccx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k499 (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k499 s) (R.k499 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k498 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k500 (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k500 s) (R.k500 c) :=
  ap_mono (ap_neg (k499 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k501 (h : InAp s c) : Ap (25773277237 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k501 s) (R.k501 c) :=
  ap_mono (ap_mul (s2q h) (ccy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k502 (h : InAp s c) : Ap (51546554474 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k502 s) (R.k502 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k501 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k503 (h : InAp s c) : Ap (51546554474 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k503 s) (R.k503 c) :=
  ap_mono (ap_neg (k502 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k504 (h : InAp s c) : Ap (197593792898 / 2 ^ 80 : ℝ) (104 : ℝ) (G.k504 s) (R.k504 c) :=
  ap_mono (ap_smul 2 (by norm_num) (Cm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k505 (h : InAp s c) : Ap (197593792898 / 2 ^ 80 : ℝ) (104 : ℝ) (G.k505 s) (R.k505 c) :=
  ap_mono (ap_neg (k504 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k506 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k506 s) (R.k506 c) :=
  ap_mono (ap_mul (c2p h) (ssx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k507 (h : InAp s c) : Ap (103092453578 / 2 ^ 80 : ℝ) (56 : ℝ) (G.k507 s) (R.k507 c) :=
  ap_mono (ap_sub (Cm h) (k506 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k508 (h : InAp s c) : Ap (206184907156 / 2 ^ 80 : ℝ) (112 : ℝ) (G.k508 s) (R.k508 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k507 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k509 (h : InAp s c) : Ap (206184907156 / 2 ^ 80 : ℝ) (112 : ℝ) (G.k509 s) (R.k509 c) :=
  ap_mono (ap_neg (k508 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k510 (h : InAp s c) : Ap (68728062083 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k510 s) (R.k510 c) :=
  ap_mono (ap_mul (bb h) (ssz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k511 (h : InAp s c) : Ap (137456124166 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k511 s) (R.k511 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k510 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k512 (h : InAp s c) : Ap (137456124166 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k512 s) (R.k512 c) :=
  ap_mono (ap_neg (k511 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k513 (h : InAp s c) : Ap (99870769347 / 2 ^ 80 : ℝ) (54 : ℝ) (G.k513 s) (R.k513 c) :=
  ap_mono (ap_sub (Sm h) (aa h) (by norm_num)) (by norm_num) (by norm_num)
theorem k514 (h : InAp s c) : Ap (137456058629 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k514 s) (R.k514 c) :=
  ap_mono (ap_mul (s2m h) (ssz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k515 (h : InAp s c) : Ap (137456058629 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k515 s) (R.k515 c) :=
  ap_mono (ap_neg (k514 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k516 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k516 s) (R.k516 c) :=
  ap_mono (ap_mul (s2p h) (ssx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k517 (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k517 s) (R.k517 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k516 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k518 (h : InAp s c) : Ap (8591114258 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k518 s) (R.k518 c) :=
  ap_mono (ap_neg (k517 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k519 (h : InAp s c) : Ap (25773277237 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k519 s) (R.k519 c) :=
  ap_mono (ap_mul (s2q h) (ssy h) (by norm_num)) (by norm_num) (by norm_num)
theorem k520 (h : InAp s c) : Ap (51546554474 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k520 s) (R.k520 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k519 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k521 (h : InAp s c) : Ap (51546554474 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k521 s) (R.k521 c) :=
  ap_mono (ap_neg (k520 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k522 (h : InAp s c) : Ap (199741538694 / 2 ^ 80 : ℝ) (108 : ℝ) (G.k522 s) (R.k522 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k513 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k523 (h : InAp s c) : Ap (4295557129 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k523 s) (R.k523 c) :=
  ap_mono (ap_mul (c2p h) (ccx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k524 (h : InAp s c) : Ap (104166326476 / 2 ^ 80 : ℝ) (58 : ℝ) (G.k524 s) (R.k524 c) :=
  ap_mono (ap_sub (k513 h) (k523 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k525 (h : InAp s c) : Ap (208332652952 / 2 ^ 80 : ℝ) (116 : ℝ) (G.k525 s) (R.k525 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k524 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k526 (h : InAp s c) : Ap (68728062083 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k526 s) (R.k526 c) :=
  ap_mono (ap_mul (bb h) (ccz h) (by norm_num)) (by norm_num) (by norm_num)
theorem k527 (h : InAp s c) : Ap (137456124166 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k527 s) (R.k527 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k526 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k528 (h : InAp s c) : Ap 0 (16 : ℝ) (G.k528 s) (R.k528 c) :=
  ap_mono (ap_add (rm h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k529 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k529 s) (R.k529 c) :=
  ap_mono (ap_add (rp h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k530 (h : InAp s c) : Ap 0 (8 : ℝ) (G.k530 s) (R.k530 c) :=
  ap_mono (ap_add (rq h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k531 (h : InAp s c) : Ap 0 (12 : ℝ) (G.k531 s) (R.k531 c) :=
  ap_mono (ap_add (k530 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem k532 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k532 s) (R.k532 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k533 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k533 s) (R.k533 c) :=
  ap_mono (ap_mul (k528 h) (k528 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k534 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (272 : ℝ) (G.k534 s) (R.k534 c) :=
  ap_mono (ap_add (k532 h) (k533 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k535 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k535 s) (R.k535 c) :=
  ap_mono (ap_mul (k529 h) (k529 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k536 (h : InAp s c) : Ap (196608 / 2 ^ 80 : ℝ) (336 : ℝ) (G.k536 s) (R.k536 c) :=
  ap_mono (ap_add (k534 h) (k535 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k537 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k537 s) (R.k537 c) :=
  ap_mono (ap_mul (k531 h) (k531 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k538 (h : InAp s c) : Ap (262144 / 2 ^ 80 : ℝ) (480 : ℝ) (G.k538 s) (R.k538 c) :=
  ap_mono (ap_add (k536 h) (k537 h) (by norm_num)) (by norm_num) (by norm_num)
theorem er01 (h : InAp s c) : Ap (196608 / 2 ^ 80 : ℝ) (240 : ℝ) (G.er01 s) (R.er01 c) :=
  ap_mono (ap_half (k538 h)) (by norm_num) (by norm_num)
theorem k539 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k539 s) (R.k539 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k540 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k540 s) (R.k540 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem er2 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (32 : ℝ) (G.er2 s) (R.er2 c) :=
  ap_mono (ap_add (k539 h) (k540 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k541 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k541 s) (R.k541 c) :=
  ap_mono (ap_mul (rl h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k542 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k542 s) (R.k542 c) :=
  ap_mono (ap_mul (rm h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k543 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k543 s) (R.k543 c) :=
  ap_mono (ap_add (k541 h) (k542 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k544 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k544 s) (R.k544 c) :=
  ap_mono (ap_mul (rm h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k545 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (96 : ℝ) (G.k545 s) (R.k545 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k544 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k546 (h : InAp s c) : Ap (262144 / 2 ^ 80 : ℝ) (128 : ℝ) (G.k546 s) (R.k546 c) :=
  ap_mono (ap_add (k543 h) (k545 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k547 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k547 s) (R.k547 c) :=
  ap_mono (ap_mul (rZ h) (rZ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k548 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k548 s) (R.k548 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k547 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k549 (h : InAp s c) : Ap (393216 / 2 ^ 80 : ℝ) (416 : ℝ) (G.k549 s) (R.k549 c) :=
  ap_mono (ap_add (k546 h) (k548 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k550 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k550 s) (R.k550 c) :=
  ap_mono (ap_mul (k529 h) (k529 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k551 (h : InAp s c) : Ap (65536 / 2 ^ 80 : ℝ) (144 : ℝ) (G.k551 s) (R.k551 c) :=
  ap_mono (ap_mul (k531 h) (k531 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k552 (h : InAp s c) : Ap (131072 / 2 ^ 80 : ℝ) (208 : ℝ) (G.k552 s) (R.k552 c) :=
  ap_mono (ap_add (k550 h) (k551 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k553 (h : InAp s c) : Ap (262144 / 2 ^ 80 : ℝ) (416 : ℝ) (G.k553 s) (R.k553 c) :=
  ap_mono (ap_smul 2 (by norm_num) (k552 h) (by norm_num)) (by norm_num) (by norm_num)
theorem er34 (h : InAp s c) : Ap (655360 / 2 ^ 80 : ℝ) (832 : ℝ) (G.er34 s) (R.er34 c) :=
  ap_mono (ap_add (k549 h) (k553 h) (by norm_num)) (by norm_num) (by norm_num)
theorem n24 : Ap 0 (((3765425866358160376 : ℕ) : ℝ) / 2 ^ 64) (G.n24 s) (R.n24 c) := ap_cst 3765425866358160376
theorem n16 : Ap 0 (((4611686018427387904 : ℕ) : ℝ) / 2 ^ 64) (G.n16 s) (R.n16 c) := ap_cst 4611686018427387904
theorem n48 : Ap 0 (((2662558164157085850 : ℕ) : ℝ) / 2 ^ 64) (G.n48 s) (R.n48 c) := ap_cst 2662558164157085850
theorem mg0_0 (h : InAp s c) : Ap (1073807360 / 2 ^ 80 : ℝ) (4 : ℝ) (G.mg0_0 s) (R.mg0_0 c) :=
  ap_mono (ap_mul (k476 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_1 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.mg0_1 s) (R.mg0_1 c) :=
  ap_mono (ap_mul (k477 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_2 (h : InAp s c) : Ap (2147811332 / 2 ^ 80 : ℝ) (4 : ℝ) (G.mg0_2 s) (R.mg0_2 c) :=
  ap_mono (ap_mul (k479 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_3 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.mg0_3 s) (R.mg0_3 c) :=
  ap_mono (ap_mul (k480 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_4 (h : InAp s c) : Ap (25772752940 / 2 ^ 80 : ℝ) (28 : ℝ) (G.mg0_4 s) (R.mg0_4 c) :=
  ap_mono (ap_mul (k481 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_5 (h : InAp s c) : Ap (23625007144 / 2 ^ 80 : ℝ) (24 : ℝ) (G.mg0_5 s) (R.mg0_5 c) :=
  ap_mono (ap_mul (k483 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg0_6 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.mg0_6 s) (R.mg0_6 c) :=
  ap_mono (ap_mul (bsz h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k554 (h : InAp s c) : Ap (18255577116 / 2 ^ 80 : ℝ) (20 : ℝ) (G.k554 s) (R.k554 c) :=
  ap_mono (ap_add (mg0_0 h) (mg0_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k555 (h : InAp s c) : Ap (20403388448 / 2 ^ 80 : ℝ) (24 : ℝ) (G.k555 s) (R.k555 c) :=
  ap_mono (ap_add (k554 h) (mg0_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k556 (h : InAp s c) : Ap (26846691372 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k556 s) (R.k556 c) :=
  ap_mono (ap_add (k555 h) (mg0_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k557 (h : InAp s c) : Ap (52619444312 / 2 ^ 80 : ℝ) (60 : ℝ) (G.k557 s) (R.k557 c) :=
  ap_mono (ap_add (k556 h) (mg0_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k558 (h : InAp s c) : Ap (76244451456 / 2 ^ 80 : ℝ) (84 : ℝ) (G.k558 s) (R.k558 c) :=
  ap_mono (ap_add (k557 h) (mg0_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k559 (h : InAp s c) : Ap (93426221212 / 2 ^ 80 : ℝ) (100 : ℝ) (G.k559 s) (R.k559 c) :=
  ap_mono (ap_add (k558 h) (mg0_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k560 (h : InAp s c) : Ap (100137828519 / 2 ^ 80 : ℝ) (108 : ℝ) (G.k560 s) (R.k560 c) :=
  ap_mono (ap_sub (Hm h) (k559 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_c (h : InAp s c) : Ap (20440614188 / 2 ^ 80 : ℝ) (26651262554386027027365888 / 2 ^ 80 : ℝ) (G.M0_c s) (R.M0_c c) :=
  ap_mono (ap_mul (k560 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k561 (h : InAp s c) : Ap (2147614720 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k561 s) (R.k561 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_0 (h : InAp s c) : Ap (438445556 / 2 ^ 80 : ℝ) (1974167596621187187212288 / 2 ^ 80 : ℝ) (G.M0_0 s) (R.M0_0 c) :=
  ap_mono (ap_mul (k561 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k562 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k562 s) (R.k562 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_1 (h : InAp s c) : Ap (7014493667 / 2 ^ 80 : ℝ) (7896670386484748748849152 / 2 ^ 80 : ℝ) (G.M0_1 s) (R.M0_1 c) :=
  ap_mono (ap_mul (k562 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k563 (h : InAp s c) : Ap (4295622664 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k563 s) (R.k563 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_2 (h : InAp s c) : Ap (876905841 / 2 ^ 80 : ℝ) (1974167596621187187212288 / 2 ^ 80 : ℝ) (G.M0_2 s) (R.M0_2 c) :=
  ap_mono (ap_mul (k563 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k564 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k564 s) (R.k564 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_3 (h : InAp s c) : Ap (2630532940 / 2 ^ 80 : ℝ) (3948335193242374374424576 / 2 ^ 80 : ℝ) (G.M0_3 s) (R.M0_3 c) :=
  ap_mono (ap_mul (k564 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k565 (h : InAp s c) : Ap (51545505880 / 2 ^ 80 : ℝ) (56 : ℝ) (G.k565 s) (R.k565 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_4 (h : InAp s c) : Ap (10521747865 / 2 ^ 80 : ℝ) (13819173176348310310486016 / 2 ^ 80 : ℝ) (G.M0_4 s) (R.M0_4 c) :=
  ap_mono (ap_mul (k565 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k566 (h : InAp s c) : Ap (47250014288 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k566 s) (R.k566 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_5 (h : InAp s c) : Ap (9644934315 / 2 ^ 80 : ℝ) (11845005579727123123273728 / 2 ^ 80 : ℝ) (G.M0_5 s) (R.M0_5 c) :=
  ap_mono (ap_mul (k566 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k567 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k567 s) (R.k567 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg0_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M0_6 (h : InAp s c) : Ap (7014493667 / 2 ^ 80 : ℝ) (7896670386484748748849152 / 2 ^ 80 : ℝ) (G.M0_6 s) (R.M0_6 c) :=
  ap_mono (ap_mul (k567 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k568 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027898635615616368640 / 2 ^ 80 : ℝ) (G.k568 s) (R.k568 c) :=
  ap_mono (ap_mul (er01 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k569 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027901053467255570432 / 2 ^ 80 : ℝ) (G.k569 s) (R.k569 c) :=
  ap_mono (ap_add (k568 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem Er0 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027901057865302081536 / 2 ^ 80 : ℝ) (G.Er0 s) (R.Er0 c) :=
  ap_mono (ap_add (k569 h) (dm) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_1 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.mg1_1 s) (R.mg1_1 c) :=
  ap_mono (ap_mul (k484 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_2 (h : InAp s c) : Ap (2147811332 / 2 ^ 80 : ℝ) (4 : ℝ) (G.mg1_2 s) (R.mg1_2 c) :=
  ap_mono (ap_mul (k486 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_3 (h : InAp s c) : Ap (6443302924 / 2 ^ 80 : ℝ) (8 : ℝ) (G.mg1_3 s) (R.mg1_3 c) :=
  ap_mono (ap_mul (k487 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_4 (h : InAp s c) : Ap (27920236588 / 2 ^ 80 : ℝ) (36 : ℝ) (G.mg1_4 s) (R.mg1_4 c) :=
  ap_mono (ap_mul (k488 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_5 (h : InAp s c) : Ap (23625007144 / 2 ^ 80 : ℝ) (24 : ℝ) (G.mg1_5 s) (R.mg1_5 c) :=
  ap_mono (ap_mul (k491 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg1_6 (h : InAp s c) : Ap (17181769756 / 2 ^ 80 : ℝ) (16 : ℝ) (G.mg1_6 s) (R.mg1_6 c) :=
  ap_mono (ap_mul (k492 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k570 (h : InAp s c) : Ap (19329581088 / 2 ^ 80 : ℝ) (20 : ℝ) (G.k570 s) (R.k570 c) :=
  ap_mono (ap_add (mg1_1 h) (mg1_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k571 (h : InAp s c) : Ap (25772884012 / 2 ^ 80 : ℝ) (28 : ℝ) (G.k571 s) (R.k571 c) :=
  ap_mono (ap_add (k570 h) (mg1_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k572 (h : InAp s c) : Ap (53693120600 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k572 s) (R.k572 c) :=
  ap_mono (ap_add (k571 h) (mg1_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k573 (h : InAp s c) : Ap (77318127744 / 2 ^ 80 : ℝ) (88 : ℝ) (G.k573 s) (R.k573 c) :=
  ap_mono (ap_add (k572 h) (mg1_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k574 (h : InAp s c) : Ap (94499897500 / 2 ^ 80 : ℝ) (104 : ℝ) (G.k574 s) (R.k574 c) :=
  ap_mono (ap_add (k573 h) (mg1_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k575 (h : InAp s c) : Ap (100943069351 / 2 ^ 80 : ℝ) (111 : ℝ) (G.k575 s) (R.k575 c) :=
  ap_mono (ap_sub (Km h) (k574 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_c (h : InAp s c) : Ap (20604983285 / 2 ^ 80 : ℝ) (27391575403118972222570496 / 2 ^ 80 : ℝ) (G.M1_c s) (R.M1_c c) :=
  ap_mono (ap_mul (k575 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k576 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k576 s) (R.k576 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_1 (h : InAp s c) : Ap (7014493667 / 2 ^ 80 : ℝ) (7896670386484748748849152 / 2 ^ 80 : ℝ) (G.M1_1 s) (R.M1_1 c) :=
  ap_mono (ap_mul (k576 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k577 (h : InAp s c) : Ap (4295622664 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k577 s) (R.k577 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_2 (h : InAp s c) : Ap (876905841 / 2 ^ 80 : ℝ) (1974167596621187187212288 / 2 ^ 80 : ℝ) (G.M1_2 s) (R.M1_2 c) :=
  ap_mono (ap_mul (k577 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k578 (h : InAp s c) : Ap (12886605848 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k578 s) (R.k578 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_3 (h : InAp s c) : Ap (2630532940 / 2 ^ 80 : ℝ) (3948335193242374374424576 / 2 ^ 80 : ℝ) (G.M1_3 s) (R.M1_3 c) :=
  ap_mono (ap_mul (k578 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k579 (h : InAp s c) : Ap (55840473176 / 2 ^ 80 : ℝ) (72 : ℝ) (G.k579 s) (R.k579 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_4 (h : InAp s c) : Ap (11398454393 / 2 ^ 80 : ℝ) (17767508369590684684910592 / 2 ^ 80 : ℝ) (G.M1_4 s) (R.M1_4 c) :=
  ap_mono (ap_mul (k579 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k580 (h : InAp s c) : Ap (47250014288 / 2 ^ 80 : ℝ) (48 : ℝ) (G.k580 s) (R.k580 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_5 (h : InAp s c) : Ap (9644934315 / 2 ^ 80 : ℝ) (11845005579727123123273728 / 2 ^ 80 : ℝ) (G.M1_5 s) (R.M1_5 c) :=
  ap_mono (ap_mul (k580 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k581 (h : InAp s c) : Ap (34363539512 / 2 ^ 80 : ℝ) (32 : ℝ) (G.k581 s) (R.k581 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg1_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M1_6 (h : InAp s c) : Ap (7014493667 / 2 ^ 80 : ℝ) (7896670386484748748849152 / 2 ^ 80 : ℝ) (G.M1_6 s) (R.M1_6 c) :=
  ap_mono (ap_mul (k581 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k582 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027898635615616368640 / 2 ^ 80 : ℝ) (G.k582 s) (R.k582 c) :=
  ap_mono (ap_mul (er01 h) (n24) (by norm_num)) (by norm_num) (by norm_num)
theorem k583 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027901053467255570432 / 2 ^ 80 : ℝ) (G.k583 s) (R.k583 c) :=
  ap_mono (ap_add (k582 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem Er1 (h : InAp s c) : Ap (105669 / 2 ^ 80 : ℝ) (59225027901057865302081536 / 2 ^ 80 : ℝ) (G.Er1 s) (R.Er1 c) :=
  ap_mono (ap_add (k583 h) (dm) (by norm_num)) (by norm_num) (by norm_num)
theorem mg2_0 (h : InAp s c) : Ap (4295557128 / 2 ^ 80 : ℝ) (8 : ℝ) (G.mg2_0 s) (R.mg2_0 c) :=
  ap_mono (ap_mul (k493 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg2_1 (h : InAp s c) : Ap (4295557128 / 2 ^ 80 : ℝ) (8 : ℝ) (G.mg2_1 s) (R.mg2_1 c) :=
  ap_mono (ap_mul (k494 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k584 (h : InAp s c) : Ap (8591114256 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k584 s) (R.k584 c) :=
  ap_mono (ap_add (mg2_0 h) (mg2_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k585 (h : InAp s c) : Ap (9664987154 / 2 ^ 80 : ℝ) (22566615299473077927804928 / 2 ^ 80 : ℝ) (G.k585 s) (R.k585 c) :=
  ap_mono (ap_sub (Rm h) (k584 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M2_c (h : InAp s c) : Ap (2416312325 / 2 ^ 80 : ℝ) (5641653824868269481951232 / 2 ^ 80 : ℝ) (G.M2_c s) (R.M2_c c) :=
  ap_mono (ap_mul (k585 h) (n16) (by norm_num)) (by norm_num) (by norm_num)
theorem k586 (h : InAp s c) : Ap (8591114256 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k586 s) (R.k586 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg2_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M2_0 (h : InAp s c) : Ap (2147844100 / 2 ^ 80 : ℝ) (4 : ℝ) (G.M2_0 s) (R.M2_0 c) :=
  ap_mono (ap_mul (k586 h) (n16) (by norm_num)) (by norm_num) (by norm_num)
theorem k587 (h : InAp s c) : Ap (8591114256 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k587 s) (R.k587 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg2_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M2_1 (h : InAp s c) : Ap (2147844100 / 2 ^ 80 : ℝ) (4 : ℝ) (G.M2_1 s) (R.M2_1 c) :=
  ap_mono (ap_mul (k587 h) (n16) (by norm_num)) (by norm_num) (by norm_num)
theorem k588 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k588 s) (R.k588 c) :=
  ap_mono (ap_mul (er2 h) (n16) (by norm_num)) (by norm_num) (by norm_num)
theorem k589 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (9671406559334885036851200 / 2 ^ 80 : ℝ) (G.k589 s) (R.k589 c) :=
  ap_mono (ap_add (k588 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem Er2 (h : InAp s c) : Ap (98304 / 2 ^ 80 : ℝ) (9671406559339283083362304 / 2 ^ 80 : ℝ) (G.Er2 s) (R.Er2 c) :=
  ap_mono (ap_add (k589 h) (dm) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_0 (h : InAp s c) : Ap (4295557128 / 2 ^ 80 : ℝ) (8 : ℝ) (G.mg3_0 s) (R.mg3_0 c) :=
  ap_mono (ap_mul (k495 h) (rl h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_1 (h : InAp s c) : Ap (549824300052 / 2 ^ 80 : ℝ) (256 : ℝ) (G.mg3_1 s) (R.mg3_1 c) :=
  ap_mono (ap_mul (k497 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_2 (h : InAp s c) : Ap (34364522568 / 2 ^ 80 : ℝ) (32 : ℝ) (G.mg3_2 s) (R.mg3_2 c) :=
  ap_mono (ap_mul (k500 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_3 (h : InAp s c) : Ap (206186283432 / 2 ^ 80 : ℝ) (128 : ℝ) (G.mg3_3 s) (R.mg3_3 c) :=
  ap_mono (ap_mul (k503 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_4 (h : InAp s c) : Ap (790375237128 / 2 ^ 80 : ℝ) (416 : ℝ) (G.mg3_4 s) (R.mg3_4 c) :=
  ap_mono (ap_mul (k505 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_5 (h : InAp s c) : Ap (824739694160 / 2 ^ 80 : ℝ) (448 : ℝ) (G.mg3_5 s) (R.mg3_5 c) :=
  ap_mono (ap_mul (k509 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg3_6 (h : InAp s c) : Ap (549824562200 / 2 ^ 80 : ℝ) (256 : ℝ) (G.mg3_6 s) (R.mg3_6 c) :=
  ap_mono (ap_mul (k512 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k590 (h : InAp s c) : Ap (554119857180 / 2 ^ 80 : ℝ) (264 : ℝ) (G.k590 s) (R.k590 c) :=
  ap_mono (ap_add (mg3_0 h) (mg3_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k591 (h : InAp s c) : Ap (588484379748 / 2 ^ 80 : ℝ) (296 : ℝ) (G.k591 s) (R.k591 c) :=
  ap_mono (ap_add (k590 h) (mg3_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k592 (h : InAp s c) : Ap (794670663180 / 2 ^ 80 : ℝ) (424 : ℝ) (G.k592 s) (R.k592 c) :=
  ap_mono (ap_add (k591 h) (mg3_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k593 (h : InAp s c) : Ap (1585045900308 / 2 ^ 80 : ℝ) (840 : ℝ) (G.k593 s) (R.k593 c) :=
  ap_mono (ap_add (k592 h) (mg3_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k594 (h : InAp s c) : Ap (2409785594468 / 2 ^ 80 : ℝ) (1288 : ℝ) (G.k594 s) (R.k594 c) :=
  ap_mono (ap_add (k593 h) (mg3_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k595 (h : InAp s c) : Ap (2959610156668 / 2 ^ 80 : ℝ) (1544 : ℝ) (G.k595 s) (R.k595 c) :=
  ap_mono (ap_add (k594 h) (mg3_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k596 (h : InAp s c) : Ap (3058943989566 / 2 ^ 80 : ℝ) (1597 : ℝ) (G.k596 s) (R.k596 c) :=
  ap_mono (ap_sub (Sm h) (k595 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_c (h : InAp s c) : Ap (441520599489 / 2 ^ 80 : ℝ) (278665978718379448890163200 / 2 ^ 80 : ℝ) (G.M3_c s) (R.M3_c c) :=
  ap_mono (ap_mul (k596 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k597 (h : InAp s c) : Ap (8591114256 / 2 ^ 80 : ℝ) (16 : ℝ) (G.k597 s) (R.k597 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_0 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_0 (h : InAp s c) : Ap (1240086069 / 2 ^ 80 : ℝ) (2791894589539180452249600 / 2 ^ 80 : ℝ) (G.M3_0 s) (R.M3_0 c) :=
  ap_mono (ap_mul (k597 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k598 (h : InAp s c) : Ap (1099648600104 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k598 s) (R.k598 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_1 (h : InAp s c) : Ap (158720669358 / 2 ^ 80 : ℝ) (89340626865253774471987200 / 2 ^ 80 : ℝ) (G.M3_1 s) (R.M3_1 c) :=
  ap_mono (ap_mul (k598 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k599 (h : InAp s c) : Ap (68729045136 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k599 s) (R.k599 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_2 (h : InAp s c) : Ap (9920248714 / 2 ^ 80 : ℝ) (11167578358156721808998400 / 2 ^ 80 : ℝ) (G.M3_2 s) (R.M3_2 c) :=
  ap_mono (ap_mul (k599 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k600 (h : InAp s c) : Ap (412372566864 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k600 s) (R.k600 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_3 (h : InAp s c) : Ap (59520918658 / 2 ^ 80 : ℝ) (44670313432626887235993600 / 2 ^ 80 : ℝ) (G.M3_3 s) (R.M3_3 c) :=
  ap_mono (ap_mul (k600 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k601 (h : InAp s c) : Ap (1580750474256 / 2 ^ 80 : ℝ) (832 : ℝ) (G.k601 s) (R.k601 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_4 (h : InAp s c) : Ap (228161743495 / 2 ^ 80 : ℝ) (145178518656037383516979200 / 2 ^ 80 : ℝ) (G.M3_4 s) (R.M3_4 c) :=
  ap_mono (ap_mul (k601 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k602 (h : InAp s c) : Ap (1649479388320 / 2 ^ 80 : ℝ) (896 : ℝ) (G.k602 s) (R.k602 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_5 (h : InAp s c) : Ap (238081907754 / 2 ^ 80 : ℝ) (156346097014194105325977600 / 2 ^ 80 : ℝ) (G.M3_5 s) (R.M3_5 c) :=
  ap_mono (ap_mul (k602 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k603 (h : InAp s c) : Ap (1099649124400 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k603 s) (R.k603 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg3_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M3_6 (h : InAp s c) : Ap (158720745033 / 2 ^ 80 : ℝ) (89340626865253774471987200 / 2 ^ 80 : ℝ) (G.M3_6 s) (R.M3_6 c) :=
  ap_mono (ap_mul (k603 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k604 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518656037383516979200 / 2 ^ 80 : ℝ) (G.k604 s) (R.k604 c) :=
  ap_mono (ap_mul (er34 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k605 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518658455235156180992 / 2 ^ 80 : ℝ) (G.k605 s) (R.k605 c) :=
  ap_mono (ap_add (k604 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem Er3 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518658459633202692096 / 2 ^ 80 : ℝ) (G.Er3 s) (R.Er3 c) :=
  ap_mono (ap_add (k605 h) (dm) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_1 (h : InAp s c) : Ap (549824300052 / 2 ^ 80 : ℝ) (256 : ℝ) (G.mg4_1 s) (R.mg4_1 c) :=
  ap_mono (ap_mul (k515 h) (rm h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_2 (h : InAp s c) : Ap (34364522568 / 2 ^ 80 : ℝ) (32 : ℝ) (G.mg4_2 s) (R.mg4_2 c) :=
  ap_mono (ap_mul (k518 h) (rp h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_3 (h : InAp s c) : Ap (206186283432 / 2 ^ 80 : ℝ) (128 : ℝ) (G.mg4_3 s) (R.mg4_3 c) :=
  ap_mono (ap_mul (k521 h) (rq h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_4 (h : InAp s c) : Ap (798966220312 / 2 ^ 80 : ℝ) (432 : ℝ) (G.mg4_4 s) (R.mg4_4 c) :=
  ap_mono (ap_mul (k522 h) (rx h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_5 (h : InAp s c) : Ap (833330677344 / 2 ^ 80 : ℝ) (464 : ℝ) (G.mg4_5 s) (R.mg4_5 c) :=
  ap_mono (ap_mul (k525 h) (rd h) (by norm_num)) (by norm_num) (by norm_num)
theorem mg4_6 (h : InAp s c) : Ap (549824562200 / 2 ^ 80 : ℝ) (256 : ℝ) (G.mg4_6 s) (R.mg4_6 c) :=
  ap_mono (ap_mul (k527 h) (rf h) (by norm_num)) (by norm_num) (by norm_num)
theorem k606 (h : InAp s c) : Ap (584188822620 / 2 ^ 80 : ℝ) (288 : ℝ) (G.k606 s) (R.k606 c) :=
  ap_mono (ap_add (mg4_1 h) (mg4_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k607 (h : InAp s c) : Ap (790375106052 / 2 ^ 80 : ℝ) (416 : ℝ) (G.k607 s) (R.k607 c) :=
  ap_mono (ap_add (k606 h) (mg4_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k608 (h : InAp s c) : Ap (1589341326364 / 2 ^ 80 : ℝ) (848 : ℝ) (G.k608 s) (R.k608 c) :=
  ap_mono (ap_add (k607 h) (mg4_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k609 (h : InAp s c) : Ap (2422672003708 / 2 ^ 80 : ℝ) (1312 : ℝ) (G.k609 s) (R.k609 c) :=
  ap_mono (ap_add (k608 h) (mg4_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k610 (h : InAp s c) : Ap (2972496565908 / 2 ^ 80 : ℝ) (1568 : ℝ) (G.k610 s) (R.k610 c) :=
  ap_mono (ap_add (k609 h) (mg4_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k611 (h : InAp s c) : Ap (3071293462357 / 2 ^ 80 : ℝ) (1620 : ℝ) (G.k611 s) (R.k611 c) :=
  ap_mono (ap_sub (Cm h) (k610 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_c (h : InAp s c) : Ap (443303092350 / 2 ^ 80 : ℝ) (282679327190842020790272000 / 2 ^ 80 : ℝ) (G.M4_c s) (R.M4_c c) :=
  ap_mono (ap_mul (k611 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k612 (h : InAp s c) : Ap (1099648600104 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k612 s) (R.k612 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_1 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_1 (h : InAp s c) : Ap (158720669358 / 2 ^ 80 : ℝ) (89340626865253774471987200 / 2 ^ 80 : ℝ) (G.M4_1 s) (R.M4_1 c) :=
  ap_mono (ap_mul (k612 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k613 (h : InAp s c) : Ap (68729045136 / 2 ^ 80 : ℝ) (64 : ℝ) (G.k613 s) (R.k613 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_2 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_2 (h : InAp s c) : Ap (9920248714 / 2 ^ 80 : ℝ) (11167578358156721808998400 / 2 ^ 80 : ℝ) (G.M4_2 s) (R.M4_2 c) :=
  ap_mono (ap_mul (k613 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k614 (h : InAp s c) : Ap (412372566864 / 2 ^ 80 : ℝ) (256 : ℝ) (G.k614 s) (R.k614 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_3 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_3 (h : InAp s c) : Ap (59520918658 / 2 ^ 80 : ℝ) (44670313432626887235993600 / 2 ^ 80 : ℝ) (G.M4_3 s) (R.M4_3 c) :=
  ap_mono (ap_mul (k614 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k615 (h : InAp s c) : Ap (1597932440624 / 2 ^ 80 : ℝ) (864 : ℝ) (G.k615 s) (R.k615 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_4 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_4 (h : InAp s c) : Ap (230641746722 / 2 ^ 80 : ℝ) (150762307835115744421478400 / 2 ^ 80 : ℝ) (G.M4_4 s) (R.M4_4 c) :=
  ap_mono (ap_mul (k615 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k616 (h : InAp s c) : Ap (1666661354688 / 2 ^ 80 : ℝ) (928 : ℝ) (G.k616 s) (R.k616 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_5 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_5 (h : InAp s c) : Ap (240561910981 / 2 ^ 80 : ℝ) (161929886193272466230476800 / 2 ^ 80 : ℝ) (G.M4_5 s) (R.M4_5 c) :=
  ap_mono (ap_mul (k616 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k617 (h : InAp s c) : Ap (1099649124400 / 2 ^ 80 : ℝ) (512 : ℝ) (G.k617 s) (R.k617 c) :=
  ap_mono (ap_smul 2 (by norm_num) (mg4_6 h) (by norm_num)) (by norm_num) (by norm_num)
theorem M4_6 (h : InAp s c) : Ap (158720745033 / 2 ^ 80 : ℝ) (89340626865253774471987200 / 2 ^ 80 : ℝ) (G.M4_6 s) (R.M4_6 c) :=
  ap_mono (ap_mul (k617 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k618 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518656037383516979200 / 2 ^ 80 : ℝ) (G.k618 s) (R.k618 c) :=
  ap_mono (ap_mul (er34 h) (n48) (by norm_num)) (by norm_num) (by norm_num)
theorem k619 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518658455235156180992 / 2 ^ 80 : ℝ) (G.k619 s) (R.k619 c) :=
  ap_mono (ap_add (k618 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem Er4 (h : InAp s c) : Ap (160130 / 2 ^ 80 : ℝ) (145178518658459633202692096 / 2 ^ 80 : ℝ) (G.Er4 s) (R.Er4 c) :=
  ap_mono (ap_add (k619 h) (dm) (by norm_num)) (by norm_num) (by norm_num)
theorem k620 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k620 s) (R.k620 c) :=
  ap_mono (ap_mul (cl h) (chl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k621 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k621 s) (R.k621 c) :=
  ap_mono (ap_mul (sl h) (shl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k622 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k622 s) (R.k622 c) :=
  ap_mono (ap_sub (k620 h) (k621 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k623 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k623 s) (R.k623 c) :=
  ap_mono (ap_sub (k622 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem lol (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.lol s) (R.lol c) :=
  ap_mono (ap_sub (k623 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k624 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k624 s) (R.k624 c) :=
  ap_mono (ap_add (k620 h) (k621 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k625 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k625 s) (R.k625 c) :=
  ap_mono (ap_add (k624 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem hil (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.hil s) (R.hil c) :=
  ap_mono (ap_add (k625 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k626 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k626 s) (R.k626 c) :=
  ap_mono (ap_mul (cm h) (chm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k627 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k627 s) (R.k627 c) :=
  ap_mono (ap_mul (sm h) (shm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k628 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k628 s) (R.k628 c) :=
  ap_mono (ap_sub (k626 h) (k627 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k629 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k629 s) (R.k629 c) :=
  ap_mono (ap_sub (k628 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem lom (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.lom s) (R.lom c) :=
  ap_mono (ap_sub (k629 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k630 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k630 s) (R.k630 c) :=
  ap_mono (ap_add (k626 h) (k627 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k631 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k631 s) (R.k631 c) :=
  ap_mono (ap_add (k630 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem him (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.him s) (R.him c) :=
  ap_mono (ap_add (k631 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k632 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k632 s) (R.k632 c) :=
  ap_mono (ap_mul (cp h) (chp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k633 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k633 s) (R.k633 c) :=
  ap_mono (ap_mul (sp h) (shp h) (by norm_num)) (by norm_num) (by norm_num)
theorem k634 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k634 s) (R.k634 c) :=
  ap_mono (ap_sub (k632 h) (k633 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k635 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k635 s) (R.k635 c) :=
  ap_mono (ap_sub (k634 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem lop (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.lop s) (R.lop c) :=
  ap_mono (ap_sub (k635 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k636 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k636 s) (R.k636 c) :=
  ap_mono (ap_add (k632 h) (k633 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k637 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k637 s) (R.k637 c) :=
  ap_mono (ap_add (k636 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem hip (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.hip s) (R.hip c) :=
  ap_mono (ap_add (k637 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k638 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k638 s) (R.k638 c) :=
  ap_mono (ap_mul (cq h) (chq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k639 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k639 s) (R.k639 c) :=
  ap_mono (ap_mul (sq h) (shq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k640 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k640 s) (R.k640 c) :=
  ap_mono (ap_sub (k638 h) (k639 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k641 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k641 s) (R.k641 c) :=
  ap_mono (ap_sub (k640 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem loq (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.loq s) (R.loq c) :=
  ap_mono (ap_sub (k641 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k642 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k642 s) (R.k642 c) :=
  ap_mono (ap_add (k638 h) (k639 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k643 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641647109988614144 / 2 ^ 80 : ℝ) (G.k643 s) (R.k643 c) :=
  ap_mono (ap_add (k642 h) (eps) (by norm_num)) (by norm_num) (by norm_num)
theorem hiq (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851641651508035125248 / 2 ^ 80 : ℝ) (G.hiq s) (R.hiq c) :=
  ap_mono (ap_add (k643 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k644 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k644 s) (R.k644 c) :=
  ap_mono (ap_mul (cl h) (chl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k645 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k645 s) (R.k645 c) :=
  ap_mono (ap_mul (sl h) (shl h) (by norm_num)) (by norm_num) (by norm_num)
theorem k646 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k646 s) (R.k646 c) :=
  ap_mono (ap_sub (k644 h) (k645 h) (by norm_num)) (by norm_num) (by norm_num)
theorem spA1 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851639233656395923456 / 2 ^ 80 : ℝ) (G.spA1 s) (R.spA1 c) :=
  ap_mono (ap_sub (k646 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k647 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k647 s) (R.k647 c) :=
  ap_mono (ap_mul (cp h) (cx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k648 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k648 s) (R.k648 c) :=
  ap_mono (ap_mul (sp h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem cpx (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cpx s) (R.cpx c) :=
  ap_mono (ap_add (k647 h) (k648 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k649 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k649 s) (R.k649 c) :=
  ap_mono (ap_mul (sp h) (cx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k650 (h : InAp s c) : Ap (536936449 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k650 s) (R.k650 c) :=
  ap_mono (ap_mul (cp h) (sx h) (by norm_num)) (by norm_num) (by norm_num)
theorem spx (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.spx s) (R.spx c) :=
  ap_mono (ap_sub (k649 h) (k650 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k651 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k651 s) (R.k651 c) :=
  ap_mono (ap_mul (chp h) (chx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k652 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k652 s) (R.k652 c) :=
  ap_mono (ap_mul (shp h) (shx h) (by norm_num)) (by norm_num) (by norm_num)
theorem cPX (h : InAp s c) : Ap (393218 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cPX s) (R.cPX c) :=
  ap_mono (ap_sub (k651 h) (k652 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k653 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k653 s) (R.k653 c) :=
  ap_mono (ap_mul (shp h) (chx h) (by norm_num)) (by norm_num) (by norm_num)
theorem k654 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k654 s) (R.k654 c) :=
  ap_mono (ap_mul (chp h) (shx h) (by norm_num)) (by norm_num) (by norm_num)
theorem sPX (h : InAp s c) : Ap (393218 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sPX s) (R.sPX c) :=
  ap_mono (ap_add (k653 h) (k654 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k655 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k655 s) (R.k655 c) :=
  ap_mono (ap_mul (cpx h) (cPX h) (by norm_num)) (by norm_num) (by norm_num)
theorem k656 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k656 s) (R.k656 c) :=
  ap_mono (ap_mul (spx h) (sPX h) (by norm_num)) (by norm_num) (by norm_num)
theorem k657 (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k657 s) (R.k657 c) :=
  ap_mono (ap_sub (k655 h) (k656 h) (by norm_num)) (by norm_num) (by norm_num)
theorem spA2 (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (9671406556921431444160512 / 2 ^ 80 : ℝ) (G.spA2 s) (R.spA2 c) :=
  ap_mono (ap_sub (k657 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k658 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k658 s) (R.k658 c) :=
  ap_mono (ap_mul (cm h) (chm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k659 (h : InAp s c) : Ap (268566529 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k659 s) (R.k659 c) :=
  ap_mono (ap_mul (sm h) (shm h) (by norm_num)) (by norm_num) (by norm_num)
theorem k660 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k660 s) (R.k660 c) :=
  ap_mono (ap_sub (k658 h) (k659 h) (by norm_num)) (by norm_num) (by norm_num)
theorem spB1 (h : InAp s c) : Ap (537133058 / 2 ^ 80 : ℝ) (2417851639233656395923456 / 2 ^ 80 : ℝ) (G.spB1 s) (R.spB1 c) :=
  ap_mono (ap_sub (k660 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k661 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k661 s) (R.k661 c) :=
  ap_mono (ap_mul (chf h) (chq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k662 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k662 s) (R.k662 c) :=
  ap_mono (ap_mul (shf h) (shq h) (by norm_num)) (by norm_num) (by norm_num)
theorem cFQ (h : InAp s c) : Ap (393218 / 2 ^ 80 : ℝ) (2 : ℝ) (G.cFQ s) (R.cFQ c) :=
  ap_mono (ap_sub (k661 h) (k662 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k663 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k663 s) (R.k663 c) :=
  ap_mono (ap_mul (shf h) (chq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k664 (h : InAp s c) : Ap (196609 / 2 ^ 80 : ℝ) (1 : ℝ) (G.k664 s) (R.k664 c) :=
  ap_mono (ap_mul (chf h) (shq h) (by norm_num)) (by norm_num) (by norm_num)
theorem sFQ (h : InAp s c) : Ap (393218 / 2 ^ 80 : ℝ) (2 : ℝ) (G.sFQ s) (R.sFQ c) :=
  ap_mono (ap_add (k663 h) (k664 h) (by norm_num)) (by norm_num) (by norm_num)
theorem k665 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k665 s) (R.k665 c) :=
  ap_mono (ap_mul (cfmq h) (cFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k666 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k666 s) (R.k666 c) :=
  ap_mono (ap_abs (sfmq h)) (by norm_num) (by norm_num)
theorem k667 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k667 s) (R.k667 c) :=
  ap_mono (ap_mul (k666 h) (sFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k668 (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k668 s) (R.k668 c) :=
  ap_mono (ap_sub (k665 h) (k667 h) (by norm_num)) (by norm_num) (by norm_num)
theorem spB2P (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (9671406556921431444160512 / 2 ^ 80 : ℝ) (G.spB2P s) (R.spB2P c) :=
  ap_mono (ap_sub (k668 h) (dc) (by norm_num)) (by norm_num) (by norm_num)
theorem k669 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k669 s) (R.k669 c) :=
  ap_mono (ap_neg (sfpq h) (by norm_num)) (by norm_num) (by norm_num)
theorem k670 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k670 s) (R.k670 c) :=
  ap_mono (ap_mul (cfpq h) (cFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k671 (h : InAp s c) : Ap (1073872898 / 2 ^ 80 : ℝ) (2 : ℝ) (G.k671 s) (R.k671 c) :=
  ap_mono (ap_abs (k669 h)) (by norm_num) (by norm_num)
theorem k672 (h : InAp s c) : Ap (2148597769 / 2 ^ 80 : ℝ) (4 : ℝ) (G.k672 s) (R.k672 c) :=
  ap_mono (ap_mul (k671 h) (sFQ h) (by norm_num)) (by norm_num) (by norm_num)
theorem k673 (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (8 : ℝ) (G.k673 s) (R.k673 c) :=
  ap_mono (ap_sub (k670 h) (k672 h) (by norm_num)) (by norm_num) (by norm_num)
theorem spB2N (h : InAp s c) : Ap (4297195538 / 2 ^ 80 : ℝ) (9671406556921431444160512 / 2 ^ 80 : ℝ) (G.spB2N s) (R.spB2N c) :=
  ap_mono (ap_sub (k673 h) (dc) (by norm_num)) (by norm_num) (by norm_num)

end Sphere.Work.M723.A

