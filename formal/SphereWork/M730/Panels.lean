import SphereWork.M730.Program

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
One panel is a closed interval of reference heights and an interval of
integer exponents. A last exponent of zero means that there is no upper
bound. The last two modes use only the sixteen edges in rows A and B.
-/

inductive Mode
  | run
  | floor
  | cold
  | near
  | high
  | far
  | start
  | lower
  deriving DecidableEq

def Mode.zone : Mode → Zone
  | .run | .floor | .start => .core
  | .cold | .lower => .low
  | .near => .near
  | .high => .high
  | .far => .far

def Mode.short : Mode → Bool
  | .start | .lower => true
  | _ => false

def Mode.nonpos : Mode → Bool
  | .lower | .near | .cold => true
  | _ => false

def Mode.degree (m : Mode) (n : ℕ) := if m.short then 49 else n

structure Region (m : Mode) (g : Chart) (v : ℝ) (n : ℕ) : Prop where
  valid : g.Valid
  pos : g.Pos
  chosen : g.Chosen v
  out : NotMid g
  zone : g.InZone v m.zone
  run : m = .run → 0.265 < v
  cold : m = .cold → g.t ≤ 0.5
  start : m.short = true → n = 50

structure Panel where
  lo : ℕ
  hi : ℕ
  a : ℕ
  b : ℕ

def natFr (n : ℕ) := Fr.int n
def val5 (n : ℕ) := dec 5 n
def fix5 (n : ℕ) := Fr.fixed 5 n

@[simp] theorem natFr_val (n : ℕ) : (natFr n).val = n := by simp [natFr]
@[simp] theorem fix5_val (n : ℕ) : (fix5 n).val = val5 n := Fr.vfixed _ _
theorem val5_mono : Monotone val5 := by
  intro a b h
  unfold val5 dec
  gcongr

namespace Panel
variable (p : Panel)

structure Contains (v : ℝ) (n : ℕ) : Prop where
  vlo : val5 p.lo ≤ v
  vhi : v ≤ val5 p.hi
  nlo : p.a ≤ n
  nhi : p.b = 0 ∨ n ≤ p.b

def okay := decide (26500 ≤ p.lo ∧ p.hi ≤ 33334 ∧ 5 ≤ p.a)
def mid (m : Mode) := decide (m.zone = .core ∧ p.hi ≤ 29800)

/-- Test a proposed interval of t. The first condition uses the relation
between t² and the height. The other four cases use the endpoint bands. -/
def hits (m : Mode) (k : Key) : Bool :=
  let l := Fr.fixed 5 k.tm - Fr.fixed 5 k.tr
  let h := Fr.fixed 5 k.tm + Fr.fixed 5 k.tr
  match m with
  | .run | .floor | .start =>
    decide (l^2 + 382/100000 ≤ fix5 p.lo ∧ fix5 p.hi + 35/10000 ≤ h^2 ∧ 0 ≤ h)
  | .cold => decide (l ≤ 4535/10000 ∧ 1/2 ≤ h)
  | .near => decide (l ≤ 1/2 ∧ 515/1000 ≤ h)
  | .lower => decide (l ≤ 4535/10000 ∧ 515/1000 ≤ h)
  | .high => decide (l ≤ 574/1000 ∧ 591/1000 ≤ h)
  | .far => decide (l ≤ 574/1000 ∧ 6265/10000 ≤ h)

variable {p} {m : Mode} {k : Key} {g : Chart} {v : ℝ} {n : ℕ}

theorem t_core (hg : g.Valid) (hz : g.InZone v .core) (hp : p.Contains v n)
    (ht : p.hits .run k = true) : k.covers g := by
  norm_num [hits,Fr.le_val] at ht
  obtain ⟨lo,hi⟩ := hg.core_t hz
  unfold Key.covers
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith only [ht.1,hg.t_range.1,h,lo,hp.vlo]
  · by_contra! h
    nlinarith only [ht.2.1,ht.2.2,h,hi,hp.vhi]

theorem t_hit (hc : Region m g v n) (hp : p.Contains v n)
    (ht : p.hits m k = true) : k.covers g := by
  have hg := hc.valid
  have hz := hc.zone
  have low (he : v = 0.265) (hl : g.H ≤ v) : g.t ≤ 0.515 := by
    by_contra! h
    nlinarith only [he,hl,h,hg.H_lo]
  have high (he : v = 1/3) (hl : 0 ≤ g.H-v) : 0.574 ≤ g.t := by
    by_contra! h
    nlinarith only [he,hl,h,hg.H_gap,hg.t_range.1]
  have h₀ : 0 ≤ g.cut₀ := by unfold Chart.cut₀; positivity
  cases m with
  | run | floor | start => exact t_core hg hz hp ht
  | cold =>
    norm_num [hits,Fr.le_val] at ht
    rw [Key.covers,abs_le]
    constructor <;> linarith only [ht.1,ht.2,hg.t_range.1,hc.cold rfl]
  | near =>
    obtain ⟨e,h,t⟩ := hz
    norm_num [hits,Fr.le_val] at ht
    rw [Key.covers,abs_le]
    constructor <;> linarith only [ht.1,ht.2,t,low e h]
  | lower =>
    obtain ⟨e,h⟩ := hz
    norm_num [hits,Fr.le_val] at ht
    rw [Key.covers,abs_le]
    constructor <;> linarith only [ht.1,ht.2,hg.t_range.1,low e h]
  | high =>
    obtain ⟨e,h,t⟩ := hz
    norm_num [hits,Fr.le_val] at ht
    rw [Key.covers,abs_le]
    have hu : g.t ≤ 0.591 := by
      by_contra! h'
      nlinarith only [e,t,hg.H_lo,h']
    constructor <;> linarith only [ht.1,ht.2,hu,high e (h₀.trans h)]
  | far =>
    obtain ⟨e,h⟩ := hz
    norm_num [hits,Fr.le_val] at ht
    rw [Key.covers,abs_le]
    have hl := high e (by linarith only [h,h₀])
    constructor <;> linarith only [ht.1,ht.2,hg.t_range.2,hl]

theorem mid_hit (hc : Region m g v n) (hp : p.Contains v n)
    (ht : p.mid m = true) : g.t ∈ Icc 0.511 0.55 := by
  obtain ⟨hm,hw⟩ := of_decide_eq_true ht
  have hz := hc.zone
  rw [hm] at hz
  exact coreMid hc.valid hc.chosen.band hz
    ((hp.vhi.trans (val5_mono hw)).trans (by norm_num [val5,dec]))

structure Good (p : Panel) (v : ℝ) (n : ℕ) : Prop extends p.Contains v n where
  lo : 0.265 ≤ val5 p.lo
  hi : val5 p.hi ≤ 0.33334
  a : 5 ≤ p.a

theorem good (hp : p.Contains v n) (h : p.okay = true) : p.Good v n := by
  obtain ⟨l,u,a⟩ := of_decide_eq_true h
  exact ⟨hp,le_trans (by norm_num [val5,dec]) (val5_mono l),
    (val5_mono u).trans (by norm_num [val5,dec]),a⟩

end Panel

end MatrixBound

end Sphere.Proofs.M730Work
