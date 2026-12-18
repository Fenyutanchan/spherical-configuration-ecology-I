import SphereWork.M730.Prices

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


structure Model where
  m : Mode
  p : Panel
  w : Fr

namespace Model
variable (b : Model)

structure Ready (g : Chart) (v : ℝ) (n : ℕ) : Prop where
  reg : Region b.m g v n
  good : b.p.Good v n
  blend : b.w.val ∈ Icc (0:ℝ) 1

def z := b.m.zone.levels
def ah := b.p.ak b.z.a₁
def az := b.p.ak b.z.a₂
def aj := b.p.ak b.z.a₂₃
def ay := b.p.ak b.z.a
def bv := b.p.bk b.w b.z.b₁ b.z.b₀
def bb := b.p.bk b.w b.z.b b.z.b₀
def cv := b.p.ck b.z.c₁
def cy := b.p.ck b.z.c

def sl := b.p.slo b.m
def sh := b.p.shi b.m
def th := b.p.thi b.m

def lin (r : ℝ) :=
  if b.m.nonpos then 1 - 1.70710*r + 2*b.sh.val
  else 1 - 1.70711*r + 2*b.sl.val - 0.2929*b.th.val

def P (r : ℤ) : Fr :=
  if b.m.nonpos then 1 - Fr.fixed 5 170710 * Fr.fixed 12 r + 2*b.sh
  else 1 - Fr.fixed 5 170711 * Fr.fixed 12 r + 2*b.sl - Fr.fixed 4 2929 * b.th

theorem P_eq (r : ℤ) : (b.P r).val = b.lin (dec 12 r) := by
  unfold P lin
  split <;> norm_num [dec]

def Aterm (g : Chart) := g.Aweight b.ah.val b.az.val b.aj.val b.ay.val
def Bterm (g : Chart) := g.B0 - g.Q + b.bv.val*g.VB + b.bb.val*g.db^2
def Cterm (g : Chart) :=
  g.h^2/2 + g.k^2 + g.l^2 + b.cv.val*(2*g.dc^2) + b.cy.val*g.dy^2

def line (g : Chart) (v : ℝ) (n : ℕ) (r : ℝ) :=
  g.evalA v (b.m.degree n) - g.L + r*b.Bterm g +
    b.sl.val*b.Cterm g - b.sh.val*g.d^2 + b.lin r * (g.H-v)

variable {b} {g : Chart} {v : ℝ} {n : ℕ}

theorem Ready.band (h : b.Ready g v n) : Band v := h.reg.chosen.band

theorem Ready.sl_ge (h : b.Ready g v n) : 0 ≤ b.sl.val :=
  (Panel.s_bounds b.m h.good h.band).1

theorem Ready.bv_ge (h : b.Ready g v n) : 0 ≤ b.bv.val :=
  Panel.bk_ge h.good h.band h.blend _ _

theorem Ready.bb_ge (h : b.Ready g v n) : 0 ≤ b.bb.val :=
  Panel.bk_ge h.good h.band h.blend _ _

theorem Ready.B_ge (h : b.Ready g v n) : g.B0-g.Q ≤ b.Bterm g := by
  have hv : 0 ≤ g.VB := by unfold Chart.VB; positivity
  exact le_trans (le_add_of_nonneg_right (mul_nonneg h.bv_ge hv))
    (le_add_of_nonneg_right (mul_nonneg h.bb_ge (sq_nonneg _)))

theorem Ready.C_ge (h : b.Ready g v n) : 0 ≤ b.Cterm g := by
  have hv : 0 ≤ b.cv.val := Panel.ck_ge h.good h.band _
  have hy : 0 ≤ b.cy.val := Panel.ck_ge h.good h.band _
  unfold Cterm
  positivity

theorem Ready.deg (h : b.Ready g v n) : 2 ≤ b.m.degree n :=
  (Panel.ha h.good).trans (Panel.le_degree b.m h.good).1

theorem Ready.sign (h : b.Ready g v n) :
    if b.m.nonpos then g.H-v ≤ 0 else 0 ≤ g.H-v := by
  have hz := h.reg.zone
  have h₀ : 0 ≤ g.cut₀ := by unfold Chart.cut₀; positivity
  generalize b.m = m at hz ⊢
  cases m <;> simp [Mode.nonpos, Mode.zone, Chart.InZone] at hz ⊢ <;>
    rcases hz with ⟨hx,hy⟩ <;> linarith

theorem Ready.A (h : b.Ready g v n) : b.Aterm g ≤ g.evalA v (b.m.degree n) := by
  have ha := Chart.ac_ratios h.reg.valid h.band h.reg.zone
  have h₀ := Chart.curveA h.reg.valid h.band h.reg.pos ha
    (Panel.ha h.good) (Panel.le_degree b.m h.good).1
  refine le_trans ?_ h₀
  unfold Aterm Chart.Aweight ah az aj ay z
  gcongr <;> apply Panel.ak_le h.good h.band

theorem Ready.B (h : b.Ready g v n) :
    b.Bterm g - (1+q)*(g.H-v) ≤ g.blockB (gain (b.m.degree n) (baseB v)) := by
  have hb := Chart.b_ratios h.reg.valid h.band h.reg.zone
  have h₀ := Chart.curveB h.band h.reg.pos hb
    (Panel.hb h.good) (Panel.le_degree b.m h.good).2.1 h.blend
  have h₁ := mul_le_mul_of_nonneg_right (Panel.bk_le h.good h.band h.blend b.z.b₁ b.z.b₀)
    (by unfold Chart.VB; positivity : 0 ≤ g.VB)
  have h₂ := mul_le_mul_of_nonneg_right (Panel.bk_le h.good h.band h.blend b.z.b b.z.b₀)
    (sq_nonneg g.db)
  rw [Chart.meanB h.reg.valid] at h₀
  unfold Bterm bv bb z
  unfold baseB at h₀
  unfold z baseB at h₁ h₂
  unfold baseB
  linear_combination h₀ + h₁ + h₂

theorem Ready.C (h : b.Ready g v n) :
    b.Cterm g - g.d^2 + 2*(g.H-v) ≤ g.blockC (gain (b.m.degree n) (baseC v)) := by
  have hc := Chart.ac_ratios h.reg.valid h.band h.reg.zone
  have h₀ := Chart.curveC h.band h.reg.pos hc
    (Panel.hc h.good) (Panel.le_degree b.m h.good).2.2
  have h₁ := mul_le_mul_of_nonneg_right (Panel.ck_le h.good h.band b.z.c₁)
    (by positivity : 0 ≤ 2*g.dc^2)
  have h₂ := mul_le_mul_of_nonneg_right (Panel.ck_le h.good h.band b.z.c)
    (sq_nonneg g.dy)
  rw [Chart.meanC] at h₀
  unfold Cterm cv cy z
  unfold baseC Chart.C0 at h₀
  unfold z baseC at h₁ h₂
  unfold baseC
  linear_combination h₀ + h₁ + h₂

theorem Ready.D (h : b.Ready g v n) :
    -(1-q)*(g.H-v) ≤ g.blockD (gain (b.m.degree n) (baseD v)) := by
  have h₀ := Chart.curveD h.band h.reg.pos (by have := h.deg; omega : 1 ≤ b.m.degree n)
  rw [Chart.meanD h.reg.valid] at h₀
  unfold baseD at h₀ ⊢
  linear_combination h₀ + Chart.Q_lower g

end Model

end MatrixBound

end Sphere.Proofs.M730Work
