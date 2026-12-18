import SphereWork.M730.Cuts

noncomputable section
namespace Sphere.Proofs.M730Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound


/-!
A direct comparison uses one vector of nonnegative multipliers. For large
powers we can use the inverse estimate on successive intervals of the
A-row excess. Their endpoints are in billionths. A triple consists of one
comparison for each alternative of the fixed point inequality.
-/

inductive ProofData
  | direct (w : List ℕ)
  | chain (ws : List (ℕ × List ℕ))

inductive EndData
  | one (kind : Rule) (w : List ℕ)
  | three (u v w : ProofData)

structure Certificate where
  key : Key
  factor : ℕ
  left : EndData
  right : EndData

def stepVal (i : ℕ) := Fr.fixed 9 i

namespace Model
variable (b : Model) (k : Key) (r : ℤ) (e : EEst)

def test (a : AEst) (w : List ℕ) := (b.target r e a).check k (b.p.mid b.m) w

def track : ℕ → List (ℕ × List ℕ) → Bool
  | i, [] => decide (16000000 ≤ i)
  | i, (j,w)::ts =>
    b.test k r e (b.inverse (stepVal i) (stepVal j)) w && track j ts

def branch : ProofData → Bool
  | .direct w => b.test k r e b.basicA w
  | .chain ws => decide (Fr.fixed 12 r ≤ 8/10 ∧ b.sh ≤ 1/2) && b.track k r e 0 ws

def endpoint : EndData → Bool
  | .one kind w => b.enabled r kind && b.test k r (b.part r kind) b.basicA w
  | .three u v w =>
    decide (b.m = .run ∧ 0 ≤ b.P r) &&
    b.branch k r (EEst.flat (b.P r)) u &&
    b.branch k r (EEst.tilted (b.P r) (fix5 b.p.lo)) v &&
    b.branch k r (EEst.star (b.P r) (fix5 b.p.lo)) w

structure Known (g : Chart) (v : ℝ) (n : ℕ) : Prop where
  ready : b.Ready g v n
  fit : k.Fits g
  radius : k.Radius g
  rnn : 0 ≤ dec 12 r

variable {b k r e} {g : Chart} {v : ℝ} {n : ℕ}

theorem track_ok (h : b.Known k r g v n) (hm : b.m = .run)
    (he : b.Active r g v e) (hs : g.evalA v n < 0.016)
    {i : ℕ} (hl : (stepVal i).val ≤ g.evalA v n) {ts : List (ℕ × List ℕ)}
    (ht : b.track k r e i ts = true) : 0 ≤ b.line g v n (dec 12 r) := by
  induction ts generalizing i with
  | nil =>
    have hi : 16000000 ≤ i := of_decide_eq_true ht
    have hx : 0.016 ≤ (stepVal i).val := by
      have hc : (16000000:ℝ) ≤ i := by exact_mod_cast hi
      norm_num [stepVal,dec]
      linarith
    exact (hs.not_ge (hx.trans hl)).elim
  | cons t ts ih =>
    obtain ⟨j,w⟩ := t
    rw [track,Bool.and_eq_true] at ht
    rcases le_total (g.evalA v n) (stepVal j).val with hu|hu
    · have h₀ : 0 ≤ (stepVal i).val := by rw [stepVal,Fr.vfixed]; unfold dec; positivity
      exact from_target h.ready h.fit h.radius h.rnn he (inv_used h.ready hm h₀ hl hu) ht.1
    · exact ih hu ht.2

theorem branch_ok (h : b.Known k r g v n) (hm : b.m = .run) (hp : 0 ≤ (b.P r).val)
    (he : b.Active r g v e) {d : ProofData} (hd : b.branch k r e d = true) :
    0 ≤ b.line g v n (dec 12 r) := by
  cases d with
  | direct w => exact from_target h.ready h.fit h.radius h.rnn he (basic_used h.ready) hd
  | chain ws =>
    simp only [branch,Bool.and_eq_true,decide_eq_true_eq,Fr.le_val,Fr.vfixed] at hd
    have hr : dec 12 r ≤ 0.8 := by
      have hx := hd.1.1
      norm_num at hx
      linarith
    have hs : b.sh.val ≤ 0.5 := by
      have hx := hd.1.2
      norm_num at hx
      linarith
    rcases lt_or_ge (g.evalA v n) 0.016 with hl|hl
    · have hn := h.ready.good.a.trans h.ready.good.nlo
      refine track_ok h hm he hl ?_ hd.2
      simpa [stepVal,dec] using (Chart.evalA_nonneg h.ready.band h.ready.reg.pos
        (by omega : 1 ≤ n))
    · exact large h.ready hm h.rnn hr hs hp hl

theorem endpoint_ok (h : b.Known k r g v n)
    {d : EndData} (hd : b.endpoint k r d = true) : 0 ≤ b.line g v n (dec 12 r) := by
  cases d with
  | one kind w =>
    rw [endpoint,Bool.and_eq_true] at hd
    exact from_target h.ready h.fit h.radius h.rnn (active_single h.ready hd.1)
      (basic_used h.ready) hd.2
  | three u t w =>
    simp only [endpoint,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨⟨⟨⟨hm,hp⟩,hu⟩,ht⟩,hw⟩ := hd
    norm_num [Fr.le_val] at hp
    rcases active_three h.ready hm hp with he|he|he
    · exact branch_ok h hm hp he hu
    · exact branch_ok h hm hp he ht
    · exact branch_ok h hm hp he hw

def pairCheck (model : Model) (k : Key) (l u : EndData) :=
  model.endpoint k model.p.rlo l && model.endpoint k model.p.rhi u

theorem pair_sound (hv : b.Ready g v n) (hf : k.Fits g) (ha : k.Radius g)
    {l u : EndData} (ht : b.pairCheck k l u = true) : 0 ≤ score g b.m v n := by
  rw [pairCheck,Bool.and_eq_true] at ht
  have h₁ := Panel.r_bounds hv.good hv.band
  exact Model.interpolate hv
    (Model.endpoint_ok (b := b) (k := k) (r := b.p.rlo) (d := l)
      ⟨hv,hf,ha,h₁.1⟩ ht.1)
    (Model.endpoint_ok (b := b) (k := k) (r := b.p.rhi) (d := u)
      ⟨hv,hf,ha,(h₁.1.trans h₁.2.1).trans h₁.2.2⟩ ht.2)

end Model

namespace Certificate

def model (c : Certificate) (m : Mode) (p : Panel) : Model :=
  ⟨m,p,Fr.fixed 8 c.factor⟩

def check (c : Certificate) (m : Mode) (p : Panel) : Bool :=
  p.okay && p.hits m c.key && c.key.basic && c.key.radial &&
    decide (c.factor ≤ 100000000) &&
    (c.model m p).pairCheck c.key c.left c.right

private theorem acceptParts {m : Mode} {p : Panel} {g : Chart} {v : ℝ} {n : ℕ} {c : Certificate}
    (hr : Region m g v n) (hp : p.Contains v n)
    (ho : p.okay = true) (ht : p.hits m c.key = true)
    (hb : c.key.basic = true) (hd : c.key.radial = true)
    (hw : c.factor ≤ 100000000)
    (htest : (c.model m p).pairCheck c.key c.left c.right = true) :
    0 ≤ score g m v n := by
  have hf := Key.fit hr.valid hb (Panel.t_hit hr hp ht)
  have ha := Key.radius hr.valid hf hd
  have hg := Panel.good hp ho
  have hv : (c.model m p).Ready g v n := by
    refine ⟨hr,hg,?_⟩
    have hx : (c.factor:ℝ) ≤ 100000000 := by exact_mod_cast hw
    change (Fr.fixed 8 c.factor).val ∈ _
    rw [Fr.vfixed]
    unfold dec
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith only [hx]
  have hresult := Model.pair_sound (b := c.model m p) (k := c.key)
    (g := g) (v := v) (n := n) (l := c.left) (u := c.right) hv hf ha htest
  exact hresult

private theorem split_check {a b c d e f : Bool}
    (h : (a && b && c && d && e && f) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by
  simpa only [Bool.and_eq_true, and_assoc] using h

theorem sound {m : Mode} {p : Panel} {g : Chart} {v : ℝ} {n : ℕ} {c : Certificate}
    (hr : Region m g v n) (hp : p.Contains v n)
    (hc : c.check m p = true) : 0 ≤ score g m v n := by
  unfold check at hc
  have h := split_check hc
  exact acceptParts (c := c) hr hp h.1 h.2.1 h.2.2.1 h.2.2.2.1
    (of_decide_eq_true h.2.2.2.2.1) h.2.2.2.2.2

end Certificate

end MatrixBound

end Sphere.Proofs.M730Work
