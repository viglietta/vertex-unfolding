import VertexDecision.Tethers
import VertexDecision.BarStation

noncomputable section
namespace VertexDecision.Trace
open VertexDecision.Array Flare Slide Lock.Plate

variable {n m L i j : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
  {F W : Bodies} {a b : V2} {z : Slot}

def Inclined (z : Slot) (s : ℝ) (a b : V2) :=
  facing s (focus z 0) E N (focus z 0 + (b-a)) E N 0 1 ∧
  facing s (focus z 1) (-E) (-N) (focus z 1 + (b-a)) (-E) (-N) 0 1

def Upright (z : Slot) (s : ℝ) (a b : V2) :=
  facing s (focus z 0) (-N) E (focus z 0 + (b-a)) (-N) E 0 0 ∧
  facing s (focus z 1) N (-E) (focus z 1 + (b-a)) N (-E) 0 0

def Stops (s : ℝ) (i : ℕ) (x lo hi : ℝ) (l r : Fin 8) :=
  lowerPanel s (focus (.across i 0) l) (x,0) lo ∧
  upperPanel s (focus (.across i 0) r) (x,0) hi

def gauge (s k : ℝ) (x : V2) :=
  ∃ f g, BarStation s ((Lock.delta s)^2) (Lock.delta s) k x.1 x.2 f g

theorem Inclined.read (h : Inclined z s a b) : Tie (E+N) N a b :=
  tie_projection h.1 h.2

theorem Upright.read (h : Upright z s a b) : Tie N E a b :=
  tie_vertical h.1 h.2

theorem incline (h : Tiny s) (z : Slot) (g : proj a = proj b) : Inclined z s a b := by
  have gap : dot2 (Lock.N-(1:ℝ) • Lock.E) (b-a) = 0 := by
    simp [dot2,Lock.N,Lock.E]
    unfold proj at g
    linarith
  exact create_pair h.1 h.sm axes_std (by norm_num) gap (focus z 0) (focus z 1)

theorem upright (h : Tiny s) (z : Slot) (g : a.1 = b.1) : Upright z s a b := by
  have gap : dot2 (Lock.E-(0:ℝ) • (-Lock.N)) (b-a) = 0 := by simp [dot2,Lock.N,Lock.E,g]
  simpa only [Upright,neg_neg,Lock.E,Lock.N,E,N] using
    create_pair h.1 h.sm axes_vertical (by norm_num) gap (focus z 0) (focus z 1)

theorem stops_iff {x lo hi : ℝ} {l r : Fin 8} (h : Tiny s) (small : |x| ≤ 1/10000000)
    (low : |lo| ≤ 1/1000) (high : |hi| ≤ 1/1000) :
    Stops s i x lo hi l r ↔ lo ≤ x ∧ x ≤ hi := by
  have m {u : ℝ} (b : |u| ≤ 1/1000) : |x-u| ≤ 1/20 :=
    (abs_sub _ _).trans (by linarith)
  rw [Stops,lower_panel h.1 h.sm (low.trans (by norm_num)) (m low) (by norm_num),
    upper_panel h.1 h.sm (high.trans (by norm_num)) (m high) (by norm_num)]

def operation (F W : Bodies) (s k : ℝ) : VertexDecision.Array.Task → Prop
  | .unit i => Stops s i (xx (shifts F) i) k k 6 7
  | .diagonal i j =>
    Inclined (.diagonal i j) s (shifts F i j) (shifts F (i+1) (j+1))
  | .sum i j =>
    Inclined (.upper i j) s (shifts W i j) (shifts F (i+2) (j+1))
  | .bar i j long => gauge s (if long then k else 0) (delta (shifts F) i j)

structure Equipped (Q : Fin m → Equation (Fin n)) (F W : Bodies) (s k : ℝ) : Prop where
  pins : Braced s (n+3*m) F W
  columns : ∀ i < n+3*m, ∀ j < n+3*m,
    Upright (.link i j) s (shifts W i j) (shifts F (i+1) (j+1))
  lower : ∀ i < n+3*m, ∀ j < n+3*m,
    Inclined (.lower i j) s (shifts F i j) (shifts W i j)
  masters : ∀ i : Fin n, Stops s i.val (xx (shifts F) i.val) (k/2) (2*k) 4 5 ∧
    Inclined (.diagonal i.val i.val) s (shifts F i.val i.val) (shifts F (i.val+1) (i.val+1))
  extra : ∀ z : Slot, z.used (n+3*m) → ∀ t, VertexDecision.Array.Task.choose Q z = some t →
    operation F W s k t

end VertexDecision.Trace
