import VertexDecision.UniversalDistanceSocket
import VertexDecision.UniversalDistancePin

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {h : 0 < u} {M : Lattice.Parts Q → Motion} {D : Design Q s}

theorem hinge_index (a : Address Q) (k : a.val.dev = .hinge) : a.val.port.num = 3 := by
  obtain ⟨_,e⟩ := a.val.source (by rw [Tap.kind,k]; rfl)
  rw [e]
  rfl

theorem device_center (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) (k : Device)
    (index : k = .hinge → i = 3) (M : Pieces k → Motion) {l t : V2}
    (e : (Lattice.station u h z i k).data.rigid M)
    (move : Attached u (Lattice.station u h z i k) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (j : Pieces k) :
    dist ((scaledM (unit u) M j).go (origin h z i k j)) (focus z i) ≤ 55 := by
  cases k with
  | check r =>
    change Bool at j
    cases j
    · rw [origin,move.1 _ (.head _)]
      exact (drift lo).trans (by norm_num)
    rw [origin,move.2 _ (.head _)]
    exact (drift hi).trans (by norm_num)
  | hinge =>
    obtain rfl := index rfl
    exact tether_center hu e move lo hi j
  | bar long =>
    have k : Lattice.At u (Lattice.grid u (0,50)) (0,50) := by
      simpa [realPt] using Lattice.grid_ok u (0,50)
    apply (bar_center (h:=h) (long:=long) hu ((Lattice.focus_ok u z i).sub k) e move lo hi j).trans
    change SocketBlock.Piece at j
    cases j <;> norm_num [swing]

theorem Registered.centered (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M)
    (e : Local h M) : Centered h (scaledM (unit u) M) := by
  rintro ⟨a,k⟩
  obtain ⟨l,t⟩ := endpoints (s:=a.val.port.slot) (L:=n+3*m) a.val.use
  exact device_center hu h _ _ _ (hinge_index a) _ (e a) (r a) (b _ l) (b _ t) k

theorem Registered.rigid (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M) :
    (layoutData u h Q).rigid M ↔ Local h M :=
  ⟨restrict,fun e => assemble hu (r.centered hu b e) e⟩

theorem Registered.remote (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M)
    (e : Local h M) {k l : Lattice.Parts Q} (ne : k.1 ≠ l.1) :
    Disjoint (convexHull ℝ (placed (M k) ((layoutData u h Q).corners k)))
      (convexHull ℝ (placed (M l) ((layoutData u h Q).corners l))) :=
  actual_clear hu (r.centered hu b e) ne

def Service (D : Design Q s) (h : 0 < u) (p : Address Q) :=
  ∃ m : StationPart p → Motion,
    (blockAt u h p).data.rigid m ∧ Attached u (blockAt u h p) m
      (D.pos p.val.port.slot.left) (D.pos p.val.port.slot.right)

theorem combine (hu : 10^9 ≤ u) (b : Bounded D (1/100)) :
    (∀ p, Service D h p) ↔ ∃ M, Registered D h M ∧ (layoutData u h Q).rigid M := by
  constructor
  · intro every
    choose f g l using every
    let M (k : Lattice.Parts Q) := f k.1 k.2
    have work : Registered D h M := l
    exact ⟨M,work,(work.rigid hu b).mpr g⟩
  rintro ⟨M,r,e⟩ p
  exact ⟨_,restrict e p,r p⟩

end VertexDecision.Universal.Distance
