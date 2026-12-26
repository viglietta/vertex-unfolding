import VertexDecision.UniversalWirePath
import VertexDecision.UniversalTrunkReach

noncomputable section
namespace VertexDecision.Universal.Wire
open Trace Trace.Build Relation
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

abbrev Site (Q : Fin m → Equation (Fin n)) := Σ t : Tap Q, Fin (extent t.kind)
abbrev Backbone (_Q : Fin m → Equation (Fin n)) := Trunk.Piece (n+3*m)
abbrev Extra (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  (Site Q × Bool) ⊕ LeadsOf u hu Q
abbrev Frame (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  Backbone Q ⊕ Extra u hu Q

def onTap (l : LeadsOf u hu Q) : Tap Q :=
  Sum.elim (fun _ => l.1.val) (fun _ => l.1.val.peer) l.2

def key (l : LeadsOf u hu Q) : Bool :=
  Sum.elim (fun j => decide (j.val = 1)) (fun j => decide (j.val = 1)) l.2

theorem owns (l : LeadsOf u hu Q) : (onTap l).port.owns = Lattice.owner l := by
  rcases l with ⟨p,i|j⟩
  · simp [onTap,Lattice.owner,Port.owns,show p.val.port.left = true from p.property]
  simp [onTap,Lattice.owner,Port.owns,Tap.peer,Port.peer,show p.val.port.left = true from p.property]

def mouth (l : LeadsOf u hu Q) : Site Q :=
  ⟨onTap l, last (onTap l).kind (key l)⟩

def endAt (l : LeadsOf u hu Q) : Pt :=
  atPort (onTap l).port (goal (onTap l).kind (key l))

def loc (s : Site Q) : Pt :=
  atPort s.1.port (way s.1.kind s.1.left s.2.val)

def fromAt (s : Site Q) : Pt :=
  atPort s.1.port (orig s.1.kind s.1.left s.2.val)

theorem edge (s : Site Q) : step (fromAt s) (loc s) :=
  step_at s.1.port (walk _ _ _ s.2.isLt)

theorem finish (l : LeadsOf u hu Q) : step (loc (mouth l)) (endAt l) :=
  step_at _ (last_step _ _ _)

def up (s : Site Q) (h : s.2.val ≠ 0) : Site Q :=
  ⟨s.1,prior s.1.kind s.1.left s.2.val,(desc h).trans s.2.isLt⟩

theorem before (s : Site Q) (h : s.2.val ≠ 0) : fromAt s = loc (up s h) := by
  simp only [fromAt,orig,ite_eq_right h,loc,up]

def tile (u : ℤ) (hu : 0 < u) (s : Site Q) : Frame u hu Q := .inr (.inl (s,true))
def link (u : ℤ) (hu : 0 < u) (s : Site Q) : Frame u hu Q := .inr (.inl (s,false))
def tail (l : LeadsOf u hu Q) : Frame u hu Q := .inr (.inr l)

def support (u : ℤ) (hu : 0 < u) (s : Site Q) : Frame u hu Q :=
  if h : s.2.val = 0 then .inl (.inl s.1.host) else tile u hu (up s h)

def contact {I : Type} (a b : I) (x : XY) : Pin I := ⟨a,b,x,x⟩

def tie (u : ℤ) (hu : 0 < u) : Extra u hu Q → Pin (Frame u hu Q)
  | .inl (s,false) => contact (support u hu s) (link u hu s) (Trunk.post u (fromAt s) (loc s))
  | .inl (s,true) => contact (link u hu s) (tile u hu s) (Trunk.post u (loc s) (fromAt s))
  | .inr l => contact (tile u hu (mouth l)) (tail l) (Trunk.post u (loc (mouth l)) (endAt l))

def uses (u : ℤ) (hu : 0 < u) (s : Site Q) (q : Pt) : Prop :=
  q = fromAt s ∨ (∃ t : Site Q, ∃ h, up t h = s ∧ q = loc t) ∨
    (∃ l : LeadsOf u hu Q, mouth l = s ∧ q = endAt l)

def parts (u : ℤ) (hu : 0 < u) : Extra u hu Q → List XY
  | .inl (s,false) => Trunk.link u (fromAt s) (loc s)
  | .inl (s,true) => Trunk.tile u (loc s) (uses u hu s)
  | .inr l => Trunk.link u (loc (mouth l)) (endAt l)

def backbone (u : ℤ) (Q : Fin m → Equation (Fin n)) :=
  Trunk.board u (n+3*m) (Trunk.mouths Q)

def frame (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) : Board (Frame u hu Q) where
  corners := Sum.elim (backbone u Q).corners (parts u hu)
  pins := (backbone u Q).pins.map (Pin.map Sum.inl) ++
    (faces (Extra u hu Q)).map (tie u hu)
  welds := (backbone u Q).welds.map (Prod.map Sum.inl Sum.inl) ++
    (faces (Extra u hu Q)).map fun t => ((tie u hu t).src,(tie u hu t).dst)

end VertexDecision.Universal.Wire
