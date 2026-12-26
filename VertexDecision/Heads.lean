import VertexDecision.Tap
import VertexDecision.BarBay

namespace VertexDecision.Trace.Build
open Lock.Plate

def size : RodKind → Bool → ℕ
  | .compare, _ => 1
  | .hinge, _ => 9
  | .bar, l => if l then 21 else 19

abbrev Head (r : RodKind) (l : Bool) := Fin (size r l)

structure Entry where
  prev : Option ℕ
  fromSide : Socket
  into : Socket
  rank : ℕ
  deriving DecidableEq, Repr

def hingeRow (i : ℕ) : Entry :=
  if i = 0 then ⟨none,.face .bottom,.face .bottom,0⟩ else
  if i ≤ 4 then ⟨some (i-1),.face .left,.face .right,i⟩ else
  if i ≤ 6 then ⟨some (i-1),.face .top,.face .bottom,i⟩ else
  if i = 7 then ⟨some 0,.face .top,.face .bottom,1⟩ else
  ⟨some 7,.tip,.tip,2⟩

def barRow (l : Bool) (i : ℕ) : Entry :=
  let out := if l then Pole.bottom else Pole.top
  let inn := if l then Pole.top else Pole.bottom
  if i = 8 then ⟨none,.face .bottom,.face out,0⟩ else
  if i = 0 then ⟨some 1,.face .right,.face .left,8⟩ else
  if i ≤ 4 then ⟨some (i+1),.face inn,.face out,8-i⟩ else
  if i ≤ 7 then ⟨some (i+1),.face .left,.face .right,8-i⟩ else
  if i ≤ 11 then ⟨some (i-1),.face .right,.face .left,i-8⟩ else
  if i ≤ 15 then ⟨some (i-1),.face inn,.face out,i-8⟩ else
  if i = 16 then ⟨some 15,.face .left,.face .right,8⟩ else
  if i = 17 then ⟨some 0,.face .right,.face .bottom,9⟩ else
  if i = 18 then ⟨some 16,.face .left,.face .bottom,9⟩ else
  if i = 19 then ⟨some 17,.tip,.tip,10⟩ else
  ⟨some 19,.tail,.tip,11⟩

namespace Head
variable {r : RodKind} {l : Bool}

def row (i : Head r l) : Entry :=
  match r with
  | .compare => ⟨none,.face .bottom,.face .bottom,0⟩
  | .hinge => hingeRow i.val
  | .bar => barRow l i.val

def prev (i : Head r l) : Option (Head r l) :=
  (row i).prev.bind fun k => if h : k < size r l then some ⟨k,h⟩ else none

def profile (h m : ℝ) (i : Head r l) : Descriptor :=
  match r with
  | .compare => .station true (.test (if l then 0 else h) m)
  | .hinge =>
    if a : i.val < 7 then
      let j : Arm := ⟨i.val,a⟩
      .tile (southArm j) (eastArm j) (northArm j) (westArm j)
    else if i.val = 7 then .station true .tether
    else .link
  | .bar =>
    if a : i.val < 17 then
      let j : Seat := ⟨i.val,a⟩
      .tile (southC (!l) j) (eastC j) (northC (!l) j) (westC j)
    else if i.val < 19 then .station true (.jaw (!l) (i.val == 17))
    else if i.val = 19 then .plank false
    else .pendant

def desc (h m : ℝ) (long : Bool) (i : Head r l) : Descriptor :=
  match profile h m i with
  | .plank _ => .plank long
  | d => d

def hingeLink (l : Bool) : Head .hinge l := ⟨8,by cases l <;> decide⟩

def reserve (i : Head r l) : Bool := decide (r = .hinge) && i.val == 8

theorem child_rank (i : Head r l) {j} (e : prev i = some j) : (row j).rank < (row i).rank := by
  suffices ∀ r l, ∀ i : Head r l, ((prev i).map fun a => decide ((row a).rank < (row i).rank)).getD true = true by
    have h := this r l i
    simpa [e] using h
  intro r l
  cases r <;> cases l <;> decide

theorem root_socket (i : Head r l) (e : prev i = none) : (row i).fromSide = .face .bottom := by
  suffices ∀ r l, ∀ i : Head r l, prev i = none → (row i).fromSide = .face .bottom from this r l i e
  intro r l
  cases r <;> cases l <;> decide

def plug (i : Head r l) := (prev i,(row i).fromSide)

theorem no_repeat : Function.Injective (plug (r := r) (l := l)) := by
  intro i j e
  suffices ∀ r l, ∀ i j : Head r l, plug i = plug j → i = j from this r l i j e
  intro r l
  cases r <;> cases l <;> decide

theorem clear (i j : Head r l) (e : prev i = some j) : (row i).fromSide ≠ (row j).into := by
  suffices ∀ r l, ∀ i : Head r l,
      ((prev i).map fun a => decide ((row i).fromSide ≠ (row a).into)).getD true = true by
    have h := this r l i
    simpa [e] using h
  intro r l
  cases r <;> cases l <;> decide

theorem reserved (i : Head .hinge l) :
    (row i).fromSide ≠ .tail ∧ (row i).into ≠ .tail := by
  suffices ∀ l, ∀ i : Head .hinge l,
      (row i).fromSide ≠ .tail ∧ (row i).into ≠ .tail from this l i
  decide

end Head
end VertexDecision.Trace.Build
