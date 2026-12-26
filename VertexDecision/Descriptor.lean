import VertexDecision.Leads
import VertexDecision.Station

namespace VertexDecision.Trace.Build
open Lock.Plate

inductive Socket
  | face (side : Pole)
  | tip
  | tail
  deriving DecidableEq, Repr

inductive Flag
  | face (side : Pole)
  | short (side : Pole)
  | long (side : Pole)
  | tip
  | tail
  deriving DecidableEq, Repr

def Socket.flag : Socket → Flag
  | .face w => .face w
  | .tip => .tip
  | .tail => .tail

theorem Socket.injective : Function.Injective Socket.flag := by
  rintro (_|_|_) (_|_|_) e <;> simp_all [flag]

inductive Descriptor
  | tile (south east north west : Label)
  | station (own : Bool) (front : Front)
  | link
  | plank (long : Bool)
  | pendant

namespace Descriptor

def admissible : Descriptor → Prop
  | .tile a b c d => Allowed a b c d
  | .station _ f => f.admissible
  | _ => True

def label : Descriptor → Pole → Label
  | .tile a _ _ _, .bottom => a
  | .tile _ b _ _, .right => b
  | .tile _ _ c _, .top => c
  | .tile _ _ _ d, .left => d
  | .station own _, .bottom => attached own
  | _, _ => .plain

def tip : Descriptor → Bool
  | .station _ .tether | .station _ (.jaw false true) |
    .link | .plank _ | .pendant => true
  | _ => false

def tail : Descriptor → Bool
  | .link | .plank _ => true
  | _ => false

def bonded (d : Descriptor) (p : Pole) := (d.label p).bond
def owns (d : Descriptor) (p : Pole) := (d.label p).owns

def occupied (d : Descriptor) : Socket → Bool
  | .face p => d.bonded p
  | .tip => d.tip
  | .tail => d.tail

def required (d : Descriptor) : Flag → Bool
  | .face p | .short p => d.bonded p
  | .long p => d.owns p
  | .tip => d.tip
  | .tail => d.tail

@[simp] theorem required_flag (d : Descriptor) (s : Socket) : d.required s.flag = d.occupied s := by
  cases s <;> rfl

theorem owns_bond (d : Descriptor) (p : Pole) (h : d.owns p = true) : d.bonded p = true := by
  unfold owns at h
  unfold bonded
  cases e : d.label p <;> simp_all [Label.owns,Label.bond]

end Descriptor

def Matched (a b : Descriptor) : Socket → Socket → Prop
  | .face p, .face q => a.bonded p = true ∧ b.bonded q = true ∧ a.owns p ≠ b.owns q
  | .face _, _ | _, .face _ => False
  | x, y => a.occupied x = true ∧ b.occupied y = true

theorem Matched.both {a b : Descriptor} {x y : Socket} (h : Matched a b x y) :
    a.occupied x = true ∧ b.occupied y = true := by
  cases x <;> cases y <;> simp only [Matched,Descriptor.occupied] at h ⊢ <;> tauto

end VertexDecision.Trace.Build
