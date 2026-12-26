import VertexDecision.UniversalElbow
import VertexDecision.UniversalSocketForest

noncomputable section

namespace VertexDecision.Universal.Lattice
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)

def Pieces : Device → Type
  | .check _ => Bool
  | .hinge => Member
  | .bar _ => SocketBlock.Piece

instance pieceType : ∀ t, Fintype (Pieces t)
  | .check _ => inferInstanceAs (Fintype Bool)
  | .hinge => inferInstanceAs (Fintype Member)
  | .bar _ => inferInstanceAs (Fintype SocketBlock.Piece)

def station (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) : (t : Device) → Block (Pieces t)
  | .check t => panel u z i t
  | .hinge => Member.block u (firstTip u z)
  | .bar long => SocketBlock.packet u hu long (focus u z i-grid u (0,50))

theorem station_card (t : Device) : Fintype.card (Pieces t) ≤ 80 := by
  cases t with
  | check => exact show Fintype.card Bool ≤ 80 by decide
  | hinge => exact show Fintype.card Member ≤ 80 by decide
  | bar => exact SocketBlock.pieces.le

theorem station_size (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Device) :
    let W := (station u hu z i t).data
    W.pins.length ≤ 78 ∧ W.welds.length ≤ 76 ∧ (∀ j, (W.corners j).length ≤ 7) ∧
      ∀ p ∈ W.pins, p.left ∈ W.corners p.src ∧ p.right ∈ W.corners p.dst := by
  cases t with
  | check t =>
    refine ⟨Nat.zero_le 78,Nat.zero_le 76,?_,fun _ k => (List.not_mem_nil k).elim⟩
    intro j
    change Bool at j
    cases j <;> simp [station,panel,pairBlock]
  | hinge =>
    refine ⟨show 3 ≤ 78 by decide,Nat.zero_le 76,?_,?_⟩
    · intro j
      change Member at j
      cases j <;> simp [station,Member.block,Member.keep]
    change ∀ p ∈ (Member.block u (firstTip u z)).data.pins, _
    intro p h
    simp only [Member.block,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [station,Member.block,Member.keep]
  | bar long =>
    let r := Bar.rhombus (if long then 10000000 else 0) (u^4) (by positivity)
    let p := focus u z i-grid u (0,50)
    obtain ⟨x,y,w⟩ := SocketBlock.counts r p
    exact ⟨x.le,y.le,w,SocketBlock.marked r p⟩

variable {F : Type} {D : Board F} {a b : F} {u : ℤ} {hu : 0 < u}
    {z : Slot} {i : Fin 8} {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem station_ok {t : Device} (e : Embedded (station u hu z i t) D a b) :
    request D (unit u) (rate u) a b z i t := by
  cases t with
  | check t => exact panel_ok hu e
  | hinge => exact Member.installed hu e
  | bar long => exact SocketBlock.packet_ok (h:=hu) (long:=long) e

abbrev Address (Q : Fin m → Equation (Fin n)) := {p : Tap Q // p.left = true}

def address (h : z.used (n+3*m)) {t : Device} (e : Build.code Q z i = some t) :
    Address Q := ⟨⟨⟨z,i,true⟩,t,h,e⟩,rfl⟩

def blockAt (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  station u hu p.val.port.slot p.val.port.num p.val.dev

def Supplied (D : Board F) (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n))
    (r : Node → F) :=
  ∀ p : Address Q, Nonempty (Embedded (blockAt u hu p) D
    (r p.val.port.slot.left) (r p.val.port.slot.right))

def Supplied.plan {r : Node → F} (small : 10^9 ≤ u) (e : Supplied D u hu Q r) :
    Plan D (unit u) (rate u) Q where
  owner := r
  scale := unit_pos hu
  tiny := tiny small
  serves _ h _ _ k := station_ok (e (address h k)).some

end VertexDecision.Universal.Lattice
