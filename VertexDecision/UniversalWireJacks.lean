import VertexDecision.UniversalWireJunction

noncomputable section
namespace VertexDecision.Universal.Wire
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf Parts Pieces station arm along Member)

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def seat (u : ℤ) (z : Slot) (i : Fin 8) (d : Device) (b k : Bool) : XY :=
  match d with
  | .check _ => if b then Lattice.focus u z i - along (arm u) (Lattice.side z i)
    else Lattice.focus u z i + along (arm u) (Lattice.side z i)
  | .hinge => forkPin u z b k
  | .bar _ => barPin u z i b

theorem align (p : Tap Q) (k : Bool) :
    landing u p.port p.kind k = seat u p.port.slot p.port.num p.dev p.left k := by
  cases h : p.dev with
  | check => exact panel_end p h k
  | hinge => exact fork_end p h k
  | bar => exact bar_end p h k

def extra (u : ℤ) (z : Slot) : (d : Device) → Pieces d → List XY
  | .hinge,.upperKey => [forkPin u z true true]
  | .hinge,.lowerKey => [forkPin u z false true]
  | .hinge,_ | .check _,_ | .bar _,_ => []

def stock (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (d : Device) (j : Pieces d) :=
  (station u hu z i d).data.corners j ++ extra u z d j

theorem first (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (j : Fin (station u hu z i d).first.length) :
    seat u z i d true (decide (j.val = 1)) ∈ stock u hu z i d ((station u hu z i d).first.get j) := by
  cases d with
  | check t =>
    have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
  | hinge =>
    change Fin 2 at j
    fin_cases j
    · exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact List.mem_append_right _ (.head _)
  | bar t =>
    have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact List.mem_append_left _ (.head _)

theorem last_pin (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (j : Fin (station u hu z i d).last.length) :
    seat u z i d false (decide (j.val = 1)) ∈ stock u hu z i d ((station u hu z i d).last.get j) := by
  cases d with
  | check t =>
    have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
  | hinge =>
    change Fin 2 at j
    fin_cases j
    · exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact List.mem_append_right _ (.head _)
  | bar t =>
    have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    exact List.mem_append_left _ (.head _)

def stockAt (u : ℤ) (hu : 0 < u) (j : Lattice.Parts Q) :=
  stock u hu j.1.val.port.slot j.1.val.port.num j.1.val.dev j.2

theorem retained (l : LeadsOf u hu Q) :
    (route u hu Q).site l ∈ stockAt u hu (Lattice.endpiece l) := by
  rw [site_eq,align]
  rcases l with ⟨p,i|j⟩
  · change seat _ _ _ _ p.val.left _ ∈ _
    rw [p.property]
    exact first _ _ _ _ _ i
  have h : p.val.peer.left = false := by
    change (!p.val.left) = false
    rw [p.property]; rfl
  change seat _ _ _ _ p.val.peer.left _ ∈ _
  rw [h]
  exact last_pin _ _ _ _ _ j

end VertexDecision.Universal.Wire
