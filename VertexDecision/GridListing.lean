import VertexDecision.Listing
import VertexDecision.MainTree

namespace VertexDecision.Trace.Build
open VertexDecision.Array Scan

variable {m n L : ℕ}

def slotAt : Fin 6 → ℕ → ℕ → Slot
  | 0 => .across
  | 1 => .rise
  | 2 => .link
  | 3 => .diagonal
  | 4 => .lower
  | 5 => .upper

def readPort (a : Tap.Address L) : Port :=
  ⟨slotAt a.1 a.2.1.val a.2.2.1.val,a.2.2.2.1,a.2.2.2.2⟩

theorem readPort_addr {Q : Fin m → Equation (Fin n)} (p : Tap Q) :
    readPort p.addr = p.port := by
  change Port.mk (slotAt (Tap.serial p.port.slot).1 (Tap.serial p.port.slot).2.1
    (Tap.serial p.port.slot).2.2) p.port.num p.port.left = _
  have e (s : Slot) : slotAt (Tap.serial s).1 (Tap.serial s).2.1 (Tap.serial s).2.2 = s := by
    cases s <;> rfl
  rw [e]

def readTap (Q : Fin m → Equation (Fin n)) (z : Port) : Option (Tap Q) :=
  if h : z.slot.used (n+3*m) then
    match e : code Q z.slot z.num with
    | none => none
    | some t => some ⟨z,t,h,e⟩
  else none

theorem readTap_ok {Q : Fin m → Equation (Fin n)} (p : Tap Q) :
    readTap Q p.port = some p := by
  unfold readTap
  rw [dite_eq_left (show p.port.slot.used (n+3*m) from p.use)]
  split
  · rename_i e
    rw [p.assigned] at e
    contradiction
  · exact congrArg some (Tap.unique rfl)

def addresses (L : ℕ) : Listing (Tap.Address L) :=
  (Listing.fin 6).prod ((Listing.fin (L+1)).prod ((Listing.fin (L+1)).prod
    ((Listing.fin 8).prod Listing.bool)))

def taps (Q : Fin m → Equation (Fin n)) : Listing (Tap Q) :=
  ⟨(addresses (n+3*m)).data.filterMap fun a => readTap Q (readPort a),fun p =>
    List.mem_filterMap.mpr ⟨p.addr,(addresses _).all _,by rw [readPort_addr,readTap_ok]⟩⟩

def twigs (Q : Fin m → Equation (Fin n)) : Listing (Twigs Q) :=
  (taps Q).sigma fun p => (Listing.fin (span p.kind)).sum (Listing.fin (size p.kind p.left))

def bodies (L : ℕ) : Listing (Spine.Body L) :=
  ((Listing.fin (L+1)).prod (Listing.fin (L+1))).sum ((Listing.fin L).prod (Listing.fin L))

def hinges (L : ℕ) : Listing (Spine.Hinge L) :=
  ((Listing.fin L).sum ((Listing.fin L).prod (Listing.fin (L+1)))).sum
    ((Listing.fin L).prod (Listing.fin L))

def squares (L : ℕ) (v : Node) : Listing (Pad L designs v) :=
  ⟨cells L designs v 18000,fun x => cells_mem L designs v x (carrier_size x.property)⟩

def pieces (Q : Fin m → Equation (Fin n)) : Listing (Main Q) :=
  ((bodies (n+3*m)).sigma fun x => squares _ (node x)).sum (twigs Q)

def edges (Q : Fin m → Equation (Fin n)) : Listing (Edges Q) :=
  ((bodies (n+3*m)).sigma fun x =>
    (squares (n+3*m) (node x)).filter (· ≠ base _ _ _)).sum
    ((twigs Q).sum (hinges (n+3*m)))

end VertexDecision.Trace.Build
