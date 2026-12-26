import VertexDecision.UniversalParts

noncomputable section
namespace VertexDecision.Universal.Lattice
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Array.Spine (Hinge Body)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

abbrev jointAddresses (Q : Fin m → Equation (Fin n)) :=
    {p : Address Q // p.val.dev = .hinge}

def here (Q : Fin m → Equation (Fin n)) (e : Hinge (n+3*m)) :
    jointAddresses Q := ⟨⟨Tap.tie Q e true,rfl⟩,rfl⟩

theorem hinges (Q : Fin m → Equation (Fin n)) :
    (∑ p : Address Q, if p.val.dev = .hinge then 1 else 0 : ℕ) =
      Fintype.card (Hinge (n+3*m)) := by
  have bij : Function.Bijective (here Q) := by
    constructor
    · intro e f eq
      exact (Tap.tie_inj (congrArg (fun a : jointAddresses Q => a.val.val) eq)).1
    rintro ⟨p,h⟩
    obtain ⟨e,w⟩ := p.val.source (by rw [Tap.kind,h]; rfl)
    rw [p.property] at w
    exact ⟨e,Subtype.ext (Subtype.ext w.symm)⟩
  have eq := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [eq,Fintype.card_subtype]
  rw [Finset.card_filter]

theorem balance_one (u : ℤ) (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Device) :
    let W := station u hu z i t
    W.data.pins.length + (W.first.length + W.last.length) =
      Fintype.card (Pieces t) + if t = .hinge then 1 else 0 := by
  cases t with
  | check t =>
    change 0+(1+1) = Fintype.card Bool + 0
    decide
  | hinge =>
    change 3+(2+2) = Fintype.card Member + 1
    decide
  | bar long =>
    let r := Bar.rhombus (if long then 10000000 else 0) (u^4) (by positivity)
    let p := focus u z i-grid u (0,50)
    change (SocketBlock.board r p).pins.length + (1+1) = Fintype.card SocketBlock.Piece + 0
    rw [(SocketBlock.counts r p).1,SocketBlock.pieces]

def terminals (u : ℤ) (hu : 0 < u) (p : Address Q) :=
  let W := blockAt u hu p
  W.first.length + W.last.length

theorem balance (u : ℤ) (hu : 0 < u) (Q : Fin m → Equation (Fin n)) :
    (layoutData u hu Q).pins.length + (∑ p : Address Q, terminals u hu p) + 1 =
      Fintype.card (Parts Q) + Fintype.card (Body (n+3*m)) := by
  have len : (layoutData u hu Q).pins.length =
      ∑ p : Address Q, (blockAt u hu p).data.pins.length := by
    simp only [layoutData,List.length_flatMap,jobs,faces,pinset,List.length_map]
    exact Finset.sum_map_toList _ _
  rw [len,← Finset.sum_add_distrib]
  have eq (p : Address Q) : (blockAt u hu p).data.pins.length + terminals u hu p =
      Fintype.card (StationPart p) + if p.val.dev = .hinge then 1 else 0 :=
    balance_one u hu p.val.port.slot p.val.port.num p.val.dev
  simp_rw [eq]
  rw [Finset.sum_add_distrib,hinges,← Fintype.card_sigma]
  rw [(VertexDecision.Array.Spine.counts _).1,(VertexDecision.Array.Spine.counts _).2]
  exact Nat.add_assoc _ _ _

end VertexDecision.Universal.Lattice
