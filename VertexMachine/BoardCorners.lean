import VertexMachine.BoardCatalog

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem rootRead : Fast w (fun x => flagCode (Q:=Q x) (boardPins (Q x)).root) := by
  let Q₀ := (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Equation (Fin 0))
  refine (Fast.const (flagCode (Q:=Q₀) (boardPins Q₀).root)).change fun x => ?_
  have e : token Q₀ (boardPins Q₀).root = token (Q x) (boardPins (Q x)).root := Subtype.ext rfl
  unfold flagCode Atlas.key
  rw [e]
  rfl

theorem owner {p : ∀ x, (printKit (Q x)).Flag}
    (hp : Fast w (fun x => flagCode (p x))) :
    Fast w (fun x => panelCode ((boardPins (Q x)).owner (p x))) := left hp

theorem alongRead (h : EquationTime w Q) {r : B → A} (hw : Fast u (fun x => w (r x)))
    {p : ∀ x, (printKit (Q (r x))).Flag} (hp : Fast u (fun x => flagCode (p x))) :
    Fast u (fun x => flagCode ((boardPins (Q (r x))).along (p x))) := by
  have k := panelRead h hw (p:=fun x => (p x).1) (left hp)
  have z : Small u (fun x => Atlas.key (Q (r x)) (p x)) := byPairs (right hp)
  have code := (k.prod z).post fun t =>
    ((Atlas.seek (Atlas.atlas.after t.1 t.2) (Atlas.atlas.corners t.1)).1.map key).getD []
  have next : Fast u (fun x => key (Atlas.key (Q (r x)) ((printKit (Q (r x))).turn (p x)))) :=
    code.change fun x => by rw [Atlas.next_key]; rfl
  exact (left hp).pair next

end
end VertexMachine.Board
