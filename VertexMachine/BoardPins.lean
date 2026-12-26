import VertexMachine.Paths
import VertexMachine.BoardJunction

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

open scoped Classical
open Param

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem pinsT (h : EquationTime w Q) :
    PinsTime w (fun _ => panelCode) (fun _ => armCode) (fun _ => flagCode)
      (fun x => boardPins (Q x)) (fun x => flagId (Q x)) (fun x => armId (Q x)) := by
  refine ⟨named (flagsList h) (fun _ => flag_inj),named (arms h) (fun _ => arm_inj),
    fun _ => panel_inj,(named (panels h) (fun _ => panel_inj)).count,rootRead,
    ?_,?_,?_,?_⟩
  · constructor
    intro B v j i _ p
    exact owner p
  · constructor
    intro B v j i q p
    exact alongRead h q p
  · constructor
    intro B v j i q p
    exact flagRead h q p true
  · constructor
    intro B v j i q p
    exact flagRead h q p false

theorem punchedAt (h : EquationTime w Q) {root : ∀ x, (boards (Q x)).Panels}
    (hr : Fast w fun x => panelCode (root x))
    {entry : ∀ x, (boards (Q x)).Panels → (printKit (Q x)).Flag}
    (he : Maps w (fun _ => panelCode) (fun _ => flagCode) entry) :
    Maps w (fun _ => flagCode) (fun _ => prod ratWord ratWord)
      (fun x => (boards (Q x)).punched fixed_tiny (root x) (entry x)) := by
  constructor
  intro B u j i hw hi
  have f : Fast u (fun x => panelCode (i x).1) := left hi
  have g := panelRead h hw f
  have t := Small.bit (f.eq (hr.via j hw))
  have k : Small u (fun x => Atlas.key (Q (j x)) (i x)) := byPairs (right hi)
  have e := he.call j (fun x => (i x).1) hw f
  have d : Small u (fun x => Atlas.key (Q (j x)) (entry (j x) (i x).1)) := byPairs (right e)
  refine ((g.prod (t.prod (d.prod k))).post fun z =>
    prod ratWord ratWord (Atlas.atlas.xy z.1 z.2.1 z.2.2.1 z.2.2.2)).change fun x => ?_
  rw [←Atlas.chart_coord]
  simp [panel_inj.eq_iff,(Atlas.ident_inj _).eq_iff]

theorem punchedT (h : EquationTime w Q)
    {entry : ∀ x, (boards (Q x)).Panels → (printKit (Q x)).Flag}
    (he : Maps w (fun _ => panelCode) (fun _ => flagCode) entry) :
    Maps w (fun _ => flagCode) (fun _ => prod ratWord ratWord)
      (fun x => (boards (Q x)).punched fixed_tiny (westAnchor (Q x) fixed_tiny).1 (entry x)) :=
  punchedAt h (left (rootRead (w:=w) (Q:=Q))) he

theorem chartT (h : EquationTime w Q) (d : Constants) :
    Maps w (fun _ => flagCode) (fun _ => prod ratWord ratWord)
      (fun x => (coordinates (Q x) d).1) :=
  punchedT h (pinsT h).entryT

end
end VertexMachine.Board
