import VertexDecision.UniversalWideTimeCopy

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}


attribute [local instance] Scan.diskDE Scan.edgeDE
open Cap.Outline Cap.Pins

theorem sourceDataT (s : PinsTime w pU pK e a r k)
    {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n) (t : Len w m)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F) :
    Print.Data w
      (fun x => Redrawn.Scan.printed (a x) (r x) (k x) (C x) (M x) (F x) (n x) (m x))
      (fun x => Print.vertex (a x) (Redrawn.Scan.marks (a x) (r x) (k x)) (e x))
      (fun x => Print.bottom (a x) (e x))
      (fun x => Print.unit (a x) (Redrawn.Scan.marks (a x) (r x) (k x)) (e x))
      (fun x => Print.edge (a x) (Redrawn.Scan.marks (a x) (r x) (k x)) (e x))
      (fun x => Print.face (a x) (Redrawn.Scan.marks (a x) (r x) (k x)) (e x) (pU x)) := by
  have y := Redrawn.VertexMachine.Param.PinsTime.paintedRoofT s h t c d f
  have z := s.headT (M:=M) (F:=F) h t c
  have route : Arcs w (fun i => Print.tile (a i) (e i))
      (fun i (j : Nonroot (Redrawn.Scan.leader (a i) (r i) (k i))) => Print.tile (a i) (e i) j.val)
      (fun i => Redrawn.Scan.routes (a i) (r i) (k i)) :=
    ⟨Redrawn.VertexMachine.Param.PinsTime.routesT s,⟨fun _ _ _ u => u⟩⟩
  have mark := Redrawn.VertexMachine.Param.PinsTime.marksT s
  exact Redrawn.VertexMachine.Param.PinsTime.dataT s
    (Redrawn.VertexMachine.Param.PinsTime.lead s) mark y.1 route y.2 z.M z.t (inputT h t)
    (Redrawn.VertexMachine.Param.PinsTime.cellsT s mark y.1)

end VertexDecision.Universal.WideTime
