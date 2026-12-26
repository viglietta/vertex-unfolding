import VertexDecision.UniversalWideTimeTranscript
import VertexDecision.UniversalWideTimePack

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
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Outline Cap.Pins
open scoped Classical

theorem transcriptT (s : PinsTime w pU pK e a r k)
    {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n) (t : Len w m)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F) :
    Fast w fun x => packed (transcript (a x) (r x) (k x) (C x) (M x) (F x) (n x) (m x)) := by
  have y := Redrawn.VertexMachine.Param.PinsTime.paintedRoofT s h t c d f
  have root := Redrawn.VertexMachine.Param.PinsTime.lead s
  have mark := Redrawn.VertexMachine.Param.PinsTime.marksT s
  exact stageT s root mark y.1 (sourceDataT s h t c d f) (s.verticesT root mark)

theorem transcriptTableT (s : PinsTime w pU pK e a r k)
    {C M : ∀ i, R i → Tilt.P2} {F : ∀ i, U i → Tilt.P2}
    (h : Len w n) (t : Len w m)
    (c : Maps w e (fun _ => xy) C) (d : Maps w e (fun _ => xy) M)
    (f : Maps w pU (fun _ => xy) F)
    (full : ∀ x, Full (transcript (a x) (r x) (k x) (C x) (M x) (F x) (n x) (m x))) :
    Fast w fun x => Binary.table
      (extension (transcript (a x) (r x) (k x) (C x) (M x) (F x) (n x) (m x))) :=
  extensionT (e:=fun x => transcript (a x) (r x) (k x) (C x) (M x) (F x) (n x) (m x))
    (transcriptT s h t c d f) full

end VertexDecision.Universal.WideTime
