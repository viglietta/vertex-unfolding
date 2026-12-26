import VertexDecision.UniversalWideTimeRoot

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

theorem usedT (t : Fast w fun x => readout (s x)) :
    Rows w (fun x => used (s x)) (fun x => name (s x)) := by
  have h := (armsT t).rows
  have p := Rows.map (f:=fun x i => (s x).kit.pin (.inl i))
    (d:=fun x => name (s x)) h
    (fun j i a b => (jointsT (s:=fun x => s (j x)) (i:=i) (t.via j a) b).1)
  have q := Rows.map (f:=fun x i => (s x).kit.pin (.inr i))
    (d:=fun x => name (s x)) h
    (fun j i a b => (jointsT (s:=fun x => s (j x)) (i:=i) (t.via j a) b).2)
  apply (p.cat q).change
  intro x
  simp only [used,List.map_append,VertexMachine.Board.concat]

theorem spareT (t : Fast w fun x => readout (s x)) {i : ∀ x, (s x).kit.Flag}
    (u : Fast w fun x => name (s x) (i x)) : Bit w fun x => spare (s x) (i x) := by
  have h := usedT t
  have a := Rows.member h (fun x => name_inj _) i u
  have b := Rows.member h (fun x => name_inj _) (fun x => (s x).kit.turn (i x)) (turnT t u)
  apply (band (bneg a) (bneg b)).change
  intro x
  simp [spare]

theorem usableT (t : Fast w fun x => readout (s x)) :
    Rows w (fun x => usable (s x)) (fun x => name (s x)) :=
  Rows.filter (flagsT t).rows (d:=fun x => spare (s x))
    (fun j i a b => spareT (s:=fun x => s (j x)) (i:=i) (t.via j a) b)

theorem firstT (t : Fast w fun x => readout (s x)) :
    Fast w fun x => name (s x) (first (s x)) := by
  have e (x : A) : 0 < (usable (s x)).length := List.length_pos_iff.mpr (available (s x))
  apply (Rows.pick (usableT t) (fun x => ⟨0,e x⟩) (Len.const 0)).change
  intro x
  simp [first,List.head_eq_getElem]

theorem rootT (t : Fast w fun x => readout (s x)) :
    Fast w fun x => name (s x) (pins (s x)).root :=
  turnT (i:=fun x => first (s x)) t (firstT t)

end VertexDecision.Universal.WideTime
