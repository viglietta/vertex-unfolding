import VertexDecision.UniversalPrinterOrder

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem spinePinsT (Q : ∀ x, Fin (m x) → Equation (Fin (n x))) (d : Len w fun i => n i+3*m i)
    (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => spinePins (u i) (hu i) (Q i)) (fun _ => pinWord frameName) := by
  apply Rows.map (f:=fun i => trunkPin (u i) (hu i) (Q i)) (listOnce (tieListT d) (fun _ => tieInj))
  intro B a j t e q
  exact trunkPinT (fun i => Q (j i)) (d.via j e) (fun i => hu (j i)) (h.via j e) q

theorem extraPinsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => extraPins (u i) (hu i) (Q i)) (fun _ => pinWord frameName) := by
  apply Rows.map (f:=fun i => Wire.tie (u i) (hu i))
    (listOnce (extraListT z hu) (fun _ => extraInj))
  intro B a j t e q
  exact extraPinT (fun i => hu (j i)) (h.via j e) q

theorem framePinsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => framePins (u i) (hu i) (Q i)) (fun _ => pinWord frameName) :=
  Source.append (spinePinsT Q (dim z) hu h) (extraPinsT z hu h)

theorem frameCornersT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => (frameList (u i) (hu i) (Q i)).unique)
      (fun i => cornersWord frameName (frame (u i) (hu i) (Q i))) :=
  Rows.transform (listOnce (frameListT z hu) (fun _ => frameInj)) fun j _ e q =>
    q.pair (cornersT z hu h (r:=j) e q)

theorem frameTuring (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Fast w fun i => (frameOrder (u i) (hu i) (Q i)).output := by
  have p := framePinsT z hu h
  have e : Rows w (fun i => (framePins (u i) (hu i) (Q i)).map ends)
      (fun _ => weldWord frameName) :=
    Rows.map (f:=fun _ => ends) p (fun _ _ _ t => left t)
  exact (frameCornersT z hu h).pair (p.pair e)

open Lattice.Time.SourceTable

def makeFrame (s : Word) := frameOrder (SourceTable.scale s) (pos s) (SourceTable.grid s).equations

theorem frameMachine :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (makeFrame x).output := by
  obtain ⟨M,c,k,h⟩ := singleTape (frameTuring Source.generateT pos scaleT)
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,y,v,r,q⟩ := h x
  exact ⟨t,y,v,r,q x rfl⟩

end
end VertexDecision.Universal.Printer
