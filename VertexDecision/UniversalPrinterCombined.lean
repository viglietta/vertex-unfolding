import VertexDecision.UniversalPrinterJoin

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

section
variable {F : A → Type} [∀ i, Fintype (F i)] {D : ∀ i, Board (F i)}
  {p : ∀ i, PrintOrder (D i)}

theorem cornersRows (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).ids) (fun i => cornersWord (p i).name (D i)) := left h

theorem pinRows (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).pins) (fun i => pinWord (p i).name) := left (right h)

theorem weldRows (h : Fast w fun i => (p i).output) :
    Rows w (fun i => (p i).welds) (fun i => weldWord (p i).name) := right (right h)

end

theorem combinedCornersT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => (order (u i) (hu i) (Q i)).ids)
      (fun i => cornersWord name (route (u i) (hu i) (Q i)).board) := by
  have a := cornersRows (frameTuring z hu h)
  have b := cornersRows (sortedT z hu h)
  exact Source.append (Rows.map (f:=fun _ => Sum.inl) a
    (fun _ _ _ p => ((Fast.const [false]).cat (left p)).pair (right p)))
    (Rows.map (f:=fun _ => Sum.inr) b
      (fun _ _ _ p => ((Fast.const [true]).cat (left p)).pair (right p)))

theorem combinedPinsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => (order (u i) (hu i) (Q i)).pins) (fun _ => pinWord name) := by
  have a := pinRows (frameTuring z hu h)
  have b := pinRows (sortedT z hu h)
  exact Source.append (Source.append
    (Rows.map (f:=fun _ => Pin.map Sum.inl) a (fun _ _ _ p =>
      (((Fast.const [false]).cat (left (left p))).pair
        ((Fast.const [false]).cat (right (left p)))).pair (right p)))
    (Rows.map (f:=fun _ => Pin.map Sum.inr) b (fun _ _ _ p =>
      (((Fast.const [true]).cat (left (left p))).pair
        ((Fast.const [true]).cat (right (left p)))).pair (right p)))) (finalPinsT z hu h)

theorem combinedWeldsT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Rows w (fun i => (order (u i) (hu i) (Q i)).welds) (fun _ => weldWord name) := by
  have a := weldRows (frameTuring z hu h)
  have b := weldRows (sortedT z hu h)
  exact Source.append (Source.append
    (Rows.map (f:=fun _ => Prod.map Sum.inl Sum.inl) a (fun _ _ _ p =>
      ((Fast.const [false]).cat (left p)).pair ((Fast.const [false]).cat (right p))))
    (Rows.map (f:=fun _ => Prod.map Sum.inr Sum.inr) b (fun _ _ _ p =>
      ((Fast.const [true]).cat (left p)).pair ((Fast.const [true]).cat (right p)))))
    (Rows.map (f:=fun _ => ends) (finalPinsT z hu h) (fun _ _ _ p => left p))

theorem combinedT (z : EquationTime w Q) (hu : ∀ i, 0 < u i) (h : Zval w u) :
    Fast w fun i => (order (u i) (hu i) (Q i)).output :=
  (combinedCornersT z hu h).pair ((combinedPinsT z hu h).pair (combinedWeldsT z hu h))

end
end VertexDecision.Universal.Printer
