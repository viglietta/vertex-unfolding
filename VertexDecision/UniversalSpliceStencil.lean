import VertexDecision.UniversalSpliceRecover
import VertexDecision.UniversalDecorOrder
import VertexDecision.UniversalStockMachine
import VertexDecision.UniversalSurface
import VertexDecision.KitSpace

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

open Cap.Pins FrameRecover Variants
open Printer
open Bloom.Search.Binary.Gen Complexity

def stencil (x : Word) {r : Rims (select x)} (s : Seating r (printed x) (span x)) :=
  s.full (Printer.reaches x).choose (Printer.tree x) (unique_slots x) (ample x) (supply x).height

theorem read_stencil (x : Word) {r : Rims (select x)} (s : Seating r (printed x) (span x))
    {f} (ok : (stencil x s).Placed f) : ∃ v, (Binary.parse x).2.eval v := by
  obtain ⟨_,c⟩ := Printer.reaches x
  obtain ⟨M,u⟩ := Seating.extract (s:=s) (root:=(Printer.reaches x).choose)
    (t:=Printer.tree x) (c:=unique_slots x) (big:=ample x) (d:=(supply x).height)
    ok (supply x).small (supply x).arity c
    ((supply x).exactHeight.ge.trans (Nat.le_add_right _ 3))
  exact Printer.sound x u

theorem cover_kit {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (A : Kit U K)
    {n : ℕ} {P : A.pins.Ancestry} {C : A.Flag → P2} {w : U → ℝ}
    (fit : A.Scaled (real2 ∘ C)) (proto : Prototype P C w)
    (width : ∀ i, (A.list i).length ≤ n) :
    ∃ (S : Instance) (e : U ↪ S.F), S.plated n ∧
      Fintype.card S.F + Fintype.card S.N + 6141 = 17601 * Fintype.card A.Flag ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, A.Placed f) ∧ (S.unfolds → ∃ f, A.Placed f) := by
  obtain ⟨_,_,up,metric⟩ := proto.space
  obtain ⟨S,e,ok,count,read,keep⟩ := up.selected metric (fun i => (A.sides i).trans (width i))
  refine ⟨S,e,ok,count,keep,read.trans (A.print_iff fit),?_⟩
  rintro ⟨y,h⟩
  obtain ⟨g,b,_⟩ := keep y h
  exact (A.print_iff fit).mp (read.mp ⟨g,b⟩)

end VertexDecision.Universal.Decor
