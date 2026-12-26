import VertexDecision.UniversalRegularNumber

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 100000

open Bloom.Search.Binary.Gen Complexity
open VertexDecision.Universal.Lattice.Time.SourceTable (pos grid scale)
open Printer (sourceOrder supply span ample PrintOrder)
open Decor (main select printed powered selected anchor)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

abbrev Ready (x : Word) := Panel (pos x) (grid x).equations (span x)

structure Product {F : Type} {D : Board F} (f : Decor.Weld D → Bool) (a : Decor.Sound D) (L : ℚ) where
  rims : Decor.Rims f
  seat : Decor.Seating rims a L
  width : ∀ i, (rims.rim i).length ≤ 10

abbrev Output (x : Word) := Product (select x) (printed x) (span x)

def render (x : Word) (s : Ready x) : Output x where
  rims := s.rims (sourceOrder x) (printed x) (ample x) (Printer.tree x)
    (Decor.unique_slots x) (select x) (selected x)
  seat := s.seat (sourceOrder x) (printed x) (ample x) (f:=select x) (selected x)
    (Printer.tree x) (Decor.unique_slots x)
  width := s.width (sourceOrder x) (printed x) (ample x) (f:=select x) (selected x)
    (Printer.tree x) (Decor.unique_slots x)

abbrev Base (x : Word) := Wire.Sheet (scale x) (pos x) (grid x).equations

def draw (x : Word) {preset : Base x → Bool} (a : Heads (span x) preset) : Output x :=
  render x (assemble (ample x) a)

namespace Output
variable {x : Word} (s : Output x)
def kit := Decor.stencil x s.seat

theorem sides (i : Decor.Plates x) : ((kit s).list i).length ≤ 10 :=
  Decor.sides (s.rims.base (Decor.unique_slots x)) _ s.width i

theorem sound {f} (p : (kit s).Placed f) : ∃ v, (Binary.parse x).2.eval v :=
  Decor.read_stencil x s.seat p

end Output

end VertexDecision.Universal.Regular
