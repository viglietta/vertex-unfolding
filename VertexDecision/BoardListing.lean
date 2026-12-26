import VertexDecision.GridListing
import VertexDecision.Layout

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384

def poles : Listing Pole := ⟨[.top,.bottom,.left,.right], by intro p; cases p <;> simp⟩

def labelsAt {U : Type} (D : U → Descriptor) (l : Listing U) : Listing (Tags D) :=
  (l.prod (poles.prod Listing.bool)).filter fun z =>
    if z.2.2 then (D z.1).owns z.2.1 = true else (D z.1).bonded z.2.1 = true

def cornersAt (xs : List V2) : Listing (Lock.Plate.Corner xs) :=
  ⟨xs.attach,fun p => List.mem_attach _ _⟩

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

def marks := labelsAt (boards Q).kind (pieces Q)
def panelList : Listing (boards Q).Panels := (pieces Q).sum (marks Q)
def armList : Listing (boards Q).Arm := (edges Q).sum (marks Q)
def flagList : Listing (printKit Q).Flag :=
  (panelList Q).sigma fun u => cornersAt ((printKit Q).list u)

def armId := (armList Q).names
def flagId := (flagList Q).names

def coordinates (d : Constants) := layout d Q (armId Q)

theorem coordinates_ok :
    ∃ d : Constants, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let Q := (Reduction.generate t).equations
      let T := coordinates Q d
      (boardPins Q).PricedData (∃ x, t.eval x) d.bits T.1 T.2.1 T.2.2
        (sizeAt (boards Q).kind fixedS) := by
  obtain ⟨d,ok⟩ := layout_exists
  exact ⟨d,fun t => ok t (armId _)⟩

end VertexDecision.Trace.Build
