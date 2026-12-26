import VertexDecision.UniversalWideTimeTurnTime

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

def used (s : Folio) : List s.kit.Flag :=
  let l := Scan.order s.req.job.strutIndex
  l.map (fun i => s.kit.pin (.inl i)) ++ l.map (fun i => s.kit.pin (.inr i))

theorem unused (s : Folio) (x : s.kit.Flag) : x ∉ used s ↔ ∀ i, s.kit.pin i ≠ x := by
  simp only [used,List.mem_append,List.mem_map,Scan.order_all,true_and,not_or,not_exists]
  constructor
  · rintro ⟨l,r⟩ (i|i)
    · exact l i
    exact r i
  exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩

def spare (s : Folio) (x : s.kit.Flag) :=
  decide (x ∉ used s) && decide (s.kit.turn x ∉ used s)

def usable (s : Folio) := (Scan.order (rank s)).filter (spare s)

theorem open_side (s : Folio) (x : s.kit.Flag) :
    x ∈ usable s ↔ (∀ i, s.kit.pin i ≠ x) ∧ ∀ i, s.kit.pin i ≠ s.kit.turn x := by
  simp [usable,spare,Scan.order_all,unused]

theorem available (s : Folio) : usable s ≠ [] := by
  obtain ⟨x,a,b⟩ := s.kit.pins.free_side
  exact List.ne_nil_of_mem ((open_side s x).mpr ⟨a,b⟩)

def first (s : Folio) := (usable s).head (available s)

theorem free (s : Folio) :
    (∀ i, s.kit.pin i ≠ first s) ∧ ∀ i, s.kit.pin i ≠ s.kit.turn (first s) :=
  (open_side s _).mp (List.head_mem (available s))

def pins (s : Folio) := s.kit.pins.withRoot (s.kit.turn (first s)) (free s).2

theorem unpinned (s : Folio) : ∀ i, (pins s).pin i ≠ (pins s).plates.start :=
  s.kit.pins.unpinned _ (free s).1 (free s).2

end VertexDecision.Universal.WideTime
