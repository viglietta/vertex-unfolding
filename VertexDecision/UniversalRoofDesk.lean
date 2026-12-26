import VertexDecision.DiskShortRoofLayout
import VertexDecision.DiskShortFiller
import VertexDecision.UniversalRampLaunch

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Branches Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option Elab.async false
set_option maxRecDepth 4096

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) [plan : JointPlan c]
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wire" => SurfaceE A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => c.shortPin plan.chart
local notation "Core" => CoreF U A.WallIndex c.sel
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which
local notation "Body" => A.FinalFaces c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Point" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel

def desk (v : End Wire) : Req ((Graph).port v) := by
  refine ⟨request v.1 v.2,?_⟩
  have e := A.strip.endpoints A.sideLabel Parameters.tipIndex c.sel c.order c.which c.G c.ready.hits
    (request v.1 v.2)
  have a := request_eta v.1 v.2
  rw [a.1,a.2] at e
  exact e

def counter (slots : ∀ d, Req d → ShortBand.Index) (v : End Wire) :=
  slots ((Graph).port v) (c.desk v)

theorem desk_face (v : End Wire) :
    c.shortRequest _ (c.desk v) = .inl (Seats.exterior Cut v) := by
  change Sum.inl (Seats.exterior Cut (edgeOf (request v.1 v.2),endOf (request v.1 v.2))) = _
  rw [(request_eta v.1 v.2).1,(request_eta v.1 v.2).2]

theorem desk_label (v : End Wire) :
    Peg v = c.p (socket c.sel ((Graph).port v) (c.shortLabel _ (c.desk v))) := by
  have a := (A.strip.disk_fixed A.sideLabel c.sel c.order plan.chart Parameters.tipIndex c.which (request v.1 v.2)).trans (c.desk v).property
  exact congrArg (fun d => c.p (socket c.sel d (c.shortLabel _ (c.desk v)))) a

def Assigned (b : Batch Disk) (g : Disk → Fin 3) (slots : ∀ d, Req d → ShortBand.Index) :=
  ∀ i, Function.Injective (slots i) ∧ ∀ r,
    let k := slots i r
    b.sort i (ShortBand.orig (g i) k) = c.shortLabel i r ∧
    b.sort i (ShortBand.orig (g i) (ShortBand.next k)) = c.shortLabel i r



theorem counter_unique {b : Batch Disk} {g : Disk → Fin 3} {slots : ∀ d, Req d → ShortBand.Index}
    (a : c.Assigned b g slots) (u v : End Wire)
    (same : (Graph).port u = (Graph).port v)
    (equal : c.counter slots u = c.counter slots v) : u = v := by
  have key (d e : Disk) (x : Req d) (y : Req e) (h : d = e) (k : slots d x = slots e y) :
      x.val = y.val := by
    subst e
    rw [(a d).1 k]
  have q : request u.1 u.2 = request v.1 v.2 := key _ _ (c.desk u) (c.desk v) same equal
  have t := request_eta u.1 u.2
  rw [q,(request_eta v.1 v.2).1,(request_eta v.1 v.2).2] at t
  exact Prod.ext t.1.symm t.2.symm

theorem counter_triangle {b : Batch Disk} {g : Disk → Fin 3} {slots : ∀ d, Req d → ShortBand.Index}
    (a : c.Assigned b g slots) (v : End Wire) :
    ShortBand.Profile.Roof.triangle (ShortBand.profile b g ((Graph).port v)) (c.counter slots v) := by
  have h := (a _).2 (c.desk v)
  exact (b.sort _).injective (h.1.trans h.2.symm)

end
end VertexDecision.Cap.Pins.StripCore

