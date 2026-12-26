import VertexDecision.DiskShortAssign
import VertexDecision.StripBuildHeight

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Cap.Links
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

def shortPin (chart : Chart A.WallIndex c.sel) (u : End (SurfaceE A.WallIndex c.sel)) :=
  c.p (.inl (.inr (A.strip.address A.sideLabel c.sel c.order chart Parameters.tipIndex c.which
    (request u.1 u.2))))

def Flexible : Prop :=
  ∀ chart e, e ≠ splitEdge A.sideLabel c.sel →
    CopyAt (DiskArms.tilt c.M)
      (A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p (Shell.filler e))
      (c.shortPin chart (e,false)) (c.shortPin chart (e,true))

end VertexDecision.Cap.Pins.StripCore
