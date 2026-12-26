import VertexDecision.UniversalRoofDesign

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

structure Cabinet (m : Core → FaceTriple) where
  printed : Core → V3 → V2
  chief : c.Launch m (fun i => printed (coreStart Cut i))
  minor : ∀ e, e ≠ Cut → c.ShortFiller e (m (Shell.filler e)) (printed (Shell.filler e))

theorem furnish (flex : c.Flexible) (m : Core → FaceTriple) (f : Start U → V3 → V2) (h : c.Launch m f)
    (good : ∀ e, e ≠ Cut → (m (Shell.filler e)).nondegenerate (Wall (Shell.filler e))) :
    Nonempty (c.Cabinet m) := by
  choose ext h' using fun e : {e : Wire // e ≠ Cut} => c.build_short_filler flex e.val e.property _ (good _ e.property)
  let printed : Core → V3 → V2
    | .inl u => f (.inl u)
    | .inr none => f (.inr false)
    | .inr (some e) => if p : e = Cut then f (.inr true) else ext ⟨e,p⟩
  refine ⟨printed,?_,?_⟩
  · have eq : (fun i => printed (coreStart Cut i)) = f := by
      funext i
      rcases i with u|(_|_)
      · rfl
      · rfl
      simp [coreStart,Shell.filler,printed]
    rwa [eq]
  intro e ne
  simpa only [Shell.filler,printed,dite_eq_right ne] using h' ⟨e,ne⟩

def sectionOf : Core → Wire
  | .inl _ => Cut
  | .inr none => Cut
  | .inr (some e) => e

theorem whole (i : Start U) : c.sectionOf (coreStart Cut i) = Cut := by
  rcases i with u|(_|_) <;> rfl

theorem primary (i : Core) (p : c.sectionOf i = Cut) :
    ∃ j, i = coreStart Cut j := by
  rcases i with u|(_|e)
  · exact ⟨.inl u,rfl⟩
  · exact ⟨.inr false,rfl⟩
  change e = Cut at p
  subst e
  exact ⟨.inr true,rfl⟩

theorem secondary (i : Core) (p : c.sectionOf i ≠ Cut) :
    i = Shell.filler (c.sectionOf i) := by
  rcases i with u|(_|e)
  · exact (p rfl).elim
  · exact (p rfl).elim
  rfl

theorem mainWall (i : Bool) :
    Seats.exterior (U:=U) Cut (Cut,i) = coreStart Cut (.inr i) := by
  cases i <;> simp [Seats.exterior,coreStart]

theorem auxWall {e : Wire} (ne : e ≠ Cut) (i : Bool) :
    Seats.exterior (U:=U) Cut (e,i) = Shell.filler e := by
  simp [Seats.exterior,ne]

theorem extLabel (v : End Wire) : c.sectionOf (Seats.exterior Cut v) = v.1 := by
  rcases v with ⟨e,i⟩
  by_cases eq : e = Cut
  · subst e
    rw [c.mainWall i]
    exact c.whole (.inr i)
  rw [c.auxWall eq]
  rfl



def supply {m : Core → FaceTriple} (a : c.Cabinet m) (e : Wire) : ShortBand.Profile.Roof.Design c.M c.allowance :=
  if p : e = Cut then Launch.design c a.chief else ShortFiller.design c (a.minor e p)

theorem supply_pin {m : Core → FaceTriple} (a : c.Cabinet m) (v : End Wire) :
    (c.supply a v.1).endPt v.2 = a.printed (Seats.exterior Cut v) (Peg v) := by
  rcases v with ⟨e,i⟩
  change (c.supply a e).endPt i = _
  by_cases h : e = Cut
  · subst e
    rw [supply,dite_eq_left rfl,c.mainWall]
    cases i <;> rfl
  rw [supply,dite_eq_right h,c.auxWall h]
  rfl

end
end VertexDecision.Cap.Pins.StripCore

