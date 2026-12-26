import VertexDecision.DiskShortRoofWitness
import VertexDecision.UniversalRoofMarkers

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

open DiskSection.ShortBand.Profile.Roof
local notation "pegs" => fun b d => Outline.shortPoint c.sel b d (V:=Low (R:=R)) (B:=A.Bottom)

def restrictDisk (b : Batch Disk) (g : Disk → Fin 3) (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (d : Disk) :
    Direction (ShortBand.has (g d)) (ShortBand.edge (g d)) where
  forward i x y := dir.forward (.inr (d,i)) (pegs b.sort d x) (pegs b.sort d y)
  reverse {_i x y} a u v := dir.reverse (.inr ⟨d,x,y,a,rfl,rfl⟩) ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
  opposite {_i _j x y} n a u v w t := dir.opposite
    (fun e => n (Prod.mk.inj (Sum.inr.inj e)).2) (.inr ⟨d,x,y,a,rfl,rfl⟩)
    ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ ⟨_,t,rfl⟩
  through {_i x y z} n a k u v w := dir.through
    (fun e => n (shortPoint_inj c.sel b.sort e).2) (.inr ⟨d,x,y,a,rfl,rfl⟩)
    (.inr ⟨d,x,z,k,rfl,rfl⟩) ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ ⟨_,w,rfl⟩

def chirality (b : Batch Disk) (g : Disk → Fin 3) (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (d : Disk) :=
  reflected (c.restrictDisk b g dir d)

theorem dance {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (i : ShortBand.Panel) (d : Disk)
    (eq : mir = c.chirality b g dir) : witness dir (c.canvas a b g W P D) (.inr (d,i)) := by
  subst mir
  have printed := h.signs d i
  have record := canonical (ShortBand.profile b g d) (c.restrictDisk b g dir d) i
  generalize t : triple (ShortBand.profile b g d) i = coord at record printed
  rcases coord with ⟨x,y,w⟩
  obtain ⟨l,fx,fy,fw,wx,wy,k⟩ := record
  refine ⟨pegs b.sort d x,pegs b.sort d y,pegs b.sort d w,.inr ⟨d,x,y,l,rfl,rfl⟩,⟨_,fx,rfl⟩,
    ⟨_,fy,rfl⟩,⟨_,fw,rfl⟩,fun e => wx (shortPoint_inj c.sel b.sort e).2,
    fun e => wy (shortPoint_inj c.sel b.sort e).2,?_⟩
  change sense (c.chirality b g dir d) (Cell.turn (D d i x) (D d i y) (D d i w)) at printed
  rw [at_disk,at_disk,at_disk]
  refine k.trans ?_
  change (c.chirality b g dir d = false) ↔ _
  cases r : c.chirality b g dir d <;> rw [r] at printed
  · exact iff_of_true rfl printed
  exact iff_of_false (by decide) (not_lt_of_ge (le_of_lt printed))

theorem choreography {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g))
    (ok : ∀ i, dir.Matches (shortened c.sel c.p b g W) (.inl i) (m i)) (eq : mir = c.chirality b g dir) :
    ∀ f, witness dir (c.canvas a b g W P D) f := by
  rintro (i|⟨d,i⟩)
  · apply records (L:=P (c.sectionOf i) ∘ a.printed i) (ok i) rfl
    rw [FaceTriple.determinant]
    exact lt_of_lt_of_eq (FaceTriple.determinant.mp (c.printed a i).2)
      ((h.rotations (c.sectionOf i)).2.1 (a.printed i (m i).A) (a.printed i (m i).C)
        (a.printed i (m i).P)).symm
  exact c.dance h dir i d eq

end
end VertexDecision.Cap.Pins.StripCore

